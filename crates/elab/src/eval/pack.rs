// SPDX-License-Identifier: Apache-2.0
//! The packed-value operations of the evaluator: the hardware pack of the leaves of a value
//! into `UInt[W]` (`Op::Pack`), the hardware unpack of bits into a value (`Op::Extract`), and
//! `reinterpret` between a hardware data type and its bits (ADR 0042). Each walk keeps its own
//! stack.

use super::arms::leaf_ty;
use super::hwops::{Side, convert_text, lit_of, share};
use super::{Evaluator, Opnd, Out, Res, at, fail};
use crate::Code;
use crate::agg::Agg;
use crate::hw::{HwId, Node, Op, Seen, Val};
use crate::int::{BitBuf, words};
use crate::limit;
use crate::ops::{self, MAX_WIDTH, int_text};
use crate::types::{Span, Ty, TyId, Types, upward};
use crate::unpack::unpack;
use crate::value::{Value, copy_list, width_size};
use core_ir::Bits;
use parse::ast::Pos;
use resolve::Prelude;
use std::num::NonZeroU32;

/// How a hardware unpack makes the leaf of a scalar type from its bits.
#[derive(Clone, Copy)]
pub(super) enum Leaf {
    /// A binder of a `match`: an `extract` node, charged as a hardware operation with one
    /// operand.
    Charged,
    /// `reinterpret` of bits of this width: an `extract` node with no charge here. A leaf with
    /// all the bits is the bits at the type of the leaf (section 7.4).
    Whole(u32),
}

/// The width of the bits type of the data type `t`. The pair check gave 1 to 65536 bits.
fn bits_width(tys: &Types, t: TyId) -> u32 {
    u32::try_from(tys.meta(t).width.to_u64().unwrap_or(0)).unwrap_or(u32::MAX)
}

/// A data type of `reinterpret` (section 5.6): hardware data that is not a `UInt` and not an
/// `SInt`.
fn data_type(tys: &Types, t: TyId) -> bool {
    tys.meta(t).data && !tys.get(t).is_finite()
}

/// Whether the type `t` has a bits type `UInt[data_bits(t)]`: its width is 1 to 65536.
pub(super) fn has_bits(tys: &Types, t: TyId) -> bool {
    (tys.meta(t).width.to_u64()).is_some_and(|w| (1..=MAX_WIDTH).contains(&w))
}

/// The row of the pair check of `reinterpret` to `t` of a value of the type `u` (step 5 of
/// section 5.6, Lean `pairRow`). It is the first row of section 6.2 that applies, or 0 for a
/// valid pair. A valid pair is a `UInt` or an `SInt` of one width on both sides, or a data type
/// and its bits type. The check reads only the kind and the metadata of the types.
fn pair_row(tys: &Types, t: TyId, u: TyId) -> u8 {
    let (mt, mu) = (tys.meta(t), tys.meta(u));
    let bits_of = |d: TyId, b: TyId| *tys.get(b) == Ty::UInt(bits_width(tys, d));
    if tys.get(t).is_finite() && tys.get(u).is_finite() {
        u8::from(mt.width != mu.width)
    } else if !mt.data || !mu.data {
        2
    } else if (data_type(tys, t) && !has_bits(tys, t)) || (data_type(tys, u) && !has_bits(tys, u)) {
        3
    } else if data_type(tys, t) && data_type(tys, u) {
        4
    } else if data_type(tys, t) {
        if bits_of(t, u) { 0 } else { 5 }
    } else if bits_of(u, t) {
        0
    } else {
        6
    }
}

/// The `S010` text of the row `pair_row` of `reinterpret` to `t` of a value of the type `u`
/// (section 6.2, Lean `pairText`). `{X}` is the first of `t` and `u` that the row names. Each
/// text names the types in their source form.
fn pair_text(tys: &Types, t: TyId, u: TyId) -> String {
    let (to, from) = (tys.text(t), tys.text(u));
    let to_bits = int_text(&tys.meta(t).width);
    let from_bits = int_text(&tys.meta(u).width);
    match pair_row(tys, t, u) {
        2 => {
            let named = if tys.meta(t).data { from } else { to };
            format!(
                "`reinterpret` converts only hardware data, not {named}; use hardware data, for \
                 example a `UInt`, on both sides"
            )
        }
        3 => {
            let (named, bits) = if data_type(tys, t) && !has_bits(tys, t) {
                (to, to_bits)
            } else {
                (from, from_bits)
            };
            format!(
                "`reinterpret` has no bits type for {named}, because {named} has {bits} bits, \
                 and a `UInt` has 1 to 65536 bits; convert its parts one at a time, or remove \
                 the conversion"
            )
        }
        4 => format!(
            "`reinterpret` converts {from} to {to} only through UInt[{from_bits}]; convert the \
             value to UInt[{from_bits}] first"
        ),
        5 => format!(
            "`reinterpret` makes {to} only from UInt[{to_bits}], not {from}; convert the value \
             to UInt[{to_bits}] first"
        ),
        6 => format!(
            "`reinterpret` gives the bits of {from} only as UInt[{from_bits}], not {to}; convert \
             to UInt[{from_bits}], then convert that value to {to}"
        ),
        _ => convert_text(Prelude::Reinterpret, tys.get(t), tys.get(u), &from, &to),
    }
}

impl Evaluator<'_> {
    /// The hardware leaf of the scalar type `ty` that the side gives: a constant for a static
    /// leaf, the node itself for a hardware leaf.
    fn pack_leaf(&mut self, pos: Pos, side: &Side<'_>, width: u32) -> Res<HwId> {
        match (side, side.value()) {
            (Side::Hw(h), _) => Ok(*h),
            (_, Some(v)) => lit_of(pos, v.clone(), &mut self.graph, &self.tys),
            _ => fail(
                Code::S010,
                pos,
                format!("a part of UInt[{width}] has no leaves"),
            ),
        }
    }

    /// Pushes the hardware leaves of the part `side` of the type `ty` onto `leaves`, in packing
    /// order (section 7.4, Lean `Agg.packLeaves`). A static leaf is a constant, and a leaf of a
    /// reference refers to its name, so the walk never expands a reference into a node. A part
    /// without a leaf and without a bit adds nothing, and the metadata tells it with no walk. A
    /// part without a leaf and with `w` bits holds only reserved bits, so it adds the constant 0
    /// of `w` bits. A layout record (ADR 0057) gives its parts from the bit 0 up (`upward`), and
    /// reserved bits give the constant 0 of their width. The walk keeps its own stack. The
    /// copies of the payload values paid for each part that it visits.
    fn pack_collect(
        &mut self,
        pos: Pos,
        width: u32,
        (ty, side): (TyId, Side<'_>),
        leaves: &mut Vec<HwId>,
    ) -> Res<()> {
        /// A container whose parts wait: the next part to visit and the count.
        struct Frame<'a> {
            ty: TyId,
            side: Side<'a>,
            next: u64,
            len: u64,
            /// The parts of a layout record from the bit 0 up (ADR 0057).
            order: Option<Vec<(Option<usize>, Span)>>,
        }
        let mut stack: Vec<Frame<'_>> = Vec::new();
        let mut visit = Some((ty, side));
        loop {
            let taken = visit.take();
            if let Some((t, _)) = &taken
                && self.tys.meta(*t).leaves.is_zero()
            {
                if let Some(w) = self.tys.meta(*t).width.to_u64().filter(|w| *w > 0) {
                    leaves.push(self.zero_leaf(pos, width, w)?);
                }
            } else if let Some((t, side)) = taken {
                #[cfg(test)]
                crate::counters::add(crate::counters::Count::Packed, 1);
                let order = self.tys.layout(t).map(upward);
                let len = match self.tys.get(t) {
                    Ty::Bool | Ty::UInt(_) | Ty::SInt(_) => {
                        leaves.push(self.pack_leaf(pos, &side, width)?);
                        None
                    }
                    Ty::Array(_, n) => Some(n.to_u64().unwrap_or(u64::MAX)),
                    Ty::Tuple(ts) => Some(ts.len() as u64),
                    Ty::Struct(_) | Ty::Enum(_) => {
                        Some(self.tys.parts(t).map_or(0, |p| p.types.len() as u64))
                    }
                    _ => {
                        return fail(
                            Code::S010,
                            pos,
                            format!("a part of UInt[{width}] has no leaves"),
                        );
                    }
                };
                if let Some(len) = len {
                    let len = order.as_ref().map_or(len, |o| o.len() as u64);
                    stack.push(Frame {
                        ty: t,
                        side,
                        next: 0,
                        len,
                        order,
                    });
                }
            }
            let Some(top) = stack.last_mut() else {
                return Ok(());
            };
            if top.next >= top.len {
                stack.pop();
                continue;
            }
            let mut part = top.next;
            top.next += 1;
            if let Some(order) = &top.order {
                match order.get(usize::try_from(part).unwrap_or(usize::MAX)) {
                    Some((Some(k), _)) => part = *k as u64,
                    Some((None, span)) => {
                        let w = u64::from(span.width);
                        leaves.push(self.zero_leaf(pos, width, w)?);
                        continue;
                    }
                    None => continue,
                }
            }
            let (ct, step, offset) = self.child_of(pos, top.ty, part)?;
            let leaf = leaf_ty(self.tys.get(ct));
            let empty = leaf.is_none() && self.tys.meta(ct).leaves.is_zero();
            let env = (&mut self.graph, &mut self.paths);
            let idx = usize::try_from(part).unwrap_or(usize::MAX);
            let Some(child) = top
                .side
                .child(idx, (&step, offset, leaf.as_ref(), empty), pos, env)
            else {
                return fail(
                    Code::S010,
                    pos,
                    format!("a part of UInt[{width}] has no leaves"),
                );
            };
            visit = Some((ct, child));
        }
    }

    /// The constant 0 of `w` bits: reserved bits of a pack into `UInt[width]` (ADR 0057).
    fn zero_leaf(&mut self, pos: Pos, width: u32, w: u64) -> Res<HwId> {
        let Some(w) = u32::try_from(w).ok().and_then(NonZeroU32::new) else {
            return fail(
                Code::S010,
                pos,
                format!("a part of UInt[{width}] has no leaves"),
            );
        };
        lit_of(pos, Value::UInt(Bits::zero(w)), &mut self.graph, &self.tys)
    }

    /// The hardware pack at `pos` into `UInt[width]` of the leaves of the parts `parts`, each
    /// with its type, in packing order (`Op::Pack`, section 7.4). The node has no charge here:
    /// the lowering charges each core node of a pack.
    pub(super) fn pack_hw(&mut self, pos: Pos, width: u32, parts: &[(TyId, Val)]) -> Res<HwId> {
        let mut leaves = Vec::new();
        for (ty, val) in parts {
            let side = match val {
                Val::Static(v) => Side::Val(v),
                Val::Hw(h) => Side::Hw(*h),
                Val::Agg(a) => Side::of_agg(a),
                Val::Handle(_) | Val::Pending(..) => {
                    return fail(
                        Code::S010,
                        pos,
                        format!("a part of UInt[{width}] has no leaves"),
                    );
                }
            };
            self.pack_collect(pos, width, (*ty, side), &mut leaves)?;
        }
        Ok(self.graph.mk(pos, Ty::UInt(width), Op::Pack(width), leaves))
    }

    /// `reinterpret` at `pos` to the type `to` of the data `d` (section 5.6, Lean `recast`). The
    /// copies of the arguments and the rules of a `data` context come before it. The pair check
    /// comes first, with no charge: `S010` with the text of its row (`pair_text`). A `UInt` and
    /// an `SInt` of one width convert by the rule of slice 1. Else one side is a data type `D`,
    /// and the other side is exactly `UInt[n]`, with `n` the `data_bits` of `D`. The bits of a
    /// value put its first leaf in the low bits (section 5.1).
    ///
    /// - A static pack charges the size of its result, then packs the leaves.
    /// - A hardware pack gives the node `(pack n ..)` of the leaves (`pack_hw`), with no charge.
    /// - An unpack checks the depth of its result, then the size limit at its zero size. Each
    ///   check gives `S015` at the call.
    /// - A static unpack then charges the zero size of `D` and reads the leaves.
    /// - A hardware unpack of `b` with two or more leaves marks `b` (`share`). The mark charges
    ///   the size of `b`. Then the unpack charges the zero size of `D` for its parts, unless `D`
    ///   is an enum. Each leaf is `(extract b o w)`.
    /// - One leaf is the operand at the other type (`Graph::retype`), with no node.
    /// - A hardware node has no charge here: the lowering charges each core node (section 7.4).
    pub(super) fn recast(&mut self, pos: Pos, to: TyId, d: Opnd) -> Res<Val> {
        let from = match &d {
            Opnd::Hw(h) => Some(self.tys.mk(self.graph.ty(*h))),
            Opnd::Static(out) => self.store.seen(out).ty(&self.graph, &mut self.tys),
        };
        let Some(from) = from else {
            return fail(
                Code::S010,
                pos,
                format!("{} is not data", self.opnd_text(&d)),
            );
        };
        if pair_row(&self.tys, to, from) != 0 {
            return fail(Code::S010, pos, pair_text(&self.tys, to, from));
        }
        if self.tys.get(to).is_finite() {
            self.pack_of(pos, to, from, d)
        } else {
            self.unpack_of(pos, to, &d)
        }
    }

    /// The depth check of a new enum value of the type `t` at `pos` (section 5.5): 1 more than
    /// its type. It comes before the value, the charge, and the shared mark exist.
    pub(super) fn enum_depth(&self, pos: Pos, t: TyId) -> Res<()> {
        self.bounded(pos, 1 + t.depth().max(1))
    }

    /// `reinterpret` at `pos` to the finite type `to` of the data `d` of the type `from`, after
    /// the pair check (Lean `packOf`). It is a conversion of slice 1 when `from` is finite, else
    /// a pack.
    fn pack_of(&mut self, pos: Pos, to: TyId, from: TyId, d: Opnd) -> Res<Val> {
        let signed = matches!(self.tys.get(to), Ty::SInt(_));
        let finite = self.tys.get(from).is_finite();
        let width = bits_width(&self.tys, from);
        let out = match d {
            Opnd::Hw(h) if finite => return self.hw_convert(pos, Prelude::Reinterpret, to, h),
            Opnd::Hw(h) => Out::Made(Val::Hw(h)),
            Opnd::Static(out) => out,
        };
        match self.store.seen(&out) {
            Seen::Static(v @ (Value::UInt(x) | Value::SInt(x))) if finite => {
                let made = ops::reinterpret(signed, x, v.size(), &mut self.fuel);
                return Ok(Val::Static(made.map_err(at(pos))?));
            }
            Seen::Static(_) => {
                // The size does not read the leaves, so the charge comes before the pack.
                self.charge(pos, u128::from(width_size(width)))?;
                let mut buf = BitBuf::new(width);
                if let Seen::Static(v) = self.store.seen(&out) {
                    v.pack_into(&self.tys, &mut buf);
                }
                let Some(bits) = buf.finish(width) else {
                    return fail(
                        Code::S010,
                        pos,
                        format!("a part of UInt[{width}] has no leaves"),
                    );
                };
                return Ok(Val::Static(Value::UInt(bits)));
            }
            _ => {}
        }
        let val = self.store.take(out);
        let h = self.pack_hw(pos, width, &[(from, val)])?;
        if let Some(Node { args, .. }) = self.graph.node(h)
            && let [leaf] = args.as_slice()
        {
            let leaf = *leaf;
            return Ok(Val::Hw(self.graph.retype(pos, leaf, Ty::UInt(width))));
        }
        Ok(Val::Hw(h))
    }

    /// The unpack at `pos` of the bits `d` to the data type `to`, after the pair check (Lean
    /// `unpackOf`).
    fn unpack_of(&mut self, pos: Pos, to: TyId, d: &Opnd) -> Res<Val> {
        self.bounded(pos, self.tys.zero_depth(to))?;
        limit::zero(&self.tys.meta(to).zero_size).map_err(at(pos))?;
        match d {
            Opnd::Static(out) => {
                let Seen::Static(Value::UInt(x)) = self.store.seen(out) else {
                    return fail(
                        Code::S010,
                        pos,
                        format!("{} is not data", self.opnd_text(d)),
                    );
                };
                // The size does not read the bits, so the charge comes before the unpack.
                self.fuel
                    .pay_int(&self.tys.meta(to).zero_size)
                    .map_err(at(pos))?;
                let Some(v) = unpack(&self.tys, &words(x), to, 0) else {
                    return fail(
                        Code::S010,
                        pos,
                        format!("{} has no static unpack", self.tys.text(to)),
                    );
                };
                Ok(Val::Static(v))
            }
            Opnd::Hw(b) => {
                let leaves = self.tys.meta(to).leaves.to_u64().unwrap_or(u64::MAX);
                let env = (&mut self.fuel, &mut self.graph, &mut self.naming);
                let b = share(pos, leaves, env, *b)?;
                if !matches!(self.tys.get(to), Ty::Enum(_)) {
                    self.fuel
                        .pay_int(&self.tys.meta(to).zero_size)
                        .map_err(at(pos))?;
                }
                let whole = Leaf::Whole(bits_width(&self.tys, to));
                Ok(self.unpack_hw(pos, (b, whole), to, 0)?.into_val())
            }
        }
    }

    /// The hardware unpack of the bits `y` from the bit `off` into a value of the type `t` at
    /// `pos` (section 7.4). A data scalar is one leaf of `y`, which `leaf` makes. A part without
    /// a leaf is its static value, which the metadata tells with no walk. The other parts keep
    /// the packing order. The zero size of the type paid for the walk before (section 5.4). The
    /// walk keeps its own stack.
    pub(super) fn unpack_hw(
        &mut self,
        pos: Pos,
        (y, leaf): (HwId, Leaf),
        t: TyId,
        off: u64,
    ) -> Res<Agg> {
        enum Step {
            Visit(TyId, u64),
            Node(TyId, usize),
        }
        let mut done: Vec<Agg> = Vec::new();
        let mut work = vec![Step::Visit(t, off)];
        while let Some(step) = work.pop() {
            let (t, off) = match step {
                Step::Visit(t, off) => (t, off),
                Step::Node(t, n) => {
                    let xs = done.split_off(done.len().saturating_sub(n));
                    let Some(node) = Agg::node(&self.graph, &self.tys, t, xs) else {
                        return fail(Code::S010, pos, "the part has the wrong shape".to_owned());
                    };
                    done.push(node);
                    continue;
                }
            };
            if self.tys.meta(t).leaves.is_zero() {
                let Some(v) = crate::unpack::unpack(&self.tys, &[], t, off) else {
                    return fail(
                        Code::S010,
                        pos,
                        format!("{} has no static unpack", self.tys.text(t)),
                    );
                };
                done.push(Agg::Static(v));
                continue;
            }
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Unpacked, 1);
            match self.tys.get(t).clone() {
                scalar @ (Ty::Bool | Ty::UInt(_) | Ty::SInt(_)) => {
                    let width = u32::try_from(self.tys.meta(t).width.to_u64().unwrap_or(0))
                        .unwrap_or(u32::MAX);
                    let start = u32::try_from(off).unwrap_or(u32::MAX);
                    let op = Op::Extract {
                        off: start,
                        w: width,
                    };
                    let h = match leaf {
                        Leaf::Whole(all) if all == width => self.graph.retype(pos, y, scalar),
                        Leaf::Whole(_) => self.graph.mk(pos, scalar, op, vec![y]),
                        Leaf::Charged => {
                            let Val::Hw(h) = self.node(pos, scalar, op, vec![y])? else {
                                return fail(Code::S010, pos, "an extract is hardware".to_owned());
                            };
                            h
                        }
                    };
                    done.push(Agg::Hw(h));
                }
                Ty::Array(elem, len) => {
                    let n = usize::try_from(len.to_u64().unwrap_or(0)).unwrap_or(0);
                    let width = self.tys.meta(elem).width.to_u64().unwrap_or(0);
                    work.push(Step::Node(t, n));
                    work.extend(
                        (0..n as u64).rev().map(|k| {
                            Step::Visit(elem, off.saturating_add(k.saturating_mul(width)))
                        }),
                    );
                }
                Ty::Tuple(parts) => {
                    work.push(Step::Node(t, parts.len()));
                    work.extend(parts.iter().enumerate().rev().map(|(k, part)| {
                        Step::Visit(*part, off.saturating_add(self.tys.offset(t, k as u64)))
                    }));
                }
                Ty::Struct(_) | Ty::Enum(_) => {
                    let Some(parts) = self.tys.parts(t) else {
                        return fail(
                            Code::S010,
                            pos,
                            format!("{} has no specialization", self.tys.text(t)),
                        );
                    };
                    let parts = copy_list(parts.types);
                    work.push(Step::Node(t, parts.len()));
                    work.extend(parts.iter().enumerate().rev().map(|(k, part)| {
                        Step::Visit(*part, off.saturating_add(self.tys.offset(t, k as u64)))
                    }));
                }
                other => {
                    return fail(
                        Code::S010,
                        pos,
                        format!("{} is not hardware data", self.tys.text_of(&other)),
                    );
                }
            }
        }
        match done.pop() {
            Some(a) => Ok(a),
            None => fail(Code::S010, pos, "the unpack has no value".to_owned()),
        }
    }
}
