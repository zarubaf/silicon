// SPDX-License-Identifier: Apache-2.0
//! The bit range `x[hi:lo]` and the bit index `x[i]` of a `UInt` (ADR 0049, F82, design sections
//! 5.1, 5.2, and 6.2), as Lean `rangeOf`, `rangeBounds`, `bitIndex`, and `selectBits` define them.
//! A selection of a static `UInt` uses the function of the core `extract`, and a selection of a
//! hardware `UInt` makes one `extract` node. A bit index is a step of a read (`eval/place`), and a
//! bit range is a node of its own: its base evaluates in full, then `hi`, then `lo`.

use super::place::Index;
use super::{Evaluator, Out, Res, fail, need};
use crate::Code;
use crate::agg::Agg;
use crate::hw::{Handle, Op, Seen, Val};
use crate::int::Int;
use crate::ops::int_text;
use crate::types::{Ty, TyId};
use crate::value::Value;
use parse::ast::{Expr, Pos};
use resolve::Target;

/// The `S010` text "Bit range of a type" of section 6.2.
const RANGE_TYPE: &str = "a type takes its arguments as `[a, b]`, not as a bit range `[hi:lo]`";

/// The `S010` text "Bit range as a place" of section 6.2. It holds for a bit index too.
const BIT_PLACE: &str = "a bit range or a bit index is not a place; assign the whole value, for \
                         example `v = v[7:4] ## x;`";

/// The `S017` text "Bit range as a target" of section 6.2. It holds for a bit index too.
pub(super) const BIT_TARGET: &str = "a bit range or a bit index is not a `:=` target; drive the \
                                     whole value, for example `r := r[7:4] ## x;`";

/// A bound of a bit range, read once when it evaluates: a static integer, or the text of a
/// value that is not one (Lean `indexOf`).
pub(super) enum Bound {
    Int(Int),
    Bad(String),
}

/// The two bounds of a bit range at the node `pos`: `hi` at `hp` and `lo` at `lp`.
pub(super) struct Bounds {
    pub(super) pos: Pos,
    pub(super) hp: Pos,
    pub(super) lp: Pos,
    pub(super) hi: Bound,
    pub(super) lo: Bound,
}

impl Bound {
    /// The integer, else `S010` at `pos` (check 3 of section 5.2).
    fn int(&self, pos: Pos) -> Res<&Int> {
        match self {
            Bound::Int(k) => Ok(k),
            Bound::Bad(v) => fail(
                Code::S010,
                pos,
                format!("an index is a static integer, not {v}"),
            ),
        }
    }
}

/// The name of the type `UInt[w]` in a message.
fn uint_name(w: u32) -> String {
    format!("UInt[{w}]")
}

/// The `S013` text "Bit range out of range" for the bounds `h` and `l` of a `UInt[w]`.
fn range_out_text(h: &Int, l: &Int, w: u32) -> String {
    format!(
        "the bit range [{}:{}] is out of range for {}; use bounds from {} down to 0",
        int_text(h),
        int_text(l),
        uint_name(w),
        w - 1
    )
}

impl Evaluator<'_> {
    /// The width `W` of a `UInt[W]`, static or hardware (Lean `Val.uintWidth?`). A part of a node
    /// is the same value before its normal form.
    pub(super) fn uint_width(&self, s: Seen<'_>) -> Option<u32> {
        match s {
            Seen::Static(Value::UInt(x)) | Seen::Agg(Agg::Static(Value::UInt(x))) => {
                Some(x.width())
            }
            Seen::Hw(h) => match self.graph.ty(h) {
                Ty::UInt(w) => Some(w),
                _ => None,
            },
            Seen::Agg(Agg::Hw(h)) => self.uint_width(Seen::Hw(*h)),
            Seen::Agg(Agg::Ref(_, t)) => match self.tys.get(*t) {
                Ty::UInt(w) => Some(*w),
                _ => None,
            },
            _ => None,
        }
    }

    /// A `UInt` as the base of a step of a `:=` target (Lean `Val.uintBase`): a `UInt` value, or
    /// a handle of a `UInt` register, wire, own output, or child input.
    pub(super) fn uint_base(&self, s: Seen<'_>) -> bool {
        let data = match s {
            Seen::Handle(Handle::Res { ty, .. }) => *ty,
            Seen::Handle(Handle::Input { port, .. }) => port.ty,
            s => return self.uint_width(s).is_some(),
        };
        matches!(self.tys.get(data), Ty::UInt(_))
    }

    /// The width of a type of other data (Lean `otherData`): an `SInt`, a `Bool`, a struct, or an
    /// enum. Such data takes a bit selection only after a `reinterpret`.
    pub(super) fn other_ty(&self, t: TyId) -> Option<Int> {
        matches!(
            self.tys.get(t),
            Ty::SInt(_) | Ty::Bool | Ty::Struct(_) | Ty::Enum(_)
        )
        .then(|| self.tys.meta(t).width.clone())
    }

    /// The width of the value `s` when it is other data (`other_ty`).
    fn other_data(&self, s: Seen<'_>) -> Option<Int> {
        let hw = |ty: Ty| match ty {
            Ty::SInt(w) => Some(Int::from_u64(u64::from(w))),
            Ty::Bool => Some(Int::from_u64(1)),
            ty => self.tys.id_of(&ty).and_then(|t| self.other_ty(t)),
        };
        match s {
            Seen::Static(v) | Seen::Agg(Agg::Static(v)) => match v {
                Value::SInt(x) => Some(Int::from_u64(u64::from(x.width()))),
                Value::Bool(_) => Some(Int::from_u64(1)),
                Value::Record(t, _) | Value::Enum(t, ..) => self.other_ty(*t),
                _ => None,
            },
            Seen::Hw(h) => hw(self.graph.ty(h)),
            Seen::Agg(Agg::Hw(h)) => hw(self.graph.ty(*h)),
            Seen::Agg(a) => a.stored_ty().and_then(|t| self.other_ty(t)),
            Seen::Handle(_) | Seen::Pending(..) => None,
        }
    }

    /// Whether `s` is an array, a tuple, or a list: static, as a node, or as a reference (Lean
    /// `Val.container`).
    fn is_container(&self, s: Seen<'_>) -> bool {
        match s {
            Seen::Static(Value::Array(..) | Value::Tuple(..) | Value::List(..))
            | Seen::Agg(Agg::Array(..) | Agg::Tuple(..) | Agg::List(..)) => true,
            Seen::Agg(Agg::Ref(_, t)) => matches!(self.tys.get(*t), Ty::Array(..) | Ty::Tuple(_)),
            _ => false,
        }
    }

    /// `S010` at the index `pos` of the value `s`, which takes no index (check 2 of section 5.2,
    /// Lean `noIndex`). Other data gets the fix of ADR 0049.
    pub(super) fn no_index<T>(&self, pos: Pos, s: Seen<'_>) -> Res<T> {
        let shown = self.text(s);
        match self.other_data(s) {
            Some(n) => fail(Code::S010, pos, bit_index_text(&shown, &n)),
            None => fail(Code::S010, pos, index_text(&shown)),
        }
    }

    /// Check 2 of a bit range at `pos` for an operand that is no `UInt` (Lean `rangeKind`). The
    /// kind of the operand `shown` selects the text: a container, a type, other data of `other`
    /// bits, or another value.
    pub(super) fn range_kind<T>(
        pos: Pos,
        shown: &str,
        other: Option<Int>,
        (container, ty): (bool, bool),
    ) -> Res<T> {
        fail(Code::S010, pos, range_text(shown, other, (container, ty)))
    }

    /// Check 2 of a bit range at `pos` on the value `s`: the width of a `UInt`, else
    /// `range_kind` (Lean `rangeOperand`).
    fn range_operand(&self, pos: Pos, s: Seen<'_>) -> Res<u32> {
        if let Some(w) = self.uint_width(s) {
            return Ok(w);
        }
        let ty = matches!(s, Seen::Static(Value::Type(_)));
        Self::range_kind(
            pos,
            &self.text(s),
            self.other_data(s),
            (self.is_container(s), ty),
        )
    }

    /// A bit range or a bit index of the value `s` as a step of a place (Lean `placeStep`): a
    /// bit range of another value fails check 2, and else the step is "Bit range as a place".
    pub(super) fn bit_place<T>(&self, pos: Pos, s: Seen<'_>, range: bool) -> Res<T> {
        if range {
            self.range_operand(pos, s)?;
        }
        fail(Code::S010, pos, BIT_PLACE.to_owned())
    }

    /// The bound of a bit range at its static position, read once (Lean `indexOf`).
    pub(super) fn bound_of(&self, o: &Out) -> Bound {
        match self.store.value(o) {
            Value::Int(k) => Bound::Int(k.clone()),
            Value::UInt(x) => Bound::Int(Int::from_unsigned(x)),
            v => Bound::Bad(v.text(&self.tys)),
        }
    }

    /// The bit range `base[hi:lo]` at `pos` in an expression, whose node charged (Lean
    /// `rangeOf`). A type name or a struct item as the base charges its name node and makes no
    /// type. Another base evaluates and gives its data. It waits while each bound evaluates and
    /// gets check 1. Then the checks 2 to 4 run, and the bits are selected.
    pub(super) fn range_expr(
        &mut self,
        pos: Pos,
        (base, hi, lo): (&Expr, &Expr, &Expr),
        place: bool,
    ) -> Res<Option<Out>> {
        let named_type = match base {
            Expr::Name { pos: bp, id, .. }
                if matches!(self.target(*id), Some(Target::Prelude(k)) if k.is_type())
                    || self.struct_item(*id).is_some() =>
            {
                Some(*bp)
            }
            _ => None,
        };
        let at = if let Some(bp) = named_type {
            self.charge(bp, 1)?;
            None
        } else {
            let out = self.eval_root(base, place)?;
            let out = need(base, out)?;
            let data = self.base_data(pos, out)?;
            Some(self.store.park(data.into_out()))
        };
        let bounds = Bounds {
            pos,
            hp: hi.pos(),
            lp: lo.pos(),
            hi: self.bound_at(hi)?,
            lo: self.bound_at(lo)?,
        };
        let Some(at) = at else {
            return fail(Code::S010, pos, RANGE_TYPE.to_owned());
        };
        let data = self.store.resume_one(at);
        let width = self.range_operand(pos, self.store.seen(&data))?;
        let (off, n) = range_bounds(&bounds, width)?;
        Ok(Some(Out::Made(
            self.select_bits(pos, &data, off, n, false)?,
        )))
    }

    /// The bound `e` of a bit range: it evaluates and is static (check 1).
    pub(super) fn bound_at(&mut self, e: &Expr) -> Res<Bound> {
        let o = self.eval(e)?;
        let o = need(e, o)?;
        self.check_static(e.pos(), &o)?;
        Ok(self.bound_of(&o))
    }

    /// The bit index `i` at `xp` of the `UInt` `base`, a result of the index at `q` (Lean
    /// `bitIndex` and `selectBits`). The result is a new `Bool`.
    pub(super) fn bit_at(&mut self, q: Pos, xp: Pos, base: &Out, i: &Index) -> Res<Out> {
        let w = self.uint_width(self.store.seen(base)).unwrap_or(0);
        let k = bit_index(xp, w, i)?;
        Ok(Out::Made(self.select_bits(q, base, k, 1, true)?))
    }

    /// The `n` bits from the bit `off` of the `UInt` `base` at `pos`, after its checks (Lean
    /// `selectBits`). A static operand makes a new value, so it charges the size of its result.
    /// A hardware operand makes one `extract` node, which charges 1 plus its one operand. A bit
    /// index gives a `Bool`.
    fn select_bits(&mut self, pos: Pos, base: &Out, off: u32, n: u32, bit: bool) -> Res<Val> {
        match self.store.seen(base) {
            Seen::Static(Value::UInt(x)) | Seen::Agg(Agg::Static(Value::UInt(x))) => {
                let r = if bit {
                    Value::Bool(crate::int::bit(x, off))
                } else {
                    Value::UInt(x.extract(off, n))
                };
                self.charge(pos, u128::from(r.size()))?;
                Ok(Val::Static(r))
            }
            Seen::Hw(h) => {
                let ty = if bit { Ty::Bool } else { Ty::UInt(n) };
                self.node(pos, ty, Op::Extract { off, w: n }, vec![h])
            }
            Seen::Agg(Agg::Hw(h)) => {
                let (ty, h) = (if bit { Ty::Bool } else { Ty::UInt(n) }, *h);
                self.node(pos, ty, Op::Extract { off, w: n }, vec![h])
            }
            s => {
                let ty = matches!(s, Seen::Static(Value::Type(_)));
                Self::range_kind(
                    pos,
                    &self.text(s),
                    self.other_data(s),
                    (self.is_container(s), ty),
                )
            }
        }
    }

    /// The type that the bit range `b` selects in a part of the data type `t` of a query (Lean
    /// `tyStep`): `UInt[hi - lo + 1]` of a `UInt`, else check 2 fails.
    pub(super) fn range_ty(&mut self, t: TyId, b: &Bounds) -> Res<(usize, TyId)> {
        match self.tys.get(t) {
            Ty::UInt(w) => {
                let (lo, n) = range_bounds(b, *w)?;
                Ok((lo as usize, self.tys.mk(Ty::UInt(n))))
            }
            ty => {
                let kind = (
                    matches!(ty, Ty::Array(..) | Ty::Tuple(_) | Ty::List(_)),
                    matches!(ty, Ty::Type),
                );
                Self::range_kind(b.pos, &self.query_part_text(t), self.other_ty(t), kind)
            }
        }
    }
}

/// The `S010` texts of a bit range of an operand `shown` that is no `UInt` (section 6.2, Lean
/// `rangeKind`): a container, a type, other data of `other` bits, or another value. The width is
/// `data_bits` in full decimal, also above 256 bits, as Lean prints `t.info.width`.
fn range_text(shown: &str, other: Option<Int>, (container, ty): (bool, bool)) -> String {
    if container {
        format!(
            "a bit range `[hi:lo]` needs a UInt, not {shown}; select each element with a static \
             index"
        )
    } else if ty {
        RANGE_TYPE.to_owned()
    } else if let Some(n) = other {
        format!(
            "a bit range `[hi:lo]` needs a UInt, not {shown}; write \
             `reinterpret(UInt[{n}], x)[hi:lo]`"
        )
    } else {
        format!(
            "a bit range `[hi:lo]` needs a UInt, not {shown}; give the value a width first, for \
             example `n.u(8)[3:0]`"
        )
    }
}

/// The `S010` text "Index of a value" of section 6.2 for the value `shown`.
pub(super) fn index_text(shown: &str) -> String {
    format!("an index needs an array, a list, a tuple, or a UInt, not {shown}; remove the index")
}

/// The `S010` text "Bit index of other data" of section 6.2 for the value `shown` of `n` bits.
/// The width is `data_bits` in full decimal, also above 256 bits.
pub(super) fn bit_index_text(shown: &str, n: &Int) -> String {
    format!("an index of {shown} needs a UInt; write `reinterpret(UInt[{n}], x)[i]`")
}

/// Checks 3 and 4 of the bit index `i` at `xp` of a `UInt[w]` (Lean `bitIndex`): the index is a
/// static integer, then `0 <= i < w`. The result is the bit.
pub(super) fn bit_index(xp: Pos, w: u32, i: &Index) -> Res<u32> {
    let k = match i {
        Index::Number(k) => *k,
        Index::Wide(num) => return fail(Code::S013, xp, bit_out_text(num, w)),
        // An index that is no integer fails as the index of a container does.
        Index::Bad(_) => Evaluator::within(xp, 0, i)?,
    };
    match u32::try_from(k) {
        Ok(k) if k < w => Ok(k),
        _ => fail(Code::S013, xp, bit_out_text(&k.to_string(), w)),
    }
}

/// The `S013` text "Bit out of range" for the index `num` of a `UInt[w]`.
fn bit_out_text(num: &str, w: u32) -> String {
    format!(
        "the bit {num} is out of range for {}; use a bit from {} down to 0",
        uint_name(w),
        w.saturating_sub(1)
    )
}

/// Checks 3 and 4 of the bit range `b` of a `UInt[w]` (Lean `rangeBounds`). Each bound is a
/// static integer, `hi` first. Then the order: `hi < lo - 1` is "Reversed bit range" and
/// `hi = lo - 1` is "Empty bit range", both at `hi`. Then `hi < w`, then `0 <= lo`. The result
/// is the low bit and the width `hi - lo + 1`.
pub(super) fn range_bounds(b: &Bounds, w: u32) -> Res<(u32, u32)> {
    let h = b.hi.int(b.hp)?;
    let l = b.lo.int(b.lp)?;
    let one = Int::from_u64(1);
    let below = l.sub(&one);
    if *h < below {
        return fail(
            Code::S013,
            b.hp,
            format!(
                "the bit range [{}:{}] has its high bound below its low bound; write [{}:{}]",
                int_text(h),
                int_text(l),
                int_text(l),
                int_text(h)
            ),
        );
    }
    if *h == below {
        return fail(
            Code::S013,
            b.hp,
            format!(
                "the bit range [{}:{}] has no bits; a range has at least one bit, so guard the \
                 case with `comptime if`",
                int_text(h),
                int_text(l)
            ),
        );
    }
    if h.cmp_u64(u64::from(w)).is_ge() {
        return fail(Code::S013, b.hp, range_out_text(h, l, w));
    }
    if l.is_negative() {
        return fail(Code::S013, b.lp, range_out_text(h, l, w));
    }
    // Both bounds are in `0..w` here, so each fits a `u32`.
    let lo = l.to_u64().and_then(|k| u32::try_from(k).ok()).unwrap_or(0);
    let hi = h.to_u64().and_then(|k| u32::try_from(k).ok()).unwrap_or(0);
    Ok((lo, hi - lo + 1))
}
