// SPDX-License-Identifier: Apache-2.0
//! The select of integers of ADR 0050 (section 5.1, F84): a hardware `if` or `match` whose arms
//! are static integers that differ waits for its type, as `[]` does. A typed use at `UInt[W]` or
//! `SInt[W]` and each position of the operand rule build it. A position without a type gives
//! `S011` "Select of integers without a type" at its keyword. The Lean model holds the same
//! steps in `Eval/Types.lean` (the texts), `Eval/Container.lean` (the build), `Eval/Arms.lean`
//! (the `if`), and `Eval/HwOps.lean` (the operand rule).

use super::container::Piece;
use super::{Evaluator, Opnd, Out, Res, at, fail};
use crate::Code;
use crate::agg::Agg;
use crate::hw::{HwId, Op, Part, Seen, Select, Val};
use crate::int::Int;
use crate::ops::{self, int_text};
use crate::types::{Ty, TyId};
use crate::value::Value;
use parse::ast::{BinOp, Pos};

/// The `S011` texts "Select of integers without a type" and its `match` form for the arms of a
/// hardware `kw` with the integers `ints` in source order (section 6.2, Lean `selectText`). `X`
/// is the first integer, and `Y` the first integer after it that differs from it.
fn select_text(kw: &str, ints: &[&Int]) -> String {
    let zero = Int::from_u64(0);
    let first = ints.first().copied().unwrap_or(&zero);
    let other = ints.iter().find(|n| **n != first).copied().unwrap_or(first);
    let (x, y) = (int_text(first), int_text(other));
    if kw == "if" {
        format!(
            "the arms of a hardware `if` are the integers {x} and {y}, and no use gives them a \
             type; give the `let` a type, or give one arm a width, for example `1.u(8)`"
        )
    } else {
        format!(
            "the arms of a hardware `match` are the integers {x} and {y}, and no use gives them a \
             type; give the `let` a type, or give one arm a width, for example `1.u(8)`"
        )
    }
}

/// The integers of the arms of a select in source order (Lean `Part.ints`).
fn ints<'a>(p: &'a Part, acc: &mut Vec<&'a Int>) {
    match p {
        Part::Value(Agg::Static(Value::Int(n))) => acc.push(n),
        Part::Select(s) => {
            for arm in &s.arms {
                ints(arm, acc);
            }
        }
        _ => {}
    }
}

/// `S011` "Select of integers without a type" for a select at its keyword (Lean `noType`). A
/// nested select belongs to the outermost one.
fn no_type_of(p: &Part) -> Res<()> {
    if let Part::Select(s) = p {
        let mut acc = Vec::new();
        for arm in &s.arms {
            ints(arm, &mut acc);
        }
        return fail(Code::S011, s.pos, select_text(s.kw, &acc));
    }
    Ok(())
}

/// The first part of `p` in source order that waits for its type (Lean `Part.first?`).
fn first(p: &Part) -> Option<&Part> {
    match p {
        Part::Value(_) => None,
        Part::Array(_, ps) | Part::Tuple(_, ps) => ps.iter().find_map(first),
        p => Some(p),
    }
}

/// The first select of integers of `p` in source order (Lean `Part.select?`).
fn first_select(p: &Part) -> Option<&Part> {
    match p {
        Part::Select(_) => Some(p),
        Part::Array(_, ps) | Part::Tuple(_, ps) => ps.iter().find_map(first_select),
        _ => None,
    }
}

/// A value at a use that rejects a literal that waits for its type (Lean `waitFirst`). When its
/// first part that waits is a select of integers, it is `S011` in the step of that use.
pub(super) fn wait_first(s: Seen<'_>) -> Res<()> {
    match s {
        Seen::Pending(_, p) => first(p).map_or(Ok(()), no_type_of),
        _ => Ok(()),
    }
}

/// A literal that waits for its type at `q` with the part `p` reaches a use that gives it none
/// (Lean `untyped`). Its first part that waits gives the error: `S010` for a `[]`, and `S011`
/// for a select of integers.
pub(super) fn untyped<T>(q: Pos, p: &Part) -> Res<T> {
    first(p).map_or(Ok(()), no_type_of)?;
    fail(
        Code::S010,
        q,
        "`[]` needs the type [T; 0] from its context".to_owned(),
    )
}

/// A value at a static position, where no typed use builds a select of integers (Lean
/// `staticWait`). The first select of integers in the literal is `S011`.
pub(super) fn static_wait(s: Seen<'_>) -> Res<()> {
    match s {
        Seen::Pending(_, p) => first_select(p).map_or(Ok(()), no_type_of),
        _ => Ok(()),
    }
}

/// An arm of a select of integers (Lean `intArm`): a static integer, or a select of integers.
#[derive(Clone, Copy)]
pub(super) enum IntArm<'a> {
    Int(&'a Value),
    Select,
}

/// The arm of a select of integers that the value `s` is, if it is one.
pub(super) fn int_arm(s: Seen<'_>) -> Option<IntArm<'_>> {
    match s {
        Seen::Static(v @ Value::Int(_)) => Some(IntArm::Int(v)),
        Seen::Pending(_, Part::Select(_)) => Some(IntArm::Select),
        _ => None,
    }
}

/// Whether the arms make a select of integers (Lean `intsSelect`): each arm is a static integer
/// or a select, and an arm is a select or two integers differ.
pub(super) fn ints_select(arms: &[Option<IntArm<'_>>]) -> bool {
    let mut first: Option<&Value> = None;
    let mut differ = false;
    for (k, arm) in arms.iter().enumerate() {
        match arm {
            None => return false,
            Some(IntArm::Select) => differ = true,
            Some(IntArm::Int(v)) if k == 0 => first = Some(v),
            Some(IntArm::Int(v)) => differ |= first.is_some_and(|x| x != *v),
        }
    }
    differ
}

/// A select of integers at its keyword `pos` that waits for its type (Lean `Part.select`).
pub(super) fn pending_select(
    pos: Pos,
    kw: &'static str,
    selects: Vec<HwId>,
    arms: Vec<Part>,
    spots: Vec<Pos>,
) -> Val {
    let s = Select {
        pos,
        kw,
        sels: selects,
        arms,
        spots,
    };
    Val::Pending(pos, Box::new(Part::Select(Box::new(s))))
}

/// Whether the operand is a select of integers that waits for its type (`is_select_out`).
fn is_select(o: &Opnd) -> bool {
    matches!(o, Opnd::Static(out) if is_select_out(out))
}

/// Whether the result is a select of integers. A select is always a new value, because no
/// binding holds one, so the check reads no reference and walks no path.
pub(super) fn is_select_out(o: &Out) -> bool {
    matches!(o, Out::Made(Val::Pending(_, p)) if matches!(**p, Part::Select(_)))
}

impl Evaluator<'_> {
    /// `static_wait` of a result at a static position.
    pub(super) fn wait_static(&self, out: &Out) -> Res<()> {
        static_wait(self.store.seen(out))
    }

    /// `wait_first` of a result at a use that rejects a literal that waits for its type.
    pub(super) fn wait_first(&self, out: &Out) -> Res<()> {
        wait_first(self.store.seen(out))
    }

    /// The compares of the arms with arm 0 at `pos` (Lean `selectCompares`). They run in arm
    /// order, and each charges as a static equality, the sum of the two sizes. They stop at the
    /// first arm that is a select or that differs from arm 0. Arm 0 that is a select has none.
    /// The caller gives the size of each arm that is an integer and whether it equals arm 0.
    pub(super) fn select_compares(&mut self, pos: Pos, arms: &[Option<(u64, bool)>]) -> Res<()> {
        let Some((Some((x, _)), ys)) = arms.split_first() else {
            return Ok(());
        };
        for y in ys {
            let Some((y, same)) = y else {
                return Ok(());
            };
            self.charge(pos, u128::from(*x) + u128::from(*y))?;
            if !same {
                return Ok(());
            }
        }
        Ok(())
    }

    /// The compare data of the arms `outs` for `select_compares`.
    pub(super) fn compare_data(&self, outs: &[&Out]) -> Vec<Option<(u64, bool)>> {
        let first = outs.first().map(|o| self.store.seen(o));
        outs.iter()
            .map(|o| match (self.store.seen(o), first) {
                (Seen::Static(v @ Value::Int(_)), Some(Seen::Static(x))) => {
                    Some((v.size(), v == x))
                }
                _ => None,
            })
            .collect()
    }

    /// The `mux` node of an `if` or the `onehot` node of a `match` at `q` (Lean `selectNode`).
    fn select_node(
        &mut self,
        q: Pos,
        kw: &str,
        t: &Ty,
        selects: &[HwId],
        values: Vec<HwId>,
    ) -> Res<HwId> {
        let mut xs = selects.to_vec();
        xs.extend(values);
        self.charge(q, 1 + xs.len() as u128)?;
        let op = if kw == "if" { Op::Mux } else { Op::Onehot };
        Ok(self.graph.mk(q, t.clone(), op, xs))
    }

    /// The arms of the select `s` at a typed use of the type `t` (Lean `selectArms`). Each arm
    /// converts to `t` in arm order at its position: the conversion charges, then the fit check
    /// runs (`S012` at the arm). A nested select builds in the place of its arm. Then the node
    /// charges as a hardware operation. The constants and the node get no name.
    fn select_hw(&mut self, tid: TyId, t: &Ty, s: &Select) -> Res<HwId> {
        let mut vs = Vec::with_capacity(s.arms.len());
        for (arm, spot) in s.arms.iter().zip(&s.spots) {
            vs.push(match arm {
                Part::Select(inner) => self.select_hw(tid, t, inner)?,
                Part::Value(Agg::Static(v)) => {
                    let note = self.note.as_ref();
                    let w = ops::convert_noted(tid, v, &mut self.fuel, &self.tys, note)
                        .map_err(at(*spot))?
                        .unwrap_or_else(|| v.clone());
                    self.graph.mk(s.pos, t.clone(), Op::Lit(w), Vec::new())
                }
                p => return untyped(*spot, p),
            });
        }
        self.select_node(s.pos, s.kw, t, &s.sels, vs)
    }

    /// The typed use at `pos` of the type `t` of the select `p` (Lean `selectUse`). At `UInt[W]`
    /// or `SInt[W]` it builds. At `Int` or `Nat` it stays without a width, so it is `S011`. Each
    /// other type is `S010` with the text of a static integer.
    pub(super) fn select_use(&mut self, pos: Pos, t: TyId, p: &Part) -> Res<Agg> {
        let Part::Select(s) = p else {
            return untyped(pos, p);
        };
        match self.tys.get(t) {
            ty @ (Ty::UInt(_) | Ty::SInt(_)) => {
                let ty = ty.clone();
                Ok(Agg::Hw(self.select_hw(t, &ty, s)?))
            }
            Ty::Int | Ty::Nat => untyped(pos, p),
            _ => {
                let int = self.tys.text_of(&Ty::Int);
                let want = self.tys.text(t);
                fail(
                    Code::S010,
                    pos,
                    ops::expected_text(self.note.as_ref(), &self.tys, &want, &int),
                )
            }
        }
    }

    /// The finite type of an operand, if it has one.
    fn finite_ty(&mut self, o: &Opnd) -> Option<TyId> {
        let t = match o {
            Opnd::Hw(h) => self.tys.mk(self.graph.ty(*h)),
            Opnd::Static(out) => self.store.seen(out).ty(&self.graph, &mut self.tys)?,
        };
        self.tys.get(t).is_finite().then_some(t)
    }

    /// A select operand that a typed operand gives the type `t` (`settle`).
    fn settled(&mut self, pos: Pos, t: TyId, o: Opnd) -> Res<Opnd> {
        let Opnd::Static(out) = o else {
            return Ok(o);
        };
        Ok(Opnd::of_out(self.settle(pos, t, out)?))
    }

    /// The operand rule for a select of integers at the binary operator `op` at `pos` (Lean
    /// `selectPair`). A select next to an operand of the type `UInt[W]` or `SInt[W]` builds at
    /// that type. Each other select operand gets no type, so the first one in source order is
    /// `S011`. A shift gives no type to its operands.
    pub(super) fn select_pair(
        &mut self,
        pos: Pos,
        op: BinOp,
        a: Opnd,
        b: Opnd,
    ) -> Res<(Opnd, Opnd)> {
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        if is_select(&a) {
            if let Some(t) = self.finite_ty(&b).filter(|_| !shift) {
                return Ok((self.settled(pos, t, a)?, b));
            }
            if let Opnd::Static(Out::Made(Val::Pending(q, p))) = &a {
                return untyped(*q, p);
            }
        }
        if is_select(&b) {
            if let Some(t) = self.finite_ty(&a).filter(|_| !shift) {
                return Ok((a, self.settled(pos, t, b)?));
            }
            if let Opnd::Static(Out::Made(Val::Pending(q, p))) = &b {
                return untyped(*q, p);
            }
        }
        Ok((a, b))
    }

    /// The arms of a hardware `if` at `pos` with the condition `cond` (Lean `mux`). Arms that are
    /// static integers or selects of integers, with a select or two different integers, make a
    /// select of integers after their compares. `spots` holds the positions of the arms. A select
    /// next to an arm of the type `UInt[W]` or `SInt[W]` builds at that type first. A select next
    /// to another arm has the type `Int` in the join, so it is `S010`.
    pub(super) fn if_arms(
        &mut self,
        pos: Pos,
        cond: HwId,
        (a, b): (Opnd, Opnd),
        spots: [Pos; 2],
    ) -> Res<Val> {
        let (a, b) = match (a, b) {
            (Opnd::Static(x), Opnd::Static(y))
                if ints_select(&[int_arm(self.store.seen(&x)), int_arm(self.store.seen(&y))]) =>
            {
                let compares = self.compare_data(&[&x, &y]);
                self.select_compares(pos, &compares)?;
                let arms = vec![self.store.part(x), self.store.part(y)];
                return Ok(pending_select(pos, "if", vec![cond], arms, spots.to_vec()));
            }
            pair => pair,
        };
        let a = match is_select(&a).then(|| self.finite_ty(&b)).flatten() {
            Some(t) => self.settled(pos, t, a)?,
            None => a,
        };
        let b = match is_select(&b).then(|| self.finite_ty(&a)).flatten() {
            Some(t) => self.settled(pos, t, b)?,
            None => b,
        };
        if is_select(&a) || is_select(&b) {
            let texts = [self.opnd_text(&a), self.opnd_text(&b)];
            return super::arms::arms_type("if", pos, &texts, 0);
        }
        self.mux(pos, cond, &a, &b)
    }

    /// An array literal at `pos` whose parts that wait are all selects of integers, next to an
    /// element of a type other than `Int` and `Nat` (Lean `joinsNow` and `arrayParts`). It joins
    /// at once, and a select has the type `Int` in the join. Each select then builds at the joined
    /// type, and each other element converts to it.
    pub(super) fn joins_now(&mut self, outs: &[Out]) -> bool {
        let mut other = false;
        for o in outs {
            // A handle has its handle type (Lean `Handle.ty?`), as in `piece_ty`.
            let t = match self.store.seen(o) {
                Seen::Pending(_, Part::Select(_)) => continue,
                Seen::Pending(..) => return false,
                Seen::Handle(h) => {
                    let h = h.clone();
                    self.handle_ty(&h)
                }
                s => s.ty(&self.graph, &mut self.tys),
            };
            other |= t.is_some_and(|t| !matches!(self.tys.get(t), Ty::Int | Ty::Nat));
        }
        other
    }

    /// The array literal at `pos` of `joins_now` (Lean `arrayParts`).
    pub(super) fn array_parts(&mut self, pos: Pos, outs: Vec<Out>) -> Res<Agg> {
        let int = self.tys.mk(Ty::Int);
        let outs: Vec<Piece<'_>> = outs.into_iter().map(Piece::Out).collect();
        let mut types = Vec::with_capacity(outs.len());
        for p in &outs {
            let t = match p {
                Piece::Out(o) if matches!(self.store.seen(o), Seen::Pending(..)) => int,
                p => self.piece_ty(pos, p)?,
            };
            types.push(t);
        }
        let (units, common, clash) =
            ops::common_of(types, |t, _| *t, &mut self.tys, self.fuel.left());
        self.fuel.pay_joins(&units).map_err(at(pos))?;
        if let Some(fault) = clash {
            return Err(at(pos)(fault));
        }
        let Some(t) = common else {
            return fail(
                Code::S010,
                pos,
                "the elements of an array have no common type".to_owned(),
            );
        };
        let mut pieces = Vec::with_capacity(outs.len());
        for p in outs {
            let piece = match p {
                Piece::Out(o) if matches!(self.store.seen(&o), Seen::Pending(..)) => {
                    let part = self.store.part(o);
                    Piece::New(self.select_use(pos, t, &part)?)
                }
                p => p,
            };
            pieces.push(self.conform_piece(pos, t, piece)?);
        }
        let ty = self.tys.array(t, Int::from_u64(pieces.len() as u64));
        self.made_pieces(pos, ty, pieces)
    }
}
