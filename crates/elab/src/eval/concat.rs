// SPDX-License-Identifier: Apache-2.0
//! The concatenation `a ## b` of ADR 0049 (F86, design sections 5.1, 5.2, and 6.2), as Lean
//! `catOperand` and `catOf` define it. Both operands evaluate and read as data, then each gets
//! its check at its own position, the left one first, then the width check. Two static operands
//! give a static `UInt` by the function of the core `concat`, and else one hardware `concat`
//! node joins them, with the left operand high.

use super::pack::has_bits;
use super::{Evaluator, Opnd, Out, Res, Stop, at, fail};
use crate::Code;
use crate::agg::Agg;
use crate::hw::{HwId, Op, Seen, Val};
use crate::int::Int;
use crate::ops::{self, MAX_WIDTH};
use crate::types::{Ty, TyId};
use crate::value::Value;
use parse::ast::{BinOp, Expr, Pos};

/// The width of a hardware operand of the type `t`: `W` of a `UInt[W]`, and 1 of a `Bool`.
fn hw_width(t: &Ty) -> Option<u32> {
    match t {
        Ty::UInt(w) => Some(*w),
        Ty::Bool => Some(1),
        _ => None,
    }
}

/// The `S010` text "Concatenation of other data" of section 6.2 for the operand `shown` of `n`
/// bits.
fn cat_data_text(shown: &str, n: &Int) -> String {
    format!(
        "an operand of `##` needs a UInt or a Bool, not {shown}; write `reinterpret(UInt[{n}], \
         x)`"
    )
}

/// The `S010` text "Concatenation of a static value" of section 6.2 for the operand `shown`.
fn cat_static_text(shown: &str) -> String {
    format!(
        "an operand of `##` needs a UInt or a Bool, not {shown}; give the value a width first, \
         for example `n.u(8)`"
    )
}

impl Evaluator<'_> {
    /// The static value of the operand `o`, when it is one. A part of a node is the same value
    /// before its normal form.
    fn cat_static(&self, o: &Opnd) -> Option<Value> {
        match o {
            Opnd::Static(out) => match self.store.seen(out) {
                Seen::Static(v) | Seen::Agg(Agg::Static(v)) => Some(v.clone()),
                _ => None,
            },
            Opnd::Hw(_) => None,
        }
    }

    /// The hardware node of the operand `o`, when it is one.
    fn cat_node(&self, o: &Opnd) -> Option<HwId> {
        match o {
            Opnd::Hw(h) => Some(*h),
            Opnd::Static(out) => match self.store.seen(out) {
                Seen::Hw(h) => Some(h),
                Seen::Agg(Agg::Hw(h)) => Some(*h),
                _ => None,
            },
        }
    }

    /// The width of an operand of `##`, static or hardware (Lean `Val.catWidth?`).
    fn cat_width(&self, o: &Opnd) -> Option<u32> {
        if let Some(h) = self.cat_node(o) {
            return hw_width(&self.graph.ty(h));
        }
        self.cat_static(o).as_ref().and_then(ops::cat_width)
    }

    /// The type of the operand `o` (Lean `Val.ty?`). A handle has no data type here, because the
    /// operand read gave data already.
    fn cat_ty(&mut self, o: &Opnd) -> Option<TyId> {
        if let Some(h) = self.cat_node(o) {
            let t = self.graph.ty(h);
            return Some(self.tys.mk(t));
        }
        let Opnd::Static(out) = o else {
            return None;
        };
        match self.store.seen(out) {
            Seen::Static(v) | Seen::Agg(Agg::Static(v)) => Some(v.ty(&mut self.tys)),
            Seen::Agg(a) => a.stored_ty(),
            Seen::Hw(_) | Seen::Handle(_) | Seen::Pending(..) => None,
        }
    }

    /// The check of an operand `o` of `##` at its position `q` (Lean `catOperand`). The result
    /// is its width. Hardware data with a bits type gets the fix `reinterpret`, and each other
    /// value gets the fix of a width.
    fn cat_operand(&mut self, q: Pos, o: &Opnd) -> Res<u32> {
        if let Some(w) = self.cat_width(o) {
            return Ok(w);
        }
        let shown = self.opnd_text(o);
        match self.cat_ty(o) {
            Some(t) if self.tys.meta(t).data && has_bits(&self.tys, t) => {
                let n = self.tys.meta(t).width.clone();
                fail(Code::S010, q, cat_data_text(&shown, &n))
            }
            _ => fail(Code::S010, q, cat_static_text(&shown)),
        }
    }

    /// A hardware operand of `##` at `pos`, after its check: the node itself, or a constant of
    /// its own width.
    fn cat_hw(&mut self, pos: Pos, o: &Opnd) -> Res<HwId> {
        if let Some(h) = self.cat_node(o) {
            return Ok(h);
        }
        match self.cat_static(o) {
            Some(v) => self.lit(pos, v),
            None => Err(Stop::Defect("an operand of `##` is no data".to_owned())),
        }
    }

    /// The concatenation `lhs ## rhs` at `pos`, after its node charged (Lean `catOf`, section
    /// 5.2). Both operands evaluate and read as data, `lhs` first. Then the check of `lhs`, the
    /// check of `rhs`, and the width `A + B` of at most 65536 bits (`S012` at the node). Two
    /// static operands charge the size of the result. Else one `concat` node charges 1 plus its
    /// two operands, and a static operand is a constant with no charge.
    pub(super) fn concat_expr(&mut self, pos: Pos, lhs: &Expr, rhs: &Expr) -> Res<Option<Out>> {
        // The left operand waits in the store while the right one evaluates. Each operand reads
        // as data, so a select of integers gets no type here (`untyped`).
        let first = self.operand(pos, lhs)?;
        let parked = self.store.park(first.into_out());
        let low = self.operand(pos, rhs)?;
        let high = Opnd::of_out(self.store.resume_one(parked));
        let width = self.cat_operand(lhs.pos(), &high)? + self.cat_operand(rhs.pos(), &low)?;
        if u64::from(width) > MAX_WIDTH {
            return fail(
                Code::S012,
                pos,
                format!("the width {width} is not 1 to 65536"),
            );
        }
        if let (Some(hv), Some(lv)) = (self.cat_static(&high), self.cat_static(&low)) {
            let joined =
                ops::binary(BinOp::Concat, &hv, &lv, &mut self.fuel, &self.tys).map_err(at(pos))?;
            return Ok(Some(Out::Made(Val::Static(joined))));
        }
        let args = vec![self.cat_hw(pos, &high)?, self.cat_hw(pos, &low)?];
        let node = self.node(pos, Ty::UInt(width), Op::Bin(BinOp::Concat), args)?;
        Ok(Some(Out::Made(node)))
    }
}
