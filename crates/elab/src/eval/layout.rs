// SPDX-License-Identifier: Apache-2.0
//! The checks of a layout record in the first use of a specialization (ADR 0057, design section
//! 5.6), as Lean `layoutOf`, `layoutRange`, and `layoutField`. Each check is at the node that
//! fails it, and a check charges nothing. The word type, the bounds, and the field types charge
//! as each type and each expression does.

use super::bits::Bound;
use super::{Evaluator, Res, fail, type_pos};
use crate::Code;
use crate::int::Int;
use crate::ops::int_text;
use crate::types::{Span, Ty, TyId};
use parse::ast::{BitRange, Member, Pos, TypeExpr};

fn word_text(s: &str, t: &str) -> String {
    format!("the word type of `{s}` is `{t}`; a layout record has a word type `UInt[W]`")
}

fn data_text(t: &str, k: u32) -> String {
    format!(
        "a field of a layout record needs a hardware data type, not `{t}`; give the field a type \
         of `{k}` bits"
    )
}

fn field_width_text(f: &str, n: &Int, (hi, lo): (&Int, &Int), k: u32) -> String {
    format!(
        "the field `{f}` has `{}` bits, and its range [{}:{}] has `{k}` bits; give the field a \
         type of `{k}` bits",
        int_text(n),
        int_text(hi),
        int_text(lo)
    )
}

fn out_text(hi: &Int, lo: &Int, f: &str, w: u32) -> String {
    format!(
        "the range [{}:{}] of `{f}` is outside the word `UInt[{w}]`",
        int_text(hi),
        int_text(lo)
    )
}

fn order_text(f: &str, h: &Int, e: &Int, g: &str) -> String {
    format!(
        "the range of `{f}` starts at the bit {}, not at the bit {} below `{g}`; write the fields \
         from the high bit down",
        int_text(h),
        int_text(e)
    )
}

fn gap_text(i: &Int, s: &str) -> String {
    let i = int_text(i);
    format!(
        "the bit {i} of `{s}` has no field; name it in a field, or write `_[{i}]` for a reserved bit"
    )
}

/// The integer of a bound, else `S010` at `pos` with the text of an index.
fn int_of(b: Bound, pos: Pos) -> Res<Int> {
    match b {
        Bound::Int(k) => Ok(k),
        Bound::Bad(v) => fail(
            Code::S010,
            pos,
            format!("an index is a static integer, not {v}"),
        ),
    }
}

impl Evaluator<'_> {
    /// The checks of the layout of the struct `name` with the word type `word` and the members
    /// `members` (Lean `layoutOf`). `st` is the struct type before it exists, for the check of
    /// `Domain` in a field type. The result is the field types in declaration order, the width
    /// `W`, and the spans of the members.
    pub(super) fn layout_of(
        &mut self,
        name: &str,
        st: &Ty,
        word: &TypeExpr,
        members: &[Member],
    ) -> Res<(Vec<TyId>, u32, Vec<Span>)> {
        let wt = self.type_expr(word)?;
        let Ty::UInt(width) = *self.tys.get(wt) else {
            return fail(
                Code::S010,
                type_pos(word),
                word_text(name, &self.tys.text(wt)),
            );
        };
        let one = Int::from_u64(1);
        let mut next = Int::from_u64(u64::from(width)).sub(&one);
        let mut prev = format!("UInt[{width}]");
        let mut types = Vec::new();
        let mut spans = Vec::with_capacity(members.len());
        for m in members {
            let (range, field) = match m {
                Member::Field(f) => match &f.range {
                    Some(r) => (r, Some(&**f)),
                    None => continue,
                },
                Member::Reserved { range, .. } => (&**range, None),
            };
            let x = field.map_or("_", |f| f.name.name.as_str());
            let (hv, lv) = self.layout_range(width, &next, &prev, x, range)?;
            // Both bounds are in `0..width` here, so each fits a `u32`.
            let lo = lv.to_u64().and_then(|k| u32::try_from(k).ok()).unwrap_or(0);
            let hi = hv.to_u64().and_then(|k| u32::try_from(k).ok()).unwrap_or(0);
            let k = hi - lo + 1;
            if let Some(f) = field {
                let t = self.type_expr(&f.ty)?;
                if self.holds_domain(&[t]) {
                    return self.domain_inside(type_pos(&f.ty), st);
                }
                let meta = self.tys.meta(t);
                if !meta.data {
                    return fail(Code::S010, type_pos(&f.ty), data_text(&self.tys.text(t), k));
                }
                if meta.width.cmp_u64(u64::from(k)).is_ne() {
                    let n = &meta.width;
                    return fail(
                        Code::S012,
                        type_pos(&f.ty),
                        field_width_text(x, n, (&hv, &lv), k),
                    );
                }
                types.push(t);
            }
            spans.push(Span {
                lo,
                width: k,
                reserved: field.is_none(),
            });
            next = lv.sub(&one);
            x.clone_into(&mut prev);
        }
        if !next.is_negative() {
            return fail(Code::S021, type_pos(word), gap_text(&next, name));
        }
        Ok((types, width, spans))
    }

    /// The checks of the range `r` of the member `x` in a word of `width` bits, which starts at
    /// the bit `next` right below the member `prev` (Lean `layoutRange`). The result is the bounds.
    fn layout_range(
        &mut self,
        width: u32,
        next: &Int,
        prev: &str,
        x: &str,
        r: &BitRange,
    ) -> Res<(Int, Int)> {
        let hp = r.hi.pos();
        let h = self.bound_at(&r.hi)?;
        let (lp, l) = match &r.lo {
            Some(lo) => (lo.pos(), Some(self.bound_at(lo)?)),
            None => (hp, None),
        };
        let hv = int_of(h, hp)?;
        let lv = match l {
            Some(l) => int_of(l, lp)?,
            None => hv.clone(),
        };
        let below = lv.sub(&Int::from_u64(1));
        if hv < below {
            return fail(
                Code::S013,
                hp,
                format!(
                    "the bit range [{}:{}] has its high bound below its low bound; write [{}:{}]",
                    int_text(&hv),
                    int_text(&lv),
                    int_text(&lv),
                    int_text(&hv)
                ),
            );
        }
        if hv == below {
            return fail(
                Code::S013,
                hp,
                format!(
                    "the bit range [{}:{}] has no bits; a range has at least one bit, so guard \
                     the case with `comptime if`",
                    int_text(&hv),
                    int_text(&lv)
                ),
            );
        }
        if hv.cmp_u64(u64::from(width)).is_ge() {
            return fail(Code::S013, hp, out_text(&hv, &lv, x, width));
        }
        if lv.is_negative() {
            return fail(Code::S013, lp, out_text(&hv, &lv, x, width));
        }
        if hv != *next {
            return fail(Code::S021, hp, order_text(x, &hv, next, prev));
        }
        Ok((hv, lv))
    }
}
