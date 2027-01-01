// SPDX-License-Identifier: Apache-2.0
//! The holes of the reset value of a `reg` (ADR 0056, F92, Lean `Eval.Typed`). A hole is the
//! name `_` at a hole position. It is the zero `T()` of the type of its part, and it records the
//! path of the part. `Flatten` gives each leaf below such a path no reset.

use super::{Evaluator, Out, Res, fail};
use crate::Code;
use crate::hw::Val;
use crate::int::Int;
use crate::names::Field;
use crate::types::{Ty, TyId};
use parse::ast::{Pos, RecordEntry};
use std::collections::BTreeSet;

/// A part of the reset value at a hole position (Lean `HolePart`). `ty` is the type of the part
/// in the type of the register, or none when that type has no such part. `path` holds the fields
/// from the register to the part, the first field first. The base of a record literal is at the
/// part of the literal, and the literal keeps only the holes of the base in its fields without
/// an entry (`base_holes`).
#[derive(Clone)]
pub(super) struct HolePart {
    pub(super) ty: Option<TyId>,
    pub(super) path: Vec<Field>,
}

impl HolePart {
    /// The part of the whole register of the type `ty`.
    pub(super) fn whole(ty: TyId) -> HolePart {
        HolePart {
            ty: Some(ty),
            path: Vec::new(),
        }
    }

    /// The part at the field `f` of this part, of the type `ty`.
    fn at(&self, ty: Option<TyId>, f: Field) -> HolePart {
        let mut path = self.path.clone();
        path.push(f);
        HolePart { ty, path }
    }
}

/// The `S010` text "Hole without a part" of section 6.2 (F92).
const HOLE_PART_TEXT: &str = "the register type has no part at this `_`; a hole stands for a \
                              field, an element, or the rest of a record of the register type";

impl Evaluator<'_> {
    /// A hole at `pos` at the part `hole` (Lean `hole`). A part that the register type does not
    /// have is `S010` "Hole without a part". Only a hole position has a part.
    pub(super) fn hole(&mut self, pos: Pos, hole: Option<HolePart>) -> Res<Option<Out>> {
        let Some(HolePart { ty: Some(t), path }) = hole else {
            return fail(Code::S010, pos, HOLE_PART_TEXT.to_owned());
        };
        let v = self.zero(pos, t)?;
        self.holes.push(path);
        Ok(Some(Out::Made(Val::Static(v))))
    }

    /// The part of the element `k` of an array literal, of a tuple literal when `tuple`, or of a
    /// comprehension, at the part `hole` (Lean `elemPart` and `tuplePart`).
    pub(super) fn elem_part(
        &self,
        hole: Option<&HolePart>,
        k: usize,
        tuple: bool,
    ) -> Option<HolePart> {
        let h = hole?;
        let ty = h.ty.and_then(|t| match (self.tys.get(t), tuple) {
            (Ty::Array(e, _), false) => Some(*e),
            (Ty::Tuple(ts), true) => ts.get(k).copied(),
            _ => None,
        });
        Some(h.at(ty, Field::Elem(Int::from_u64(k as u64))))
    }

    /// The parts of the entries `fields` and then of the base of a record literal of the struct
    /// type `ty` at the part `hole` (Lean `entryParts`). An entry is at the part of its field,
    /// with the type of the field of that name, if `ty` has one. The base is at the part of the
    /// literal.
    pub(super) fn entry_parts(
        &self,
        hole: Option<&HolePart>,
        ty: TyId,
        fields: &[RecordEntry],
    ) -> Vec<Option<HolePart>> {
        let Some(h) = hole else {
            return Vec::new();
        };
        let mut parts: Vec<Option<HolePart>> = fields
            .iter()
            .map(|f| {
                let ft = self.tys.parts(ty).and_then(|p| {
                    let k = self.field_number(p.names, &f.name)?;
                    p.types.get(k).copied()
                });
                Some(h.at(ft, Field::User(f.name.name.clone())))
            })
            .collect();
        parts.push(Some(HolePart {
            ty: Some(ty),
            path: h.path.clone(),
        }));
        parts
    }

    /// The holes of the base of a record literal of the struct type `ty` at the path `path`
    /// (Lean `baseHoles`). `start` is the first hole of the base in `holes`. The base gives only
    /// the fields without an entry in `fields`, so only its holes of such a field stay. A hole of
    /// the whole base stands for each field of `ty` without an entry.
    pub(super) fn base_holes(
        &mut self,
        path: &[Field],
        ty: TyId,
        fields: &[RecordEntry],
        start: usize,
    ) {
        let named: BTreeSet<&str> = fields.iter().map(|f| f.name.name.as_str()).collect();
        let count = self.tys.parts(ty).map_or(0, |p| p.types.len());
        let base = self.holes.split_off(start.min(self.holes.len()));
        for q in base {
            match q.get(path.len()) {
                None => {
                    for k in 0..count {
                        let x = self
                            .part_sym(ty, k)
                            .and_then(|sym| self.syms.texts.get(sym))
                            .map_or_else(String::new, Clone::clone);
                        if !named.contains(x.as_str()) {
                            let mut p = path.to_vec();
                            p.push(Field::User(x));
                            self.holes.push(p);
                        }
                    }
                }
                Some(Field::User(x)) if named.contains(x.as_str()) => {}
                Some(_) => self.holes.push(q),
            }
        }
    }
}
