// SPDX-License-Identifier: Apache-2.0
//! The containers of Lean `Source.Eval`: the tuple and array literals, the literals that wait
//! for the type of a typed use, and the new containers with their depth bound. An element is a
//! static value, a hardware value, or a hardware aggregate (section 5.1).
//!
//! A new container checks its depth, then pays the charge of its size, and only then copies
//! its elements. The elements stay borrowed until then, so a reference to a large value costs
//! nothing before the charge. The size, the depth, and the number of hardware leaves of an
//! element come from its stored numbers.

use super::hole::HolePart;
use super::{Evaluator, Out, Res, Store, at, fail, need, untyped};
use crate::Code;
use crate::agg::Agg;
use crate::hw::{Graph, Handle, Kind as Resource, Part, Seen, Val};
use crate::int::Int;
use crate::ops::{self, Fuel, Note};
use crate::types::{Ty, TyId, Types};
use crate::value::Value;
use parse::ast::{Expr, Pos};
use std::borrow::Cow;
use std::cmp::Ordering;

/// What the construction of a container reads: the store that its references name, and the
/// nesting depth.
#[derive(Clone, Copy)]
struct Env<'x> {
    store: &'x Store,
    limit: u64,
    site: Option<Pos>,
}

/// A new value or type of the depth `depth` at `pos`. Above the nesting depth, it is `S015`
/// at `pos`, or at the name `site` of a function value whose signature evaluates.
pub(super) fn bounded(limit: u64, site: Option<Pos>, pos: Pos, depth: u64) -> Res<()> {
    if limit < depth {
        return fail(
            Code::S015,
            site.unwrap_or(pos),
            format!(
                "the depth {depth} goes above the nesting depth {limit}; raise --depth to at least {depth}"
            ),
        );
    }
    Ok(())
}

/// The static value of a result that is an element of a container.
fn cow(store: &Store, out: Out) -> Cow<'_, Value> {
    match out {
        Out::Made(Val::Static(v)) | Out::Named(Val::Static(v)) | Out::Kept(Val::Static(v), _) => {
            Cow::Owned(v)
        }
        Out::Ref(r) => Cow::Borrowed(store.value_at(&r)),
        Out::Made(_) | Out::Named(_) | Out::Kept(..) => Cow::Owned(Value::Unit),
    }
}

/// A tuple literal at `pos`: its depth, then the charge of its size.
fn tuple_of(env: Env<'_>, fuel: &mut Fuel, pos: Pos, elems: Vec<Cow<'_, Value>>) -> Res<Value> {
    #[cfg(test)]
    crate::counters::searched(2 * elems.len() as u64);
    let depth = 1 + elems.iter().map(|e| e.depth()).max().unwrap_or(0);
    bounded(env.limit, env.site, pos, depth)?;
    let size = 1 + elems.iter().map(|e| u128::from(e.size())).sum::<u128>();
    fuel.pay(size).map_err(at(pos))?;
    Ok(Value::tuple(
        elems.into_iter().map(Cow::into_owned).collect(),
    ))
}

/// An array literal at `pos`. Its elements take their common type. Then it checks its depth
/// and charges its size.
fn array_of<'x>(
    env: Env<'x>,
    fuel: &mut Fuel,
    tys: &mut Types,
    pos: Pos,
    elems: Vec<Cow<'x, Value>>,
) -> Res<Value> {
    #[cfg(test)]
    crate::counters::searched(3 * elems.len() as u64);
    let (units, common, clash) = ops::common_of(
        elems.iter().map(|e| &**e),
        |v, tys| v.ty(tys),
        tys,
        fuel.left(),
    );
    fuel.pay_joins(&units).map_err(at(pos))?;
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
    let mut xs = Vec::with_capacity(elems.len());
    for e in elems {
        xs.push(match ops::convert(t, &e, fuel, tys).map_err(at(pos))? {
            Some(v) => Cow::Owned(v),
            None => e,
        });
    }
    let depth = 1 + xs.iter().map(|x| x.depth()).fold(t.depth(), u64::max);
    bounded(env.limit, env.site, pos, depth)?;
    let size = 1 + xs.iter().map(|x| u128::from(x.size())).sum::<u128>();
    fuel.pay(size).map_err(at(pos))?;
    Ok(Value::Array(
        t,
        xs.into_iter().map(Cow::into_owned).collect(),
    ))
}

fn mismatch<T>(pos: Pos, t: TyId, what: &str, tys: &Types, note: Option<&Note<'_>>) -> Res<T> {
    fail(
        Code::S010,
        pos,
        ops::expected_text(note, tys, &tys.text(t), what),
    )
}

/// An element of a container that is being built: a result in the store, a part of a literal
/// that waits, or a part that a typed use made.
pub(super) enum Piece<'x> {
    Out(Out),
    Part(&'x Agg),
    New(Agg),
}

/// What a piece is, without a copy.
fn piece_seen<'a>(store: &'a Store, p: &'a Piece<'_>) -> Seen<'a> {
    match p {
        Piece::Out(o) => store.seen(o),
        Piece::Part(a) => a.seen(),
        Piece::New(a) => a.seen(),
    }
}

/// The static value of a piece that is static.
fn cow_of<'a>(store: &'a Store, p: Piece<'a>) -> Cow<'a, Value> {
    match p {
        Piece::Out(o) => cow(store, o),
        Piece::Part(Agg::Static(v)) => Cow::Borrowed(v),
        Piece::New(Agg::Static(v)) => Cow::Owned(v),
        Piece::Part(_) | Piece::New(_) => Cow::Owned(Value::Unit),
    }
}

/// The size, the depth, and the number of hardware leaves of what a piece is, from its stored
/// numbers.
fn numbers(g: &Graph, tys: &Types, s: Seen<'_>) -> (u64, u64, u64) {
    match s {
        Seen::Static(v) => (v.size(), v.depth(), 0),
        Seen::Hw(h) => (g.size(h), 1, 1),
        Seen::Agg(a) => (a.size(g, tys), a.depth(tys), a.leaves(tys)),
        Seen::Handle(_) | Seen::Pending(..) => (1, 1, 0),
    }
}

impl<'x> Piece<'x> {
    /// The piece of a result that is an element.
    fn of_outs(outs: Vec<Out>) -> Vec<Piece<'x>> {
        outs.into_iter().map(Piece::Out).collect()
    }
}

impl Evaluator<'_> {
    /// Whether each piece is a static value.
    fn all_static(&self, pieces: &[Piece<'_>]) -> bool {
        let other = pieces
            .iter()
            .position(|p| !matches!(piece_seen(&self.store, p), Seen::Static(_)));
        // The search stops at the first other piece.
        #[cfg(test)]
        crate::counters::searched(other.map_or(pieces.len(), |k| k + 1) as u64);
        other.is_none()
    }

    /// The type of a piece.
    pub(super) fn piece_ty(&mut self, pos: Pos, p: &Piece<'_>) -> Res<TyId> {
        let handle = match piece_seen(&self.store, p) {
            Seen::Handle(h) => Some(h.clone()),
            _ => None,
        };
        let ty = match handle {
            Some(h) => self.handle_ty(&h),
            None => piece_seen(&self.store, p).ty(&self.graph, &mut self.tys),
        };
        match ty {
            Some(t) => Ok(t),
            None => fail(Code::S010, pos, "an element has no type".to_owned()),
        }
    }

    /// The part that a piece gives. A result or a part that waits copies now: the caller paid
    /// the charge of the node that holds the part.
    pub(super) fn part_of_piece(&self, pos: Pos, p: Piece<'_>) -> Res<Agg> {
        match p {
            Piece::Out(o) => match Agg::of_val(self.store.take(o)) {
                Ok(a) => Ok(a),
                Err(Val::Pending(q, p)) => untyped(q, &p),
                Err(v) => fail(
                    Code::S010,
                    pos,
                    format!("{} is not data", self.text(v.seen())),
                ),
            },
            Piece::Part(a) => Ok(a.clone()),
            Piece::New(a) => Ok(a),
        }
    }

    /// The typed use of the piece `p` at the type `t` at `pos` (Lean `conformAgg`). A static
    /// part converts, a hardware leaf needs the type `t`, and a hardware aggregate converts
    /// part by part (`typed_agg`). A part of the type `t` stays where it is.
    pub(super) fn conform_piece<'x>(&mut self, pos: Pos, t: TyId, p: Piece<'x>) -> Res<Piece<'x>> {
        enum Is {
            Static,
            Hw(crate::hw::HwId),
            Handle,
            Agg(bool),
            Other,
        }
        let is = match piece_seen(&self.store, &p) {
            Seen::Static(_) => Is::Static,
            Seen::Hw(h) => Is::Hw(h),
            Seen::Agg(a) => Is::Agg(a.stored_ty() == Some(t)),
            Seen::Handle(_) => Is::Handle,
            Seen::Pending(..) => Is::Other,
        };
        match is {
            Is::Static => {
                let Seen::Static(v) = piece_seen(&self.store, &p) else {
                    return Ok(p);
                };
                match ops::convert_noted(t, v, &mut self.fuel, &self.tys, self.note.as_ref())
                    .map_err(at(pos))?
                {
                    Some(w) => Ok(Piece::New(Agg::typed(&mut self.tys, t, w))),
                    None => Ok(p),
                }
            }
            Is::Handle => self.conform_leaf(pos, t, &p).map(|()| p),
            Is::Hw(h) => {
                let ty = self.graph.ty(h);
                if ty == *self.tys.get(t) {
                    Ok(p)
                } else {
                    fail(
                        Code::S010,
                        pos,
                        ops::expected_text(
                            self.note.as_ref(),
                            &self.tys,
                            &self.tys.text(t),
                            &self.tys.text_of(&ty),
                        ),
                    )
                }
            }
            Is::Agg(true) => Ok(p),
            Is::Agg(false) => match p {
                Piece::Out(o) => Ok(Piece::New(self.typed_agg(pos, t, o)?)),
                Piece::Part(a) => Ok(Piece::New(self.typed_part(pos, t, a)?)),
                Piece::New(a) => Ok(Piece::New(self.typed_part(pos, t, &a)?)),
            },
            Is::Other => fail(
                Code::S010,
                pos,
                "an element of a container is data".to_owned(),
            ),
        }
    }

    /// The typed use of the handle leaf that `p` is, at the type `t` (Lean `Agg.handleAt` and the
    /// handle case of `Agg.plan`). The compare reads nothing and charges nothing.
    pub(super) fn conform_leaf(&mut self, pos: Pos, t: TyId, p: &Piece<'_>) -> Res<()> {
        match piece_seen(&self.store, p) {
            Seen::Handle(h) if self.handle_fits(h, t) => Ok(()),
            leaf @ Seen::Handle(_) => self.handle_mismatch(pos, t, leaf),
            _ => Ok(()),
        }
    }

    /// The new container node of the type `ty` at `pos` with the pieces: its depth (`S015`),
    /// then the charge of its size from the stored numbers of the pieces. Only then do the pieces
    /// copy.
    pub(super) fn made_pieces(&mut self, pos: Pos, ty: TyId, pieces: Vec<Piece<'_>>) -> Res<Agg> {
        let parts = pieces
            .iter()
            .map(|p| numbers(&self.graph, &self.tys, piece_seen(&self.store, p)));
        let Some(node) = Agg::shape_from(&self.tys, ty, pieces.len(), parts) else {
            return fail(Code::S010, pos, "the part has the wrong shape".to_owned());
        };
        self.bounded(pos, node.depth)?;
        self.charge(pos, u128::from(node.size))?;
        let xs = pieces
            .into_iter()
            .map(|p| self.part_of_piece(pos, p))
            .collect::<Res<_>>()?;
        Ok(Agg::finish(&self.tys, node, xs))
    }

    /// A tuple literal at `pos` with the pieces. A tuple of static values keeps the charges of a
    /// static value. Another one has the type of its elements.
    pub(super) fn tuple_piece(&mut self, pos: Pos, pieces: Vec<Piece<'_>>) -> Res<Agg> {
        if self.all_static(&pieces) {
            let env = Env {
                store: &self.store,
                limit: self.limit,
                site: self.site,
            };
            let elems = pieces.into_iter().map(|p| cow_of(env.store, p)).collect();
            return tuple_of(env, &mut self.fuel, pos, elems).map(Agg::Static);
        }
        let mut types = Vec::with_capacity(pieces.len());
        for p in &pieces {
            types.push(self.piece_ty(pos, p)?);
        }
        let ty = self.tys.tuple(types);
        self.made_pieces(pos, ty, pieces)
    }

    /// An array literal at `pos` with the pieces. Its elements take their common type by a typed
    /// use. Then it checks its depth and charges its size.
    pub(super) fn array_piece(&mut self, pos: Pos, pieces: Vec<Piece<'_>>) -> Res<Agg> {
        if self.all_static(&pieces) {
            let env = Env {
                store: &self.store,
                limit: self.limit,
                site: self.site,
            };
            let elems = pieces.into_iter().map(|p| cow_of(env.store, p)).collect();
            return array_of(env, &mut self.fuel, &mut self.tys, pos, elems).map(Agg::Static);
        }
        let mut types = Vec::with_capacity(pieces.len());
        for p in &pieces {
            types.push(self.piece_ty(pos, p)?);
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
        let mut conformed = Vec::with_capacity(pieces.len());
        for p in pieces {
            conformed.push(self.conform_piece(pos, t, p)?);
        }
        let ty = self.tys.array(t, Int::from_u64(conformed.len() as u64));
        self.made_pieces(pos, ty, conformed)
    }

    /// A literal that waits, at a typed use of the type `t` at `pos`. The type flows into each
    /// element: `[]` takes the type `[T; 0]`, and a literal of the shape of `t` makes its
    /// elements at the element types of `t`. Then the literal charges as it does at its node.
    /// Another shape is `S010` at `pos`. A select of integers builds when the walk reaches it, in
    /// source order (`select_use`).
    fn build<'x>(&mut self, pos: Pos, ty: TyId, part: &'x Part) -> Res<Piece<'x>> {
        match part {
            Part::Value(a) => Ok(Piece::Part(a)),
            Part::Empty(node) => match self.tys.get(ty) {
                Ty::Array(elem, len) if len.cmp_u64(0) == Ordering::Equal => {
                    let empty = Value::Array(*elem, Vec::new());
                    self.bounded(*node, empty.depth())?;
                    Ok(Piece::New(Agg::typed(&mut self.tys, ty, empty)))
                }
                _ => mismatch(pos, ty, "`[]`", &self.tys, self.note.as_ref()),
            },
            Part::Array(node, parts) => match self.tys.get(ty) {
                Ty::Array(elem, len) if len.cmp_u64(parts.len() as u64) == Ordering::Equal => {
                    let elem = *elem;
                    let mut pieces = Vec::with_capacity(parts.len());
                    for part in parts {
                        pieces.push(self.build(pos, elem, part)?);
                    }
                    self.array_piece(*node, pieces).map(Piece::New)
                }
                _ => mismatch(
                    pos,
                    ty,
                    "an array literal with `[]`",
                    &self.tys,
                    self.note.as_ref(),
                ),
            },
            Part::Tuple(node, parts) => match self.tys.get(ty) {
                Ty::Tuple(types) if types.len() == parts.len() => {
                    let mut pieces = Vec::with_capacity(parts.len());
                    for (k, part) in parts.iter().enumerate() {
                        let elem_ty = self.tys.part(ty, k).unwrap_or(ty);
                        pieces.push(self.build(pos, elem_ty, part)?);
                    }
                    self.tuple_piece(*node, pieces).map(Piece::New)
                }
                _ => mismatch(
                    pos,
                    ty,
                    "a tuple literal with `[]`",
                    &self.tys,
                    self.note.as_ref(),
                ),
            },
            Part::Select(_) => self.select_use(pos, ty, part).map(Piece::New),
        }
    }

    /// A new value or type of the depth `depth` at `pos`.
    pub(super) fn bounded(&self, pos: Pos, depth: u64) -> Res<()> {
        bounded(self.limit, self.site, pos, depth)
    }

    /// An element of a container literal at `pos` (Lean `element`). An element is in the `raw`
    /// context (section 9.2), so a handle is a handle leaf. An own output has no handle type, so
    /// it reads as data. A domain has no value, so it is `S010`. A literal that waits for its
    /// type gives the position of its first `[]`.
    pub(super) fn element(&mut self, pos: Pos, o: Out) -> Res<(Out, Option<Pos>)> {
        match self.store.seen(&o) {
            Seen::Pending(q, _) => Ok((o, Some(q))),
            Seen::Handle(Handle::Domain(d)) => fail(
                Code::S010,
                pos,
                format!(
                    "the domain `{}` is not an element; a domain is never a part of a value, so \
                     remove it from the literal",
                    self.domain_name(*d)
                ),
            ),
            Seen::Handle(Handle::Res {
                kind: Resource::Output,
                ..
            }) => Ok((self.data(pos, o)?.into_out(), None)),
            _ => Ok((o, None)),
        }
    }

    /// The elements of a container literal, each checked as it evaluates. The position is that
    /// of the first `[]` among the elements that wait. At the part `hole` of a reset value, the
    /// element `k` is at its part of an array, or of a tuple when `tuple` (F92).
    pub(super) fn elements(
        &mut self,
        xs: &[Expr],
        hole: Option<&HolePart>,
        tuple: bool,
    ) -> Res<(Vec<Out>, Option<Pos>)> {
        let base = self.store.parked_len();
        let mut waiting = None;
        for (k, x) in xs.iter().enumerate() {
            self.hole = self.elem_part(hole, k, tuple);
            let o = self.eval(x)?;
            let o = need(x, o)?;
            let (o, pending) = self.element(x.pos(), o)?;
            if let Some(q) = pending {
                waiting.get_or_insert(q);
            } else {
                self.arg_hw(x.pos(), &o)?;
            }
            self.store.park(o);
        }
        Ok((self.store.resume(base), waiting))
    }

    /// A container expression: `()`, a tuple or an array literal, or a selector `.N`. A literal
    /// with `[]` waits for the type of a typed use. `hole` is its part of a reset value (F92).
    pub(super) fn container(&mut self, e: &Expr, hole: Option<&HolePart>) -> Res<Option<Out>> {
        match e {
            Expr::Unit { pos } => self.made(*pos, Value::Unit),
            Expr::Tuple { pos, elems } => {
                let (outs, waiting) = self.elements(elems, hole, true)?;
                if let Some(q) = waiting {
                    let parts = outs.into_iter().map(|o| self.store.part(o)).collect();
                    let part = Box::new(Part::Tuple(*pos, parts));
                    return Ok(Some(Out::Made(Val::Pending(q, part))));
                }
                let a = self.tuple_piece(*pos, Piece::of_outs(outs))?;
                Ok(Some(Out::Made(a.into_val())))
            }
            Expr::Array { pos, elems } if elems.is_empty() => {
                self.array_join(*pos, Vec::new(), None)
            }
            Expr::Array { pos, elems } => {
                let (outs, waiting) = self.elements(elems, hole, false)?;
                self.array_join(*pos, outs, waiting)
            }
            _ => fail(Code::S010, e.pos(), "not a container expression".to_owned()),
        }
    }

    /// The join of an array literal at `pos` with the elements `outs`, after they evaluate (Lean
    /// `arrayJoin`). `waiting` is the position of the first element that waits. `[]` charges 1
    /// and waits for a type. A literal with an element that waits joins at once only when the
    /// operand rule applies, else it waits. Each other literal joins at once.
    pub(super) fn array_join(
        &mut self,
        pos: Pos,
        outs: Vec<Out>,
        waiting: Option<Pos>,
    ) -> Res<Option<Out>> {
        if outs.is_empty() {
            self.charge(pos, 1)?;
            let part = Box::new(Part::Empty(pos));
            return Ok(Some(Out::Made(Val::Pending(pos, part))));
        }
        if let Some(q) = waiting {
            // Only selects wait, next to an element of another type: the operand rule.
            if self.joins_now(&outs) {
                let a = self.array_parts(pos, outs)?;
                return Ok(Some(Out::Made(a.into_val())));
            }
            let parts = outs.into_iter().map(|o| self.store.part(o)).collect();
            let part = Box::new(Part::Array(pos, parts));
            return Ok(Some(Out::Made(Val::Pending(q, part))));
        }
        let a = self.array_piece(pos, Piece::of_outs(outs))?;
        Ok(Some(Out::Made(a.into_val())))
    }

    /// A typed use of the type `t` at `pos` gives a literal that waits its type.
    pub(super) fn settle(&mut self, pos: Pos, t: TyId, out: Out) -> Res<Out> {
        let Out::Made(Val::Pending(_, part)) = out else {
            return Ok(out);
        };
        let piece = self.build(pos, t, &part)?;
        Ok(Out::Made(self.part_of_piece(pos, piece)?.into_val()))
    }
}
