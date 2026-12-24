// SPDX-License-Identifier: Apache-2.0
//! The short form of a call (ADR 0043, section 5.6 of the front-end spec), as Lean
//! `Source.Eval.Infer`. `call_fn` selects the form by the number of arguments and evaluates the
//! arguments (steps 2 and 3). Then `short` runs the steps 4 to 6, and `run_fn` runs step 7.
//!
//! The walk (`Walk::ty` and `Walk::expr`) matches the type expression of each source with the
//! part of its argument (`Piece`). It reads only the parts and the type metadata, it has no error,
//! and it counts its visits. `short` then charges 1 for each visit at the call, before it uses the
//! result. Thus the charges and the `S015` equal those of a charge before each visit. Each visit is
//! one deducible position of the signature, so the visits bound the work of the walk.

use super::call::Actual;
use super::source::print_type;
use super::{Evaluator, Out, Res, fail};
use crate::Code;
use crate::hw::{Handle, Part, Seen, Val};
use crate::int::Int;
use crate::ops::Note;
use crate::text::literal;
use crate::types::{Ty, TyId, Types};
use crate::value::Value;
use parse::ast::{Expr, NodeId, Param, ParamMode, Pos, TypeExpr};
use resolve::{DeclId, Form, Kind, Prelude, Resolved, Target};
use std::collections::BTreeMap;

/// A part of the walk (section 5.6, **Parts**). `Ty(t, fixed)` is a type part. Its mark `fixed`
/// holds for the part of a `mut` actual, for a key part that is a type, and for each part of
/// them. `Num` is a number part, and `Key` a key part that is not a type. `WaitArray(k)` is `[]`,
/// or an array literal with `k` elements that waits for its type. `WaitTuple` is a tuple literal
/// that waits, and `WaitNone` a waiting part with no element.
enum Piece<'t> {
    Ty(TyId, bool),
    Num(Int),
    Key(&'t Value),
    WaitArray(usize),
    WaitTuple(Vec<Piece<'t>>),
    WaitNone,
}

impl<'t> Piece<'t> {
    /// The key part of the static argument `v` of a specialization.
    fn of_key(v: &'t Value) -> Piece<'t> {
        match v {
            Value::Type(t) => Piece::Ty(*t, true),
            v => Piece::Key(v),
        }
    }

    /// True when no typed use can change the part (section 5.6, **Fixed part**).
    fn fixed(&self) -> bool {
        match self {
            Piece::Ty(t, fixed) => *fixed || !(t.holds_ints() || t.holds_handles()),
            Piece::Num(_) | Piece::Key(_) => true,
            _ => false,
        }
    }

    /// The value that a fixed part binds (section 5.6, **Value of a part**). A key part of an
    /// integer type binds as the static integer of its number.
    fn value(&self) -> Value {
        match self {
            Piece::Ty(t, _) => Value::Type(*t),
            Piece::Num(n) => Value::Int(n.clone()),
            Piece::Key(Value::UInt(x)) => Value::Int(Int::from_unsigned(x)),
            Piece::Key(Value::SInt(x)) => Value::Int(Int::from_signed(x, x.width())),
            Piece::Key(v) => (*v).clone(),
            _ => Value::Unit,
        }
    }

    /// The parts of `[T; N]` that the part gives, if the form matches.
    fn array(self, tys: &Types) -> Option<(Piece<'t>, Piece<'t>)> {
        match self {
            Piece::Ty(t, fixed) => match tys.get(t) {
                Ty::Array(e, n) => Some((Piece::Ty(*e, fixed), Piece::Num(n.clone()))),
                _ => None,
            },
            Piece::WaitArray(k) => Some((Piece::WaitNone, Piece::Num(Int::from_u64(k as u64)))),
            _ => None,
        }
    }

    /// The width part of `UInt[W]`, or of `SInt[W]` when `signed`, if the form matches.
    fn width(&self, tys: &Types, signed: bool) -> Option<Piece<'t>> {
        match (self, signed) {
            (Piece::Ty(t, _), false) => match tys.get(*t) {
                Ty::UInt(w) => Some(Piece::Num(Int::from_u64(u64::from(*w)))),
                _ => None,
            },
            (Piece::Ty(t, _), true) => match tys.get(*t) {
                Ty::SInt(w) => Some(Piece::Num(Int::from_u64(u64::from(*w)))),
                _ => None,
            },
            _ => None,
        }
    }

    /// The parts of a tuple type expression with `k` elements, if the form matches.
    fn tuple(self, tys: &Types, k: usize) -> Option<Vec<Piece<'t>>> {
        match self {
            Piece::Ty(t, fixed) => match tys.get(t) {
                Ty::Tuple(ts) if ts.len() == k => {
                    Some(ts.iter().map(|t| Piece::Ty(*t, fixed)).collect())
                }
                _ => None,
            },
            Piece::WaitTuple(es) if es.len() == k => Some(es),
            _ => None,
        }
    }

    /// The key parts of a specialization of the struct item `item`, if the part is its record
    /// type.
    fn record(&self, tys: &'t Types, item: usize) -> Option<Vec<Piece<'t>>> {
        let Piece::Ty(t, _) = self else {
            return None;
        };
        let Ty::Struct(s) = tys.get(*t) else {
            return None;
        };
        if tys.parts(*t).and_then(|p| p.item()) != Some(item) {
            return None;
        }
        Some(tys.spec(*s).args().iter().map(Piece::of_key).collect())
    }
}

/// What the walk visited at the first deducible occurrence of an inferable parameter: a type
/// part, or another part.
#[derive(Clone, Copy)]
enum Visited {
    Ty(TyId),
    Other,
}

/// The state of the walk, by parameter index: the value of each inferable parameter with the
/// index of its source, the part at its first deducible occurrence, and the number of visits.
struct Found {
    vals: Vec<Option<(Value, usize)>>,
    seen: Vec<Option<Visited>>,
    visits: u64,
}

/// The context of the walk: the resolved file, the item index of each struct declaration, the
/// table of types, the short form, the parameter of each inferable declaration, and the current
/// source.
struct Walk<'t> {
    file: &'t Resolved,
    items: &'t BTreeMap<DeclId, usize>,
    tys: &'t Types,
    form: &'t Form,
    params: &'t [Option<DeclId>],
    source: usize,
}

impl<'t> Walk<'t> {
    /// Rule 1 of the walk: the bare name `id` with the part `a`. An inferable parameter records
    /// the part at its first occurrence. When it has no value, a fixed part gives it the value of
    /// `a` from the current source. Another name ends the visit.
    fn name(&self, d: &mut Found, id: NodeId, a: &Piece<'t>) {
        let Some(Target::Decl(decl)) = self.file.target(id) else {
            return;
        };
        let Some(k) = self.params.iter().position(|p| *p == Some(decl)) else {
            return;
        };
        if self.form.first(k).is_none() {
            return;
        }
        if self.form.first(k) == Some((self.source, id))
            && let Some(slot) = d.seen.get_mut(k)
        {
            *slot = Some(match a {
                Piece::Ty(t, _) => Visited::Ty(*t),
                _ => Visited::Other,
            });
        }
        if let Some(slot) = d.vals.get_mut(k)
            && slot.is_none()
            && a.fixed()
        {
            *slot = Some((a.value(), self.source));
        }
    }

    /// The index `base[args]` with the part `a`: `UInt[W]`, `SInt[W]`, or a struct
    /// specialization (rule 2), else the visit ends.
    fn index(&self, d: &mut Found, base: Option<NodeId>, args: &[Expr], a: &Piece<'t>) {
        match base.and_then(|id| self.file.target(id)) {
            Some(Target::Prelude(p @ (Prelude::UInt | Prelude::SInt))) => {
                if let ([x], Some(y)) = (args, a.width(self.tys, p == Prelude::SInt)) {
                    self.expr(d, x, y);
                }
            }
            Some(Target::Decl(s)) if self.file.decl(s).kind == Kind::Struct => {
                let parts = self.items.get(&s).and_then(|&i| a.record(self.tys, i));
                if let Some(ps) = parts
                    && ps.len() == args.len()
                {
                    for (x, y) in args.iter().zip(ps) {
                        self.expr(d, x, y);
                    }
                }
            }
            _ => {}
        }
    }

    /// The visit of a deducible position of a type expression with a part (section 5.6, **The
    /// walk**). Each visit counts first.
    fn ty(&self, d: &mut Found, t: &TypeExpr, a: Piece<'t>) {
        d.visits += 1;
        match t {
            TypeExpr::Name { id, .. } => self.name(d, *id, &a),
            TypeExpr::Array { elem, len, .. } => {
                if let Some((x, y)) = a.array(self.tys) {
                    self.ty(d, elem, x);
                    self.expr(d, len, y);
                }
            }
            TypeExpr::Index { base, args, .. } => {
                let base = match &**base {
                    TypeExpr::Name { id, .. } => Some(*id),
                    _ => None,
                };
                self.index(d, base, args, &a);
            }
            TypeExpr::Tuple { elems, .. } => {
                if let Some(ps) = a.tuple(self.tys, elems.len()) {
                    for (t, p) in elems.iter().zip(ps) {
                        self.ty(d, t, p);
                    }
                }
            }
            _ => {}
        }
    }

    /// The visit of a deducible position of an expression: a name, `[T; N]`, `UInt[W]`,
    /// `SInt[W]`, and a struct specialization.
    fn expr(&self, d: &mut Found, e: &Expr, a: Piece<'t>) {
        d.visits += 1;
        match e {
            Expr::Name { id, .. } => self.name(d, *id, &a),
            Expr::ArrayType { elem, len, .. } => {
                if let Some((x, y)) = a.array(self.tys) {
                    self.ty(d, elem, x);
                    self.expr(d, len, y);
                }
            }
            Expr::Index { base, args, .. } => {
                let base = match &**base {
                    Expr::Name { id, .. } => Some(*id),
                    _ => None,
                };
                self.index(d, base, args, &a);
            }
            _ => {}
        }
    }
}

/// What the walk found at an inferable parameter `P` without a value (section 6.2, rules 1 to 4
/// of the texts of step 6).
enum Reached {
    /// No form matched above `P`.
    No,
    /// A waiting part.
    Wait,
    /// A type with the integer flag.
    Ints,
    /// A type with the handle flag, by its text.
    Handle(String),
}

/// The names of a text of step 6: the callee `f` as the source writes it, the inferable
/// parameter `p` that it leaves out, the first source `q` of `p`, the text `a` of its argument,
/// the type expression `pt` of `q`, and the call form `decl`.
struct LeftOut<'a> {
    f: &'a str,
    p: &'a str,
    q: &'a str,
    a: String,
    pt: String,
    decl: &'a str,
}

/// The four `S007` texts of step 6 (section 6.2) by the part `at` that the walk found.
fn left_out_text(names: &LeftOut<'_>, at: Reached) -> String {
    let LeftOut {
        f,
        p,
        q,
        a,
        pt,
        decl,
    } = names;
    match at {
        Reached::No => format!(
            "`{f}` leaves out `{p}`, but `{q}` gets {a}, which does not have the form `{pt}`; \
             pass a value of the form `{pt}` as `{q}`"
        ),
        Reached::Wait => format!(
            "`{f}` leaves out `{p}`, but `{q}` holds `[]` with no element type; give each static \
             argument, as in `{decl}`"
        ),
        Reached::Ints => format!(
            "`{f}` leaves out `{p}`, but `{q}` has a static integer there, with no type; give \
             each static argument, as in `{decl}`"
        ),
        Reached::Handle(t) => format!(
            "`{f}` leaves out `{p}`, but `{q}` has the type {t}, which fixes no `{p}`; give each \
             static argument, as in `{decl}`"
        ),
    }
}

impl Evaluator<'_> {
    /// The type of the value `v` (Lean `Val.ty?`): a handle has its handle type, and a literal
    /// that waits has none.
    fn val_ty(&mut self, v: &Val) -> Option<TyId> {
        match v.seen() {
            Seen::Handle(h) => self.handle_ty(h),
            s => s.ty(&self.graph, &mut self.tys),
        }
    }

    /// The part of a literal that waits for its type. Each element of a tuple literal gives one.
    fn part_piece(&mut self, part: &Part) -> Piece<'static> {
        match part {
            Part::Value(a) => {
                let t = match a {
                    crate::agg::Agg::Handle(h) => self.handle_ty(h),
                    a => Some(a.ty(&self.graph, &mut self.tys)),
                };
                t.map_or(Piece::WaitNone, |t| Piece::Ty(t, false))
            }
            Part::Empty(_) => Piece::WaitArray(0),
            Part::Array(_, es) => Piece::WaitArray(es.len()),
            Part::Tuple(_, es) => Piece::WaitTuple(es.iter().map(|e| self.part_piece(e)).collect()),
        }
    }

    /// The type of the place of a `mut` actual: its declared type, else the type of its part.
    fn place_ty(&mut self, place: &super::place::Place) -> Option<TyId> {
        if place.ty.is_some() {
            return place.ty;
        }
        match &place.own {
            Some(v) => self.val_ty(v),
            None => self.out_ty(&Out::Ref(crate::hw::Ref {
                root: place.root,
                path: place.keys.clone(),
            })),
        }
    }

    /// The part of the argument of a source (section 5.6, **Part of an argument**). A `mut`
    /// actual gives the type of its place, with the mark `fixed`. A register, a wire, and an own
    /// output give their data type. A literal that waits gives its waiting part. Each other value
    /// gives its type.
    fn actual_piece(&mut self, a: &Actual) -> Piece<'static> {
        match a {
            Actual::Place(place) => self
                .place_ty(place)
                .map_or(Piece::WaitNone, |t| Piece::Ty(t, true)),
            Actual::Value(o) => {
                if let Seen::Handle(Handle::Res { ty, .. }) = self.store.seen(o) {
                    return Piece::Ty(*ty, false);
                }
                if let Out::Made(Val::Pending(_, part))
                | Out::Named(Val::Pending(_, part))
                | Out::Kept(Val::Pending(_, part), _) = o
                {
                    return self.part_piece(part);
                }
                self.out_ty(o)
                    .map_or(Piece::WaitNone, |t| Piece::Ty(t, false))
            }
        }
    }

    /// The text of the argument `a` in a message. A `mut` actual names the type of its place.
    fn actual_about(&mut self, a: &Actual) -> String {
        match a {
            Actual::Value(o) => self.about(self.store.seen(o)),
            Actual::Place(place) => {
                if let Some(t) = self.place_ty(place) {
                    return format!("a value of `{}`", self.tys.text(t));
                }
                if let Some(v) = &place.own {
                    return self.about(v.seen());
                }
                let part = Out::Ref(crate::hw::Ref {
                    root: place.root,
                    path: place.keys.clone(),
                });
                self.about(self.store.seen(&part))
            }
        }
    }

    /// The steps 4 to 6 of the short call at `pos` of the callee `g` with the parameters
    /// `params` and the short form `form` (section 5.6, **Order of a call**). `acts` holds the
    /// actuals of the parameters of the short form, in their order, after their evaluation. The
    /// walk takes each source in parameter order, and its visits charge at `pos`. The first
    /// inferable parameter without a value is `S007` at `pos`. The result holds the actual of each
    /// parameter, with each inferred value as a static value, and the note of each typed use of
    /// step 7.
    pub(super) fn short(
        &mut self,
        pos: Pos,
        g: &str,
        params: &[Param],
        form: &Form,
        acts: Vec<Actual>,
    ) -> Res<(Vec<Actual>, Vec<Option<Note>>)> {
        let mut by_index: Vec<Option<Actual>> = params.iter().map(|_| None).collect();
        for (&k, a) in form.kept().iter().zip(acts) {
            if let Some(slot) = by_index.get_mut(k) {
                *slot = Some(a);
            }
        }
        let mut pieces = Vec::new();
        for (j, (q, a)) in params.iter().zip(&by_index).enumerate() {
            if let (false, Some(a)) = (q.mode == ParamMode::Comptime, a) {
                pieces.push((j, self.actual_piece(a)));
            }
        }
        let file = self.file;
        let ids: Vec<Option<DeclId>> = params
            .iter()
            .map(|q| match file.target(q.name.id) {
                Some(Target::Decl(d)) => Some(d),
                _ => None,
            })
            .collect();
        let mut found = Found {
            vals: params.iter().map(|_| None).collect(),
            seen: params.iter().map(|_| None).collect(),
            visits: 0,
        };
        for (j, piece) in pieces {
            let walk = Walk {
                file,
                items: &self.items,
                tys: &self.tys,
                form,
                params: &ids,
                source: j,
            };
            if let Some(q) = params.get(j) {
                walk.ty(&mut found, &q.ty, piece);
            }
        }
        // The walk is pure and has no error, so its charges after it give the fuel and the
        // `S015` of a charge before each visit. Each visit charges 1, as the text of `S015`
        // names the units of one charge.
        for _ in 0..found.visits {
            self.charge(pos, 1)?;
        }
        let all: Vec<&str> = params.iter().map(|q| q.name.name.as_str()).collect();
        let decl = format!("{g}({})", all.join(", "));
        for (k, q) in params.iter().enumerate() {
            let Some((j, _)) = form.first(k) else {
                continue;
            };
            if found.vals.get(k).is_some_and(Option::is_some) {
                continue;
            }
            let a = match by_index.get(j).and_then(Option::as_ref) {
                Some(a) => self.actual_about(a),
                None => String::new(),
            };
            let pt = params.get(j).map(|s| print_type(&s.ty)).unwrap_or_default();
            let qn = params.get(j).map_or("", |s| s.name.name.as_str());
            let at = match found.seen.get(k).copied().flatten() {
                None => Reached::No,
                Some(Visited::Other) => Reached::Wait,
                Some(Visited::Ty(t)) if t.holds_ints() => Reached::Ints,
                Some(Visited::Ty(t)) => Reached::Handle(self.tys.text(t)),
            };
            let names = LeftOut {
                f: g,
                p: &q.name.name,
                q: qn,
                a,
                pt,
                decl: &decl,
            };
            return fail(Code::S007, pos, left_out_text(&names, at));
        }
        let notes = self.notes(params, form, &found, &decl);
        let full = by_index
            .into_iter()
            .zip(found.vals)
            .map(|(a, v)| match v {
                Some((v, _)) => Actual::Value(Out::Made(Val::Static(v))),
                None => a.unwrap_or(Actual::Value(Out::Made(Val::Static(Value::Unit)))),
            })
            .collect();
        Ok((full, notes))
    }

    /// The note of the typed use of each parameter `j` of a short call with the call form
    /// `decl` (section 6.2). It names the first inferred parameter that the type of `j` names
    /// and whose source is another parameter, else the first one that it names.
    fn notes(&self, params: &[Param], form: &Form, found: &Found, decl: &str) -> Vec<Option<Note>> {
        (0..params.len())
            .map(|j| {
                let by_type = form.named(j);
                let value_of = |k: usize| found.vals.get(k).and_then(Option::as_ref);
                let pick = by_type
                    .iter()
                    .find(|&&k| value_of(k).is_some_and(|(_, s)| *s != j))
                    .or_else(|| by_type.iter().find(|&&k| value_of(k).is_some()))?;
                let (v, s) = value_of(*pick)?;
                Some(Note {
                    param: params.get(*pick)?.name.name.clone(),
                    value: literal(&self.tys, v),
                    source: params
                        .get(*s)
                        .map(|q| q.name.name.clone())
                        .unwrap_or_default(),
                    decl: decl.to_owned(),
                })
            })
            .collect()
    }
}
