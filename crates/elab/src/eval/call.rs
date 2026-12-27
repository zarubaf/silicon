// SPDX-License-Identifier: Apache-2.0
//! The calls of Lean `Source.Eval`: a function item, a prelude function, and a type
//! constructor. A call charges its callee name, evaluates its arguments, and binds them in a
//! new call frame.

use super::place::Place;
use super::select::untyped;
use super::typed::Whole;
use super::{Evaluator, Mode, Names, Opnd, Out, Res, Slot, at, fail, need};
use crate::Code;
use crate::hw::{Ref, Seen, Val};
use crate::names::{Role, Step};
use crate::ops::{self, Note, str_text};
use crate::types::{Ty, TyId};
use crate::value::{Value, copy_list};
use parse::ast::{Expr, Ident, Item, NodeId, Param, ParamMode, Pos};
use resolve::{DeclId, Kind, Prelude, Target};

/// The callee of a call after its one evaluation: a function item or a prelude function by
/// its name, or the value of another callee.
enum Callee<'e> {
    Item(Pos, &'e str, DeclId),
    Prim(Pos, &'e str, Prelude),
    Value(Out),
}

/// What a call binds to a parameter: the result of its argument, or the place of a `mut`
/// actual.
pub(super) enum Actual {
    Value(Out),
    Place(Place),
}

/// The parameter of the argument number `k` in the evaluation order of a call whose receiver
/// binds at the parameter `bound`: the receiver evaluates first (`bound` is 0 for a plain call).
fn parameter_of(k: usize, bound: usize) -> usize {
    match k {
        0 => bound,
        k if k <= bound => k - 1,
        k => k,
    }
}

/// The values `vs` in the order of the parameters, when the first one is the receiver that
/// binds at the parameter `bound`.
fn in_parameter_order<T>(mut vs: Vec<T>, bound: usize) -> Vec<T> {
    if bound > 0 && !vs.is_empty() {
        // The remove and the insert each move the values after their position.
        #[cfg(test)]
        crate::counters::searched(2 * vs.len() as u64);
        let receiver = vs.remove(0);
        vs.insert(bound.min(vs.len()), receiver);
    }
    vs
}

impl<'a> Evaluator<'a> {
    /// The call site of the call node or the method node `node`: its number in the pre-order
    /// of its item, from the resolver. A call outside a body runs on static values only, so its
    /// site never names hardware.
    fn site(&self, node: NodeId) -> u64 {
        let site = match self.names {
            Names::Top => self.top.and_then(|t| t.site(node)),
            Names::File => self.file.site(node),
        };
        site.map_or(0, |k| k as u64)
    }

    /// The parameter that the receiver of the method node `node` binds to, from the resolver.
    fn receiver(&self, node: NodeId) -> Option<usize> {
        match self.names {
            Names::Top => self.top.and_then(|t| t.receiver(node)),
            Names::File => self.file.receiver(node),
        }
    }

    /// The callee of a call, evaluated once. The name of a function item or of a prelude
    /// function selects it without a value. Each other callee evaluates to a value.
    fn callee<'e>(&mut self, f: &'e Expr) -> Res<Callee<'e>> {
        if let Expr::Name {
            pos: fp,
            id: fid,
            name: g,
        } = f
        {
            match self.target(*fid) {
                Some(Target::Decl(id))
                    if matches!(self.decl_ref(id).kind, Kind::Fn | Kind::Module) =>
                {
                    return Ok(Callee::Item(*fp, g, id));
                }
                Some(Target::Prelude(h)) if !h.is_type() => {
                    return Ok(Callee::Prim(*fp, g, h));
                }
                _ => {}
            }
        }
        let value = self.eval(f)?;
        Ok(Callee::Value(need(f, value)?))
    }

    /// A call of a function item, a prelude function, a function value, or a type.
    pub(super) fn call(
        &mut self,
        pos: Pos,
        node: NodeId,
        f: &Expr,
        xs: &[Expr],
    ) -> Res<Option<Out>> {
        if let Expr::Path { pos, ty, .. } = f {
            return self.variant(*pos, ty, xs);
        }
        let callee = self.callee(f)?;
        let args: Vec<&Expr> = xs.iter().collect();
        match callee {
            Callee::Item(fp, g, id) => self.call_fn(pos, node, fp, g, id, &args, 0),
            Callee::Prim(fp, g, h) => self.call_prelude(pos, fp, g, h, &args, 0),
            Callee::Value(o) => {
                let Seen::Static(Value::Function(i, sig)) = self.store.seen(&o) else {
                    return self.construct(pos, o, xs);
                };
                let (i, sig) = (*i, *sig);
                self.call_value(pos, node, o, i, sig, &args)
            }
        }
    }

    /// A receiver call `recv.name(xs)`: the call of `name` with `recv` at the first parameter
    /// that the resolver recorded. The receiver evaluates first, then the arguments.
    /// The method name charges 1, as the callee name of a call does.
    pub(super) fn method(
        &mut self,
        pos: Pos,
        node: NodeId,
        recv: &Expr,
        name: &Ident,
        xs: &[Expr],
    ) -> Res<Option<Out>> {
        let target = self.target(name.id);
        let Some(bound) = self.receiver(node) else {
            return fail(
                Code::S007,
                pos,
                format!(
                    "`{}` has no parameter without `comptime` for the receiver",
                    name.name
                ),
            );
        };
        let mut args: Vec<&Expr> = Vec::with_capacity(xs.len() + 1);
        args.push(recv);
        args.extend(xs);
        match target {
            Some(Target::Decl(id)) => {
                self.call_fn(pos, node, name.pos, &name.name, id, &args, bound)
            }
            Some(Target::Prelude(h)) => {
                self.call_prelude(pos, name.pos, &name.name, h, &args, bound)
            }
            None => fail(
                Code::S010,
                pos,
                format!("`{}` is not a function", name.name),
            ),
        }
    }

    /// The arguments `xs` of a call in their evaluation order, as the actuals of the
    /// parameters, in the order of the parameters. The parameter `k` is `mut` if `is_mut(k)`.
    /// A `mut` actual resolves its place by the steps of an assignment target, and its window
    /// stays open until the last argument evaluates.
    fn actuals(
        &mut self,
        is_mut: impl Fn(usize) -> bool,
        xs: &[&Expr],
        bound: usize,
    ) -> Res<Vec<Actual>> {
        let mut slots: Vec<Option<Actual>> = xs.iter().map(|_| None).collect();
        // The values wait in the store, so that a later actual cannot change them.
        let base = self.store.parked_len();
        let mut values = Vec::with_capacity(xs.len());
        for (k, x) in xs.iter().enumerate() {
            let at = parameter_of(k, bound);
            if is_mut(at) {
                let place = Actual::Place(self.place_at(x.pos(), Code::S008, x)?);
                if let Some(slot) = slots.get_mut(at) {
                    *slot = Some(place);
                }
            } else {
                let o = self.eval(x)?;
                let o = need(x, o)?;
                self.store.park(o);
                values.push(at);
            }
        }
        // The windows of the `mut` actuals close after the last argument.
        for slot in slots.iter().flatten() {
            if let Actual::Place(place) = slot {
                self.store.shut_window(place.root);
            }
        }
        for (at, o) in values.into_iter().zip(self.store.resume(base)) {
            if let Some(slot) = slots.get_mut(at) {
                *slot = Some(Actual::Value(o));
            }
        }
        Ok(slots.into_iter().flatten().collect())
    }

    /// A call of a function item. It runs in the call frame `<fn>$<k>c`. A hardware argument
    /// and a hardware result get a core name in that frame. The write-backs of its `mut`
    /// actuals run in the frame of the caller, after the result.
    #[allow(clippy::too_many_arguments)]
    fn call_fn(
        &mut self,
        pos: Pos,
        node: NodeId,
        fp: Pos,
        g: &str,
        id: DeclId,
        xs: &[&Expr],
        bound: usize,
    ) -> Res<Option<Out>> {
        self.charge(fp, 1)?;
        let file = self.file;
        let Some(&i) = self.items.get(&id) else {
            return fail(Code::S010, fp, format!("`{g}` is not a function"));
        };
        let Some(Item::Fn { params, .. }) = file.ast().get(i) else {
            return fail(Code::S010, fp, format!("`{g}` is not a function"));
        };
        if params.len() == xs.len() {
            let acts = self.actuals(
                |k| params.get(k).is_some_and(|q| q.mode == ParamMode::Mut),
                xs,
                bound,
            )?;
            return self.run_fn(pos, node, i, acts, None);
        }
        // The number of arguments selects the form before the arguments evaluate (ADR 0043).
        let Some(form) = file.decl(id).form.as_ref() else {
            self.args(xs.iter().copied())?;
            return fail(
                Code::S007,
                pos,
                format!(
                    "`{g}` takes {} argument(s), but it has {}",
                    params.len(),
                    xs.len()
                ),
            );
        };
        if !form.short(xs.len()) {
            self.args(xs.iter().copied())?;
            return fail(Code::S007, pos, form.short_arity_text(g, xs.len()));
        }
        let kept = form.kept();
        let acts = self.actuals(
            |k| {
                kept.get(k)
                    .and_then(|&j| params.get(j))
                    .is_some_and(|q| q.mode == ParamMode::Mut)
            },
            xs,
            form.at(bound),
        )?;
        let (acts, noted) = self.short(pos, g, params, form, acts)?;
        self.run_fn(pos, node, i, acts, Some(noted))
    }

    /// A call through the function value of the item `i` with the signature `sig`, whose
    /// result is `callee`. The number of arguments comes first (`S007` at the call), before
    /// any argument evaluates. The callee waits while the arguments evaluate, and the marks of
    /// its type select the `mut` actuals. The item runs as a call by its name, with no
    /// charge for a name.
    fn call_value(
        &mut self,
        pos: Pos,
        node: NodeId,
        callee: Out,
        i: usize,
        sig: TyId,
        xs: &[&Expr],
    ) -> Res<Option<Out>> {
        let Ty::Fn(qs, _) = self.tys.get(sig) else {
            return fail(Code::S010, pos, "the value is not a function".to_owned());
        };
        if qs.len() != xs.len() {
            return fail(
                Code::S007,
                pos,
                format!(
                    "`{}` takes {} argument(s), but it has {}",
                    self.tys.fn_name(i),
                    qs.len(),
                    xs.len()
                ),
            );
        }
        let marks: Vec<bool> = qs.iter().map(|q| q.mutable).collect();
        let at = self.store.park(callee);
        let acts = self.actuals(|k| marks.get(k).copied().unwrap_or(false), xs, 0);
        self.store.resume_one(at);
        self.run_fn(pos, node, i, acts?, None)
    }

    /// The run of the function item `i` with the actuals `acts` in the order of the
    /// parameters. The typed use of each parameter gives its `S010` texts the note `noted` of a
    /// short call. A call in the full form has none.
    fn run_fn(
        &mut self,
        pos: Pos,
        node: NodeId,
        i: usize,
        acts: Vec<Actual>,
        mut noted: Option<Note<'a>>,
    ) -> Res<Option<Out>> {
        let file = self.file;
        let Some(Item::Fn {
            pos: ip,
            comptime,
            name: fn_name,
            params,
            ret,
            body,
        }) = file.ast().get(i)
        else {
            return fail(Code::S010, pos, "the value is not a function".to_owned());
        };
        let site = self.site(node);
        // The scan gives each item of the file a symbol, and `i` is an item of the file.
        let Some(&u) = self.syms.items.get(i) else {
            panic!("the item {i} is not in the table of symbols");
        };
        self.calls.push((i, pos));
        // The call sets the mode when it names none and `comptime` holds, and it records its
        // item in a guard without a record. Both are O(1), and the return of the call ends both.
        let saved = (self.mode, self.guard, self.call);
        self.mode = self.mode.or((*comptime).then_some(Mode::Static(i)));
        if let Some(g) = &mut self.guard {
            g.callee = g.callee.or(Some(i));
        }
        let ran = self.nested(pos, |ev| {
            ev.in_frame(None, |ev| {
                let (path, frame) = ev.frame_of(u, Step::Call(site));
                ev.call = frame.id;
                ev.in_item(i, frame, |ev| {
                    let mut places = Vec::new();
                    for (j, (q, a)) in params.iter().zip(acts).enumerate() {
                        if let Some(n) = &mut noted {
                            n.at = j;
                        }
                        ev.param(pos, *comptime, q, a, &mut noted, &mut places)?;
                    }
                    let rt = ev.type_expr(ret)?;
                    ev.ret = Some(rt);
                    let result = match ev.block(*ip, body)? {
                        Some(Val::Hw(h)) => {
                            let role = ev.paths.push(path, Step::Role(Role::Ret));
                            Out::Made(ev.bind_hw(pos, role, h))
                        }
                        Some(Val::Agg(a)) if a.leaves(&ev.tys) > 0 => {
                            let role = ev.paths.push(path, Step::Role(Role::Ret));
                            Out::Made(Val::Agg(Box::new(ev.bind_agg(pos, role, *a)?)))
                        }
                        Some(v) => Out::Made(v),
                        None => {
                            return fail(
                                Code::S010,
                                pos,
                                format!("`{}` ends without `return`", fn_name.name),
                            );
                        }
                    };
                    Ok((result, ev.finals(places)))
                })
            })
        });
        self.calls.pop();
        (self.mode, self.guard, self.call) = saved;
        let (result, written) = ran?;
        self.write_back(pos, written)?;
        Ok(Some(result))
    }

    /// The final value of each `mut` formal with the place of its actual, in the order of the
    /// parameters. The value leaves the frame of the callee, so it moves and no copy is made.
    fn finals(&mut self, places: Vec<(DeclId, Place)>) -> Vec<(Place, Val)> {
        let mut written = Vec::with_capacity(places.len());
        for (id, place) in places {
            if let Some(slot) = self.store.unbind(id) {
                written.push((place, slot.value));
            }
        }
        written
    }

    /// The write-backs of the call at `pos`, in the order of the parameters. Each checks the
    /// mutation rule (`S016`), then the depth of the root, then charges the size of the final
    /// value, then writes it into the live root.
    fn write_back(&mut self, pos: Pos, written: Vec<(Place, Val)>) -> Res<()> {
        for (place, value) in written {
            self.mutation(pos, place.id)?;
            // Another value has the type of the place, so it keeps the depth of the root. A list in
            // a value of a type with the handle flag can grow, so its depth comes from the value.
            match &value {
                Val::Static(v) => self.bounded(pos, place.keys.len() as u64 + v.depth())?,
                Val::Agg(a) if a.stored_ty().is_some_and(TyId::holds_handles) => {
                    self.bounded(pos, place.keys.len() as u64 + a.depth(&self.tys))?;
                }
                _ => {}
            }
            self.charge(pos, self.seen_size(value.seen()))?;
            self.store_at(pos, pos, &place, value)?;
        }
        Ok(())
    }

    /// Binds a parameter of a call. Its type can use the parameters before it. A static
    /// parameter needs a static argument. A `mut` formal copies its place, after the charge,
    /// and it is a mutable local of the callee. The copy runs with the note `note` of a short
    /// call (Lean `noted`), and the note ends with it: it moves in and back out.
    fn param(
        &mut self,
        pos: Pos,
        comptime: bool,
        q: &Param,
        actual: Actual,
        note: &mut Option<Note<'a>>,
        places: &mut Vec<(DeclId, Place)>,
    ) -> Res<()> {
        let t = self.type_expr(&q.ty)?;
        std::mem::swap(&mut self.note, note);
        let done = self.copy_in(pos, comptime, q, t, actual, places);
        std::mem::swap(&mut self.note, note);
        done
    }

    /// The copy of the actual of the parameter `q` of the type `t`, and its binding.
    fn copy_in(
        &mut self,
        pos: Pos,
        comptime: bool,
        q: &Param,
        t: TyId,
        actual: Actual,
        places: &mut Vec<(DeclId, Place)>,
    ) -> Res<()> {
        let id = self.decl(&q.name)?;
        let (x, mutable) = match actual {
            Actual::Value(v) => {
                let x = if comptime || q.mode == ParamMode::Comptime {
                    self.charge(pos, self.size(&v))?;
                    let position = if comptime {
                        "an argument of a comptime fn"
                    } else {
                        "a comptime parameter"
                    };
                    self.static_position(pos, position, &v)?;
                    self.static_handle(pos, position, t)?;
                    self.wait_static(&v)?;
                    let v = self.settle(pos, t, v)?;
                    Val::Static(self.conform(pos, t, v)?)
                } else {
                    self.typed_use(pos, t, true, v, Whole)?
                };
                (x, false)
            }
            Actual::Place(mut place) => {
                let part = match place.own.take() {
                    Some(own) => Out::Named(own),
                    None => Out::Ref(Ref {
                        root: place.root,
                        path: copy_list(&place.keys),
                    }),
                };
                self.charge(pos, self.size(&part))?;
                if comptime {
                    self.static_position(pos, "an argument of a comptime fn", &part)?;
                    self.static_handle(pos, "an argument of a comptime fn", t)?;
                }
                let ty = match place.ty {
                    Some(ty) => Some(ty),
                    None => self.out_ty(&part),
                };
                if ty != Some(t) {
                    if t.holds_handles() {
                        return self.handle_wrong(pos, t, self.store.seen(&part));
                    }
                    let actual = ty
                        .map_or_else(|| self.text(self.store.seen(&part)), |ty| self.tys.text(ty));
                    return fail(
                        Code::S010,
                        pos,
                        format!(
                            "a `mut` actual has the type {actual}, but its formal has {}",
                            self.tys.text(t)
                        ),
                    );
                }
                let x = if comptime {
                    Val::Static(self.static_value(pos, part)?)
                } else {
                    self.store.take(part)
                };
                places.push((id, place));
                (x, true)
            }
        };
        let x = self.named(pos, id, x)?;
        self.bind(
            id,
            Slot {
                ty: Some(t),
                mutable,
                value: x,
            },
        );
        Ok(())
    }

    fn call_prelude(
        &mut self,
        pos: Pos,
        fp: Pos,
        g: &str,
        builtin: Prelude,
        xs: &[&Expr],
        bound: usize,
    ) -> Res<Option<Out>> {
        self.charge(fp, 1)?;
        match builtin {
            Prelude::Push => return self.push(pos, g, xs),
            Prelude::Pop => return self.pop(pos, g, xs),
            _ => {}
        }
        let vs = in_parameter_order(self.args(xs.iter().copied())?, bound);
        if builtin == Prelude::Reset {
            return self.reset_call(pos, xs.first().map(|x| x.pos()), &vs);
        }
        if builtin == Prelude::Len {
            return self.len(pos, vs);
        }
        if builtin == Prelude::DataBits {
            return self.data_bits(pos, g, &vs);
        }
        let mut sizes = 0u128;
        #[cfg(test)]
        crate::counters::searched(vs.len() as u64);
        for v in &vs {
            sizes += self.size(v);
        }
        self.charge(pos, sizes)?;
        let mut vs = vs;
        if builtin == Prelude::Diagnostic && vs.len() == 2 {
            return self.diagnose(pos, g, vs);
        }
        if builtin == Prelude::Read {
            return self.read_call(pos, g, &vs);
        }
        if matches!(builtin, Prelude::ReadPort | Prelude::WritePort) {
            return self.port_call(pos, g, builtin, vs);
        }
        if matches!(builtin, Prelude::Resize | Prelude::Reinterpret) && vs.len() == 2 {
            return self.convert_call(pos, g, builtin, vs);
        }
        if matches!(builtin, Prelude::U | Prelude::S) && vs.len() == 2 {
            return self.width_call(pos, g, builtin, vs);
        }
        if builtin == Prelude::ListFn && vs.len() == 1 {
            let Some(t) = vs.pop() else {
                return fail(Code::S010, pos, format!("`{g}` needs one argument"));
            };
            return self.list_new(pos, g, &t);
        }
        if builtin == Prelude::Str && vs.len() == 1 {
            let Some(v) = vs.pop() else {
                return fail(Code::S010, pos, format!("`{g}` needs one argument"));
            };
            let v = self.data(pos, v)?;
            return self.str_of(pos, g, v);
        }
        self.refuse(pos, g, builtin, &vs)
    }

    /// `resize` or `reinterpret` of a value to a type, at the call `pos`. The arguments paid
    /// their copies.
    fn convert_call(
        &mut self,
        pos: Pos,
        g: &str,
        builtin: Prelude,
        mut vs: Vec<Out>,
    ) -> Res<Option<Out>> {
        let (Some(arg), Some(target)) = (vs.pop(), vs.pop()) else {
            return fail(Code::S010, pos, format!("`{g}` needs two arguments"));
        };
        self.check_static(pos, &target)?;
        let Value::Type(ty) = self.store.value(&target) else {
            return fail(
                Code::S010,
                pos,
                format!(
                    "`{g}` needs a type, not {}",
                    self.store.value(&target).text(&self.tys)
                ),
            );
        };
        let ty = *ty;
        let data = self.data(pos, arg)?;
        if builtin == Prelude::Reinterpret {
            return Ok(Some(Out::Made(self.recast(pos, ty, data)?)));
        }
        match data {
            Opnd::Static(out) => {
                let value = self.store.value(&out);
                let made = ops::resize(ty, value, &mut self.fuel, &self.tys);
                Ok(Some(Out::Made(Val::Static(made.map_err(at(pos))?))))
            }
            Opnd::Hw(hw) => Ok(Some(Out::Made(self.hw_convert(pos, builtin, ty, hw)?))),
        }
    }

    /// The call at `pos` of the width builtin `u` or `s` with the receiver and the width `W`,
    /// after the copies of the arguments charged (design section 5.6, **Order of `u` and `s`**,
    /// Lean `widthOf`). `W` is a static value (`S011`) and a `Nat` (`S010` or `S012`), then a
    /// width of 1 to 65536 (`S012`). The receiver is a static integer. A literal that waits for
    /// its type gives its own error there, and each other value is `S010`. The conversion then
    /// charges and checks the fit (`S012`), as `UInt[W](x)` and `SInt[W](x)` do. The result is a
    /// static finite value, with no core node.
    fn width_call(
        &mut self,
        pos: Pos,
        g: &str,
        builtin: Prelude,
        mut vs: Vec<Out>,
    ) -> Res<Option<Out>> {
        let (Some(width), Some(recv)) = (vs.pop(), vs.pop()) else {
            return fail(Code::S010, pos, format!("`{g}` needs two arguments"));
        };
        let nat = self.tys.mk(Ty::Nat);
        let width = self.conform(pos, nat, width)?;
        let family = if builtin == Prelude::S {
            Prelude::SInt
        } else {
            Prelude::UInt
        };
        let ty = ops::family(family, &[&width], &mut self.tys).map_err(at(pos))?;
        let value = match self.store.seen(&recv) {
            Seen::Static(Value::Int(value)) => value.clone(),
            Seen::Pending(at_pos, part) => return untyped(at_pos, part),
            seen => return fail(Code::S010, pos, width_text(builtin, &self.about(seen))),
        };
        let made = self.conform(pos, ty, Out::Made(Val::Static(Value::Int(value))))?;
        Ok(Some(Out::Made(Val::Static(made))))
    }

    /// `static_assert` and `error` at the call `pos`, and the arguments that no prelude
    /// function accepts. The arguments paid their copies.
    fn refuse(&mut self, pos: Pos, g: &str, builtin: Prelude, vs: &[Out]) -> Res<Option<Out>> {
        match (builtin, vs) {
            (Prelude::StaticAssert, [c, m]) => {
                self.check_static(pos, c)?;
                self.check_static(pos, m)?;
                match (self.store.value(c), self.store.value(m)) {
                    (Value::Bool(true), Value::Str(_)) => Ok(None),
                    (Value::Bool(false), Value::Str(m)) => fail(
                        Code::S014,
                        pos,
                        format!("static assertion failed: {}", str_text(m)),
                    ),
                    (c, m) => fail(
                        Code::S010,
                        pos,
                        format!(
                            "`{g}` does not accept [{}, {}]",
                            c.text(&self.tys),
                            m.text(&self.tys)
                        ),
                    ),
                }
            }
            (Prelude::Error, [m]) => {
                self.check_static(pos, m)?;
                match self.store.value(m) {
                    Value::Str(m) => fail(Code::S014, pos, format!("error: {}", str_text(m))),
                    m => fail(
                        Code::S010,
                        pos,
                        format!("`{g}` does not accept {}", m.text(&self.tys)),
                    ),
                }
            }
            (_, vs) => {
                let texts: Vec<String> = vs.iter().map(|v| self.text(self.store.seen(v))).collect();
                fail(
                    Code::S010,
                    pos,
                    format!("`{g}` does not accept [{}]", texts.join(", ")),
                )
            }
        }
    }
}

/// The `S010` text "Width of a value that is no integer" of design section 6.2 for the builtin
/// `u` or `s` and the value `a` of its receiver (Lean `widthText`).
fn width_text(builtin: Prelude, a: &str) -> String {
    let g = if builtin == Prelude::S { "s" } else { "u" };
    format!(
        "`{g}` gives a width only to a static integer, not to {a}; change the width of a finite \
         value with `resize`"
    )
}
