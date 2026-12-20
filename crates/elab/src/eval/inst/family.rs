// SPDX-License-Identifier: Apache-2.0
//! The port families of design section 5.6, as Lean `Elab.entry`, `Eval.entryDecl`,
//! `Eval.familySel`, `Eval.childSel`, `Eval.familyTarget`, and `Elab.childTarget` define them.
//!
//! A family `req` holds one port for each key. An entry `input req[k]: T;` is one whole port with
//! the core name `req$<k>f`. It goes into the table `Work::entries` by the symbol of its public
//! name and its key, and no frame slot holds it. A key is a `u32` (section 5.4), so each compare, sort, and
//! name of a key takes constant work. The text of an error renders when the error is made.
//!
//! The order of the checks follows section 6.2. A declaration charges its statement, evaluates
//! its key in a structural context, takes the typed use of the key at `Nat` (`family_key`), takes
//! its type and its data type, and then checks that the key is new. A selection charges its index
//! node and its name node, evaluates its key, takes the checks of a key, and then looks up the
//! entry. A selection refers to the port: it charges no size and copies nothing.

use super::public::Public;
use super::public::{directions, scalar_family};
use super::stmt::Ann;
use super::{PortDecl, entry_text};
use crate::Code;
use crate::agg::{Agg, Base};
use crate::eval::field::InstInfo;
use crate::eval::place::Sel;
use crate::eval::{Evaluator, GuardKind, Names, Out, Res, fail, need};
use crate::hw::{Handle, Port, Seen, Val};
use crate::int::Int;
use crate::names::{PathId, Step, Sym};
use crate::ops::{int_text, str_text};
use crate::types::{Ty, TyId};
use crate::value::Value;
use parse::ast::{Expr, Ident, NodeId, Pos, TypeExpr};
use resolve::{DeclId, Target};

/// The `S010` error "Family as a value" of section 6.2 at `pos`, for the family `x`.
pub(in crate::eval) fn family_value<T>(pos: Pos, x: &str) -> Res<T> {
    fail(
        Code::S010,
        pos,
        format!("`{x}` is a port family, not a value; select one port with `{x}[k]`"),
    )
}

/// The `S013` error "Child family key" of section 6.2 at `pos`, for the key `k` of the family `x`
/// of a child of the instance type `m`.
pub(in crate::eval) fn child_key<T>(pos: Pos, m: &str, x: &str, k: u32) -> Res<T> {
    fail(
        Code::S013,
        pos,
        format!(
            "the child `{m}` has no entry `{}[{k}]`; select a key that `{m}` declares",
            str_text(x)
        ),
    )
}

/// The `S010` "No public port" of section 6.2 at `pos`, for the key `key` of a child of the
/// instance type `child`. The key has the limit of a string in a message (section 5.5).
pub(in crate::eval) fn no_port<T>(pos: Pos, child: &str, key: &str) -> Res<T> {
    let key = str_text(key);
    let err = fail(
        Code::S010,
        pos,
        format!("`{child}` has no public port `{key}`; select a port that `{child}` declares"),
    );
    #[cfg(test)]
    if let Err(crate::eval::Stop::Error(e)) = &err {
        crate::counters::add(crate::counters::Count::TextBytes, e.message.len() as u64);
    }
    err
}

/// A static family key as the typed use at `Nat` sees it: a key, a number out of range with its
/// text, or a value of another type with its description.
pub(in crate::eval) enum FamKey {
    Key(u32),
    Range(String),
    Other(String),
}

impl FamKey {
    /// The key that the integer `i` stands for. It reads the bit length only, and it renders the
    /// integer only when it is out of range.
    pub(in crate::eval) fn of_int(i: &Int) -> FamKey {
        match i.to_u64().and_then(|k| u32::try_from(k).ok()) {
            Some(k) => FamKey::Key(k),
            None => FamKey::Range(int_text(i)),
        }
    }

    /// The key, or the error at `pos`. A key below 0 or of 2^32 or more is `S012` "Family key
    /// range", and a key of another type is `S010` "Family key type". A static `UInt` is such a
    /// type.
    pub(in crate::eval) fn key(&self, pos: Pos) -> Res<u32> {
        match self {
            FamKey::Key(k) => Ok(*k),
            FamKey::Range(i) => fail(
                Code::S012,
                pos,
                format!("a family key is 0 to 4294967295, not {i}; use a key in this range"),
            ),
            FamKey::Other(a) => fail(
                Code::S010,
                pos,
                format!(
                    "a family key is a static `Nat`, not {a}; compute the key from static \
                     integers, for example a loop value"
                ),
            ),
        }
    }
}

impl Evaluator<'_> {
    /// The binder of the family that the name node `node` targets, if it names a family.
    pub(in crate::eval) fn family_of(&self, node: NodeId) -> Option<DeclId> {
        match self.target(node) {
            Some(Target::Decl(id))
                if matches!(self.decl_ref(id).kind, resolve::Kind::Family { .. }) =>
            {
                Some(id)
            }
            _ => None,
        }
    }

    /// The symbol of the field name `f`, if the file scope has one.
    pub(in crate::eval) fn port_sym(&self, f: &Ident) -> Option<Sym> {
        match self.names {
            Names::Top => None,
            Names::File => self.syms.fields.get(&f.id).copied(),
        }
    }

    /// The scalar port with the symbol `y` and the name `name` at `pos` of the done instantiation
    /// `inst` of the instance type `ty`. A family of the child without a key is `S010` "Family
    /// as a value", and a name that the child does not declare is "No public port" (section
    /// 5.6). The base `base` of an `@field` is part of the name of the family in the text.
    pub(in crate::eval) fn port_named(
        &self,
        pos: Pos,
        (inst, ty): (usize, TyId),
        (y, name): (Option<Sym>, &str),
        base: Option<&Expr>,
    ) -> Res<Port> {
        if let Some(port) = y.and_then(|sym| self.elab.port(inst, (sym, None))) {
            return Ok(port);
        }
        if y.is_some_and(|sym| self.has_family(inst, sym)) {
            return match base {
                Some(base) => family_value(pos, &Self::family_name(base, name)),
                None => family_value(pos, name),
            };
        }
        no_port(pos, &self.tys.text(ty), name)
    }

    /// Whether the done instantiation `inst` has a port family with the symbol `sym`.
    pub(in crate::eval) fn has_family(&self, inst: usize, sym: Sym) -> bool {
        self.elab.interface(inst).is_some_and(|i| {
            i.declares_family(sym)
                || self
                    .syms
                    .families
                    .get(i.item)
                    .is_some_and(|m| m.contains_key(&sym))
        })
    }

    /// The symbol of the family of a child that the field `f` of the base `b` names, when `b` is
    /// an `Instance` handle whose module has that family (Lean `childFamily`).
    pub(in crate::eval) fn child_family(&self, b: &Out, f: &Ident) -> Option<Sym> {
        let Seen::Handle(Handle::Inst { inst, .. }) = self.store.seen(b) else {
            return None;
        };
        self.port_sym(f).filter(|s| self.has_family(*inst, *s))
    }

    /// The text of the port `port` in a message: its public name, or the entry `x[k]`, with the
    /// limit of a string (section 5.5).
    pub(in crate::eval) fn port_text(&self, port: &Port) -> String {
        let name = self.syms.texts.get(port.sym).map_or("", String::as_str);
        str_text(&entry_text(name, port.key))
    }

    /// The family key that the static value `v` stands for. The text of an error renders here,
    /// when the key is out of range or of another type, so a key in range makes no text.
    pub(in crate::eval) fn fam_key(&self, v: &Value) -> FamKey {
        match v {
            Value::Int(i) => FamKey::of_int(i),
            v => FamKey::Other(self.about(Seen::Static(v))),
        }
    }

    /// The typed use of the static family key `v` at `Nat`, at the key `pos` (section 5.6).
    fn family_key(&self, pos: Pos, v: &Value) -> Res<u32> {
        self.fam_key(v).key(pos)
    }

    /// The key `o` at `kp` of a selection of the family `x` with its name at `np` (section 6.2).
    /// A hardware key is `S010` "Family as a value" at the name. A handle is no static value
    /// (`S011`). Then the key gets its typed use (`family_key`).
    pub(in crate::eval) fn selection_key(&self, np: Pos, kp: Pos, x: &str, o: &Out) -> Res<u32> {
        let hardware = match self.store.seen(o) {
            Seen::Hw(_) => true,
            Seen::Agg(a) => !a.stored_ty().is_some_and(TyId::holds_handles),
            _ => false,
        };
        if hardware {
            return family_value(np, x);
        }
        self.check_static(kp, o)?;
        self.family_key(kp, self.store.value(o))
    }

    /// The `S010` "Port in a place" of section 6.2 at `pos`: a place cannot select the port `port`
    /// of the child of the `Instance` handle `info`. The fix follows the direction: an input takes a
    /// `:=` target, and the child drives an output, so the fix reads it as a value.
    pub(in crate::eval) fn port_in_place<T>(
        &self,
        pos: Pos,
        info: InstInfo,
        port: &Port,
    ) -> Res<T> {
        let (child, name) = (self.tys.text(info.ty), self.port_text(port));
        let fix = if port.input {
            format!("bind the input with a `:=` target, for example `u.{name} := e`")
        } else {
            format!(
                "the child drives the output, so read it as a value, for example `x = u.{name}`"
            )
        };
        fail(
            Code::S010,
            pos,
            format!("a place cannot select the port `{name}` of `{child}`; {fix}"),
        )
    }

    /// The field `f` at `fp` on the `Instance` handle `info` in a place, with the steps `rest` after
    /// it (Lean `placePort`). A place cannot hold a port, so the step is "Port in a place" after the
    /// look-up of the port. A field with an index after it charges the index node, then the field
    /// node (section 6.2, **Selection order**). A family of the child takes the index as its key
    /// in a structural context of the kind `Key`, and another field selects its port.
    pub(in crate::eval) fn place_port<T>(
        &mut self,
        info: InstInfo,
        (fp, f): (Pos, &Ident),
        rest: &[Sel<'_>],
    ) -> Res<T> {
        let port = if let Some(&Sel::Index(ip, args)) = rest.first() {
            self.charge(ip, 1)?;
            let [key] = args else {
                return fail(
                    Code::S010,
                    ip,
                    "an index of a value has one argument".to_owned(),
                );
            };
            self.charge(fp, 1)?;
            match self
                .port_sym(f)
                .filter(|sym| self.has_family(info.inst, *sym))
            {
                Some(sym) => {
                    let o = self.key_out(key)?;
                    let number = self.selection_key(fp, key.pos(), &f.name, &o)?;
                    match self.elab.port(info.inst, (sym, Some(number))) {
                        Some(port) => port,
                        None => {
                            return child_key(key.pos(), &self.tys.text(info.ty), &f.name, number);
                        }
                    }
                }
                None => self.port_find(fp, info, f)?,
            }
        } else {
            self.charge(fp, 1)?;
            self.port_find(fp, info, f)?
        };
        self.port_in_place(fp, info, &port)
    }

    /// The target that the port `port` of the child behind `info` gives in a `:=` target that starts
    /// at `start` (Lean `targetPort`): an input gives its handle, and an output is `S017` "Child
    /// output as a `:=` target" of section 6.2. An entry is named with its key, for example `req[3]`.
    pub(in crate::eval) fn target_port(&self, start: Pos, info: InstInfo, port: Port) -> Res<Out> {
        if port.input {
            return Ok(Out::Made(Val::Handle(Handle::Input {
                inst: info.id,
                path: info.path,
                port,
            })));
        }
        fail(
            Code::S017,
            start,
            format!(
                "`{}` is an output of the child, not a target; the child drives its outputs, so \
                 bind an input of the child",
                self.port_text(&port)
            ),
        )
    }

    /// The key expression `k` of a family, evaluated in its structural context.
    pub(in crate::eval) fn key_out(&mut self, k: &Expr) -> Res<Out> {
        self.guarded(GuardKind::Key, |ev| {
            let o = ev.eval(k)?;
            need(k, o)
        })
    }

    /// The declaration of the entry `key` of the family named by `name`, at `pos` (section 6.2,
    /// entry order). The statement charged 1. The key evaluates in a structural context and is
    /// static (`S011`), then it gets its typed use. The type gets the checks of a scalar port,
    /// and then the entry must be new (`S019`). The entry is one whole port with the core name
    /// `<x>$<k>f`. The field keeps its name apart from every other name (section 7.2), so it
    /// takes no version.
    pub(in crate::eval) fn entry_decl(
        &mut self,
        pos: Pos,
        input: bool,
        name: &Ident,
        key: &Expr,
        ty: &TypeExpr,
        ann: Ann<'_>,
    ) -> Res<()> {
        let o = self.key_out(key)?;
        self.check_static(key.pos(), &o)?;
        let k = self.family_key(key.pos(), self.store.value(&o))?;
        let tid = self.type_expr(ty)?;
        let t = self.data_type(pos, tid)?;
        let id = self.decl(name)?;
        let sym = self.sym(id);
        self.declare_entry(pos, input, (sym, k), (t, tid), None, ann)?;
        Ok(())
    }

    /// The entry `key` of the family with the public name `sym`, declared at `pos` (section 6.2,
    /// steps 7 and 8 of the entry order). The table of public names holds the name. A scalar port
    /// there is "Scalar port and port family". A family of the other direction is "Public family
    /// with two directions". A key that the family has already is "Family key twice". A new family
    /// enters the table. The entry is one whole port with the core name `<x>$<k>f`, and it goes
    /// into the table of entries by its public identity. An output with an `as` key has its
    /// `binder` for its `S018` text.
    pub(in crate::eval) fn declare_entry(
        &mut self,
        pos: Pos,
        input: bool,
        (sym, k): (Sym, u32),
        (t, tid): (Ty, TyId),
        binder: Option<Sym>,
        ann: Ann<'_>,
    ) -> Res<Val> {
        match self.public_of(sym) {
            Some((Public::Scalar, b, _)) => {
                return scalar_family(pos, self.name_text(sym), b);
            }
            Some((Public::Family(first), b, _)) if first != input => {
                return directions(pos, self.name_text(sym), b);
            }
            Some(_) => {}
            None => self.publish(sym, Public::Family(input), pos),
        }
        if let Some((_, first)) = self.elab.work.entry(sym, k) {
            let (line, col) = (first.line, first.col);
            let x = str_text(self.name_text(sym));
            return fail(
                Code::S019,
                pos,
                format!(
                    "the port `{x}[{k}]` is declared here and at {line}:{col}; declare each key \
                     of `{x}` once"
                ),
            );
        }
        let domain = self.decl_domain(pos, ann, (sym, Some(k)))?;
        self.elab.work.add_port(PortDecl {
            sym,
            key: Some(k),
            input,
            ty: t,
            tid,
            pos,
            domain,
        });
        let outer = self.paths.child(None, sym);
        let path = self.paths.push(outer, Step::Family(k));
        let v = self.port_value(pos, input, path, tid, (sym, Some(k)), binder)?;
        self.elab.work.add_entry(sym, k, v.clone(), pos);
        Ok(v)
    }

    /// The value of the entry `k` of the family `x` with the binder `id`, at the key `kp`. A key
    /// that the body did not declare before is `S013` "Undeclared family key".
    pub(in crate::eval) fn entry_val(&self, kp: Pos, x: &str, id: DeclId, k: u32) -> Res<Val> {
        match self.elab.work.entry(self.sym(id), k) {
            Some((v, _)) => Ok(v.clone()),
            None => fail(
                Code::S013,
                kp,
                format!(
                    "the port family `{x}` has no key {k} here; declare `{x}[{k}]` before this use"
                ),
            ),
        }
    }

    /// The selection of the entry `k` of the own family `x` with the binder `id`, at the index
    /// node `pos` and the key `kp`. An input entry reads as a port name does, and an output
    /// entry gives its handle. The result refers to the port, so it charges no size, and it has
    /// no local root.
    fn entry_at(
        &mut self,
        pos: Pos,
        key_pos: Pos,
        (name, family): (&str, DeclId),
        key: u32,
    ) -> Res<Out> {
        match self.entry_val(key_pos, name, family, key)? {
            Val::Agg(agg) => match *agg {
                Agg::Ref(base, ty) => {
                    let named = !self.tys.meta(ty).leaves.is_zero();
                    let value = self.read_ref(pos, base, ty)?;
                    Ok(if named {
                        Out::Named(value)
                    } else {
                        Out::Made(value)
                    })
                }
                other => Ok(Out::Named(Val::Agg(Box::new(other)))),
            },
            value => Ok(Out::Named(value)),
        }
    }

    /// The selection `req[k]` at the index node `pos`, when `base` names an own family (section
    /// 5.6): `None` for another base. The index node charged 1, and the name node charges 1. The
    /// key evaluates in a structural context, gets the checks of a selection key, and selects the
    /// entry. A selection with more or fewer than one key is `S010` before the name charges.
    pub(in crate::eval) fn family_selection(
        &mut self,
        pos: Pos,
        base: &Expr,
        args: &[Expr],
    ) -> Res<Option<Out>> {
        let Expr::Name {
            pos: name_pos,
            id,
            name,
        } = base
        else {
            return Ok(None);
        };
        let Some(family) = self.family_of(*id) else {
            return Ok(None);
        };
        let [key] = args else {
            return fail(
                Code::S010,
                pos,
                "an index of a value has one argument".to_owned(),
            );
        };
        self.charge(*name_pos, 1)?;
        let out = self.key_out(key)?;
        let number = self.selection_key(*name_pos, key.pos(), name, &out)?;
        self.entry_at(pos, key.pos(), (name, family), number)
            .map(Some)
    }

    /// The port `port` of the child number `id` with the path `path`, at `pos`: an input gives
    /// its handle, and an output refers to it, unless it has no hardware leaf and is a new static
    /// value. An output entry has the field `<k>f` (section 7.2).
    pub(in crate::eval) fn port_out(
        &mut self,
        pos: Pos,
        (id, path): (usize, PathId),
        port: Port,
    ) -> Res<Out> {
        if port.input {
            return Ok(Out::Named(Val::Handle(Handle::Input {
                inst: id,
                path,
                port,
            })));
        }
        let mut name = self.paths.child(None, port.sym);
        if let Some(key) = port.key {
            name = self.paths.push(name, Step::Family(key));
        }
        let value = self.read_ref(pos, Base::Out(path, name), port.ty)?;
        Ok(if matches!(value, Val::Static(_)) {
            Out::Made(value)
        } else {
            Out::Named(value)
        })
    }

    /// The selection `u.f[k]` at the index node `p` of the family `f` of the child behind the
    /// base `b`, with the field node at `q` (section 6.2). The index node and the field node
    /// charged 1, and `u` evaluated once. The base is an `Instance` handle whose module has the
    /// family with the symbol `sym` and the name `name` (`child_family`). The key evaluates in a structural context, gets the checks of
    /// a selection key with `S010` at `q`, and selects the entry of the child (`child_entry`).
    pub(in crate::eval) fn child_sel(
        &mut self,
        (p, q): (Pos, Pos),
        b: &Out,
        (sym, name): (Sym, &str),
        key: &Expr,
    ) -> Res<Out> {
        let Seen::Handle(Handle::Inst { id, path, inst, ty }) = self.store.seen(b) else {
            return family_value(q, name);
        };
        let (id, path, inst, ty) = (*id, *path, *inst, *ty);
        let out = self.key_out(key)?;
        let number = self.selection_key(q, key.pos(), name, &out)?;
        self.child_entry((p, key.pos()), (id, path), (inst, ty), (sym, name, number))
    }

    /// The entry `number` at `p` of the family with the symbol `sym` and the name `name` of the
    /// child number `id` with the path `path`, the instantiation `inst`, and the type `ty`. A key
    /// that the child did not declare is `S013` "Child family key" at the key `kp`.
    pub(in crate::eval) fn child_entry(
        &mut self,
        (p, kp): (Pos, Pos),
        (id, path): (usize, PathId),
        (inst, ty): (usize, TyId),
        (sym, name, number): (Sym, &str, u32),
    ) -> Res<Out> {
        match self.elab.port(inst, (sym, Some(number))) {
            Some(port) => self.port_out(p, (id, path), port),
            None => child_key(kp, &self.tys.text(ty), name, number),
        }
    }
}
