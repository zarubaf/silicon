// SPDX-License-Identifier: Apache-2.0
//! The statements of a module body (Lean `hwStmt`): `reg`, `wire`, `mem`, `instance`, and `:=`,
//! with the checks that a statement in a `fn` runs before it.

use super::bind::Target;
use super::design::{ChildDecl, ContractDecl, Mem, RegDecl, WireDecl};
use super::entry_text;
use crate::Code;
use crate::agg::Agg;
use crate::eval::typed::Whole;
use crate::eval::{Evaluator, Mode, Out, Res, Slot, fail, need};
use crate::hw::{Handle, Kind, Op, Seen, Val};
use crate::names::{Role, Step, Sym};
use crate::types::{Ty, TyId};
use crate::value::Value;
use parse::ast::{ContractKind, DomainBinding, Expr, Ident, Item, PortForm, Pos, Stmt, TypeExpr};
use resolve::Target as Ref;
use std::collections::{BTreeMap, BTreeSet};

/// The keyword of a contract clause in diagnostics.
fn contract_keyword(kind: ContractKind) -> &'static str {
    match kind {
        ContractKind::Requires => "requires",
        ContractKind::Ensures => "ensures",
        ContractKind::Invariant => "invariant",
    }
}

/// The keyword of a declaration or a `:=` statement in the text "Hardware in an extern module".
fn extern_keyword(s: &Stmt) -> &'static str {
    match s {
        Stmt::Input { .. } => "input",
        Stmt::Output { .. } => "output",
        Stmt::Reg { .. } => "reg",
        Stmt::Wire { .. } => "wire",
        Stmt::Mem { .. } => "mem",
        Stmt::Inst { .. } => "instance",
        Stmt::Contract { kind, .. } => contract_keyword(*kind),
        _ => "`:=`",
    }
}

/// The `S011` text "Hardware in an extern module": the body of the extern module `m` reaches the
/// statement of the keyword `s` in the helper `h`.
fn extern_hardware_text(m: &str, s: &str, h: &str) -> String {
    format!(
        "the extern module `{m}` makes no hardware, but its body reaches this {s} in `{h}`; \
         declare only ports and static values in an extern module"
    )
}

/// The annotation `in d` of a declaration with the kind of the declaration in a message, and
/// whether the declaration needs a domain (section 5.6). A port, a register, and a memory need
/// one. A wire does not.
#[derive(Clone, Copy)]
pub(in crate::eval) struct Ann<'a> {
    pub(in crate::eval) name: Option<&'a Ident>,
    pub(in crate::eval) kind: &'static str,
    pub(in crate::eval) need: bool,
}

impl<'a> Ann<'a> {
    /// The annotation of a port: `input` or `output`, with the need of a domain.
    pub(in crate::eval) fn port(input: bool, name: Option<&'a Ident>) -> Ann<'a> {
        Ann {
            name,
            kind: if input { "input" } else { "output" },
            need: true,
        }
    }
}

/// The `S024` text "Declaration without a domain": the module `m` has `n` domains, and the
/// declaration of the kind `k` with the name `x` has no annotation.
fn no_domain_text(m: &str, n: usize, k: &str, x: &str) -> String {
    format!(
        "the module `{m}` has {n} domains and no default, so the {k} `{x}` needs a domain; add \
         `in d` with a domain `d` of the `domains` clause"
    )
}

/// The place `{s}` of "Not a domain" for the name of an annotation.
const IN_PLACE: &str = "`in`";

/// The `S024` text "Not a domain" for the place `s` and the value `a`.
fn not_domain_text(s: &str, a: &str) -> String {
    format!(
        "{s} takes a domain, not {a}; name a domain of the `domains` clause, or a local that \
         holds one"
    )
}

/// The `S024` text "Missing domain map entry": the formal `f` of the child `c` gets no domain of
/// the parent.
fn missing_map_text(f: &str, c: &str) -> String {
    format!(
        "the domain `{f}` of `{c}` gets no domain of this module; add `{f} = d` to `with {{ ... \
         }}`, with a domain `d` of this module"
    )
}

/// The `S024` text "Unknown domain of the child": the child `c` has no formal `f`.
fn unknown_child_domain_text(c: &str, f: &str) -> String {
    format!(
        "the module `{c}` has no domain `{f}`; map only the domains of the `domains` clause of \
         `{c}`"
    )
}

/// The `S024` text "Domain mapped twice", for the formal `f` of the child `c`.
fn mapped_twice_text(f: &str, c: &str) -> String {
    format!("the map gives the domain `{f}` of `{c}` twice; give each domain of `{c}` one entry")
}

/// The place `{s}` of "Not a domain" for the right side of the map entry of the formal `f`.
fn map_place(f: &str) -> String {
    format!("the map entry of `{f}`")
}

/// The place `{s}` of "Not a domain" for the argument of `reset`.
const RESET_PLACE: &str = "`reset`";

/// The `S007` text "Arity of `reset`" (section 6.2): the call has `n` arguments. Pass 4 gives it
/// first, so the evaluator meets it only as a defect.
fn reset_count_text(n: usize) -> String {
    format!(
        "`reset` takes one domain or none, but the call has {n} arguments; write `reset(d)` or \
         `reset()`"
    )
}

/// The `S011` text "Reset in the static mode" (section 6.2): `z` makes no hardware.
fn reset_static_text(z: &str) -> String {
    format!(
        "{z} makes no hardware, so it cannot call `reset`; call `reset` in a `fn` or a module body"
    )
}

/// The `S024` text "Reset without a default domain" (section 6.2), for an owner with `n`
/// domains.
fn reset_default_text(n: usize) -> String {
    format!(
        "`reset()` reads the reset of the default domain, but this module has {n} domains; write \
         `reset(d)` with a domain `d`"
    )
}

impl Evaluator<'_> {
    /// `reset` at `pos` with the results `vs` of its arguments, after its node and its name
    /// (section 5.6, Lean `resetOf`). The argument at `at_arg` evaluated in the `raw` context.
    /// Its copy charges 1, and a value that is not a domain is `S024` "Not a domain" at the
    /// argument. In the static mode, the call is `S011`, also without an argument. Without an
    /// argument, the domain is the default domain of the owner, else `S024`. The result is a
    /// hardware `Bool` that refers to the reset input `d$0rst` of the domain `d`.
    pub(in crate::eval) fn reset_call(
        &mut self,
        pos: Pos,
        at_arg: Option<Pos>,
        vs: &[Out],
    ) -> Res<Option<Out>> {
        let given = match (at_arg, vs) {
            (Some(q), [v]) => {
                self.charge(pos, 1)?;
                match self.store.seen(v) {
                    Seen::Handle(Handle::Domain(id)) => Some(self.sym(*id)),
                    s => {
                        let a = self.about(s);
                        return fail(Code::S024, q, not_domain_text(RESET_PLACE, &a));
                    }
                }
            }
            (_, []) => None,
            _ => return fail(Code::S007, pos, reset_count_text(vs.len())),
        };
        if let Some(z) = self.reset_mode() {
            return fail(Code::S011, pos, reset_static_text(&z));
        }
        let Some(d) = given.or_else(|| self.elab.work.only_domain()) else {
            let n = self.elab.work.domain_count();
            return fail(Code::S024, pos, reset_default_text(n));
        };
        let outer = self.paths.child(None, d);
        let path = self.paths.push(outer, Step::Role(Role::Rst));
        let h = self.graph.mk(pos, Ty::Bool, Op::Ref(path), Vec::new());
        Ok(Some(Out::Named(Val::Hw(h))))
    }

    /// The static mode `{z}` of "Reset in the static mode" (section 6.2, Lean `resetMode`): the
    /// outermost `comptime fn` of the call chain, the extern module, or the `eval` command.
    /// Without the mode, none.
    fn reset_mode(&self) -> Option<String> {
        match self.mode {
            Some(Mode::Static(m)) => Some(format!("the `comptime fn` `{}`", self.item_name(m))),
            Some(Mode::Ext(m)) => Some(format!("the extern module `{}`", self.item_name(m))),
            Some(Mode::Eval) => Some("the eval command".to_owned()),
            None => None,
        }
    }

    /// The declared domain of a declaration at `pos` with the annotation `ann` and the name `x`
    /// (section 5.6, annotation order). The name of an annotation charges as an expression node,
    /// and its value is a domain, else `S024` "Not a domain" at the name. Without an annotation,
    /// the default domain is the index 0 of a table of one formal. With two or more formals, a
    /// declaration that needs a domain is `S024` "Declaration without a domain" at `pos`.
    pub(in crate::eval) fn decl_domain(
        &mut self,
        pos: Pos,
        ann: Ann<'_>,
        x: (Sym, Option<u32>),
    ) -> Res<Option<usize>> {
        if let Some(d) = ann.name {
            return self.domain_value(d, IN_PLACE).map(Some);
        }
        let n = self.elab.work.domain_count();
        if n == 1 {
            return Ok(Some(0));
        }
        if ann.need && n >= 2 {
            let m = self.item_name(self.elab.work.owner());
            let x = entry_text(self.name_text(x.0), x.1);
            return fail(Code::S024, pos, no_domain_text(m, n, ann.kind, &x));
        }
        Ok(None)
    }

    /// The domain of the name `d` at the place `s` (Lean `Elab.annotated` and `Elab.mapped`).
    /// The name charges as an expression node, and its value is a domain of the owner, else
    /// `S024` "Not a domain" at the name.
    fn domain_value(&mut self, d: &Ident, s: &str) -> Res<usize> {
        let e = Expr::Name {
            pos: d.pos,
            id: d.id,
            name: d.name.clone(),
        };
        let out = self.eval(&e)?;
        let out = need(&e, out)?;
        let domain = if let Seen::Handle(Handle::Domain(id)) = self.store.seen(&out) {
            self.elab.work.formal(self.sym(*id))
        } else {
            None
        };
        if let Some(j) = domain {
            return Ok(j);
        }
        let a = self.about(self.store.seen(&out));
        fail(Code::S024, d.pos, not_domain_text(s, &a))
    }

    /// The domain map of an `instance` at `pos` of the child `c` with the formals `formals`
    /// (section 6.2, domain map order; Lean `domainMap`). The result is the parent domain of
    /// each formal, in clause order. Without a `with` clause, a child with one formal takes the
    /// default domain of a parent with one domain. A written map gives no default. Each entry in
    /// source order checks its formal: a formal of the child, else "Unknown domain of the
    /// child", and new in the map, else "Domain mapped twice". Then its name charges as an
    /// expression node, and its value is a domain. Then each formal needs an entry.
    fn domain_map(
        &mut self,
        pos: Pos,
        c: &str,
        formals: &[&str],
        map: Option<&[DomainBinding]>,
    ) -> Res<Vec<usize>> {
        let Some(entries) = map else {
            return match formals {
                [] => Ok(Vec::new()),
                [_] if self.elab.work.domain_count() == 1 => Ok(vec![0]),
                [f, ..] => fail(Code::S024, pos, missing_map_text(f, c)),
            };
        };
        let known: BTreeSet<&str> = formals.iter().copied().collect();
        let mut got: BTreeMap<&str, usize> = BTreeMap::new();
        for b in entries {
            let f = b.formal.name.as_str();
            if !known.contains(f) {
                return fail(Code::S024, b.formal.pos, unknown_child_domain_text(c, f));
            }
            if got.contains_key(f) {
                return fail(Code::S024, b.formal.pos, mapped_twice_text(f, c));
            }
            let j = self.domain_value(&b.actual, &map_place(f))?;
            got.insert(f, j);
        }
        formals
            .iter()
            .map(|f| match got.get(f) {
                Some(&j) => Ok(j),
                None => fail(Code::S024, pos, missing_map_text(f, c)),
            })
            .collect()
    }

    /// The two checks of a declaration or a `:=` statement before its module steps, with no
    /// charge (section 6.2). Under a guard it is `S016`, and the text names the function of the
    /// outermost call under the guard. In the static mode it is `S011`. A module body has
    /// neither.
    pub(in crate::eval) fn hardware_checks(&self, pos: Pos, s: &Stmt) -> Res<()> {
        let here = self.item_name(self.item);
        if let Some(guard) = self.guard {
            let callee = self.item_name(guard.callee.unwrap_or(self.item));
            return fail(Code::S016, pos, guard.effect(callee));
        }
        let kind = match s {
            Stmt::Reg { .. } => "register",
            Stmt::Wire { .. } => "wire",
            Stmt::Mem { .. } => "memory",
            Stmt::Inst { .. } => "instance",
            Stmt::Input { .. } => "input",
            Stmt::Output { .. } => "output",
            Stmt::Contract { kind, .. } => contract_keyword(*kind),
            _ => "`:=`",
        };
        match self.mode {
            Some(Mode::Static(m)) => fail(
                Code::S011,
                pos,
                format!(
                    "the `comptime fn` `{}` makes no hardware, but its call reaches this {kind} \
                     in `{here}`; call `{here}` from a `fn` or a module body",
                    self.item_name(m)
                ),
            ),
            Some(Mode::Eval) => fail(
                Code::S011,
                pos,
                format!(
                    "the `eval` command makes no hardware, but its expression reaches this \
                     {kind} in `{here}`; evaluate an expression that makes no hardware, or \
                     elaborate a module that calls `{here}`"
                ),
            ),
            // The body of the extern declares its own ports, so only a helper makes hardware.
            Some(Mode::Ext(m)) if m != self.item => fail(
                Code::S011,
                pos,
                extern_hardware_text(self.item_name(m), extern_keyword(s), here),
            ),
            Some(Mode::Ext(_)) | None => Ok(()),
        }
    }

    /// A statement of a module body that makes hardware. Its statement charge is paid.
    pub(in crate::eval) fn module_stmt(&mut self, s: &Stmt) -> Res<()> {
        match s {
            Stmt::Input {
                pos,
                name,
                form,
                ty,
                domain,
            }
            | Stmt::Output {
                pos,
                name,
                form,
                ty,
                domain,
            } => {
                let input = matches!(s, Stmt::Input { .. });
                let ann = Ann::port(input, domain.as_ref());
                if let PortForm::Indexed(k) = form {
                    return self.entry_decl(*pos, input, name, k, ty, ann);
                }
                let tid = self.type_expr(ty)?;
                let t = self.data_type(*pos, tid)?;
                if matches!(form, PortForm::Scalar) && matches!(self.mode, Some(Mode::Ext(_))) {
                    self.extern_port(ty, name, tid)?;
                }
                let id = self.decl(name)?;
                let v = match form {
                    PortForm::Keyed(k) => self.keyed_port(*pos, input, id, (t, tid), k, ann)?,
                    _ => self.port(*pos, input, self.sym(id), (t, tid), None, ann)?,
                };
                self.bind(
                    id,
                    Slot {
                        ty: Some(tid),
                        mutable: false,
                        value: v,
                    },
                );
            }
            Stmt::Reg {
                pos,
                name,
                ty,
                domain,
                init,
            } => self.reg_stmt(*pos, name, ty, domain.as_ref(), init)?,
            Stmt::Mem {
                pos,
                name,
                word,
                depth,
                domain,
            } => self.mem_stmt(*pos, name, word, depth, domain.as_ref())?,
            Stmt::Wire {
                pos,
                name,
                ty,
                domain,
            } => self.wire_stmt(*pos, name, ty, domain.as_ref())?,
            Stmt::Connect { pos, target, value } => {
                let t = self.connect_target(target)?;
                let o = self.eval(value)?;
                let o = need(value, o)?;
                let ty = match &t {
                    Target::Own { ty, .. } => *ty,
                    Target::Child { port, .. } => port.ty,
                };
                let copies = o.is_ref();
                let v = self.typed_use(*pos, ty, copies, o, Whole)?;
                let v = self.sink_value(*pos, ty, v)?;
                self.bind_target(*pos, t, v);
            }
            Stmt::Inst {
                pos,
                name,
                module,
                args,
                map,
                ..
            } => self.inst_stmt(*pos, name, module, args, map.as_deref())?,
            Stmt::Contract { pos, kind, cond } => {
                let o = self.eval(cond)?;
                let o = need(cond, o)?;
                let bool_ty = self.tys.mk(Ty::Bool);
                let v = self.typed_use(*pos, bool_ty, o.is_ref(), o, Whole)?;
                let cond = self.sink_value(*pos, bool_ty, v)?;
                self.elab.work.add_contract(ContractDecl {
                    pos: *pos,
                    kind: *kind,
                    cond,
                });
            }
            _ => {}
        }
        Ok(())
    }

    /// The value of a `:=` binding of the type `t` at `pos`, after its typed use. A static
    /// scalar becomes a hardware constant. A static value of another type is empty or has only
    /// static leaves, so it stays static. A hardware value and a hardware aggregate stay.
    pub(super) fn sink_value(&mut self, pos: Pos, t: TyId, v: Val) -> Res<Agg> {
        match v {
            Val::Static(x) if matches!(self.tys.get(t), Ty::Bool | Ty::UInt(_) | Ty::SInt(_)) => {
                Ok(Agg::Hw(self.lit(pos, x)?))
            }
            Val::Static(x) => Ok(Agg::Static(x)),
            Val::Hw(h) => Ok(Agg::Hw(h)),
            Val::Agg(a) => Ok(*a),
            v @ (Val::Handle(_) | Val::Pending(..)) => fail(
                Code::S010,
                pos,
                format!("{} is not data", self.text(v.seen())),
            ),
        }
    }

    /// A `wire` statement. The wire keeps its declared domain for the tag check (section 7.5).
    fn wire_stmt(
        &mut self,
        pos: Pos,
        name: &Ident,
        ty: &TypeExpr,
        domain: Option<&Ident>,
    ) -> Res<()> {
        let tid = self.type_expr(ty)?;
        self.data_type(pos, tid)?;
        let id = self.decl(name)?;
        let ann = Ann {
            name: domain,
            kind: "wire",
            need: false,
        };
        let domain = self.decl_domain(pos, ann, (self.sym(id), None))?;
        let path = self.fresh(id);
        self.elab.work.add_wire(WireDecl { path, domain });
        let w = self.resource(Kind::Wire, path, tid, pos, (self.sym(id), None), None);
        self.bind(
            id,
            Slot {
                ty: Some(tid),
                mutable: false,
                value: w,
            },
        );
        Ok(())
    }

    /// A `reg` statement. A register in a combinational module is `S017` before its type.
    pub(super) fn reg_stmt(
        &mut self,
        pos: Pos,
        name: &Ident,
        ty: &TypeExpr,
        domain: Option<&Ident>,
        init: &Expr,
    ) -> Res<()> {
        if !self.elab.work.clocked() {
            return fail(
                Code::S017,
                pos,
                "a combinational module has no register; remove `domains()` from the module, or \
                 move the register to a clocked module"
                    .to_owned(),
            );
        }
        let tid = self.type_expr(ty)?;
        let ty = self.data_type(pos, tid)?;
        let id = self.decl(name)?;
        let ann = Ann {
            name: domain,
            kind: "register",
            need: true,
        };
        let domain = self
            .decl_domain(pos, ann, (self.sym(id), None))?
            .unwrap_or(0);
        let out = self.eval(init)?;
        let out = need(init, out)?;
        self.copy(pos, &out)?;
        let out = self.settle(pos, tid, out)?;
        let init = self.conform(pos, tid, out)?;
        let path = self.fresh(id);
        self.elab.work.add_reg(RegDecl {
            path,
            ty: ty.clone(),
            init,
            pos,
            domain,
        });
        let reg = self.resource(Kind::Reg, path, tid, pos, (self.sym(id), None), None);
        self.bind(
            id,
            Slot {
                ty: Some(tid),
                mutable: false,
                value: reg,
            },
        );
        Ok(())
    }

    /// A `mem` statement. Each error is at the statement: a combinational module (`S017`), the
    /// word type, then the depth. No `[T; N]` type is made, so the depth adds no metadata
    /// charge. The name binds a memory handle, which is never data.
    pub(super) fn mem_stmt(
        &mut self,
        pos: Pos,
        name: &Ident,
        word: &TypeExpr,
        depth: &Expr,
        domain: Option<&Ident>,
    ) -> Res<()> {
        if !self.elab.work.clocked() {
            return fail(
                Code::S017,
                pos,
                "a combinational module has no memory; remove `domains()` from the module, or \
                 move the memory to a clocked module"
                    .to_owned(),
            );
        }
        let tid = self.type_expr(word)?;
        self.mem_word(pos, tid)?;
        let out = self.structural(|ev| {
            let out = ev.eval(depth)?;
            need(depth, out)
        })?;
        let depth = self.mem_depth(pos, &out)?;
        let id = self.decl(name)?;
        let ann = Ann {
            name: domain,
            kind: "memory",
            need: true,
        };
        let domain = self
            .decl_domain(pos, ann, (self.sym(id), None))?
            .unwrap_or(0);
        let path = self.fresh(id);
        let sym = self.sym(id);
        let number = self.elab.work.add_mem(Mem {
            name: sym,
            path,
            word: tid,
            depth,
            pos,
            domain,
            read: None,
            write: None,
            read_at: None,
            write_at: None,
        });
        self.bind(
            id,
            Slot {
                ty: None,
                mutable: false,
                value: Val::Handle(Handle::Mem(number)),
            },
        );
        Ok(())
    }

    /// An `instance` statement.
    pub(super) fn inst_stmt(
        &mut self,
        pos: Pos,
        name: &Ident,
        module: &Ident,
        args: &[Expr],
        map: Option<&[DomainBinding]>,
    ) -> Res<()> {
        let i = match self.file.target(module.id) {
            Some(Ref::Decl(id)) => self.items.get(&id).copied(),
            _ => None,
        }
        .unwrap_or(usize::MAX);
        let args = self.arguments(pos, i, args)?;
        let Some(Item::Module {
            name: m, domains, ..
        }) = self.file.ast().get(i)
        else {
            return fail(Code::S010, pos, "an instance needs a module".to_owned());
        };
        let clocked = domains.as_ref().is_none_or(|d| !d.is_empty());
        if !self.elab.work.clocked() && clocked {
            return fail(
                Code::S017,
                pos,
                format!(
                    "a combinational module has no clocked child `{}`; remove `domains()` from \
                     the module, or move the instance to a clocked module",
                    m.name
                ),
            );
        }
        // A module without a `domains` clause has the one formal `clock`.
        let formals: Vec<&str> = match domains.as_deref() {
            None => vec!["clock"],
            Some(ds) => ds.iter().map(|d| d.name.as_str()).collect(),
        };
        let mapped = self.domain_map(pos, &m.name, &formals, map)?;
        // The converted arguments paid for their sizes, so the type adds no charge.
        let values: Vec<Value> = args.iter().map(|(_, v)| v.clone()).collect();
        let done = self.instantiate(pos, i, args)?;
        let ty = self
            .tys
            .instance(i, &package::mark(m.pos.file, &m.name), values);
        let id = self.decl(name)?;
        let path = self.fresh(id);
        let k = self.elab.work.add_child(ChildDecl {
            path,
            inst: done,
            pos,
            name: name.name.clone(),
            domains: mapped,
        });
        self.bind(
            id,
            Slot {
                ty: None,
                mutable: false,
                value: Val::Handle(Handle::Inst {
                    id: k,
                    path,
                    inst: done,
                    ty,
                }),
            },
        );
        Ok(())
    }

    /// The target of a `:=` binding: a register, a wire, an own output, or a child input. A handle
    /// alias and the steps of `target_part` can select it. Each other part is `S017` at the start
    /// of the target. `S018` counts the target by its resource.
    pub(super) fn connect_target(&mut self, e: &Expr) -> Res<Target> {
        let part = self.target_part(e)?;
        match self.store.seen(&part) {
            Seen::Handle(Handle::Res { kind, id, ty, path }) => Ok(Target::Own {
                kind: *kind,
                id: *id,
                ty: *ty,
                path: *path,
            }),
            Seen::Handle(Handle::Input { inst, path, port }) => Ok(Target::Child {
                inst: *inst,
                path: *path,
                port: port.clone(),
            }),
            seen => fail(Code::S017, e.pos(), Self::kind_text(&self.about(seen))),
        }
    }

    /// A port, a register, and a wire have a hardware data type (section 5.1), also an
    /// aggregate and an empty one. The metadata tells, so a function type at any depth is
    /// `S010` with no walk.
    pub(super) fn data_type(&self, pos: Pos, t: TyId) -> Res<Ty> {
        self.not_handle(pos, t)?;
        if self.tys.meta(t).data {
            Ok(self.tys.get(t).clone())
        } else {
            fail(
                Code::S010,
                pos,
                format!(
                    "a port, a register, and a wire need a hardware data type, not `{}`; use a \
                     fixed-width type, for example `UInt[8]`",
                    self.tys.text(t)
                ),
            )
        }
    }
}
