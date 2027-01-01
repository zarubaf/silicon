// SPDX-License-Identifier: Apache-2.0
//! One walk over the resolved AST in source order. It recurses over blocks and expressions,
//! so it runs on the front-end thread.

use crate::{Code, Error};
use parse::ast::{
    Arm, Builtin, BuiltinArgs, Expr, FnParam, Ident, Item, Member, NodeId, Param, ParamMode,
    Pattern, PortForm, Pos, RecordEntry, Stmt, TypeExpr,
};
use resolve::{DeclId, Form, Kind, Prelude, Resolved, ResolvedExpr, Target};
use std::collections::{BTreeMap, BTreeSet};

/// The item whose body is open, for `S006`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    Module,
    Fn,
    ComptimeFn,
    Extern,
}

/// The signature of an item that a call, an instance, or a type name needs.
enum Sig {
    /// A function: its `comptime` mark and the mode of each parameter. Each parameter of a
    /// `comptime fn` is static.
    Fn {
        comptime: bool,
        modes: Vec<ParamMode>,
    },
    /// A module: its number of parameters.
    Module(usize),
    /// A struct: its number of parameters and its number of fields.
    Struct { params: usize, fields: usize },
    /// A `type` item. Only elaboration knows its type.
    Alias,
    /// An `enum` item: a complete type.
    Enum,
}

/// The rule of a constructor call `T(...)`.
#[derive(Clone, Copy)]
enum Ctor {
    /// A prelude type or an array type: no argument, or one static argument.
    Convert,
    /// A struct: no argument, or one argument for each field.
    Record(usize),
    /// A `type` item: elaboration checks the call.
    Unknown,
}

/// A type in an expression or a type name: its text for a message, the number of index
/// arguments it misses, and its constructor rule.
struct Head {
    text: String,
    missing: usize,
    ctor: Ctor,
    /// The end of the text of its `S007`: the signature of a handle type family.
    fix: String,
    /// True for `Instance`, which also misses one argument for each parameter of its module.
    inst: bool,
}

impl Head {
    /// The head of a type that an index or an array type makes: a complete type.
    fn complete(ctor: Ctor) -> Head {
        Head {
            text: "a complete type".to_owned(),
            missing: 0,
            ctor,
            fix: String::new(),
            inst: false,
        }
    }
}

/// Which parameters of a callee are static positions.
#[derive(Clone, Copy)]
enum Statics {
    /// A function: every parameter of a `comptime fn`, else each `comptime` parameter.
    Params { comptime: bool },
    /// Every argument: `static_assert` and `error` take messages.
    All,
}

/// A function that a call names: the modes of its parameters, its static positions, and its
/// short form (ADR 0043), if it has one, with the mark that the call selects it. A constructor
/// `T(n)` has no modes, and its argument is static.
#[derive(Clone, Copy)]
struct Callee<'a> {
    modes: &'a [ParamMode],
    statics: Statics,
    form: Option<(&'a Form, bool)>,
}

impl<'a> Callee<'a> {
    /// The parameter of the argument `k` in the form that the call selects, if there is one.
    fn param(&self, k: usize) -> Option<usize> {
        match self.form {
            Some((f, true)) => f.kept().get(k).copied(),
            _ => Some(k),
        }
    }

    /// The mode of the parameter of the argument `k`, if the argument has a parameter.
    fn param_mode(&self, k: usize) -> Option<ParamMode> {
        self.param(k).and_then(|j| self.modes.get(j)).copied()
    }

    fn is_static(&self, k: usize) -> bool {
        match self.statics {
            Statics::Params { comptime } => {
                comptime || self.param_mode(k) == Some(ParamMode::Comptime)
            }
            Statics::All => true,
        }
    }

    /// The mode of the parameter of the argument `k`.
    fn mode(&self, k: usize) -> ParamMode {
        self.param_mode(k).unwrap_or(ParamMode::None)
    }

    /// The callee in the form that `got` arguments select (Lean `Callee.select`). The short form
    /// has the parameters that are not inferable, in their order. Each other number keeps the
    /// full form.
    fn select(self, got: usize) -> Callee<'a> {
        Callee {
            form: self.form.map(|(f, _)| (f, f.short(got))),
            ..self
        }
    }

    /// The place of the parameter `b` in the form that `got` arguments select.
    fn at(&self, got: usize, b: usize) -> usize {
        match self.form {
            Some((f, _)) if f.short(got) => f.at(b),
            _ => b,
        }
    }
}

fn prelude_statics(p: Prelude) -> Statics {
    match p {
        Prelude::StaticAssert | Prelude::Error => Statics::All,
        _ => Statics::Params { comptime: false },
    }
}

/// Whether a call or a static position makes an expression static: the context, or the callee.
fn static_at(is_static: bool, callee: Option<&Callee<'_>>, k: usize) -> bool {
    is_static || callee.is_some_and(|c| c.is_static(k))
}

/// Whether operand `k` of a builtin is a static position. The operand of `@TypeOf` and of `@ports`
/// is none, also in a static position, so it can name a resource. The argument of `@typeInfo` and of
/// `@Struct` is none either (ADR 0031), so a register there gets the `S010` of pass 5. The base of `@field` takes
/// the context of the builtin. The key of `@field` is always a static position (design section 9.2).
fn builtin_operand_is_static(builtin: Builtin, k: usize, is_static: bool) -> bool {
    match builtin {
        Builtin::TypeOf | Builtin::TypeInfo | Builtin::Struct | Builtin::Ports => false,
        Builtin::Field => k == 1 || is_static,
    }
}

/// Whether the chain of indices `ty` starts at a builtin or a call in a type position.
fn complete_root(ty: &TypeExpr) -> bool {
    let mut cur = ty;
    while let TypeExpr::Index { base, .. } = cur {
        cur = base;
    }
    matches!(cur, TypeExpr::Builtin { .. } | TypeExpr::Call { .. })
}

pub(crate) fn run(resolved: &Resolved) -> Vec<Error> {
    let sigs = sigs(resolved);
    let mut walker = Walker {
        resolved,
        expr: None,
        sigs: &sigs,
        errors: Vec::new(),
        seq: 0,
        mutable: BTreeSet::new(),
        pending: BTreeMap::new(),
        comptime: false,
        memory: None,
    };
    for (i, item) in resolved.ast().iter().enumerate() {
        // The prelude struct has no source position, so its errors would not rank by position.
        if !resolved.is_prelude_item(i) {
            walker.item(item);
        }
    }
    walker.finish()
}

/// Checks an expression in the file scope as a static position, as Lean `Check.checkExpr`
/// does.
pub(crate) fn run_expr(resolved: &Resolved, expr: &ResolvedExpr) -> Vec<Error> {
    let sigs = sigs(resolved);
    let mut walker = Walker {
        resolved,
        expr: Some(expr),
        sigs: &sigs,
        errors: Vec::new(),
        seq: 0,
        mutable: BTreeSet::new(),
        pending: BTreeMap::new(),
        comptime: false,
        memory: None,
    };
    walker.expr(true, expr.expr());
    walker.finish()
}

/// The signatures of the functions, the modules, the structs, and the aliases of the file.
fn sigs(resolved: &Resolved) -> BTreeMap<DeclId, Sig> {
    let mut sigs = BTreeMap::new();
    for item in resolved.ast() {
        let (name, sig) = match item {
            Item::Const { .. } | Item::Import { .. } | Item::Pub { .. } => continue,
            Item::Fn {
                comptime,
                name,
                params,
                ..
            } => (
                name,
                Sig::Fn {
                    comptime: *comptime,
                    modes: params.iter().map(|p| p.mode).collect(),
                },
            ),
            Item::Module { name, params, .. } => (name, Sig::Module(params.len())),
            Item::Struct {
                name,
                params,
                members,
                ..
            } => (
                name,
                Sig::Struct {
                    params: params.len(),
                    fields: members.iter().filter_map(Member::field).count(),
                },
            ),
            Item::Alias { name, .. } => (name, Sig::Alias),
            Item::Enum { name, .. } => (name, Sig::Enum),
        };
        if let Some(Target::Decl(id)) = resolved.target(name.id) {
            sigs.insert(id, sig);
        }
    }
    sigs
}

struct Walker<'a> {
    resolved: &'a Resolved,
    /// The expression of the command line, whose names have their own map of targets.
    expr: Option<&'a ResolvedExpr>,
    sigs: &'a BTreeMap<DeclId, Sig>,
    /// The errors with their order in the walk, which breaks a tie of positions.
    errors: Vec<(usize, Error)>,
    /// The next order number.
    seq: usize,
    /// The `let mut` locals and the `mut` formals: the mutable roots.
    mutable: BTreeSet<DeclId>,
    /// For each root, the number of open windows that hold it as pending. A `mut` actual reads
    /// and changes only the counter of its root, so it needs no scan of the open windows.
    pending: BTreeMap<DeclId, usize>,
    /// Whether the body of a `comptime fn` is open, for `S006` at a memory port call.
    comptime: bool,
    /// The memory whose index holds the current expression, for the `S005` text: its name, and
    /// the text of the index argument, which is the argument when that is a name.
    memory: Option<(String, String)>,
}

/// The `S005` texts of design section 6.2 for the name of a resource of the kind `what`.
/// `memory` is the memory whose index holds the name, if there is one, with the text of the
/// index argument.
fn resource_text(name: &str, what: &str, memory: Option<&(String, String)>) -> String {
    match memory {
        None => format!(
            "`{name}` is {what}; write a static value at a static position, for example a \
             literal, a `const`, or a `comptime` parameter"
        ),
        Some((m, i)) => format!(
            "`{name}` is {what}, but an index is a static position; `{m}` is a memory, not an \
             array: its one `read_port` call reads a word, `{m}.read_port({i}, true).data`, and \
             the word comes one cycle later"
        ),
    }
}

fn type_arity(p: Prelude) -> usize {
    match p {
        Prelude::UInt
        | Prelude::SInt
        | Prelude::List
        | Prelude::Reg
        | Prelude::Wire
        | Prelude::Input
        | Prelude::Instance => 1,
        Prelude::Mem => 2,
        _ => 0,
    }
}

/// The `S007` text "Arity of `reset`" (design section 6.2): the call has `n` arguments, a
/// receiver included.
fn reset_arity_text(n: usize) -> String {
    format!(
        "`reset` takes one domain or none, but the call has {n} arguments; write `reset(d)` or \
         `reset()`"
    )
}

/// The signature of a prelude type family, for the fix of its `S007` (design section 6.2).
fn signature(p: Prelude) -> Option<&'static str> {
    Some(match p {
        Prelude::UInt => "UInt[W]",
        Prelude::SInt => "SInt[W]",
        Prelude::List => "List[T]",
        Prelude::Reg => "Reg[T]",
        Prelude::Wire => "Wire[T]",
        Prelude::Input => "Input[T]",
        Prelude::Mem => "Mem[T, N]",
        Prelude::Instance => "Instance[M, args]",
        _ => return None,
    })
}

fn resource(kind: Kind) -> Option<&'static str> {
    match kind {
        Kind::Input | Kind::Output | Kind::Family { .. } => Some("a port"),
        Kind::Reg => Some("a register"),
        Kind::Wire => Some("a wire"),
        Kind::Mem => Some("a memory"),
        Kind::Instance => Some("an instance"),
        _ => None,
    }
}

impl<'a> Walker<'a> {
    /// What the name node with an id points to.
    fn target(&self, id: NodeId) -> Option<Target> {
        match self.expr {
            Some(expr) => expr.target(id),
            None => self.resolved.target(id),
        }
    }

    /// The declaration of an id: of the file, or of a binder of the expression.
    fn decl(&self, id: DeclId) -> &resolve::Decl {
        match self.expr {
            Some(expr) => expr.decl(self.resolved, id),
            None => self.resolved.decl(id),
        }
    }

    /// The parameter that the receiver of the method node with an id binds to.
    fn receiver_of(&self, id: NodeId) -> Option<usize> {
        match self.expr {
            Some(expr) => expr.receiver(id),
            None => self.resolved.receiver(id),
        }
    }

    /// The errors in position order.
    fn finish(mut self) -> Vec<Error> {
        // The sort is stable, so at one position the first error of the walk stays first.
        self.errors.sort_by_key(|(seq, e)| (e.pos, *seq));
        self.errors.into_iter().map(|(_, e)| e).collect()
    }

    fn tick(&mut self) -> usize {
        self.seq += 1;
        self.seq
    }

    fn report(&mut self, code: Code, pos: Pos, message: String) {
        let seq = self.tick();
        self.errors.push((seq, Error { code, pos, message }));
    }

    /// `S007` at `pos` if `what` has `got` arguments, not `want`. `fix` ends the text.
    fn arity(&mut self, pos: Pos, what: &str, want: usize, got: usize, fix: &str) {
        if want != got {
            self.report(
                Code::S007,
                pos,
                format!("{what} takes {want} argument(s), but it has {got}{fix}"),
            );
        }
    }

    /// `S007` at `pos` if the head with the index arguments `args` misses arguments. The module
    /// of `Instance` is its first argument, a module item after `resolve`.
    fn index_arity(&mut self, pos: Pos, head: &Head, args: &[Expr]) {
        let mut want = head.missing;
        if head.inst
            && let Some(Expr::Name { id, .. }) = args.first()
            && let Some(Target::Decl(id)) = self.target(*id)
            && let Some(Sig::Module(k)) = self.sigs.get(&id)
        {
            want += k;
        }
        self.arity(pos, &head.text, want, args.len(), &head.fix);
    }

    /// `S007` at `pos` if the callee with the name node `id` has `got` arguments, a receiver
    /// included, and neither the number of its parameters nor that of its short form. The prelude
    /// `reset` takes zero or one argument (design section 5.6), with the text "Arity of `reset`".
    fn callee_arity(&mut self, pos: Pos, id: NodeId, name: &str, callee: &Callee<'_>, got: usize) {
        if self.target(id) == Some(Target::Prelude(Prelude::Reset)) {
            if got > 1 {
                self.report(Code::S007, pos, reset_arity_text(got));
            }
            return;
        }
        let want = callee.modes.len();
        if let Some((f, _)) = callee.form {
            if got != want && !f.short(got) {
                self.report(Code::S007, pos, f.short_arity_text(name, got));
            }
        } else {
            let fix = self.read_fix(id);
            self.arity(pos, &format!("`{name}`"), want, got, fix);
        }
    }

    /// The fix of the `S007` text of the prelude `read`. Another callee has none.
    fn read_fix(&self, id: NodeId) -> &'static str {
        match self.target(id) {
            Some(Target::Prelude(Prelude::Read)) => "; write `read(h)` with one register or wire",
            _ => "",
        }
    }

    /// The head of a type name. A struct misses its parameters. A `type` item is a complete
    /// type. A local has no known head.
    fn head(&self, id: NodeId, name: &str) -> Option<Head> {
        let text = format!("`{name}`");
        match self.target(id)? {
            Target::Prelude(p) if p.is_type() => Some(Head {
                text,
                missing: type_arity(p),
                ctor: Ctor::Convert,
                fix: signature(p).map_or_else(String::new, |sig| format!("; write `{sig}`")),
                inst: p == Prelude::Instance,
            }),
            Target::Prelude(_) => None,
            Target::Decl(id) => match self.sigs.get(&id)? {
                Sig::Struct { params, fields } => Some(Head {
                    text,
                    missing: *params,
                    ctor: Ctor::Record(*fields),
                    fix: format!("; pass one argument for each `comptime` parameter of `{name}`"),
                    inst: false,
                }),
                Sig::Alias | Sig::Enum => Some(Head {
                    text,
                    missing: 0,
                    ctor: Ctor::Unknown,
                    fix: String::new(),
                    inst: false,
                }),
                Sig::Fn { .. } | Sig::Module(_) => None,
            },
        }
    }

    /// A name that is not a type. A resource or a port family in a static position is `S005`.
    fn resource_name(&mut self, is_static: bool, pos: Pos, id: NodeId, name: &str) {
        if let Some(Target::Decl(id)) = self.target(id)
            && is_static
            && let Some(what) = resource(self.decl(id).kind)
        {
            self.report(
                Code::S005,
                pos,
                resource_text(name, what, self.memory.as_ref()),
            );
        }
    }

    /// The name of the memory that the base of an index names.
    fn memory_base(&self, base: &Expr) -> Option<String> {
        let Expr::Name { id, name, .. } = base else {
            return None;
        };
        match self.target(*id) {
            Some(Target::Decl(d)) if self.decl(d).kind == Kind::Mem => Some(name.clone()),
            _ => None,
        }
    }

    /// The function that a name node points to: a `fn` item or a prelude function. Another
    /// name has no known parameters.
    fn callee(&self, id: NodeId) -> Option<Callee<'a>> {
        match self.target(id)? {
            Target::Decl(id) => match self.sigs.get(&id)? {
                Sig::Fn { comptime, modes } => Some(Callee {
                    modes,
                    statics: Statics::Params {
                        comptime: *comptime,
                    },
                    form: self.resolved.decl(id).form.as_ref().map(|f| (f, false)),
                }),
                _ => None,
            },
            Target::Prelude(p) if p.is_type() => None,
            Target::Prelude(p) => Some(Callee {
                modes: p.modes(),
                statics: prelude_statics(p),
                form: None,
            }),
        }
    }

    /// Checks the arity of a call at `pos` with `got` arguments. `head` is the type head of a
    /// type callee. The result is the callee.
    fn call(
        &mut self,
        pos: Pos,
        callee: &Expr,
        head: Option<&Head>,
        got: usize,
    ) -> Option<Callee<'a>> {
        if let Some(head) = head {
            return match head.ctor {
                Ctor::Convert => {
                    if got > 1 {
                        self.report(
                            Code::S007,
                            pos,
                            format!("a constructor takes 0 or 1 argument(s), but it has {got}"),
                        );
                    }
                    Some(Callee {
                        modes: &[],
                        statics: Statics::All,
                        form: None,
                    })
                }
                Ctor::Record(fields) => {
                    if got != 0 && got != fields {
                        self.report(
                            Code::S007,
                            pos,
                            format!(
                                "a struct constructor takes 0 or {fields} argument(s), but it has \
                                 {got}; pass one value for each field, or none for the zero"
                            ),
                        );
                    }
                    None
                }
                Ctor::Unknown => None,
            };
        }
        let Expr::Name { id, name, .. } = callee else {
            return None;
        };
        let callee = self.callee(*id)?;
        self.callee_arity(pos, *id, name, &callee, got);
        Some(callee.select(got))
    }

    /// Checks the receiver call `node` at `pos` to the function with the name node `id`,
    /// which has `got` explicit arguments. The receiver binds to the parameter that `resolve`
    /// recorded. The result is the callee and the index of that parameter, or `None` after an
    /// `S007`.
    fn receiver(
        &mut self,
        pos: Pos,
        node: NodeId,
        id: NodeId,
        name: &str,
        got: usize,
    ) -> Option<(Callee<'a>, usize)> {
        let callee = self.callee(id)?;
        let Some(bound) = self.receiver_of(node) else {
            self.report(
                Code::S007,
                pos,
                format!("`{name}` has no parameter without `comptime` for the receiver"),
            );
            return None;
        };
        self.callee_arity(pos, id, name, &callee, got + 1);
        Some((callee.select(got + 1), callee.at(got + 1, bound)))
    }

    /// The root of a place: the declaration of the name at its base.
    fn root(&self, expr: &Expr) -> Option<DeclId> {
        let mut cur = expr;
        loop {
            match cur {
                Expr::Name { id, .. } => {
                    return match self.target(*id)? {
                        Target::Decl(id) => Some(id),
                        Target::Prelude(_) => None,
                    };
                }
                Expr::Index { base, .. }
                | Expr::Select { base, .. }
                | Expr::Field { base, .. }
                | Expr::Range { base, .. } => {
                    cur = base;
                }
                Expr::Builtin {
                    args: BuiltinArgs::Field(base, _),
                    ..
                } => cur = base,
                _ => return None,
            }
        }
    }

    /// Makes the root pending for one more window.
    fn hold(&mut self, root: DeclId) {
        *self.pending.entry(root).or_insert(0) += 1;
    }

    /// Ends the windows of the roots.
    fn release(&mut self, roots: &[DeclId]) {
        for root in roots {
            if let Some(n) = self.pending.get_mut(root) {
                *n = n.saturating_sub(1);
            }
        }
    }

    /// The `mut` actual `x`, before its parts. It is `S008` if it is not a place with a
    /// mutable root, or if its root is pending. Then its root is pending. The result is the
    /// root, for `release`.
    fn mut_actual(&mut self, x: &Expr) -> Option<DeclId> {
        let Some(root) = self.root(x) else {
            self.report(Code::S008, x.pos(), "a `mut` actual is a place".to_owned());
            return None;
        };
        if !self.mutable.contains(&root) {
            self.report(
                Code::S008,
                x.pos(),
                "a `mut` actual has a `let mut` local or a `mut` formal as its root".to_owned(),
            );
            return None;
        }
        if self.pending.get(&root).copied().unwrap_or(0) > 0 {
            self.report(
                Code::S008,
                x.pos(),
                "the root of this `mut` actual is pending in its window".to_owned(),
            );
        }
        self.hold(root);
        Some(root)
    }

    /// The check of the actual `x` at the parameter `k` of the callee, before its parts. The
    /// result is the root that it makes pending.
    fn pre(&mut self, callee: Option<&Callee<'_>>, k: usize, x: &Expr) -> Option<DeclId> {
        if callee.is_some_and(|c| c.mode(k) == ParamMode::Mut) {
            self.mut_actual(x)
        } else {
            None
        }
    }

    fn expr(&mut self, is_static: bool, expr: &Expr) {
        self.visit(is_static, false, expr);
    }

    /// `S006` at the call `pos` of a memory port function in a `comptime fn`. It reads the
    /// resolved callee, so a user function with such a name has no rule. It comes before the
    /// `S007` of the call.
    fn port_call(&mut self, pos: Pos, id: NodeId) {
        if self.comptime
            && matches!(
                self.target(id),
                Some(Target::Prelude(Prelude::ReadPort | Prelude::WritePort))
            )
        {
            self.report(
                Code::S006,
                pos,
                "a `comptime fn` has no memory port call".to_owned(),
            );
        }
    }

    /// A name in an expression: the head of a type name, else a resource that a static position
    /// must not name.
    fn name_use(
        &mut self,
        is_static: bool,
        base: bool,
        pos: Pos,
        id: NodeId,
        name: &str,
    ) -> Option<Head> {
        let head = self.head(id, name);
        match &head {
            Some(h) if !base => self.arity(pos, &h.text, h.missing, 0, &h.fix),
            Some(_) => {}
            None => self.resource_name(is_static, pos, id, name),
        }
        head
    }

    /// The variant path `ty::variant` with the payload values `args`, which a call gives. It is
    /// `S007` at `pos` if the number of values differs from the number of payload types. A
    /// payload value is not a static position.
    fn constructor(
        &mut self,
        pos: Pos,
        ty: &Ident,
        variant: &Ident,
        args: &[Expr],
        is_static: bool,
    ) {
        let found = match self.expr {
            Some(expr) => expr.variant(ty.id),
            None => self.resolved.variant(ty.id),
        };
        if let Some(found) = found
            && let Some(Item::Enum { variants, .. }) = self.resolved.ast().get(found.item)
            && let Some(want) = variants.get(found.index).map(|v| v.payload.len())
            && want != args.len()
        {
            self.report(
                Code::S007,
                pos,
                format!(
                    "the variant `{}::{}` has {want} payload value(s), but the constructor has \
                     {}; pass one value for each payload type",
                    ty.name,
                    variant.name,
                    args.len()
                ),
            );
        }
        for arg in args {
            self.expr(is_static, arg);
        }
    }

    /// An expression. `is_static` is true in a static position. `base` is true for the base of
    /// an index, whose index holds the arguments of a type name. The result is the type head
    /// of a type in an expression: a type name, an index of one, or `[T; N]`. Another
    /// expression gives `None`. Thus the walk visits each node once.
    fn visit(&mut self, is_static: bool, base: bool, expr: &Expr) -> Option<Head> {
        match expr {
            Expr::Num { .. } | Expr::Bool { .. } | Expr::Str { .. } | Expr::Unit { .. } => None,
            Expr::Path {
                pos, ty, variant, ..
            } => {
                self.constructor(*pos, ty, variant, &[], is_static);
                None
            }
            Expr::Name { pos, id, name } => self.name_use(is_static, base, *pos, *id, name),
            Expr::Unary { arg, .. } => {
                self.expr(is_static, arg);
                None
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.expr(is_static, lhs);
                self.expr(is_static, rhs);
                None
            }
            Expr::Cond { cond, yes, no, .. } => {
                self.expr(is_static, cond);
                self.expr(is_static, yes);
                self.expr(is_static, no);
                None
            }
            Expr::Call {
                pos, callee, args, ..
            } => {
                self.call_expr(is_static, *pos, callee, args);
                None
            }
            Expr::Method {
                pos,
                id,
                recv,
                callee,
                args,
            } => {
                self.method_call(is_static, *pos, *id, recv, callee.name(), args);
                None
            }
            Expr::Index { pos, base, args } => {
                let head = self.visit(is_static, true, base);
                if let Some(h) = &head {
                    self.index_arity(*pos, h, args);
                }
                let memory = self.memory_base(base);
                let outer = self.memory.take();
                for arg in args {
                    let address = match arg {
                        Expr::Name { name, .. } => name.clone(),
                        _ => "ADDRESS".to_owned(),
                    };
                    self.memory = memory.clone().map(|m| (m, address));
                    self.expr(true, arg);
                }
                self.memory = outer;
                head.map(|h| Head::complete(h.ctor))
            }
            Expr::Field { base, .. } | Expr::Select { base, .. } => {
                self.expr(is_static, base);
                None
            }
            // Each bound of a bit range is a static position (F82). A type base has no arity
            // check here: pass 5 gives "Bit range of a type".
            Expr::Range { base, hi, lo, .. } => {
                self.visit(is_static, true, base);
                self.expr(true, hi);
                self.expr(true, lo);
                None
            }
            Expr::Record {
                head, fields, base, ..
            } => {
                self.record(is_static, head, fields, base.as_deref());
                None
            }
            Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
                for elem in elems {
                    self.expr(is_static, elem);
                }
                None
            }
            // The bounds are static, as the bounds of a `comptime for` are (F90).
            Expr::Compr { lo, hi, body, .. } => {
                self.expr(true, lo);
                self.expr(true, hi);
                self.expr(is_static, body);
                None
            }
            Expr::ArrayType { elem, len, .. } => {
                self.type_expr(elem);
                self.expr(true, len);
                Some(Head::complete(Ctor::Convert))
            }
            Expr::Match { scrut, arms, .. } => self.matched(is_static, scrut, arms),
            Expr::Builtin { args, .. } => {
                self.builtin_operands(is_static, args);
                None
            }
            Expr::FnType { params, ret, .. } => Some(self.fn_type_head(params, ret)),
        }
    }

    /// A receiver call `recv.name(args)` at `pos` with the node `id`, in a static position if
    /// `is_static`.
    fn method_call(
        &mut self,
        is_static: bool,
        pos: Pos,
        id: NodeId,
        recv: &Expr,
        name: &Ident,
        args: &[Expr],
    ) {
        // The receiver evaluates first. It binds to the parameter `bound`, so the argument `k`
        // binds to the parameter `k` before `bound` and to `k + 1` from `bound` on.
        self.port_call(pos, name.id);
        let bound = self.receiver(pos, id, name.id, &name.name, args.len());
        let callee = bound.map(|(c, _)| c);
        let at = bound.map_or(0, |(_, b)| b);
        let mut held = Vec::new();
        held.extend(self.pre(callee.as_ref(), at, recv));
        self.expr(static_at(is_static, callee.as_ref(), at), recv);
        for (k, arg) in args.iter().enumerate() {
            let j = if k < at { k } else { k + 1 };
            held.extend(self.pre(callee.as_ref(), j, arg));
            self.expr(static_at(is_static, callee.as_ref(), j), arg);
        }
        self.release(&held);
    }

    /// A record literal (F85): the head is a static position, as a callee is, and the checks of
    /// the fields wait for pass 5. The base is an argument of a constructor, as an entry value is.
    fn record(
        &mut self,
        is_static: bool,
        head: &Expr,
        fields: &[RecordEntry],
        base: Option<&Expr>,
    ) {
        self.visit(true, false, head);
        for value in fields.iter().map(|f| &f.value).chain(base) {
            self.expr(is_static, value);
        }
    }

    /// A call at `pos` of `callee` with the arguments `args`, in a static position if
    /// `is_static`: a variant constructor, or a call of a function, a type, or a value.
    fn call_expr(&mut self, is_static: bool, pos: Pos, callee: &Expr, args: &[Expr]) {
        if let Expr::Path { ty, variant, .. } = callee {
            self.constructor(pos, ty, variant, args, is_static);
            return;
        }
        if let Expr::Name { id, .. } = callee {
            self.port_call(pos, *id);
        }
        let head = self.visit(true, false, callee);
        let target = self.call(pos, callee, head.as_ref(), args.len());
        let mut roots = Vec::new();
        for (k, arg) in args.iter().enumerate() {
            roots.extend(self.pre(target.as_ref(), k, arg));
            self.expr(static_at(is_static, target.as_ref(), k), arg);
        }
        self.release(&roots);
    }

    /// The operands of a builtin, in an expression or in a type position.
    fn builtin_operands(&mut self, is_static: bool, args: &BuiltinArgs) {
        for (k, arg) in args.operands().enumerate() {
            self.expr(builtin_operand_is_static(args.builtin(), k, is_static), arg);
        }
    }

    /// `S007` at `pos` for `m` index arguments after the builtin `b` in a type position (Lean
    /// `Check.builtinIndexText`). `@ports` gives a list and not a type, so its text has its own
    /// form. Each other builtin has "Index of a builtin type", with the fix `{h}` of its builtin.
    fn builtin_index(&mut self, pos: Pos, b: Builtin, m: usize) {
        let q = format!("@{}", b.name());
        let h = match b {
            Builtin::Ports => {
                self.report(
                    Code::S007,
                    pos,
                    "`@ports` gives a `List[PortInfo]`; select a port type with \
                     `@field(@ports(u)[0], \"ty\")`"
                        .to_owned(),
                );
                return;
            }
            Builtin::TypeOf | Builtin::Struct => "the type is complete, so remove the index",
            Builtin::TypeInfo => {
                "`@typeInfo` gives a record, so remove the index, and select a `Type` from the \
                 record, for example `@field(@typeInfo(T), \"element\")`"
            }
            Builtin::Field => {
                "remove the index, or select inside `@field`, for example \
                 `@field(@field(x, k), i)`"
            }
        };
        self.report(
            Code::S007,
            pos,
            format!("`{q}(...)` in a type position takes 0 argument(s), but it has {m}; {h}"),
        );
    }

    /// A `match`: the scrutinee, then each arm. A binder is a plain local: a static position
    /// can name it, and it is no mutable root.
    fn matched(&mut self, is_static: bool, scrut: &Expr, arms: &[Arm]) -> Option<Head> {
        self.expr(is_static, scrut);
        for arm in arms {
            for pat in &arm.pats {
                self.pattern(pat);
            }
            self.expr(is_static, &arm.value);
        }
        None
    }

    /// `S007` at the start of a variant pattern whose binders and `_` do not match the payload
    /// values of its variant.
    fn pattern(&mut self, pat: &Pattern) {
        let Pattern::Variant {
            pos,
            ty,
            variant,
            binders,
            ..
        } = pat
        else {
            return;
        };
        let found = match self.expr {
            Some(expr) => expr.variant(ty.id),
            None => self.resolved.variant(ty.id),
        };
        if let Some(found) = found
            && let Some(Item::Enum { variants, .. }) = self.resolved.ast().get(found.item)
            && let Some(want) = variants.get(found.index).map(|v| v.payload.len())
            && want != binders.len()
        {
            self.report(
                Code::S007,
                *pos,
                format!(
                    "the variant `{}` has {want} payload value(s), but the pattern has {}; \
                     write one binder or `_` for each payload value",
                    variant.name,
                    binders.len()
                ),
            );
        }
    }

    /// The head of a function type in an expression, after its parts.
    fn fn_type_head(&mut self, params: &[FnParam], ret: &TypeExpr) -> Head {
        self.fn_type(params, ret);
        Head {
            text: "a function type".to_owned(),
            missing: 0,
            ctor: Ctor::Unknown,
            fix: String::new(),
            inst: false,
        }
    }

    /// The parameter types and the result type of a function type.
    fn fn_type(&mut self, params: &[FnParam], ret: &TypeExpr) {
        for param in params {
            self.type_expr(&param.ty);
        }
        self.type_expr(ret);
    }

    fn type_expr(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Name { pos, id, name } => {
                if let Some(h) = self.head(*id, name) {
                    self.arity(*pos, &h.text, h.missing, 0, &h.fix);
                }
            }
            TypeExpr::Index { pos, base, args } => {
                if let TypeExpr::Name { id, name, .. } = &**base {
                    if let Some(h) = self.head(*id, name) {
                        self.index_arity(*pos, &h, args);
                    }
                } else {
                    match &**base {
                        TypeExpr::Builtin { args: b, .. } => {
                            self.builtin_index(*pos, b.builtin(), args.len());
                        }
                        // The `S007` text "Index of a call type".
                        TypeExpr::Call { .. } => self.report(
                            Code::S007,
                            *pos,
                            "a call in a type position gives a complete type, so it takes no \
                             index; move the index into the arguments of the call"
                                .to_owned(),
                        ),
                        // In a chain of indices after a builtin or a call, only the first
                        // reports.
                        chain if complete_root(chain) => {}
                        TypeExpr::Fn { .. } => {
                            self.arity(*pos, "a function type", 0, args.len(), "");
                        }
                        _ => self.arity(*pos, "a complete type", 0, args.len(), ""),
                    }
                    self.type_expr(base);
                }
                for arg in args {
                    self.expr(true, arg);
                }
            }
            // The resolver makes each path type a name.
            TypeExpr::Unit { .. } | TypeExpr::Path { .. } => {}
            TypeExpr::Tuple { elems, .. } => {
                for elem in elems {
                    self.type_expr(elem);
                }
            }
            TypeExpr::Array { elem, len, .. } => {
                self.type_expr(elem);
                self.expr(true, len);
            }
            TypeExpr::Fn { params, ret, .. } => self.fn_type(params, ret),
            // A builtin in a type position is no static position, and its operands keep the
            // rules of the builtin in an expression.
            TypeExpr::Builtin { args, .. } => self.builtin_operands(false, args),
            // A call in a type position is no static position either, and its callee and its
            // arguments keep the rules of a call in an expression.
            TypeExpr::Call {
                pos, callee, args, ..
            } => self.call_expr(false, *pos, callee, args),
        }
    }

    /// `S006` at `pos` if a `comptime fn` has the statement `what`, or an extern has the
    /// statement of the keyword `keyword`. A port is no such statement of an extern, so its
    /// keyword is empty.
    fn placement(&mut self, owner: Owner, pos: Pos, what: &str, keyword: &str) {
        match owner {
            Owner::ComptimeFn => {
                self.report(Code::S006, pos, format!("a `comptime fn` has no {what}"));
            }
            Owner::Extern if !keyword.is_empty() => self.extern_statement(pos, keyword),
            _ => {}
        }
    }

    /// `S006` at `pos` for the statement of the keyword `keyword` in an extern.
    fn extern_statement(&mut self, pos: Pos, keyword: &str) {
        self.report(
            Code::S006,
            pos,
            format!(
                "an extern module has no {keyword}; declare only ports and static values in an \
                 extern module"
            ),
        );
    }

    fn stmts(&mut self, owner: Owner, stmts: &[Stmt]) {
        for stmt in stmts {
            self.stmt(owner, stmt);
        }
    }

    /// The name of a domain annotation `in d`, as an expression in no static position (slice
    /// 6b).
    fn domain(&mut self, domain: Option<&Ident>) {
        if let Some(d) = domain {
            let name = Expr::Name {
                pos: d.pos,
                id: d.id,
                name: d.name.clone(),
            };
            self.expr(false, &name);
        }
    }

    /// A declaration of a register, a wire, a memory, or a port, in source order.
    fn resource_stmt(&mut self, owner: Owner, stmt: &Stmt) {
        match stmt {
            Stmt::Reg {
                pos,
                ty,
                domain,
                init,
                ..
            } => {
                self.placement(owner, *pos, "register", "reg");
                self.type_expr(ty);
                self.domain(domain.as_ref());
                if let Some(init) = init {
                    self.expr(true, init);
                }
            }
            Stmt::Wire {
                pos, ty, domain, ..
            } => {
                self.placement(owner, *pos, "wire", "wire");
                self.type_expr(ty);
                self.domain(domain.as_ref());
            }
            Stmt::Mem {
                pos,
                word,
                depth,
                domain,
                ..
            } => {
                self.placement(owner, *pos, "memory", "mem");
                self.type_expr(word);
                self.expr(true, depth);
                self.domain(domain.as_ref());
            }
            Stmt::Input {
                pos,
                form,
                ty,
                domain,
                ..
            }
            | Stmt::Output {
                pos,
                form,
                ty,
                domain,
                ..
            } => {
                self.placement(owner, *pos, "port", "");
                if let PortForm::Indexed(key) = form {
                    self.expr(true, key);
                }
                self.type_expr(ty);
                self.domain(domain.as_ref());
                if let PortForm::Keyed(key) = form {
                    self.expr(true, key);
                }
            }
            _ => {}
        }
    }

    fn stmt(&mut self, owner: Owner, stmt: &Stmt) {
        match stmt {
            Stmt::Local {
                mutable,
                name,
                ty,
                value,
                ..
            } => {
                if let Some(ty) = ty {
                    self.type_expr(ty);
                }
                self.expr(false, value);
                if *mutable {
                    self.declare_mutable(name.id);
                }
            }
            Stmt::Assign { target, value, .. } => {
                let root = self.root(target);
                if let Some(root) = root {
                    self.hold(root);
                }
                self.expr(false, target);
                self.expr(false, value);
                self.release(root.as_slice());
            }
            Stmt::Connect { pos, target, value } => {
                self.placement(owner, *pos, "`:=`", "`:=`");
                self.expr(false, target);
                self.expr(false, value);
            }
            Stmt::Reg { .. }
            | Stmt::Wire { .. }
            | Stmt::Mem { .. }
            | Stmt::Input { .. }
            | Stmt::Output { .. } => self.resource_stmt(owner, stmt),
            Stmt::Inst {
                pos,
                module,
                args,
                map,
                ..
            } => {
                self.placement(owner, *pos, "instance", "instance");
                if let Some(Target::Decl(id)) = self.target(module.id)
                    && let Some(Sig::Module(want)) = self.sigs.get(&id)
                {
                    let want = *want;
                    self.arity(*pos, &format!("`{}`", module.name), want, args.len(), "");
                }
                for arg in args {
                    self.expr(true, arg);
                }
                for b in map.iter().flatten() {
                    self.domain(Some(&b.actual));
                }
            }
            Stmt::Ret { pos, value } => {
                if owner == Owner::Module {
                    self.report(Code::S006, *pos, "a module body has no `return`".to_owned());
                }
                if owner == Owner::Extern {
                    self.extern_statement(*pos, "return");
                }
                if let Some(value) = value {
                    self.expr(false, value);
                }
            }
            Stmt::CtIf { cond, yes, no, .. } => {
                self.expr(true, cond);
                self.stmts(owner, yes);
                if let Some(no) = no {
                    self.stmts(owner, no);
                }
            }
            Stmt::CtFor { lo, hi, body, .. } => {
                self.expr(true, lo);
                self.expr(true, hi);
                self.stmts(owner, body);
            }
            Stmt::Block { body, .. } => self.stmts(owner, body),
            Stmt::Expr { value, .. } => self.expr(false, value),
            Stmt::Alias { ty, .. } => self.type_expr(ty),
        }
    }

    fn params(&mut self, params: &[Param]) {
        for param in params {
            self.type_expr(&param.ty);
            if param.mode == ParamMode::Mut {
                self.declare_mutable(param.name.id);
            }
        }
    }

    /// Records the declaration of the name node as a mutable root.
    fn declare_mutable(&mut self, id: NodeId) {
        if let Some(Target::Decl(decl)) = self.target(id) {
            self.mutable.insert(decl);
        }
    }

    fn item(&mut self, item: &Item) {
        match item {
            Item::Const { ty, value, .. } => {
                self.type_expr(ty);
                self.expr(true, value);
            }
            Item::Fn {
                comptime,
                params,
                ret,
                body,
                ..
            } => {
                self.params(params);
                self.type_expr(ret);
                let owner = if *comptime {
                    Owner::ComptimeFn
                } else {
                    Owner::Fn
                };
                self.comptime = *comptime;
                self.stmts(owner, body);
                self.comptime = false;
            }
            Item::Module {
                params,
                attach,
                body,
                ext,
                ..
            } => {
                self.params(params);
                // Each argument of an attachment is a static position (slice 6a).
                if let Some(a) = attach {
                    for x in a.contract_args.iter().chain(&a.proof_args) {
                        self.expr(true, x);
                    }
                }
                let owner = if ext.is_some() {
                    Owner::Extern
                } else {
                    Owner::Module
                };
                self.stmts(owner, body);
            }
            Item::Struct {
                params,
                word,
                members,
                ..
            } => {
                self.params(params);
                // Each bound of a layout record is a static position (ADR 0057).
                if let Some(word) = word {
                    self.type_expr(word);
                    for member in members {
                        let range = match member {
                            Member::Field(f) => f.range.as_ref(),
                            Member::Reserved { range, .. } => Some(&**range),
                        };
                        if let Some(range) = range {
                            self.expr(true, &range.hi);
                            if let Some(lo) = &range.lo {
                                self.expr(true, lo);
                            }
                        }
                    }
                }
                for field in members.iter().filter_map(Member::field) {
                    self.type_expr(&field.ty);
                }
            }
            Item::Alias { ty, .. } => self.type_expr(ty),
            Item::Enum { tag, variants, .. } => {
                self.type_expr(tag);
                for variant in variants {
                    for ty in &variant.payload {
                        self.type_expr(ty);
                    }
                    self.expr(true, &variant.tag);
                }
            }
            // An import has no type, and the resolver removes each `pub` mark.
            Item::Import { .. } | Item::Pub { .. } => {}
        }
    }
}
