// SPDX-License-Identifier: Apache-2.0
//! The pass before the evaluation. It finds the heights that size the stack of the evaluator,
//! the value of each number literal, and the symbols of the source names.
//!
//! The evaluator recurses over the AST, and each active call, constant in progress, or
//! instantiation in progress starts the recursion again in its item. The pass finds two
//! heights: the highest node, and the highest node that can start a nested evaluation, a
//! call, the use of a constant, or an `instance` statement. `parse::NestedStack` sizes the
//! stack from them.
//!
//! The decimal conversion of a literal is not a unit of the cost model: Lean parses a literal
//! to its integer. Thus it runs here, once for each literal, and the evaluation only copies a
//! value after it paid for it. The text table of the symbols runs here too, as the Lean
//! `symbols` runs before the fuel counts.

use crate::int::Int;
use crate::names::Sym;
use parse::NestedStack;
use parse::ast::{
    Arm, Builtin, BuiltinArgs, Expr, FnParam, Ident, Item, Member, NodeId, Pattern, PortForm, Pos,
    RecordEntry, Stmt, TypeExpr,
};
use resolve::{DeclId, Kind, Resolved, ResolvedExpr, Target};
use std::collections::{BTreeMap, BTreeSet};

/// The value of each number literal, by its parse and its node id. The key is `true` for a
/// literal of the top expression, which is a different parse with its own ids.
pub(crate) type Numbers = BTreeMap<(bool, NodeId), Int>;

/// The argument lists of index expressions that hold a call, a receiver call, or a type
/// expression, by the address of the list. The AST does not move while the evaluator runs, and
/// an index node has no id of its own. An evaluation looks up the property and scans no
/// expression.
#[derive(Default)]
pub(crate) struct CallArgs(BTreeSet<usize>);

impl CallArgs {
    fn key(args: &[Expr]) -> usize {
        args.as_ptr() as usize
    }

    /// Whether the arguments `args` of an index hold a call. Such an index can change a local
    /// of its frame while it evaluates, because only a call passes a local as a `mut` actual or
    /// runs a statement.
    pub(crate) fn has_call(&self, args: &[Expr]) -> bool {
        !args.is_empty() && self.0.contains(&Self::key(args))
    }
}

/// The symbols of a file. Each distinct source name gets one number, so a lookup or a key
/// compares numbers and not text.
#[derive(Default)]
pub(crate) struct Syms {
    /// The text of each symbol.
    pub texts: Vec<String>,
    /// The symbol of each text. The scan fills it, and a name that the run computes extends it
    /// (`symbol_of`), so each text has one symbol.
    table: BTreeMap<String, Sym>,
    /// The symbol of the name of each declaration, at the index of its id: each declaration of
    /// the file, then each binder of the top expression. The scan makes it from the list of
    /// the declarations, so a declaration without a name node has its symbol too.
    decls: Vec<Sym>,
    /// The symbol of each field name, by its node id.
    pub fields: BTreeMap<NodeId, Sym>,
    /// The symbol of the name of each item.
    pub items: Vec<Sym>,
    /// The number of each field of each struct item by the symbol of its name, in the order of
    /// the items. An item that is not a struct has none.
    pub struct_fields: Vec<BTreeMap<Sym, usize>>,
    /// The symbol of each field of each struct item, in the order of its declaration. An item
    /// that is not a struct has none. The name of a field in a leaf name comes from it.
    pub field_order: Vec<Vec<Sym>>,
    /// The port families of each module item by the symbol of their name, in the order of the
    /// items: `true` for an input, with the position of the first indexed declaration in the
    /// source. The resolver finds them in the whole body, also in the arm of a `comptime if`
    /// that does not run. A helper body fills its item too, and an item with no indexed port has none.
    pub families: Vec<BTreeMap<Sym, (bool, Pos)>>,
    /// The symbol of `clock`, the default domain.
    pub clock: Sym,
    /// The symbols of `tag` and `payload`, the names of the parts of an enum.
    pub tag: Sym,
    pub payload: Sym,
}

impl Syms {
    /// The symbol of the text `x`. A text that has none takes the next free symbol, and its text
    /// goes into the table once. The caller of a computed name charges the size of `x` first.
    pub(crate) fn symbol_of(&mut self, x: &str) -> Sym {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Named, x.len() as u64);
        if let Some(&s) = self.table.get(x) {
            return s;
        }
        let s = self.texts.len();
        self.texts.push(x.to_owned());
        self.table.insert(x.to_owned(), s);
        s
    }

    /// The symbol of the name of the declaration `id`. Only the resolver makes an id, and the
    /// scan gives each declaration of its result a symbol. So an id without one is an id of
    /// another file: a defect of the caller, never an input of the user. Thus the lookup stops
    /// at once, and it never answers with the symbol of another name.
    pub(crate) fn decl(&self, id: DeclId) -> Sym {
        let Some(&s) = self.decls.get(id.index()) else {
            panic!(
                "the declaration {} is not in the table of symbols, which has {} declarations",
                id.index(),
                self.decls.len()
            );
        };
        s
    }

    /// The symbol of the text `x`, if a name of the file or of a computed key has it.
    pub(crate) fn find(&self, x: &str) -> Option<Sym> {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Named, x.len() as u64);
        self.table.get(x).copied()
    }
}

/// The result of the pass before the evaluation of `top` in the file scope of `file`.
pub(crate) struct Scan {
    pub stack: NestedStack,
    pub numbers: Numbers,
    pub call_args: CallArgs,
    pub syms: Syms,
    /// The expression nodes that the pass visited, for the tests of the work.
    #[cfg(test)]
    pub nodes: u64,
}

pub(crate) fn of(file: &Resolved, top: Option<&ResolvedExpr>) -> Scan {
    let mut walk = Walk {
        file,
        top,
        height: 0,
        nested: 0,
        numbers: Numbers::new(),
        call_args: CallArgs::default(),
        #[cfg(test)]
        nodes: 0,
        syms: Syms::default(),
        families: BTreeMap::new(),
    };
    if let Some(top) = top {
        walk.expr(top.expr(), 1);
    }
    walk.top = None;
    for item in file.ast() {
        let s = walk.intern(&item.name().name);
        walk.syms.items.push(s);
    }
    walk.syms.clock = walk.intern("clock");
    walk.syms.tag = walk.intern("tag");
    walk.syms.payload = walk.intern("payload");
    for item in file.ast() {
        walk.item(item);
    }
    let binders = top.map_or(&[][..], ResolvedExpr::binders);
    for d in file.decls().iter().chain(binders) {
        let s = walk.intern(&d.name);
        walk.syms.decls.push(s);
    }
    Scan {
        stack: NestedStack::new(walk.height, walk.nested),
        numbers: walk.numbers,
        call_args: walk.call_args,
        syms: walk.syms,
        #[cfg(test)]
        nodes: walk.nodes,
    }
}

struct Walk<'a> {
    file: &'a Resolved,
    /// The top expression while the walk is in it: it has its own map of targets.
    top: Option<&'a ResolvedExpr>,
    height: usize,
    nested: usize,
    numbers: Numbers,
    call_args: CallArgs,
    #[cfg(test)]
    nodes: u64,
    syms: Syms,
    /// The port families of the module item that the walk is in.
    families: BTreeMap<Sym, (bool, Pos)>,
}

impl Walk<'_> {
    /// Whether the use of the name `id` can start a nested evaluation: a constant, a `type`
    /// item, a struct item, or a function item, whose signature evaluates as a value. A `type`
    /// statement is a local, which starts none.
    fn starts_nesting(&self, id: NodeId) -> bool {
        let target = match self.top {
            Some(top) => top.target(id),
            None => self.file.target(id),
        };
        let Some(Target::Decl(decl)) = target else {
            return false;
        };
        let d = match self.top {
            Some(top) => top.decl(self.file, decl),
            None => self.file.decl(decl),
        };
        match d.kind {
            Kind::Const | Kind::Struct | Kind::Enum | Kind::Fn => true,
            // The items come first among the declarations, so a `type` item has an index below
            // the number of items, and a `type` statement does not.
            Kind::Alias => decl.index() < self.file.ast().len(),
            _ => false,
        }
    }

    fn reach(&mut self, depth: usize) {
        self.height = self.height.max(depth);
    }

    fn intern(&mut self, x: &str) -> Sym {
        self.syms.symbol_of(x)
    }

    /// The symbol of the name of the binder `b`. The names take their symbols in the order of
    /// the walk. The declaration of `b` has the same name, so it gets this symbol in `of`.
    fn binder(&mut self, b: &Ident) -> Sym {
        self.intern(&b.name)
    }

    /// Notes the port family of an indexed declaration at `pos` with the symbol `s` of its name.
    /// Its name node targets the family, whose kind tells the direction of its first entry. The
    /// earliest position in the source stays.
    fn family(&mut self, name: &Ident, s: Sym, pos: Pos) {
        let Some(Target::Decl(id)) = self.file.target(name.id) else {
            return;
        };
        if let Kind::Family { input } = self.file.decl(id).kind {
            let first = self.families.entry(s).or_insert((input, pos));
            if pos < first.1 {
                first.1 = pos;
            }
        }
    }

    fn item(&mut self, item: &Item) {
        let mut struct_fields = BTreeMap::new();
        let mut field_order = Vec::new();
        self.families = BTreeMap::new();
        match item {
            Item::Const { ty, value, .. } => {
                self.ty(ty, 1);
                self.expr(value, 1);
            }
            Item::Fn {
                params, ret, body, ..
            } => {
                self.stmts(body, 1);
                for p in params {
                    self.binder(&p.name);
                    self.ty(&p.ty, 1);
                }
                self.ty(ret, 1);
            }
            Item::Module {
                params,
                domains,
                attach,
                body,
                ..
            } => {
                self.stmts(body, 1);
                for p in params {
                    self.binder(&p.name);
                    self.ty(&p.ty, 1);
                }
                for d in domains.iter().flatten() {
                    self.binder(d);
                }
                for x in attach
                    .iter()
                    .flat_map(|a| a.contract_args.iter().chain(&a.proof_args))
                {
                    self.expr(x, 1);
                }
            }
            Item::Struct {
                params,
                word,
                members,
                ..
            } => {
                for p in params {
                    self.binder(&p.name);
                    self.ty(&p.ty, 1);
                }
                // The word type and the bounds of a layout record (ADR 0057), as Lean
                // `scanItem`.
                if let Some(word) = word {
                    self.ty(word, 1);
                    for member in members {
                        let range = match member {
                            Member::Field(f) => f.range.as_ref(),
                            Member::Reserved { range, .. } => Some(&**range),
                        };
                        if let Some(range) = range {
                            self.expr(&range.hi, 1);
                            if let Some(lo) = &range.lo {
                                self.expr(lo, 1);
                            }
                        }
                    }
                }
                let mut numbers = BTreeMap::new();
                for (k, f) in members.iter().filter_map(Member::field).enumerate() {
                    let s = self.intern(&f.name.name);
                    field_order.push(s);
                    numbers.entry(s).or_insert(k);
                    self.ty(&f.ty, 1);
                }
                struct_fields = numbers;
            }
            Item::Alias { ty, .. } => self.ty(ty, 1),
            Item::Enum { tag, variants, .. } => {
                self.ty(tag, 1);
                for v in variants {
                    for ty in &v.payload {
                        self.ty(ty, 1);
                    }
                    self.expr(&v.tag, 1);
                }
            }
            // An import has no body, and the resolver removes each `pub` mark.
            Item::Import { .. } | Item::Pub { .. } => {}
        }
        self.syms.struct_fields.push(struct_fields);
        self.syms.field_order.push(field_order);
        self.syms.families.push(std::mem::take(&mut self.families));
    }

    fn stmts(&mut self, ss: &[Stmt], depth: usize) {
        for s in ss {
            self.stmt(s, depth);
        }
    }

    fn stmt(&mut self, s: &Stmt, depth: usize) {
        self.reach(depth);
        let d = depth + 1;
        match s {
            Stmt::Local {
                name, ty, value, ..
            } => {
                if let Some(ty) = ty {
                    self.ty(ty, d);
                }
                self.expr(value, d);
                self.binder(name);
            }
            Stmt::Assign { target, value, .. } | Stmt::Connect { target, value, .. } => {
                self.expr(target, d);
                self.expr(value, d);
            }
            Stmt::Reg { name, ty, init, .. } => {
                self.ty(ty, d);
                if let Some(init) = init {
                    self.expr(init, d);
                }
                self.binder(name);
            }
            Stmt::Mem {
                name, word, depth, ..
            } => {
                self.ty(word, d);
                self.expr(depth, d);
                self.binder(name);
            }
            Stmt::Input {
                pos,
                name,
                form,
                ty,
                ..
            }
            | Stmt::Output {
                pos,
                name,
                form,
                ty,
                ..
            } => {
                if let PortForm::Indexed(k) = form {
                    self.expr(k, d);
                }
                self.ty(ty, d);
                if let PortForm::Keyed(k) = form {
                    self.expr(k, d);
                }
                let s = self.binder(name);
                self.family(name, s, *pos);
            }
            Stmt::Wire { name, ty, .. } | Stmt::Alias { name, ty, .. } => {
                self.ty(ty, d);
                self.binder(name);
            }
            Stmt::Inst { name, args, .. } => {
                self.nested = self.nested.max(depth);
                for a in args {
                    self.expr(a, d);
                }
                self.binder(name);
            }
            Stmt::Ret { value, .. } => {
                if let Some(v) = value {
                    self.expr(v, d);
                }
            }
            Stmt::CtIf { cond, yes, no, .. } => {
                self.expr(cond, d);
                self.stmts(yes, d + 1);
                if let Some(no) = no {
                    self.stmts(no, d + 1);
                }
            }
            Stmt::CtFor {
                var, lo, hi, body, ..
            } => {
                self.expr(lo, d);
                self.expr(hi, d);
                self.binder(var);
                self.stmts(body, d + 1);
            }
            Stmt::Block { body, .. } => self.stmts(body, d),
            Stmt::Expr { value, .. } => {
                self.expr(value, d);
            }
        }
    }

    fn ty(&mut self, t: &TypeExpr, depth: usize) {
        self.reach(depth);
        match t {
            // The resolver makes each path type a name.
            TypeExpr::Unit { .. } | TypeExpr::Path { .. } => {}
            TypeExpr::Name { id, .. } => {
                if self.starts_nesting(*id) {
                    self.nested = self.nested.max(depth);
                }
            }
            TypeExpr::Index { base, args, .. } => {
                self.ty(base, depth + 1);
                for a in args {
                    self.expr(a, depth + 1);
                }
            }
            TypeExpr::Tuple { elems, .. } => {
                for e in elems {
                    self.ty(e, depth + 1);
                }
            }
            TypeExpr::Array { elem, len, .. } => {
                self.ty(elem, depth + 1);
                self.expr(len, depth + 1);
            }
            TypeExpr::Fn { params, ret, .. } => self.fn_type(params, ret, depth + 1),
            TypeExpr::Builtin { args, .. } => {
                self.builtin(args, depth + 1);
            }
            // The call evaluates as the call expression of the same text, one node deeper.
            TypeExpr::Call { callee, args, .. } => {
                self.reach(depth + 1);
                self.nested = self.nested.max(depth + 1);
                self.expr(callee, depth + 2);
                for a in args {
                    self.expr(a, depth + 2);
                }
            }
        }
    }

    fn fn_type(&mut self, params: &[FnParam], ret: &TypeExpr, depth: usize) {
        for param in params {
            self.ty(&param.ty, depth);
        }
        self.ty(ret, depth);
    }

    /// The patterns of an arm, then its value. True when the value holds a call.
    fn arm(&mut self, arm: &Arm, depth: usize) -> bool {
        for pat in &arm.pats {
            self.pattern(pat);
        }
        self.expr(&arm.value, depth)
    }

    /// The value of the literal of a pattern, and the symbols of its binders.
    fn pattern(&mut self, pat: &Pattern) {
        match pat {
            Pattern::Int { id, value, .. } => {
                let n = Int::from_decimal(value.as_str()).unwrap_or_else(Int::zero);
                self.numbers.insert((self.top.is_some(), *id), n);
            }
            Pattern::Variant { binders, .. } => {
                for b in binders.iter().flatten() {
                    self.binder(b);
                }
            }
            Pattern::Wild { .. } | Pattern::Bool { .. } => {}
        }
    }

    /// Walks the operands of a builtin, and tells whether one holds a call. The key of an `@field`
    /// evaluates like an index: a call in it can change a local of the base while the base waits.
    fn builtin(&mut self, args: &BuiltinArgs, depth: usize) -> bool {
        let mut calls = false;
        for (i, e) in args.operands().enumerate() {
            let in_arg = self.expr(e, depth);
            if in_arg && i == 1 && args.builtin() == Builtin::Field {
                self.call_args
                    .0
                    .insert(CallArgs::key(std::slice::from_ref(e)));
            }
            calls |= in_arg;
        }
        calls
    }

    /// Walks a bit range (F82), and tells whether it holds a call. A bound with a call can
    /// change a local of a place while it evaluates, as the index of a place does.
    fn range(&mut self, base: &Expr, bounds: [&Expr; 2], depth: usize) -> bool {
        let mut calls = self.expr(base, depth);
        for bound in bounds {
            if self.expr(bound, depth) {
                self.call_args
                    .0
                    .insert(CallArgs::key(std::slice::from_ref(bound)));
                calls = true;
            }
        }
        calls
    }

    /// Walks a record literal (F85): the head, then each entry, then the base. The name of an
    /// entry is a field name, before its value.
    fn record(
        &mut self,
        head: &Expr,
        fields: &[RecordEntry],
        base: Option<&Expr>,
        d: usize,
    ) -> bool {
        let mut calls = self.expr(head, d);
        for f in fields {
            if self.top.is_none() {
                let s = self.intern(&f.name.name);
                self.syms.fields.insert(f.name.id, s);
            }
            calls |= self.expr(&f.value, d);
        }
        if let Some(b) = base {
            calls |= self.expr(b, d);
        }
        calls
    }

    /// Walks an array comprehension (F90): the bounds, then the binder of the body, as a
    /// `comptime for`.
    fn compr(&mut self, var: &Ident, [lo, hi, body]: [&Expr; 3], d: usize) -> bool {
        let l = self.expr(lo, d);
        let h = self.expr(hi, d);
        self.binder(var);
        self.expr(body, d) || l || h
    }

    /// Walks the expression, and tells whether it holds a call, a receiver call, or a type
    /// expression.
    #[allow(clippy::too_many_lines)] // One arm for each kind of expression.
    fn expr(&mut self, e: &Expr, depth: usize) -> bool {
        self.reach(depth);
        #[cfg(test)]
        {
            self.nodes += 1;
        }
        let d = depth + 1;
        match e {
            Expr::Num { id, value, .. } => {
                let n = Int::from_decimal(value.as_str()).unwrap_or_else(Int::zero);
                self.numbers.insert((self.top.is_some(), *id), n);
                false
            }
            Expr::Bool { .. } | Expr::Str { .. } | Expr::Unit { .. } => false,
            // The first use of the enum runs its checks one level deeper.
            Expr::Path { .. } => {
                self.nested = self.nested.max(depth);
                false
            }
            Expr::Name { id, .. } => {
                if self.starts_nesting(*id) {
                    self.nested = self.nested.max(depth);
                }
                false
            }
            Expr::Unary { arg, .. } => self.expr(arg, d),
            Expr::ArrayType { elem, len, .. } => {
                self.ty(elem, d);
                self.expr(len, d);
                true
            }
            Expr::FnType { params, ret, .. } => {
                self.fn_type(params, ret, d);
                true
            }
            Expr::Binary { lhs, rhs, .. } => {
                let l = self.expr(lhs, d);
                self.expr(rhs, d) || l
            }
            Expr::Cond { cond, yes, no, .. } => {
                let c = self.expr(cond, d);
                let y = self.expr(yes, d);
                self.expr(no, d) || c || y
            }
            Expr::Call { callee, args, .. } => {
                self.nested = self.nested.max(depth);
                self.expr(callee, d);
                for a in args {
                    self.expr(a, d);
                }
                true
            }
            Expr::Method { recv, args, .. } => {
                self.nested = self.nested.max(depth);
                self.expr(recv, d);
                for a in args {
                    self.expr(a, d);
                }
                true
            }
            Expr::Index { base, args, .. } => {
                let mut calls = self.expr(base, d);
                let mut in_args = false;
                for a in args {
                    in_args |= self.expr(a, d);
                }
                if in_args && !args.is_empty() {
                    self.call_args.0.insert(CallArgs::key(args));
                }
                calls |= in_args;
                calls
            }
            Expr::Field { base, field, .. } => {
                if self.top.is_none() {
                    let s = self.intern(&field.name);
                    self.syms.fields.insert(field.id, s);
                }
                self.expr(base, d)
            }
            Expr::Select { base, .. } => self.expr(base, d),
            Expr::Range { base, hi, lo, .. } => self.range(base, [&**hi, &**lo], d),
            Expr::Record {
                head, fields, base, ..
            } => self.record(head, fields, base.as_deref(), d),
            Expr::Compr {
                var, lo, hi, body, ..
            } => self.compr(var, [&**lo, &**hi, &**body], d),
            Expr::Match { scrut, arms, .. } => {
                let mut calls = self.expr(scrut, d);
                for arm in arms {
                    calls |= self.arm(arm, d);
                }
                calls
            }
            Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
                let mut calls = false;
                for e in elems {
                    calls |= self.expr(e, d);
                }
                calls
            }
            Expr::Builtin { args, .. } => self.builtin(args, d),
        }
    }
}
