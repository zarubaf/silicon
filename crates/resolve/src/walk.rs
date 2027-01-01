// SPDX-License-Identifier: Apache-2.0
//! One walk over the AST. It declares each name, resolves each use, and collects the errors
//! of passes 2 and 3 apart, because pass 2 errors rank before pass 3 errors (design
//! section 6.2). It recurses over the AST, so it runs on the front-end thread.

use crate::form;
use crate::prelude::{Built, INSTANCE_TEXT, Leaf, NAMESPACE, Prelude, STD, STRUCTS};
use crate::scope::Scopes;
use crate::{
    Call, Code, Decl, DeclId, Error, Kind, LeanRef, Paths, Resolved, Table, Target, VariantNames,
    VariantRef,
};
use parse::ast::{
    Arm, Attachment, BitRange, Callee, Expr, FnParam, Ident, Item, Key, Member, NodeId, Param,
    ParamMode, Pattern, PortForm, Pos, Stmt, TypeExpr, Variant,
};
use std::collections::{BTreeMap, BTreeSet};

/// Resolves the names of the items of each file of a workspace, in index order, as Lean
/// `Resolve.resolve`. The items of all files take one array: the root first, then each package
/// in index order. Each file has its own item scope. The items have no `pub` mark: `paths` holds
/// the marks, the alias tables, and the package names. Returns the table with the item scope of
/// the root, or the errors of the first pass with an error over all files.
pub(crate) fn run(
    files: &mut [&mut [Item]],
    paths: Paths,
    externs: package::Externs,
    built: &[Built],
) -> Result<Table, Vec<Error>> {
    let mut walker = Walker {
        paths,
        externs,
        ..Walker::default()
    };
    let ids: Vec<Vec<DeclId>> = files
        .iter()
        .enumerate()
        .map(|(file, items)| {
            let ids: Vec<DeclId> = items.iter().map(|item| walker.declare_item(item)).collect();
            let table = items.iter().zip(&ids);
            let table = table.map(|(item, &id)| (item.name().name.clone(), id));
            walker.paths.tables.push(table.collect());
            // The file table holds each file, and `exports` holds each package of the table
            // (`resolve_files`), so both indices exist.
            let package = walker.paths.files[file].package;
            let pubs = &walker.paths.pubs;
            let exports = &mut walker.paths.exports[package];
            for (item, &id) in items.iter().zip(&ids) {
                // An import alias is no item of a path (section 5.6), so no import exports it.
                if matches!(item, Item::Import { .. }) {
                    continue;
                }
                let name = &item.name().name;
                if pubs.get(id.0).copied().unwrap_or(false) || !exports.contains_key(name) {
                    exports.insert(name.clone(), id);
                }
            }
            walker.steps += items.len() as u64;
            ids
        })
        .collect();
    walker.declare_prelude(built);
    walker.package_names(&ids);
    let mut root = None;
    for (file, (items, ids)) in files.iter_mut().zip(&ids).enumerate() {
        walker.scopes = Scopes::default();
        walker.file = file;
        for (item, &id) in items.iter().zip(ids) {
            walker.bind_item(item.name(), id);
        }
        for &id in ids {
            walker.namespace(id);
        }
        for item in items.iter_mut() {
            walker.item(item);
        }
        let scopes = std::mem::take(&mut walker.scopes);
        root.get_or_insert_with(|| scopes.into_items());
    }
    // A root directory has no flat surface, so an expression of `eval` sees no item by its bare
    // name (`resolve_expr`).
    if walker.paths.files.first().is_some_and(|f| f.stem.is_some()) {
        root = None;
    }
    let Walker {
        decls,
        names,
        duplicates,
        unresolved,
        calls,
        variants,
        variant_names,
        prelude,
        paths,
        extern_entries,
        attachments,
        implicit_domains,
        steps,
        ..
    } = walker;
    let mut errors = if duplicates.is_empty() {
        unresolved
    } else {
        duplicates
    };
    if errors.is_empty() {
        return Ok(Table {
            decls,
            items: root.unwrap_or_default(),
            names,
            calls,
            variants,
            variant_names,
            prelude,
            paths,
            extern_entries,
            attachments,
            implicit_domains,
            steps,
        });
    }
    errors.sort_by_key(|e| e.pos);
    Err(errors)
}

/// Resolves the names of an expression in the file scope of `resolved`. Returns the map from
/// the id of each name node of the expression to its target and the id of each call node to
/// its call site, or the errors of the first pass with an error.
pub(crate) fn run_expr(resolved: &Resolved, expr: &mut Expr) -> Result<ExprTable, Vec<Error>> {
    let mut walker = Walker {
        decls: resolved.decls.clone(),
        scopes: Scopes::of_items(resolved.items.clone()),
        variant_names: resolved.variant_names.clone(),
        prelude: resolved.prelude.clone(),
        paths: resolved.paths.clone(),
        ..Walker::default()
    };
    walker.expr(expr);
    let mut errors = if walker.duplicates.is_empty() {
        walker.unresolved
    } else {
        walker.duplicates
    };
    if errors.is_empty() {
        let extra = walker.decls.split_off(resolved.decls.len());
        return Ok((walker.names, walker.calls, walker.variants, extra));
    }
    errors.sort_by_key(|e| e.pos);
    Err(errors)
}

/// The targets of the name nodes, the call sites of the call nodes, the variants of the paths,
/// and the declarations of the binders.
pub(crate) type ExprTable = (
    BTreeMap<NodeId, Target>,
    BTreeMap<NodeId, Call>,
    BTreeMap<NodeId, VariantRef>,
    Vec<Decl>,
);

#[derive(Default)]
struct Walker {
    decls: Vec<Decl>,
    names: BTreeMap<NodeId, Target>,
    scopes: Scopes,
    /// `S002`, pass 2.
    duplicates: Vec<Error>,
    /// `S003`, pass 3.
    unresolved: Vec<Error>,
    /// The call site of each call node and method node, and the receiver parameter.
    calls: BTreeMap<NodeId, Call>,
    /// The variant that each variant path names, by the id of the first name of the path.
    variants: BTreeMap<NodeId, VariantRef>,
    /// For each enum item, the first variant with each name.
    variant_names: VariantNames,
    /// The next call site of the current item body.
    next_site: usize,
    /// The parameters that the names of the current signature resolved to, in order, while the
    /// walk reads a `fn` signature, else `None`. A `fn` item reads them to tell whether it is
    /// generic, and which parameters each parameter type names. A body records none, so the
    /// list holds one signature only.
    param_uses: Option<Vec<DeclId>>,
    /// The declaration of each prelude struct, in the order of `STRUCTS`.
    prelude: Vec<DeclId>,
    /// The port names of the module body or the `fn` body that the walk is in (`families`). A
    /// `comptime fn` has none.
    ports: BTreeMap<String, PortName>,
    /// What a path through an import needs.
    paths: Paths,
    /// The extern entries of the map by their keys.
    externs: package::Externs,
    /// The entry of each extern module item, by the index of the item.
    extern_entries: BTreeMap<usize, package::Extern>,
    /// The contract and the proof of each module item with an attachment, by the index of the
    /// item.
    attachments: BTreeMap<usize, (LeanRef, LeanRef)>,
    /// The implicit domain `clock` of each module item without a `domains` clause, by the index
    /// of the item.
    implicit_domains: BTreeMap<usize, DeclId>,
    /// The index of the file that the walk is in: 0 for the root.
    file: usize,
    /// The map look-ups of the item tables, the item scopes, and the paths, for the tests of
    /// the work: one for each item of a table, each binding of an item, and each step of a path.
    steps: u64,
}

/// The target of a path: a variant of an enum item, an item of a package, a prelude declaration
/// of `std::prelude`, or none after an error.
enum Path {
    Variant(usize, usize),
    Item(DeclId),
    Prelude(Target),
    None,
}

/// The kind of the target of a receiver call that is no function (section 6.2, ADR 0046), as Lean
/// `NotFn`. An import alias is a `Package`, with the path of its fix when the ordinary scoping at
/// the call finds the alias (rows 6 and 7). `Local` is a bare name that only the ordinary scoping
/// declares.
enum NotFn {
    Struct,
    Constant,
    Type,
    Module,
    Variant,
    Package(Option<String>),
    Local,
}

/// The name `_`: a hole in a reset value, and no name elsewhere (ADR 0056).
const WILD: &str = "_";

/// The `S003` text "`_` as a value" of section 6.2 (F91).
pub(crate) const WILD_TEXT: &str = "`_` is no name: `let _ = e;` discards `e`, and in a reset value `_` \
                         means no reset for a part; name a value";

/// The `S003` texts "Receiver call of" a kind of section 6.2, for the name or path `x`: a struct,
/// a constant, a type, a module, a variant, an import alias, a hidden import alias, and a local.
fn not_fn_text(x: &str, kind: &NotFn) -> String {
    match kind {
        NotFn::Struct => format!(
            "`{x}` is a struct, not a function; a receiver call `a.f()` names only a function, so \
             build a `{x}` with its constructor, or name a function after the dot"
        ),
        NotFn::Constant => format!(
            "`{x}` is a constant, not a function; a receiver call `a.f()` names only a function, \
             so write `{x}(a)` if `{x}` holds a function value, or name a function after the dot"
        ),
        NotFn::Type => format!(
            "`{x}` is a type, not a function; a receiver call `a.f()` names only a function, so \
             name a function after the dot"
        ),
        NotFn::Module => format!(
            "`{x}` is a module, not a function; a receiver call `a.f()` names only a function, so \
             name a function after the dot"
        ),
        NotFn::Variant => format!(
            "`{x}` is a variant, not a function; a receiver call `a.f()` names only a function, so \
             name a function after the dot"
        ),
        NotFn::Package(Some(w)) => format!(
            "`{x}` names a package, not a function; a receiver call `a.f()` names only a \
             function, so name a function of its package by a path, as in `a.{w}::f()`"
        ),
        NotFn::Package(None) => format!(
            "`{x}` names a package, not a function; a receiver call `a.f()` names only a \
             function, so name a function after the dot"
        ),
        NotFn::Local => format!(
            "`{x}` is a local declaration, not a function item; a receiver call `a.f()` never \
             names a local declaration, so write `{x}(a)` if `{x}` holds a function value, or \
             name a function after the dot"
        ),
    }
}

/// The reference `target` of a function, or the kind of a target that is no function.
fn as_fn(target: Target, kind: Option<NotFn>) -> Result<Target, NotFn> {
    kind.map_or(Ok(target), Err)
}

/// The text of the path `h::x::y`, or `x::y` without `h`.
fn path_name(head: Option<&Ident>, x: &Ident, y: &Ident) -> String {
    match head {
        Some(h) => format!("{}::{}::{}", h.name, x.name, y.name),
        None => format!("{}::{}", x.name, y.name),
    }
}

/// The `S003` text "No item in the package" of section 6.2 for the package `p` and the name `x`.
fn no_item_text(p: &str, x: &str) -> String {
    format!("the package `{p}` has no item `{x}`; use an item that `{p}` declares")
}

/// The `S003` text "File of a package" of section 6.2 for the stem `x` of a member of the
/// package `p`, through the import alias `z`.
fn file_of_package_text(x: &str, p: &str, z: &str) -> String {
    format!(
        "`{x}` is a file of the package `{p}`; an importer names a `pub` item without its file, \
         as in `{z}::Name`"
    )
}

/// The `S003` text "Contract path" of section 6.2 for the path `x`.
fn contract_path_text(x: &str) -> String {
    format!(
        "`{x}` is not a path `a::Name` with an import alias `a`; name the contract and the proof \
         through the import of their package"
    )
}

/// The `S003` text "Contract without Lean modules" of section 6.2 for the package `p`.
fn no_lean_text(p: &str) -> String {
    format!(
        "the package `{p}` has no Lean modules in the dependency map; add a `lean` entry for \
         `{p}` to the map"
    )
}

/// The `S003` text "Import alias as a value" of section 6.2 for the name `z`.
fn alias_value_text(z: &str) -> String {
    format!("`{z}` is not a value; an import alias names a package, so use it in a path `{z}::x`")
}

/// What the family walk of a module body knows of one port name: its family, as the position
/// of its first indexed declaration, its binder, and whether that declaration is an input, and
/// the position of its first scalar port.
#[derive(Default)]
struct PortName {
    family: Option<(Pos, DeclId, bool)>,
    scalar: Option<Pos>,
}

impl Walker {
    fn new_decl(&mut self, name: &Ident, kind: Kind, receiver: Option<usize>) -> DeclId {
        let id = DeclId(self.decls.len());
        self.decls.push(Decl {
            kind,
            receiver,
            name: name.name.clone(),
            pos: name.pos,
            generic: false,
            form: None,
        });
        self.names.insert(name.id, Target::Decl(id));
        id
    }

    fn duplicate(&mut self, name: &Ident) {
        self.duplicate_at(name, name.pos);
    }

    /// `S002` for the name at `pos`.
    fn duplicate_at(&mut self, name: &Ident, pos: Pos) {
        self.duplicates.push(Error {
            code: Code::S002,
            pos,
            message: format!("`{}` is already declared in this scope", name.name),
        });
    }

    /// `S002` for a name that the innermost scope has. The error is at the later of the two
    /// names: the family walk declares a family before the statements, so the earlier name in
    /// the source can be the one that fails.
    fn duplicate_here(&mut self, name: &Ident) {
        let at = self
            .scopes
            .here(&name.name)
            .and_then(|other| self.decls.get(other.0))
            .map_or(name.pos, |other| name.pos.max(other.pos));
        self.duplicate_at(name, at);
    }

    /// Declares an item. The items of all files take their declarations first, in index order,
    /// so the declaration of an item has the index of the item in the workspace.
    fn declare_item(&mut self, item: &Item) -> DeclId {
        let (name, kind, receiver) = match item {
            Item::Const { name, .. } => (name, Kind::Const, None),
            Item::Fn { name, params, .. } => (
                name,
                Kind::Fn,
                params.iter().position(|q| q.mode != ParamMode::Comptime),
            ),
            Item::Module { name, .. } => (name, Kind::Module, None),
            Item::Struct { name, .. } => (name, Kind::Struct, None),
            Item::Alias { name, .. } => (name, Kind::Alias, None),
            Item::Enum { name, .. } => (name, Kind::Enum, None),
            Item::Import { name, .. } => (name, Kind::Import, None),
            Item::Pub { item, .. } => return self.declare_item(item),
        };
        let id = self.new_decl(name, kind, receiver);
        if let Item::Import { dep, .. } = item {
            self.paths.deps.insert(id, dep.name.clone());
        }
        if let Item::Enum { variants, .. } = item {
            let mut names = BTreeMap::new();
            for (j, v) in variants.iter().enumerate() {
                names.entry(v.name.name.clone()).or_insert(j);
            }
            self.variant_names.insert(id, names);
        }
        id
    }

    /// Binds the name of the item `id` in the item scope of its file. A second item of one name
    /// is `S002` at the later name. When one of the two is an import, the error has the text
    /// "Second import alias", and the later item takes the name, as in Lean `bindItem`.
    fn bind_item(&mut self, name: &Ident, id: DeclId) {
        self.steps += 1;
        let Some(other) = self.scopes.item(&name.name) else {
            let _ = self.scopes.declare_item(&name.name, id);
            return;
        };
        let import = |d: DeclId| self.decls[d.0].kind == Kind::Import;
        if !import(id) && !import(other) {
            self.duplicate(name);
            return;
        }
        let b = self.decls[other.0].pos;
        let z = &name.name;
        self.duplicates.push(Error {
            code: Code::S002,
            pos: name.pos,
            message: format!(
                "`{z}` is declared here and at {}:{}; rename the import alias or the item",
                b.line, b.col
            ),
        });
        self.scopes.rebind_item(&name.name, id);
    }

    /// `S002` "Namespace name taken" for the item `id` when it is an import alias or an enum with
    /// the name of a stem of the package, as Lean `namespaces` (section 5.6, F83). It is at the
    /// name of the alias or the enum.
    fn namespace(&mut self, id: DeclId) {
        let d = &self.decls[id.0];
        if !matches!(d.kind, Kind::Import | Kind::Enum) {
            return;
        }
        let Some(file) = self.stem_file(&d.name) else {
            return;
        };
        let (pos, x) = (d.pos, d.name.clone());
        let f = self.file_path(file);
        self.duplicates.push(Error {
            code: Code::S002,
            pos,
            message: format!(
                "`{x}` is the name of the file `{f}` of this package; rename the import alias or \
                 the enum"
            ),
        });
    }

    /// The `S002` errors of the names of a package across its members, as Lean `packageNames`
    /// (section 5.6, F83). A module name is unique in the package, with or without `pub`. Thus a
    /// later module of a name in another file is "Module name twice". A `pub` name is unique in
    /// a package of the map. Thus a later `pub` item of a name in another file is "Exported name
    /// twice", unless both are modules. Two items of one file have the `S002` of their item
    /// scope. Each error is at the name of the later item in member order, and it names the
    /// first item of the name.
    fn package_names(&mut self, ids: &[Vec<DeclId>]) {
        let mut modules: BTreeMap<(usize, String), (usize, Pos)> = BTreeMap::new();
        let mut pubs: BTreeMap<(usize, String), (usize, Pos, bool)> = BTreeMap::new();
        let mut errors = Vec::new();
        for (file, ids) in ids.iter().enumerate() {
            // The file table holds each file (`resolve_files`), so the index exists.
            let package = self.paths.files[file].package;
            for &id in ids {
                let decl = &self.decls[id.0];
                let module = decl.kind == Kind::Module;
                let key = (package, decl.name.clone());
                let (x, pos) = (&decl.name, decl.pos);
                if module {
                    match modules.get(&key) {
                        Some(&(first, at)) if first != file => {
                            let f = self.file_path(first);
                            errors.push(Error {
                                code: Code::S002,
                                pos,
                                message: format!(
                                    "the module `{x}` is declared here and in `{f}` at {}:{}; a \
                                     package has one module of each name, so rename one module",
                                    at.line, at.col
                                ),
                            });
                        }
                        Some(_) => {}
                        None => {
                            modules.insert(key.clone(), (file, pos));
                        }
                    }
                }
                if package == 0 || !self.paths.pubs.get(id.0).copied().unwrap_or(false) {
                    continue;
                }
                match pubs.get(&key) {
                    Some(&(first, at, both)) if first != file && !(module && both) => {
                        let f = self.file_path(first);
                        errors.push(Error {
                            code: Code::S002,
                            pos,
                            message: format!(
                                "`{x}` is `pub` here and in `{f}` at {}:{}; a package exports \
                                 each name once, so rename one of the two items",
                                at.line, at.col
                            ),
                        });
                    }
                    Some(_) => {}
                    None => {
                        pubs.insert(key, (file, pos, module));
                    }
                }
            }
        }
        // These errors come before the errors of the walk, so at one position they win, as the
        // `S002` of Lean `packageNames` wins over the `S002` of a file.
        self.duplicates.extend(errors);
    }

    /// Declares the prelude structs and gives the names of their items their targets, past the
    /// item scope. Their names are not in the item scope, so a user item shadows them. All
    /// structs are declared first, because a field type can name a later struct.
    fn declare_prelude(&mut self, built: &[Built]) {
        let decls: Vec<DeclId> = built
            .iter()
            .map(|b| self.declare_hidden(&b.name, Kind::Struct))
            .collect();
        for b in built {
            let params: Vec<DeclId> = b
                .params
                .iter()
                .map(|p| self.declare_hidden(p, Kind::Param))
                .collect();
            for &(id, leaf) in &b.uses {
                let target = match leaf {
                    Leaf::Prim(name) => Prelude::of(name).map(Target::Prelude),
                    Leaf::Param => params.first().copied().map(Target::Decl),
                    Leaf::Struct(k) => decls.get(k).copied().map(Target::Decl),
                };
                if let Some(target) = target {
                    self.names.insert(id, target);
                }
            }
        }
        self.prelude = decls;
    }

    /// Declares a name of a prelude struct, which has no source position.
    fn declare_hidden(&mut self, name: &Ident, kind: Kind) -> DeclId {
        let id = DeclId(self.decls.len());
        self.decls.push(Decl {
            kind,
            receiver: None,
            name: name.name.clone(),
            pos: Pos::root(0, 0),
            generic: false,
            form: None,
        });
        self.names.insert(name.id, Target::Decl(id));
        id
    }

    /// Declares a name in the innermost scope. A use resolves to it only after this call.
    fn declare(&mut self, name: &Ident, kind: Kind) {
        let id = self.new_decl(name, kind, None);
        if !self.scopes.declare_local(&name.name, id) {
            self.duplicate_here(name);
        }
    }

    /// Declares the domain `clock` of the module `module` without a `domains` clause. The name
    /// has no token: its position is the module, and no node declares it.
    fn declare_implicit_domain(&mut self, pos: Pos, module: &Ident) {
        let id = DeclId(self.decls.len());
        self.decls.push(Decl {
            kind: Kind::Domain,
            receiver: None,
            name: "clock".to_owned(),
            pos,
            generic: false,
            form: None,
        });
        // The scope is new, so the name cannot repeat.
        let _ = self.scopes.declare_local("clock", id);
        if let Some(Target::Decl(item)) = self.names.get(&module.id) {
            self.implicit_domains.insert(item.0, id);
        }
    }

    fn item(&mut self, item: &mut Item) {
        match item {
            Item::Const { ty, value, .. } => {
                self.ty(ty);
                self.expr(value);
            }
            Item::Fn {
                comptime,
                name,
                params,
                ret,
                body,
                ..
            } => {
                // The parameters and the top statements of the body share one scope.
                self.scopes.open();
                let uses = self.signature(params);
                self.ty(ret);
                let in_ret = self.param_uses.take().unwrap_or_default();
                // A function is generic when it has a `comptime` parameter, or when a
                // parameter type or the result type names a parameter.
                let generic = !in_ret.is_empty()
                    || uses.iter().any(|u| !u.is_empty())
                    || params.iter().any(|q| q.mode == ParamMode::Comptime);
                let form = form::of(params, &uses, &self.names, &self.decls);
                if let Some(Target::Decl(id)) = self.names.get(&name.id) {
                    self.decls[id.0].generic = generic;
                    self.decls[id.0].form = form;
                }
                self.next_site = 0;
                self.ports.clear();
                // A helper has the scope of its own family names, as a module body has. In a
                // `comptime fn`, `typeck` rejects a port (`S006`).
                if !*comptime {
                    self.families(body);
                }
                self.stmts(body);
                self.scopes.close();
            }
            Item::Module {
                pos,
                name,
                params,
                domains,
                attach,
                body,
                ext,
            } => {
                if let Some(key) = ext {
                    self.extern_entry(name, key);
                }
                // The paths of an attachment resolve in the scope of the file, before the
                // parameters (section 5.6).
                if let Some(a) = attach {
                    self.attachment_refs(name, a);
                }
                self.scopes.open();
                // Without a `domains` clause, the module has the default domain `clock`. It
                // comes first, so a repeat of the name is an error at the later declaration.
                if domains.is_none() {
                    self.declare_implicit_domain(*pos, name);
                }
                self.params(params);
                for domain in domains.iter().flatten() {
                    self.declare(domain, Kind::Domain);
                }
                if let Some(a) = attach {
                    for x in a.contract_args.iter_mut().chain(a.proof_args.iter_mut()) {
                        self.expr(x);
                    }
                }
                self.next_site = 0;
                self.ports.clear();
                self.families(body);
                self.stmts(body);
                self.scopes.close();
            }
            Item::Struct {
                params,
                word,
                members,
                ..
            } => self.struct_item(params, word.as_mut(), members),
            Item::Alias { ty, .. } => self.ty(ty),
            Item::Enum { tag, variants, .. } => {
                self.ty(tag);
                self.variants(variants);
            }
            Item::Import { dep, .. } => {
                let known = self
                    .paths
                    .aliases
                    .get(self.file)
                    .is_some_and(|a| a.contains_key(&dep.name));
                if !known {
                    self.reject(
                        dep.pos,
                        format!(
                            "`{}` is not a dependency of this package; add it to the aliases of \
                             the package in the dependency map",
                            dep.name
                        ),
                    );
                }
            }
            Item::Pub { item, .. } => self.item(item),
        }
    }

    /// The contract and the proof of the attachment `a` of the module `name`, as Lean
    /// `contractRef` gives them.
    fn attachment_refs(&mut self, name: &Ident, a: &Attachment) {
        let contract = self.contract_ref(&a.contract_quals, &a.contract);
        let proof = self.contract_ref(&a.proof_quals, &a.proof);
        if let Some(Target::Decl(id)) = self.names.get(&name.id) {
            self.attachments.insert(id.0, (contract, proof));
        }
    }

    /// The package and the Lean name of the contract or proof path `quals::last`, in the scope
    /// of the file, as Lean `contractRef` (section 5.6, F54). A path of two parts `a::C` with an
    /// import alias `a` gives the index of the package of `a` and the Lean name `N.C`, with the
    /// Lean namespace `N` of its `lean` entry. Another path is `S003` "Contract path" at its
    /// start. A package without a `lean` entry is `S003` "Contract without Lean modules" at `a`.
    /// An import of an unknown dependency has its own `S003`, so its path adds none.
    fn contract_ref(&mut self, quals: &[Ident], last: &Ident) -> LeanRef {
        self.steps += 3;
        let none = LeanRef {
            package: 0,
            name: String::new(),
        };
        let import = match quals {
            [a] => self
                .scopes
                .lookup(&a.name)
                .filter(|id| self.decls[id.0].kind == Kind::Import)
                .map(|id| (a, id)),
            _ => None,
        };
        let Some((a, import)) = import else {
            let start = quals.first().unwrap_or(last);
            let mut x = String::new();
            for q in quals {
                x.push_str(&q.name);
                x.push_str("::");
            }
            x.push_str(&last.name);
            self.reject(start.pos, contract_path_text(&x));
            return none;
        };
        let index = self
            .paths
            .deps
            .get(&import)
            .and_then(|dep| self.paths.aliases.get(self.file)?.get(dep))
            .copied();
        let Some(index) = index else {
            return none;
        };
        if let Some(ns) = self.paths.namespaces.get(&index) {
            return LeanRef {
                package: index,
                name: format!("{ns}.{}", last.name),
            };
        }
        let package = self.paths.packages.get(index).cloned().unwrap_or_default();
        self.reject(a.pos, no_lean_text(&package));
        none
    }

    /// The extern entry of the map for the key of the extern module `name`. A key without an
    /// entry is `S003` "Unknown extern key" at the string.
    fn extern_entry(&mut self, name: &Ident, key: &Key) {
        self.steps += 1;
        let Some(entry) = self.externs.get(&key.key).cloned() else {
            self.reject(
                key.pos,
                format!(
                    "the dependency map has no extern `\"{}\"`; add the key to the map, or use a \
                     key that the map lists",
                    key.key
                ),
            );
            return;
        };
        if let Some(Target::Decl(id)) = self.names.get(&name.id) {
            self.extern_entries.insert(id.0, entry);
        }
    }

    /// A variant name is in no scope: only a second variant with the name is an error.
    fn variants(&mut self, variants: &mut [Variant]) {
        let mut seen = BTreeSet::new();
        for variant in variants {
            if !seen.insert(variant.name.name.as_str()) {
                self.duplicates.push(Error {
                    code: Code::S002,
                    pos: variant.name.pos,
                    message: format!(
                        "the variant `{}` is already declared in this enum; rename one of the \
                         two variants",
                        variant.name.name
                    ),
                });
            }
            for ty in &mut variant.payload {
                self.ty(ty);
            }
            self.expr(&mut variant.tag);
        }
    }

    /// The parameters of a `fn` item. A parameter type can use the parameters before it. The
    /// result holds, for each parameter, the parameters that its type names. The record of the
    /// uses stays on for the result type, and the item ends it.
    fn signature(&mut self, params: &mut [Param]) -> Vec<Vec<DeclId>> {
        let mut uses = Vec::with_capacity(params.len());
        for param in params {
            self.param_uses = Some(Vec::new());
            self.ty(&mut param.ty);
            uses.push(self.param_uses.take().unwrap_or_default());
            self.declare(&param.name, Kind::Param);
        }
        self.param_uses = Some(Vec::new());
        uses
    }

    /// A parameter type can use the parameters before it.
    fn params(&mut self, params: &mut [Param]) {
        for param in params {
            self.ty(&mut param.ty);
            self.declare(&param.name, Kind::Param);
        }
    }

    /// A struct item. The parameters, the word type, the bounds, and the field types share one
    /// scope.
    fn struct_item(
        &mut self,
        params: &mut [Param],
        word: Option<&mut TypeExpr>,
        members: &mut [Member],
    ) {
        self.scopes.open();
        self.params(params);
        if let Some(word) = word {
            self.ty(word);
        }
        self.fields(members);
        self.scopes.close();
    }

    /// The members of a struct, as Lean `members`. A field name is in no scope: only a second
    /// field with the name is an error. Reserved bits have no name. Each member resolves in
    /// declaration order: its bit range, then the type of a field (ADR 0057).
    fn fields(&mut self, members: &mut [Member]) {
        let mut seen = BTreeSet::new();
        for member in members {
            match member {
                Member::Field(field) => {
                    if !seen.insert(field.name.name.as_str()) {
                        self.duplicates.push(Error {
                            code: Code::S002,
                            pos: field.name.pos,
                            message: format!("the field `{}` is already declared", field.name.name),
                        });
                    }
                    if let Some(range) = &mut field.range {
                        self.bit_range(range);
                    }
                    self.ty(&mut field.ty);
                }
                Member::Reserved { range, .. } => self.bit_range(range),
            }
        }
    }

    /// The bounds of a bit range of a layout record, `hi` first.
    fn bit_range(&mut self, range: &mut BitRange) {
        self.expr(&mut range.hi);
        if let Some(lo) = &mut range.lo {
            self.expr(lo);
        }
    }

    /// The family walk of a module body or of the body of a `fn` without `comptime` (section
    /// 5.6): one pre-order walk of each statement at
    /// each block depth, before the statements resolve. It enters a block, both arms of a
    /// `comptime if`, and the body of a `comptime for`, and no nested item. An explicit stack
    /// holds the open lists, so a deep nest of blocks needs no recursion.
    fn families(&mut self, body: &[Stmt]) {
        let mut open = vec![body.iter()];
        while let Some(list) = open.last_mut() {
            let Some(stmt) = list.next() else {
                open.pop();
                continue;
            };
            match stmt {
                Stmt::Input { name, form, .. } => self.see_form(name, form, true),
                Stmt::Output { name, form, .. } => self.see_form(name, form, false),
                Stmt::CtIf { yes, no, .. } => {
                    if let Some(no) = no {
                        open.push(no.iter());
                    }
                    open.push(yes.iter());
                }
                Stmt::CtFor { body, .. } | Stmt::Block { body, .. } => open.push(body.iter()),
                _ => {}
            }
        }
    }

    /// The family walk sees a port of the form `form`. A port with an `as` key is no port name of
    /// the walk: its binder is a name of the body only.
    fn see_form(&mut self, name: &Ident, form: &PortForm, input: bool) {
        match form {
            PortForm::Scalar => self.see_port(name, false, input),
            PortForm::Indexed(_) => self.see_port(name, true, input),
            PortForm::Keyed(_) => {}
        }
    }

    /// The family walk sees the port name `name`, with a key if `indexed`, as an input if
    /// `input`. The walk runs in source order, so each `S002` is at the later name. The first
    /// indexed declaration of a name takes a declaration and binds the family in the scope of
    /// the body.
    fn see_port(&mut self, name: &Ident, indexed: bool, input: bool) {
        let seen = self.ports.get(name.name.as_str());
        let (family, scalar) = seen.map_or((None, None), |e| (e.family, e.scalar));
        let clash = match (indexed, family, scalar) {
            (false, Some((b, ..)), _) | (true, _, Some(b)) => Some((false, b)),
            (true, Some((b, _, first)), None) if first != input => Some((true, b)),
            _ => None,
        };
        if let Some((directions, b)) = clash {
            let x = &name.name;
            let (line, col) = (b.line, b.col);
            self.duplicates.push(if directions {
                Error {
                    code: Code::S002,
                    pos: name.pos,
                    message: format!(
                        "the port family `{x}` has an input entry and an output entry, here and \
                         at {line}:{col}; give the entries of one direction another name"
                    ),
                }
            } else {
                Error {
                    code: Code::S002,
                    pos: name.pos,
                    message: format!(
                        "`{x}` names a port family and a scalar port, here and at {line}:{col}; \
                         use one form for the name"
                    ),
                }
            });
        }
        if !indexed {
            if scalar.is_none() {
                self.note(&name.name, |e| e.scalar = Some(name.pos));
            }
            return;
        }
        if family.is_none() {
            let id = self.new_decl(name, Kind::Family { input }, None);
            if !self.scopes.declare_local(&name.name, id) {
                self.duplicate_here(name);
            }
            self.note(&name.name, |e| e.family = Some((name.pos, id, input)));
        }
    }

    /// Changes the entry of the port name. The first sight of the name makes the entry, so a
    /// name is copied once, not once for each use.
    fn note(&mut self, name: &str, change: impl FnOnce(&mut PortName)) {
        if let Some(entry) = self.ports.get_mut(name) {
            change(entry);
        } else {
            let mut entry = PortName::default();
            change(&mut entry);
            self.ports.insert(name.to_owned(), entry);
        }
    }

    /// The statement `input name[k]: T;` or `output name[k]: T;`, and the same without a key.
    /// An indexed declaration of a module body takes its family, and binds the name in its own
    /// block too (section 5.6). Another port declares a local.
    /// The domain annotation `in d` of a declaration: a name in the scope of an expression
    /// (slice 6b).
    fn domain(&mut self, domain: Option<&Ident>) {
        if let Some(d) = domain {
            self.value_name(d.pos, d.id, &d.name);
        }
    }

    fn port(
        &mut self,
        name: &Ident,
        form: &mut PortForm,
        ty: &mut TypeExpr,
        domain: Option<&Ident>,
        kind: Kind,
    ) {
        if let PortForm::Indexed(key) = form {
            self.expr(key);
        }
        self.ty(ty);
        self.domain(domain);
        if let PortForm::Keyed(key) = form {
            self.expr(key);
        }
        let family = matches!(form, PortForm::Indexed(_))
            .then(|| self.ports.get(name.name.as_str()))
            .flatten()
            .and_then(|e| e.family);
        let Some((_, id, _)) = family else {
            self.declare(name, kind);
            return;
        };
        self.names.insert(name.id, Target::Decl(id));
        match self.scopes.here(&name.name) {
            Some(bound) if bound == id => {}
            Some(_) => self.duplicate_here(name),
            None => {
                let _ = self.scopes.declare_local(&name.name, id);
            }
        }
    }

    fn stmts(&mut self, stmts: &mut [Stmt]) {
        for stmt in stmts {
            self.stmt(stmt);
        }
    }

    fn block(&mut self, stmts: &mut [Stmt]) {
        self.scopes.open();
        self.stmts(stmts);
        self.scopes.close();
    }

    /// A declaration of a register, a wire, a memory, or a port. Its name is in scope after it.
    fn resource_stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Reg {
                name,
                ty,
                domain,
                init,
                ..
            } => {
                self.ty(ty);
                self.domain(domain.as_ref());
                if let Some(init) = init {
                    self.reset_expr(init);
                }
                self.declare(name, Kind::Reg);
            }
            Stmt::Wire {
                name, ty, domain, ..
            } => {
                self.ty(ty);
                self.domain(domain.as_ref());
                self.declare(name, Kind::Wire);
            }
            Stmt::Mem {
                name,
                word,
                depth,
                domain,
                ..
            } => {
                self.ty(word);
                self.expr(depth);
                self.domain(domain.as_ref());
                self.declare(name, Kind::Mem);
            }
            Stmt::Input {
                name,
                form,
                ty,
                domain,
                ..
            } => self.port(name, form, ty, domain.as_ref(), Kind::Input),
            Stmt::Output {
                name,
                form,
                ty,
                domain,
                ..
            } => self.port(name, form, ty, domain.as_ref(), Kind::Output),
            _ => {}
        }
    }

    /// A name is in scope after its statement, so the type and the value cannot use it.
    fn stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Local {
                name, ty, value, ..
            } => {
                if let Some(ty) = ty {
                    self.ty(ty);
                }
                self.expr(value);
                // A `let` with the binder `_` discards its value, so it binds no name (F91).
                if name.name == WILD {
                    self.new_decl(name, Kind::Local, None);
                } else {
                    self.declare(name, Kind::Local);
                }
            }
            Stmt::Assign { target, value, .. } | Stmt::Connect { target, value, .. } => {
                self.expr(target);
                self.expr(value);
            }
            Stmt::Reg { .. }
            | Stmt::Wire { .. }
            | Stmt::Mem { .. }
            | Stmt::Input { .. }
            | Stmt::Output { .. } => self.resource_stmt(stmt),
            Stmt::Inst {
                name,
                quals,
                module,
                args,
                map,
                ..
            } => {
                if quals.is_empty() {
                    self.module_name(module.pos, module.id, &module.name);
                } else {
                    self.module_path(quals, module);
                }
                for arg in args {
                    self.expr(arg);
                }
                // The domain value of an entry resolves as an expression; its formal resolves in
                // pass 5.
                for b in map.iter().flatten() {
                    self.domain(Some(&b.actual));
                }
                self.declare(name, Kind::Instance);
            }
            Stmt::Ret { value, .. } => {
                if let Some(value) = value {
                    self.expr(value);
                }
            }
            Stmt::CtIf { cond, yes, no, .. } => {
                self.expr(cond);
                self.block(yes);
                if let Some(no) = no {
                    self.block(no);
                }
            }
            Stmt::CtFor {
                var, lo, hi, body, ..
            } => {
                self.expr(lo);
                self.expr(hi);
                // The variable and the top statements of the body share one scope.
                self.scopes.open();
                self.declare(var, Kind::Loop);
                self.stmts(body);
                self.scopes.close();
            }
            Stmt::Block { body, .. } => self.block(body),
            Stmt::Expr { value, .. } => self.expr(value),
            Stmt::Alias { name, ty, .. } => {
                self.ty(ty);
                self.declare(name, Kind::Alias);
            }
        }
    }

    /// The reset value of a `reg` (ADR 0056, F92, Lean `resetExpr`). The name `_` at a hole
    /// position is a hole, and it binds to nothing. The hole positions are the value itself, the
    /// value of an entry and the base of a record literal at a hole position, an element of an
    /// array or a tuple literal at a hole position, and the body of an array comprehension at a
    /// hole position. Each other form resolves as an expression does, so a `_` there is `S003`
    /// "`_` as a value". The parts resolve in the order of `expr`.
    fn reset_expr(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Name { name, .. } if name == WILD => {}
            Expr::Record {
                head, fields, base, ..
            } => {
                self.expr(head);
                for value in fields
                    .iter_mut()
                    .map(|f| &mut f.value)
                    .chain(base.as_deref_mut())
                {
                    self.reset_expr(value);
                }
            }
            Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
                for elem in elems {
                    self.reset_expr(elem);
                }
            }
            Expr::Compr {
                var, lo, hi, body, ..
            } => {
                self.expr(lo);
                self.expr(hi);
                self.scopes.open();
                self.declare(var, Kind::Loop);
                self.reset_expr(body);
                self.scopes.close();
            }
            _ => self.expr(expr),
        }
    }

    fn ty(&mut self, ty: &mut TypeExpr) {
        match ty {
            TypeExpr::Name { pos, id, name } => self.type_name(*pos, *id, name),
            TypeExpr::Path {
                pos,
                head,
                qual,
                name,
            } => {
                let (pos, x, id) = (*pos, path_name(head.as_ref(), qual, name), qual.id);
                match self.path_ref(pos, head.as_ref(), qual, name) {
                    Path::Item(j) => {
                        if !self.is_type(Target::Decl(j)) {
                            self.reject(pos, format!("`{x}` is not a type"));
                        }
                        self.names.insert(id, Target::Decl(j));
                    }
                    Path::Prelude(t) => {
                        if !self.is_type(t) {
                            self.reject(pos, format!("`{x}` is not a type"));
                        }
                        self.names.insert(id, t);
                    }
                    Path::Variant(..) => self.reject(pos, format!("`{x}` is not a type")),
                    Path::None => {}
                }
                *ty = TypeExpr::Name { pos, id, name: x };
            }
            TypeExpr::Index { base, args, .. } => {
                self.ty(base);
                let inst = matches!(&**base, TypeExpr::Name { id, .. }
                    if self.names.get(id) == Some(&Target::Prelude(Prelude::Instance)));
                self.index_args(inst, args);
            }
            TypeExpr::Unit { .. } => {}
            TypeExpr::Tuple { elems, .. } => {
                for elem in elems {
                    self.ty(elem);
                }
            }
            TypeExpr::Array { elem, len, .. } => {
                self.ty(elem);
                self.expr(len);
            }
            TypeExpr::Fn { params, ret, .. } => self.fn_type(params, ret),
            // The operands resolve as in an expression, so a parameter in them makes a `fn`
            // generic: `fn f(x: UInt[8]) -> @TypeOf(x)`.
            TypeExpr::Builtin { args, .. } => {
                for operand in args.operands_mut() {
                    self.expr(operand);
                }
            }
            // The callee is the expression of the same text, so it resolves by the scoping of an
            // expression (design section 5.6).
            TypeExpr::Call {
                id, callee, args, ..
            } => self.call(*id, callee, args),
        }
    }

    /// The parameter types and the result type of a function type. They declare no name.
    fn fn_type(&mut self, params: &mut [FnParam], ret: &mut TypeExpr) {
        for param in params {
            self.ty(&mut param.ty);
        }
        self.ty(ret);
    }

    /// A call node with the id `id`: its call site, then its callee and its arguments.
    fn call(&mut self, id: NodeId, callee: &mut Expr, args: &mut [Expr]) {
        self.site(id);
        self.expr(callee);
        for arg in args {
            self.expr(arg);
        }
    }

    fn expr(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Num { .. } | Expr::Bool { .. } | Expr::Str { .. } | Expr::Unit { .. } => {}
            Expr::Name { pos, id, name } => self.value_name(*pos, *id, name),
            Expr::Unary { arg, .. } => self.expr(arg),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            Expr::Cond { cond, yes, no, .. } => {
                self.expr(cond);
                self.expr(yes);
                self.expr(no);
            }
            Expr::Call {
                pos,
                id,
                callee,
                args,
            } => {
                self.call(*id, callee, args);
                // A path that stays a path is a variant. A variant constructor is one node at the
                // start of its path, also in parentheses (design section 6.2, Lean `pathCall`).
                if let Expr::Path { pos: at, .. } = &**callee {
                    *pos = *at;
                }
            }
            Expr::Method {
                id,
                recv,
                callee,
                args,
                ..
            } => {
                self.site(*id);
                self.expr(recv);
                self.method(callee);
                self.bind_receiver(*id, callee.name());
                for arg in args {
                    self.expr(arg);
                }
            }
            Expr::Index { base, args, .. } => {
                self.expr(base);
                let inst = matches!(&**base, Expr::Name { id, .. }
                    if self.names.get(id) == Some(&Target::Prelude(Prelude::Instance)));
                self.index_args(inst, args);
            }
            Expr::Field { base, .. } | Expr::Select { base, .. } => self.expr(base),
            Expr::Range { base, hi, lo, .. } => {
                self.expr(base);
                self.expr(hi);
                self.expr(lo);
            }
            // The name of an entry stays a name: pass 5 finds its field (F85).
            Expr::Record {
                head, fields, base, ..
            } => {
                self.expr(head);
                for value in fields
                    .iter_mut()
                    .map(|f| &mut f.value)
                    .chain(base.as_deref_mut())
                {
                    self.expr(value);
                }
            }
            // The bounds resolve outside the scope of the binder, as in a `comptime for` (F90).
            Expr::Compr {
                var, lo, hi, body, ..
            } => {
                self.expr(lo);
                self.expr(hi);
                self.scopes.open();
                self.declare(var, Kind::Loop);
                self.expr(body);
                self.scopes.close();
            }
            Expr::ArrayType { elem, len, .. } => {
                self.ty(elem);
                self.expr(len);
            }
            Expr::FnType { params, ret, .. } => self.fn_type(params, ret),
            Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => {
                for elem in elems {
                    self.expr(elem);
                }
            }
            Expr::Builtin { args, .. } => {
                for operand in args.operands_mut() {
                    self.expr(operand);
                }
            }
            Expr::Path { .. } => self.value_path(expr),
            Expr::Match { scrut, arms, .. } => {
                self.expr(scrut);
                for arm in arms {
                    self.arm(arm);
                }
            }
        }
    }

    /// A path in an expression. A variant keeps its path node, with the first two parts of a
    /// path of three parts in its `ty`. An item of a package becomes a name node with the text of
    /// the path, as the resolved form of Lean has it.
    fn value_path(&mut self, expr: &mut Expr) {
        let Expr::Path {
            pos,
            head,
            ty,
            variant,
        } = expr
        else {
            return;
        };
        let pos = *pos;
        match self.path_ref(pos, head.as_ref(), ty, variant) {
            Path::Variant(item, index) => {
                self.variants.insert(ty.id, VariantRef { item, index });
                if let Some(h) = head.take() {
                    ty.name = format!("{}::{}", h.name, ty.name);
                }
            }
            target => {
                let x = path_name(head.as_ref(), ty, variant);
                if let Path::Item(j) = target {
                    if self.is_module(Target::Decl(j)) {
                        self.reject(
                            pos,
                            format!("`{x}` is not a value; a module is used only in an `instance`"),
                        );
                    }
                    self.bind(ty.id, Target::Decl(j));
                }
                if let Path::Prelude(t) = target {
                    self.bind(ty.id, t);
                }
                *expr = Expr::Name {
                    pos,
                    id: ty.id,
                    name: x,
                };
            }
        }
    }

    /// The arguments of an index. The first argument of the prelude `Instance` (`inst`) resolves
    /// by the ordinary scoping to a module item. Another first argument is `S003` at its start.
    /// That error replaces each `S003` in the argument, as Lean `indexArgs` does.
    fn index_args(&mut self, inst: bool, args: &mut [Expr]) {
        let Some((first, rest)) = args.split_first_mut() else {
            return;
        };
        if inst {
            self.module_argument(first);
        } else {
            self.expr(first);
        }
        for arg in rest {
            self.expr(arg);
        }
    }

    fn module_argument(&mut self, arg: &mut Expr) {
        if let Expr::Name { id, name, .. } = arg
            && let Some(module) = self.scopes.lookup(name)
            && self.decls[module.0].kind == Kind::Module
        {
            self.names.insert(*id, Target::Decl(module));
            return;
        }
        let before = self.unresolved.len();
        // A path to a module item of a package is a module. A path with its own `S003` keeps
        // it.
        if let Expr::Path {
            pos,
            head,
            ty,
            variant,
        } = arg
        {
            let pos = *pos;
            match self.path_ref(pos, head.as_ref(), ty, variant) {
                Path::Item(j) if self.is_module(Target::Decl(j)) => {
                    self.names.insert(ty.id, Target::Decl(j));
                    let name = path_name(head.as_ref(), ty, variant);
                    *arg = Expr::Name {
                        pos,
                        id: ty.id,
                        name,
                    };
                    return;
                }
                Path::None => return,
                _ => {}
            }
        }
        // A name stays unresolved: it is the placeholder of Lean.
        if !matches!(arg, Expr::Name { .. } | Expr::Path { .. }) {
            self.expr(arg);
        }
        self.unresolved.truncate(before);
        self.reject(arg.pos(), INSTANCE_TEXT.to_owned());
    }

    /// An arm. Its patterns resolve in list order (`pattern`). The binders are locals of a new
    /// scope that holds only the value of the arm, so a binder shadows an outer name, and a
    /// second binder with one name is `S002`.
    fn arm(&mut self, arm: &mut Arm) {
        self.scopes.open();
        for pat in &mut arm.pats {
            self.pattern(pat);
        }
        self.expr(&mut arm.value);
        self.scopes.close();
    }

    /// A pattern. The path of a variant pattern resolves as a variant path in an expression, and
    /// its binders are locals of the current scope.
    fn pattern(&mut self, pat: &mut Pattern) {
        match pat {
            Pattern::Variant {
                pos,
                head,
                ty,
                variant,
                binders,
            } => {
                let pos = *pos;
                match self.path_ref(pos, head.as_ref(), ty, variant) {
                    Path::Variant(item, index) => {
                        self.variants.insert(ty.id, VariantRef { item, index });
                    }
                    Path::Item(_) | Path::Prelude(_) => {
                        let x = path_name(head.as_ref(), ty, variant);
                        self.reject(
                            pos,
                            format!("`{x}` is not a variant; a pattern names a variant, for example `E::V`"),
                        );
                    }
                    Path::None => {}
                }
                if let Some(h) = head.take() {
                    ty.name = format!("{}::{}", h.name, ty.name);
                }
                for binder in binders.iter().flatten() {
                    self.declare(binder, Kind::Local);
                }
            }
            Pattern::Wild { .. } | Pattern::Int { .. } | Pattern::Bool { .. } => {}
        }
    }

    /// The target of the path `x::y`, or `h::x::y` with the first part `h`, at `pos`, as Lean
    /// `pathRef` (section 5.6). The first part resolves by the rule "Head of a path" (F83). Its
    /// order is an import alias of the file, a stem of the package, an enum of the file, and then
    /// `std`. A local never names it, because a local has no items. An import alias `a`
    /// gives the item of `a::x` (`package_item`), and a stem gives the item of `stem::x`
    /// (`member_item`). In a path of three parts that item must be an enum, with the variant of
    /// `a::E::V`. An enum `E` gives the variant of `E::V`. Each other prefix is `S003` "Path
    /// without an enum" at `pos`. Its `{x}` is the first part, or the first two parts when the
    /// first part resolves. Each step is one look-up in a map, so a path takes work in its
    /// length.
    fn path_ref(&mut self, pos: Pos, head: Option<&Ident>, x: &Ident, y: &Ident) -> Path {
        self.steps += 1;
        let first = head.unwrap_or(x);
        let inner = if head.is_some() { x } else { y };
        let item = self
            .scopes
            .item(&first.name)
            .filter(|id| id.0 < self.paths.pubs.len());
        let kind = item.map(|id| self.decls[id.0].kind);
        if let (Some(i), Some(Kind::Import)) = (item, kind) {
            let found = self.package_item(i, inner);
            return self.through(found, pos, head, x, y);
        }
        if let Some(file) = self.stem_file(&first.name) {
            let found = self.member_item(file, inner);
            return self.through(found, pos, head, x, y);
        }
        match (item, kind, head) {
            (Some(i), Some(Kind::Enum), None) => self.variant_of(i, None, x, y),
            (Some(_), Some(Kind::Enum), Some(h)) => {
                self.not_enum(pos, &format!("{}::{}", h.name, x.name), &y.name)
            }
            _ if first.name == STD => self.std_path(head, x, y),
            (_, _, None) => self.not_enum(pos, &x.name, &y.name),
            (_, _, Some(a)) => self.not_enum(pos, &a.name, &x.name),
        }
    }

    /// The target of a path whose first part names a package or a member, with the item `found`
    /// of its second part: the item of a path of two parts, or the variant `y` of the enum
    /// `found` in a path of three parts.
    fn through(
        &mut self,
        found: Option<DeclId>,
        pos: Pos,
        head: Option<&Ident>,
        x: &Ident,
        y: &Ident,
    ) -> Path {
        match (found, head) {
            (Some(j), None) => Path::Item(j),
            (Some(j), Some(_)) if self.decls[j.0].kind == Kind::Enum => {
                self.variant_of(j, head, x, y)
            }
            (Some(_), Some(h)) => self.not_enum(pos, &format!("{}::{}", h.name, x.name), &y.name),
            (None, _) => Path::None,
        }
    }

    /// The file of the member of the package of the current file with the stem `name`, as the
    /// stems of Lean `File`. A package file and a one-file root have no stem.
    fn stem_file(&self, name: &str) -> Option<usize> {
        let k = self.paths.files.get(self.file)?.package;
        self.paths.stems.get(k)?.get(name).copied()
    }

    /// The item `x` of the member with the file index `file` of the own package, as Lean
    /// `memberItem` (section 5.6, F83). Each item of the member counts, with or without `pub`.
    /// An import alias is no item of a path, so a name that the member does not declare, or that
    /// names an import alias, is `S003` "No item in the file" at `x`.
    fn member_item(&mut self, file: usize, name: &Ident) -> Option<DeclId> {
        self.steps += 2;
        let found = self
            .paths
            .tables
            .get(file)
            .and_then(|table| table.get(&name.name))
            .copied()
            .filter(|j| self.decls[j.0].kind != Kind::Import);
        if found.is_none() {
            // The path of the file is copied only for the error.
            let f = self.file_path(file);
            let x = &name.name;
            self.reject(
                name.pos,
                format!("the file `{f}` has no item `{x}`; use an item that `{f}` declares"),
            );
        }
        found
    }

    /// The path of the file `file` as its error line prints it (section 6.2).
    fn file_path(&self, file: usize) -> String {
        let path = self.paths.files.get(file).and_then(|f| f.path.clone());
        path.unwrap_or_default()
    }

    /// The target of a path of the built-in package `std`, with the parts after `std`, as Lean
    /// `stdPath` (section 5.6). Only `std::prelude::y` with a prelude name `y` has a target. Each
    /// other path is `S003` "No item in the package" at its second part, and at `y` when only `y`
    /// is no prelude name. The prelude look-up is one step.
    fn std_path(&mut self, head: Option<&Ident>, x: &Ident, y: &Ident) -> Path {
        self.steps += 1;
        let missing = match head {
            None => y,
            Some(_) if x.name != NAMESPACE => x,
            Some(_) => match self.prelude_target(&y.name) {
                Some(target) => return Path::Prelude(target),
                None => y,
            },
        };
        self.reject(missing.pos, no_item_text(STD, &missing.name));
        Path::None
    }

    /// `S003` "Path without an enum" at `pos` for the path `x::y`.
    fn not_enum(&mut self, pos: Pos, x: &str, y: &str) -> Path {
        self.reject(
            pos,
            format!(
                "`{x}` is not an enum, an import, or a file of this package, so `{x}::{y}` names \
                 nothing; use the name of an enum, an import, or a file"
            ),
        );
        Path::None
    }

    /// The variant `y` of the enum item `item`, which prints as `h::x`, or `x` without `h`. A
    /// name that is no variant is `S003` at `y`, and the result is then the variant 0. The text
    /// of the enum is made only for the error.
    fn variant_of(&mut self, item: DeclId, head: Option<&Ident>, x: &Ident, y: &Ident) -> Path {
        self.steps += 1;
        let index = self
            .variant_names
            .get(&item)
            .and_then(|names| names.get(&y.name))
            .copied();
        if index.is_none() {
            let shown = match head {
                Some(h) => format!("{}::{}", h.name, x.name),
                None => x.name.clone(),
            };
            self.reject(
                y.pos,
                format!(
                    "`{shown}` has no variant `{}`; use a variant that `{shown}` declares",
                    y.name
                ),
            );
        }
        Path::Variant(item.0, index.unwrap_or(0))
    }

    /// The item `x` of the package of the import item `i` (section 5.6), as Lean `pkgItem`. An
    /// import alias is no item of the exports, so there is no re-export. A name that the package
    /// does not declare is `S003` "No item in the package" at `x`. A stem of a member of the
    /// package is "File of a package" instead (F83). An item without `pub` is `S003` "Private
    /// item" at `x`. An import of an unknown dependency has its own `S003` at the import, so its
    /// paths add none.
    fn package_item(&mut self, import: DeclId, name: &Ident) -> Option<DeclId> {
        self.steps += 2;
        let dep = self.paths.deps.get(&import)?;
        let index = *self.paths.aliases.get(self.file)?.get(dep)?;
        let found = self
            .paths
            .exports
            .get(index + 1)
            .and_then(|table| table.get(&name.name))
            .copied();
        if let Some(item) = found
            && self.paths.pubs.get(item.0).copied().unwrap_or(false)
        {
            return Some(item);
        }
        // The package name is copied only for the error.
        let package = self.paths.packages.get(index).cloned().unwrap_or_default();
        let x = &name.name;
        let stem = self.paths.stems.get(index + 1);
        let message = if found.is_some() {
            format!(
                "`{x}` is private to the package `{package}`; mark it `pub` in `{package}`, or use \
                 a `pub` item"
            )
        } else if stem.is_some_and(|s| s.contains_key(x)) {
            let z = self.decls.get(import.0).map_or("", |d| d.name.as_str());
            file_of_package_text(x, &package, z)
        } else {
            no_item_text(&package, x)
        };
        self.reject(name.pos, message);
        None
    }

    /// The module path `quals::module` of an `instance`, as Lean `moduleRef`. A path that names
    /// no module item of a package is `S003` at its first part. The module then holds the whole
    /// path at the position of its first part, as the resolved form of Lean does.
    fn module_path(&mut self, quals: &mut Vec<Ident>, module: &mut Ident) {
        let Some(a) = quals.first() else {
            return;
        };
        let (head, x) = match quals.get(1) {
            Some(b) => (Some(a), b),
            None => (None, a),
        };
        let pos = a.pos;
        let text = path_name(head, x, module);
        match self.path_ref(pos, head, x, module) {
            Path::Item(j) if self.is_module(Target::Decl(j)) => {
                self.names.insert(module.id, Target::Decl(j));
            }
            Path::None => {}
            _ => self.reject(pos, format!("`{text}` is not a module")),
        }
        module.name = text;
        module.pos = pos;
        quals.clear();
    }

    /// Gives the call node or the method node with the id the next call site of the body.
    fn site(&mut self, id: NodeId) {
        let site = self.next_site;
        self.calls.insert(
            id,
            Call {
                site,
                receiver: None,
            },
        );
        self.next_site += 1;
    }

    /// Records the parameter that the receiver of the method node `id` binds to, from the
    /// function that its name points to.
    fn bind_receiver(&mut self, id: NodeId, name: &Ident) {
        let receiver = match self.names.get(&name.id) {
            Some(Target::Decl(d)) => self.decls[d.0].receiver,
            Some(Target::Prelude(p)) => p.receiver(),
            None => None,
        };
        if let Some(call) = self.calls.get_mut(&id) {
            call.receiver = receiver;
        }
    }

    /// The function of the receiver call with the callee `callee` (section 5.6, ADR 0046), as
    /// Lean `method`. A name resolves in the item scope, then in the prelude, and never to a
    /// local. A path resolves as the callee path of a plain call (`path_ref`), so a local never
    /// hides an import alias in it. Its target must be a function only when the path resolves without
    /// an error, so the error of the path stays the error of the call. A path to a function
    /// becomes a name with the text of the path, as the callee of a plain call does. Each target
    /// that is no function is `S003` at the name or the start of the path (`not_fn_text`). A
    /// path after the dot never continues, so its fix never names a path.
    fn method(&mut self, callee: &mut Callee) {
        let Callee::Path {
            pos,
            head,
            ty,
            variant,
        } = callee
        else {
            return self.method_name(callee.name());
        };
        let pos = *pos;
        // `variant_of` gives the variant 0 after its error, which a type path needs, so the count
        // of the errors tells whether the path resolved.
        let before = self.unresolved.len();
        let path = self.path_ref(pos, head.as_ref(), ty, variant);
        if self.unresolved.len() != before {
            return;
        }
        let kind = match path {
            Path::Variant(..) => Err(NotFn::Variant),
            Path::Item(j) => as_fn(Target::Decl(j), self.item_kind(j, None)),
            Path::Prelude(target) => as_fn(target, self.prelude_kind(target)),
            // An import of an unknown dependency has its own `S003`, so its path adds none.
            Path::None => return,
        };
        let name = path_name(head.as_ref(), ty, variant);
        match kind {
            Ok(target) => {
                self.names.insert(ty.id, target);
                let id = ty.id;
                *callee = Callee::Name(Ident { pos, id, name });
            }
            Err(k) => self.reject(pos, not_fn_text(&name, &k)),
        }
    }

    /// A bare name `name` after the dot. A name that the item scope and the prelude do not
    /// declare is "Receiver call of a local" when the ordinary scoping declares it, else the
    /// text of an undeclared name. The name `std` without an item is the package `std::prelude`.
    fn method_name(&mut self, name: &Ident) {
        let found = self.scopes.lookup(&name.name);
        let kind = match self.scopes.item(&name.name) {
            Some(id) => {
                let fix = (found == Some(id)).then(|| name.name.clone());
                as_fn(Target::Decl(id), self.item_kind(id, fix))
            }
            None => match self.prelude_target(&name.name) {
                Some(target) => as_fn(target, self.prelude_kind(target)),
                None if name.name == STD => Err(NotFn::Package(
                    found.is_none().then(|| format!("{STD}::{NAMESPACE}")),
                )),
                None if found.is_some() => Err(NotFn::Local),
                None => return self.unknown(name.pos, &name.name),
            },
        };
        match kind {
            Ok(target) => {
                self.names.insert(name.id, target);
            }
            Err(k) => self.reject(name.pos, not_fn_text(&name.name, &k)),
        }
    }

    /// The kind of the item `id` after the dot, or `None` for a function, as Lean `itemKind`. An
    /// import alias is a package with the fix `fix`. The item scope and a path hold only items.
    fn item_kind(&self, id: DeclId, fix: Option<String>) -> Option<NotFn> {
        match self.decls[id.0].kind {
            Kind::Fn => None,
            Kind::Const => Some(NotFn::Constant),
            Kind::Struct => Some(NotFn::Struct),
            Kind::Alias | Kind::Enum => Some(NotFn::Type),
            Kind::Module => Some(NotFn::Module),
            Kind::Import => Some(NotFn::Package(fix)),
            Kind::Param
            | Kind::Local
            | Kind::Loop
            | Kind::Reg
            | Kind::Wire
            | Kind::Mem
            | Kind::Input
            | Kind::Output
            | Kind::Family { .. }
            | Kind::Instance
            | Kind::Domain => unreachable!("an item scope and a path give only items"),
        }
    }

    /// The kind of a prelude declaration after the dot, or `None` for a prelude function, as Lean
    /// `preludeKind`. Each other prelude name is a type, and a prelude struct is an item.
    fn prelude_kind(&self, target: Target) -> Option<NotFn> {
        match target {
            Target::Prelude(p) => (!p.is_fn()).then_some(NotFn::Type),
            Target::Decl(id) => self.item_kind(id, None),
        }
    }

    fn lookup(&self, name: &str) -> Option<Target> {
        match self.scopes.lookup(name) {
            Some(id) => Some(Target::Decl(id)),
            None => self.prelude_target(name),
        }
    }

    /// The prelude declaration of a name: a prelude name, else a prelude struct.
    fn prelude_target(&self, name: &str) -> Option<Target> {
        Prelude::of(name).map(Target::Prelude).or_else(|| {
            let k = STRUCTS.iter().position(|s| s.name == name)?;
            self.prelude.get(k).copied().map(Target::Decl)
        })
    }

    fn is_module(&self, target: Target) -> bool {
        matches!(target, Target::Decl(id) if self.decls[id.0].kind == Kind::Module)
    }

    fn reject(&mut self, pos: Pos, message: String) {
        self.unresolved.push(Error {
            code: Code::S003,
            pos,
            message,
        });
    }

    fn unknown(&mut self, pos: Pos, name: &str) {
        self.reject(pos, format!("`{name}` is not declared"));
    }

    /// A name in an expression is anything but a module. The package `std` gets the text of an
    /// import alias. The name `_` is no name, so it reads no declaration (F91).
    fn value_name(&mut self, pos: Pos, id: NodeId, name: &str) {
        if name == WILD {
            self.reject(pos, WILD_TEXT.to_owned());
            return;
        }
        match self.lookup(name) {
            Some(target) if self.is_module(target) => self.reject(
                pos,
                format!("`{name}` is not a value; a module is used only in an `instance`"),
            ),
            Some(Target::Decl(d)) if self.decls[d.0].kind == Kind::Import => {
                self.reject(pos, alias_value_text(name));
            }
            Some(target) => self.bind(id, target),
            None if name == STD => self.reject(pos, alias_value_text(name)),
            None => self.unknown(pos, name),
        }
    }

    /// Points the name node `id` at its target.
    fn bind(&mut self, id: NodeId, target: Target) {
        if let Target::Decl(d) = target
            && self.decls[d.0].kind == Kind::Param
            && let Some(uses) = &mut self.param_uses
        {
            uses.push(d);
        }
        self.names.insert(id, target);
    }

    /// Whether a name can stand in a type position: a prelude type, a `struct` item, a `type`
    /// item, or a local. Only elaboration knows whether a local holds a type.
    fn is_type(&self, target: Target) -> bool {
        match target {
            Target::Prelude(p) => p.is_type(),
            Target::Decl(id) => !matches!(
                self.decls[id.0].kind,
                Kind::Const | Kind::Fn | Kind::Module | Kind::Import
            ),
        }
    }

    fn type_name(&mut self, pos: Pos, id: NodeId, name: &str) {
        match self.lookup(name) {
            Some(target) if self.is_type(target) => self.bind(id, target),
            Some(_) => self.reject(pos, format!("`{name}` is not a type")),
            None if name == STD => self.reject(pos, format!("`{name}` is not a type")),
            None => self.unknown(pos, name),
        }
    }

    /// The module of an `instance` is a module item. The package `std` is no module.
    fn module_name(&mut self, pos: Pos, id: NodeId, name: &str) {
        match self.lookup(name) {
            Some(target) if self.is_module(target) => {
                self.names.insert(id, target);
            }
            Some(_) => self.reject(pos, format!("`{name}` is not a module")),
            None if name == STD => self.reject(pos, format!("`{name}` is not a module")),
            None => self.unknown(pos, name),
        }
    }
}
