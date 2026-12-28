// SPDX-License-Identifier: Apache-2.0
//! The name resolver of the Silicon front end: the item table, the scopes, and the resolved
//! AST. See [the front end design](../../doc/design/2026-10-09-frontend.md), sections 4.1
//! and 6.

mod form;
mod prelude;
mod scope;
mod walk;

use parse::ast::{Expr, Item, NodeId, Pos};
use parse::{Parse, ParsedExpr, StackError};
use std::collections::BTreeMap;
use std::fmt;

pub use form::Form;
pub use package::Workspace;
pub use prelude::{Prelude, RESPONSE, TYPE_NAMES};

/// The codes of passes 2 and 3 of the front end (design section 6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    /// A name is not unique in its scope.
    S002,
    /// A name does not resolve, or it has the wrong kind for its position.
    S003,
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Code::S002 => "S002",
            Code::S003 => "S003",
        })
    }
}

/// An error of pass 2 or pass 3. Only the first one is normative.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub code: Code,
    pub pos: Pos,
    pub message: String,
}

/// Why a parse has no resolved AST.
pub enum Failed {
    /// Pass 1 found an error. `Parse::errors` has it.
    Parse(Parse),
    /// Pass 2 found `S002`, or pass 3 found `S003`. The errors are in position order, and
    /// all have one code.
    Names(Vec<Error>),
    /// The machine cannot give the stack for the syntax depth.
    Stack(StackError),
}

/// The index of a declaration in its `Resolved`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DeclId(usize);

impl DeclId {
    /// The place of the declaration in the declarations of its file ([`Resolved::decls`]), with
    /// the binders of a top expression after them ([`ResolvedExpr::binders`]).
    #[must_use]
    pub fn index(self) -> usize {
        self.0
    }
}

/// What a declaration declares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Const,
    Fn,
    Module,
    Struct,
    Enum,
    /// A `type` item, or a `type` statement.
    Alias,
    Param,
    Local,
    /// The variable of a `comptime for`.
    Loop,
    Reg,
    Wire,
    Mem,
    Input,
    Output,
    /// The name of a port family: it holds every `input name[k]` or `output name[k]` of one
    /// module body. `input` tells if its first entry is an input.
    Family {
        input: bool,
    },
    Instance,
    Domain,
    /// An `import` item: its name is the import alias of a dependency.
    Import,
}

/// A declaration: its kind, its name, and the position of the name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decl {
    pub kind: Kind,
    /// For a `fn` item, the parameter that a receiver binds to; see [`Resolved::receiver`].
    pub receiver: Option<usize>,
    pub name: String,
    pub pos: Pos,
    /// For a `fn` item, whether it is generic: it has a `comptime` parameter, or a parameter
    /// type or its result type names one of its parameters. A generic function is no value.
    pub generic: bool,
    /// For a `fn` item with an inferable parameter, its short form (ADR 0043).
    pub form: Option<Form>,
}

/// The enum item and the variant that a variant path `E::V` names. The item is the index of the
/// enum in [`Resolved::ast`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VariantRef {
    pub item: usize,
    pub index: usize,
}

/// For each enum item, the index of the first variant with each name.
type VariantNames = BTreeMap<DeclId, BTreeMap<String, usize>>;

/// The call site of a call node or a method node, with the parameter that the receiver binds to.
#[derive(Clone, Copy)]
pub(crate) struct Call {
    site: usize,
    receiver: Option<usize>,
}

/// What a name points to: a declaration, or a name of the prelude.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Prelude(Prelude),
    Decl(DeclId),
}

/// The parses of the files of a workspace with their names resolved. It is an owned value with no reference cycle: a name
/// points to its declaration by index.
///
/// The map from a node id to a target holds each name node of the AST: a declaration points
/// to itself, and a use points to its declaration or to the prelude. The AST is still
/// the AST of the parse, moved out of it: the lossless tree is gone. It keeps the syntax depth
/// of the parse. A pass that recurses over it runs through `parse::on_stack` with
/// [`Resolved::depth`]. Dropping it is safe on any stack.
pub struct Resolved {
    ast: Vec<Item>,
    depth: usize,
    decls: Vec<Decl>,
    items: BTreeMap<String, DeclId>,
    names: BTreeMap<NodeId, Target>,
    calls: BTreeMap<NodeId, Call>,
    variants: BTreeMap<NodeId, VariantRef>,
    variant_names: VariantNames,
    /// The number of user items of all files: the prelude struct items follow them in `ast`.
    users: usize,
    /// The number of items of the root file: they come first in `ast`.
    roots: usize,
    /// The declaration of each prelude struct, in the order of `prelude::STRUCTS`.
    prelude: Vec<DeclId>,
    /// What a path through an import needs.
    paths: Paths,
    /// The extern entry of the map for each extern module item, by the index of the item.
    extern_entries: BTreeMap<usize, package::Extern>,
    /// The contract and the proof of each module item with an attachment, by the index of the
    /// item (slice 6a).
    attachments: BTreeMap<usize, (LeanRef, LeanRef)>,
    /// The implicit domain `clock` of each module item without a `domains` clause, by the index
    /// of the item.
    implicit_domains: BTreeMap<usize, DeclId>,
    /// The look-ups of the item tables, the item scopes, and the paths (`walk::run`).
    steps: u64,
    /// The `PackageId` of each package in index order.
    ids: Vec<package::PackageId>,
    /// The file table of the workspace (`package::Workspace::table`).
    table: Vec<package::FileInfo>,
}

/// What a path through an import needs, as the context of Lean `Resolve` holds it. A step of a
/// path is one look-up in a map.
#[derive(Clone, Default)]
pub(crate) struct Paths {
    /// Whether each user item has the `pub` mark, by its index. Its length is the number of
    /// user items.
    pubs: Vec<bool>,
    /// The alias table of the package of each file: the index of the package of each dependency
    /// name.
    aliases: Vec<package::Aliases>,
    /// The name of each package, by its index.
    packages: Vec<String>,
    /// The file table of the workspace: the package, the path, and the stem of each file.
    files: Vec<package::FileInfo>,
    /// The file of each stem of each package, by the number of the package (F83).
    stems: Vec<BTreeMap<String, usize>>,
    /// The items of each file by name. A later item of one name wins, as in Lean `names`.
    tables: Vec<BTreeMap<String, DeclId>>,
    /// The items of each package by its number for a path `a::x`, as Lean `Space.exports`. A
    /// `pub` item wins over an item without the mark, so the look-up finds the `pub` item of a
    /// name in each member of the package (F83).
    exports: Vec<BTreeMap<String, DeclId>>,
    /// The dependency name of each import item.
    deps: BTreeMap<DeclId, String>,
    /// The Lean namespace of each package with a `lean` entry, by the index of the package.
    namespaces: BTreeMap<usize, String>,
}

/// A contract or a proof of an attachment after pass 3, as Lean `Resolve.Application` without
/// its arguments: the index of the package of its import alias and the Lean name `N.C`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LeanRef {
    pub package: usize,
    pub name: String,
}

impl Resolved {
    /// The items of all files of the workspace in index order, then the prelude structs.
    #[must_use]
    pub fn ast(&self) -> &[Item] {
        &self.ast
    }

    /// The items of the root file. They come first in [`Resolved::ast`].
    #[must_use]
    pub fn root_items(&self) -> &[Item] {
        self.ast.get(..self.roots).unwrap_or_default()
    }

    /// Whether the item `i` of [`Resolved::ast`] is a prelude struct. The prelude structs follow
    /// the user items, so they change no index of a user item. They have no source position, so
    /// a pass that orders by position skips them.
    #[must_use]
    pub fn is_prelude_item(&self, i: usize) -> bool {
        i >= self.users
    }

    /// The index in [`Resolved::ast`] of the prelude struct with a name, such as `ReadResponse`.
    /// It reads a table of constant size, so it takes constant work.
    #[must_use]
    pub fn prelude_struct(&self, name: &str) -> Option<usize> {
        let k = prelude::STRUCTS.iter().position(|s| s.name == name)?;
        Some(self.users + k)
    }

    /// The index in [`Resolved::ast`] of the prelude struct `FieldInfo`. It always exists.
    #[must_use]
    pub fn field_info_struct(&self) -> usize {
        self.users + prelude::FIELD_INFO
    }

    /// The index in [`Resolved::ast`] of the prelude struct `PortInfo`. It always exists.
    #[must_use]
    pub fn port_info_struct(&self) -> usize {
        self.users + prelude::PORT_INFO
    }

    /// The work of the resolution of the items and the paths: one unit for each item of a table,
    /// each binding of an item, and each step of a path. A test of the work reads it, so it
    /// checks the work and not the time.
    #[must_use]
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// The `PackageId` of each package of the workspace in index order, as Lean
    /// `Workspace.ids`: the package with the file index `f` has the entry `f - 1`. The
    /// serialization takes its package tokens from them (section 7.1).
    #[must_use]
    pub fn ids(&self) -> &[package::PackageId] {
        &self.ids
    }

    /// The path in the map of the file with the index `file`, as Lean `Package.pathOf`. The
    /// root has no path in the map. A record names a position in a dependency by it (section
    /// 8.2).
    #[must_use]
    pub fn map_path(&self, file: usize) -> Option<&str> {
        self.table.get(file)?.path.as_deref()
    }

    /// The package number of the file with the index `file`, as Lean `Package.packageOf`: the
    /// mark and the token of its items (`package::mark`). The table covers each file of the
    /// workspace. The command line (`command_file`) is outside it and gives the root, the
    /// package 0. The expression of `eval` and the top selection belong to the root.
    #[must_use]
    pub fn package_of(&self, file: usize) -> usize {
        self.table.get(file).map_or(0, |f| f.package)
    }

    /// The file index of the command line, as Lean `Workspace.commandFile`: the index after the
    /// last file. The file table has no entry for it, so a position of the command line has no
    /// path in an error line (section 8).
    #[must_use]
    pub fn command_file(&self) -> usize {
        self.table.len()
    }

    /// The stem of the file with the index `file` when it is a member of a directory (section
    /// 11.6, F83). A struct, an enum, and a function of a member serialize with it (section 7.1).
    #[must_use]
    pub fn stem(&self, file: usize) -> Option<&str> {
        self.table.get(file)?.stem.as_deref()
    }

    /// The extern entry of the map for the extern module item `i` of [`Resolved::ast`]. It is
    /// `None` for an item that is no extern module.
    #[must_use]
    pub fn extern_entry(&self, i: usize) -> Option<&package::Extern> {
        self.extern_entries.get(&i)
    }

    /// The contract and the proof of the attachment of the module item `i` of
    /// [`Resolved::ast`], as pass 3 resolves them (slice 6a). It is `None` for an item without an
    /// attachment.
    #[must_use]
    pub fn attachment(&self, i: usize) -> Option<&(LeanRef, LeanRef)> {
        self.attachments.get(&i)
    }

    /// The declaration of the implicit domain `clock` of the module item `i` of
    /// [`Resolved::ast`]. No name node declares it, so only this method gives it. It is `None`
    /// for a module with a `domains` clause and for an item that is no module.
    #[must_use]
    pub fn implicit_domain(&self, i: usize) -> Option<DeclId> {
        self.implicit_domains.get(&i).copied()
    }

    /// The syntax depth of the parse, which sizes the stack of each pass over the AST.
    #[must_use]
    pub fn depth(&self) -> usize {
        self.depth
    }

    /// Each declaration, in the order of the ids.
    #[must_use]
    pub fn decls(&self) -> &[Decl] {
        &self.decls
    }

    /// The declaration of an id from this value.
    #[must_use]
    pub fn decl(&self, id: DeclId) -> &Decl {
        &self.decls[id.0]
    }

    /// The item table of a one-file root: the item with a name. A root directory has no flat
    /// surface, so its table is empty (F83).
    #[must_use]
    pub fn item(&self, name: &str) -> Option<DeclId> {
        self.items.get(name).copied()
    }

    /// What the name node with an id points to.
    #[must_use]
    pub fn target(&self, id: NodeId) -> Option<Target> {
        self.names.get(&id).copied()
    }

    /// The call site of the call node or the method node with an id: its rank in pre-order
    /// among the calls of its item body, from 0.
    #[must_use]
    pub fn site(&self, id: NodeId) -> Option<usize> {
        self.calls.get(&id).map(|c| c.site)
    }

    /// The variant that the path node with an id names. The id is the id of the first name of
    /// the path.
    #[must_use]
    pub fn variant(&self, id: NodeId) -> Option<VariantRef> {
        self.variants.get(&id).copied()
    }

    /// The parameter that the receiver of the method node with an id binds to: the first
    /// parameter of the function without a written `comptime` mark. `None` if there is none.
    #[must_use]
    pub fn receiver(&self, id: NodeId) -> Option<usize> {
        self.calls.get(&id).and_then(|c| c.receiver)
    }
}

/// Resolves the names of each file of a workspace (section 9.7), as Lean `Resolve.resolve`.
/// Pass 1 ends in each file before pass 2 starts. Pass 2 runs over all files in index order
/// before pass 3 (section 6.2), so an `S002` of a later file comes before an `S003` of an
/// earlier file. The result holds the items of the root, then the items of each package in
/// index order, then the prelude structs. The root comes first, so the index of a root item is
/// its index in the root file.
///
/// # Errors
/// Returns `Failed::Parse` with the first parse in index order that has an error,
/// `Failed::Names` for `S002` or `S003`, and `Failed::Stack` if the machine cannot give the
/// stack for the syntax depth.
pub fn resolve_files(workspace: Workspace<Parse>) -> Result<Resolved, Failed> {
    let parsed = workspace.try_map(|_, parse| parse.into_ast().map_err(Failed::Parse))?;
    let depth = parsed.files().map(|(_, d)| *d).max().unwrap_or(1);
    let roots = parsed.root_files().map(|(items, _)| items.len()).sum();
    let ids = parsed.packages.iter().map(|p| p.id.clone()).collect();
    let file_table = parsed.table();
    let externs = parsed.externs;
    let mut paths = Paths {
        aliases: file_table
            .iter()
            .map(|f| match f.package.checked_sub(1) {
                Some(k) => parsed
                    .packages
                    .get(k)
                    .map(|p| p.aliases.clone())
                    .unwrap_or_default(),
                None => parsed.aliases.clone(),
            })
            .collect(),
        stems: stems(&file_table, parsed.packages.len() + 1),
        files: file_table.clone(),
        exports: vec![BTreeMap::new(); parsed.packages.len() + 1],
        packages: parsed.packages.iter().map(|p| p.id.name.clone()).collect(),
        namespaces: parsed.namespaces,
        ..Paths::default()
    };
    // A `pub` item is the item after the mark, and `pubs` keeps the mark.
    let mut files: Vec<Vec<Item>> = parsed
        .root
        .into_iter()
        .chain(parsed.packages.into_iter().flat_map(|p| p.members))
        .map(|m| m.file.0)
        .map(|items| {
            items
                .into_iter()
                .map(|item| {
                    let (item, mark) = item.unpub();
                    paths.pubs.push(mark);
                    item
                })
                .collect()
        })
        .collect();
    let built = prelude::build();
    let table = parse::on_stack(depth, || {
        let mut views: Vec<&mut [Item]> = files.iter_mut().map(Vec::as_mut_slice).collect();
        walk::run(&mut views, paths, externs, &built)
    })
    .map_err(Failed::Stack)?
    .map_err(Failed::Names)?;
    let mut ast: Vec<Item> = files.into_iter().flatten().collect();
    let users = ast.len();
    ast.extend(built.into_iter().map(|b| b.item));
    Ok(Resolved {
        ast,
        depth,
        decls: table.decls,
        items: table.items,
        names: table.names,
        calls: table.calls,
        variants: table.variants,
        variant_names: table.variant_names,
        users,
        roots,
        prelude: table.prelude,
        paths: table.paths,
        extern_entries: table.extern_entries,
        attachments: table.attachments,
        implicit_domains: table.implicit_domains,
        steps: table.steps,
        ids,
        table: file_table,
    })
}

/// The file of each stem of each package of the file table `files`, by the number of the
/// package, as Lean `stemsOf`.
fn stems(files: &[package::FileInfo], packages: usize) -> Vec<BTreeMap<String, usize>> {
    let mut stems = vec![BTreeMap::new(); packages];
    for (i, f) in files.iter().enumerate() {
        if let (Some(s), Some(t)) = (&f.stem, stems.get_mut(f.package)) {
            t.insert(s.clone(), i);
        }
    }
    stems
}

/// An expression in the file scope, such as the `EXPR` of `eval`, with its names resolved.
/// It is its own parse, so it has its own map from the id of each name node to its target.
/// A target indexes the declarations of the `Resolved` of its file. It keeps the syntax depth
/// of its parse. Dropping it is safe on any stack.
pub struct ResolvedExpr {
    expr: Expr,
    depth: usize,
    /// The declarations of the binders of the expression, after the declarations of its file.
    extra: Vec<Decl>,
    names: BTreeMap<NodeId, Target>,
    calls: BTreeMap<NodeId, Call>,
    variants: BTreeMap<NodeId, VariantRef>,
}

impl ResolvedExpr {
    /// The expression.
    #[must_use]
    pub fn expr(&self) -> &Expr {
        &self.expr
    }

    /// The syntax depth for a pass over the expression and the file of `resolved`.
    #[must_use]
    pub fn depth_with(&self, resolved: &Resolved) -> usize {
        self.depth.max(resolved.depth)
    }

    /// What the name node with an id of the expression points to.
    #[must_use]
    pub fn target(&self, id: NodeId) -> Option<Target> {
        self.names.get(&id).copied()
    }

    /// The declaration of each binder of a pattern in the expression, in the order of the ids.
    /// The first one has the id after the last declaration of the file.
    #[must_use]
    pub fn binders(&self) -> &[Decl] {
        &self.extra
    }

    /// The declaration of an id of this expression: a declaration of its file, or a binder of a
    /// pattern in the expression.
    #[must_use]
    pub fn decl<'a>(&'a self, file: &'a Resolved, id: DeclId) -> &'a Decl {
        match id.0.checked_sub(file.decls.len()) {
            Some(k) => self.extra.get(k).unwrap_or_else(|| file.decl(id)),
            None => file.decl(id),
        }
    }

    /// The call site of the call node or the method node with an id, from 0 in pre-order.
    #[must_use]
    pub fn site(&self, id: NodeId) -> Option<usize> {
        self.calls.get(&id).map(|c| c.site)
    }

    /// The parameter that the receiver of the method node with an id binds to, or `None`.
    #[must_use]
    pub fn receiver(&self, id: NodeId) -> Option<usize> {
        self.calls.get(&id).and_then(|c| c.receiver)
    }

    /// The variant that the path node with an id names.
    #[must_use]
    pub fn variant(&self, id: NodeId) -> Option<VariantRef> {
        self.variants.get(&id).copied()
    }
}

/// Resolves the names of an expression in the scope of the root of `resolved`, as Lean
/// `resolveExpr`. A one-file root gives the scope of its file. A root directory has no flat
/// surface, because `pub` has no effect in the root, so the expression names an item of a member
/// only as `stem::x` (F83). A name in the expression is an item or a prelude name, and never a
/// module. The result is the resolved
/// expression, or the errors in position order: the `S002` errors if there are any, else the
/// `S003` errors.
///
/// # Errors
/// Returns an error if the machine cannot give the stack for the syntax depth of `expr`.
pub fn resolve_expr(
    resolved: &Resolved,
    expr: ParsedExpr,
) -> Result<Result<ResolvedExpr, Vec<Error>>, StackError> {
    let (mut expr, depth) = expr.into_parts();
    let names = parse::on_stack(depth, || walk::run_expr(resolved, &mut expr))?;
    Ok(names.map(|(names, calls, variants, extra)| ResolvedExpr {
        expr,
        depth,
        extra,
        names,
        calls,
        variants,
    }))
}

/// The result of a successful walk.
struct Table {
    decls: Vec<Decl>,
    items: BTreeMap<String, DeclId>,
    names: BTreeMap<NodeId, Target>,
    calls: BTreeMap<NodeId, Call>,
    variants: BTreeMap<NodeId, VariantRef>,
    variant_names: VariantNames,
    prelude: Vec<DeclId>,
    paths: Paths,
    extern_entries: BTreeMap<usize, package::Extern>,
    attachments: BTreeMap<usize, (LeanRef, LeanRef)>,
    implicit_domains: BTreeMap<usize, DeclId>,
    steps: u64,
}

#[cfg(test)]
mod tests;
