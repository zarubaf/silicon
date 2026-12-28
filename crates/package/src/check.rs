// SPDX-License-Identifier: Apache-2.0
//! The checks of pass 0 (section 6.2 of the front-end spec), as Lean `Package.check` and
//! `Package.checkDigests`. Pass 0 is linear in the bytes of the map: the checks look up each
//! entry and each alias in an ordered map, and the cycle check is a depth-first walk with its
//! own stack that visits each package and each alias once.

use std::collections::{BTreeMap, BTreeSet};

use syntax::{Pos, SyntaxKind};

use crate::map::{Alias, Entry, LeanEntry, Parsed, parse_map};
use crate::{Aliases, Code, Extern, Externs, Member, PackageId, Pkg, Workspace, sha256};

/// A dependency map that passed steps 2 to 5 of pass 0. Its fields stay private, so only a
/// checked map makes a workspace.
pub struct Map {
    parsed: Parsed,
}

fn error(pos: Pos, message: String) -> crate::Error {
    crate::Error {
        code: Code::S023,
        pos,
        message,
    }
}

/// A package name: an ASCII identifier of at most 64 bytes that is not a keyword (section 6.1).
fn name_form(s: &str) -> bool {
    syntax::is_identifier(s) && s.len() <= 64 && SyntaxKind::keyword(s).is_none()
}

/// An `INT` of a version and the rest after it: `0`, or digits without a leading zero, below
/// 2^64.
fn version_int(s: &str) -> Option<&str> {
    let end = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
    let (digits, rest) = s.split_at(end);
    let lead = digits.len() > 1 && digits.starts_with('0');
    (!digits.is_empty() && !lead && digits.parse::<u64>().is_ok()).then_some(rest)
}

/// The version form of section 11.6: `INT "." INT "." INT suffix?`, where a suffix is
/// `[-+][0-9A-Za-z.-]*`.
fn version_form(v: &str) -> bool {
    let rest = version_int(v)
        .and_then(|r| r.strip_prefix('.'))
        .and_then(version_int)
        .and_then(|r| r.strip_prefix('.'))
        .and_then(version_int);
    match rest {
        Some("") => true,
        Some(r) => {
            let mut cs = r.chars();
            matches!(cs.next(), Some('-' | '+'))
                && cs.all(|d| d.is_ascii_alphanumeric() || d == '.' || d == '-')
        }
        None => false,
    }
}

/// A path of the map is relative and has no `..` part (section 11.6).
fn path_form(f: &str) -> bool {
    !f.starts_with('/') && !f.split('/').any(|part| part == "..")
}

/// A path of the map names a file: its last part is not empty and not `.` (section 11.6).
fn file_form(f: &str) -> bool {
    f.rsplit('/')
        .next()
        .is_some_and(|last| !last.is_empty() && last != ".")
}

/// A path `p/` of the map names a package directory when `p` names a file (section 11.6, F83),
/// as Lean `Package.dirForm`.
fn dir_form(f: &str) -> bool {
    f.strip_suffix('/').is_some_and(file_form)
}

fn index_order_text(i: usize, j: usize) -> String {
    format!(
        "the entry has the index {i}, but the next index is {j}; number the entries 0, 1, 2, and \
         so on, in file order"
    )
}

fn second_entry_text(first: usize, later: usize, e: &Entry) -> String {
    format!(
        "the entries {first} and {later} both give the package `{}@{}` from `{}`; keep one \
         entry, and point each alias at its index",
        e.name, e.version, e.source
    )
}

fn package_name_text(p: &str) -> String {
    format!(
        "the package name `{p}` is not an ASCII identifier of at most 64 bytes, or it is a \
         keyword; rename the package to an identifier that is not a keyword"
    )
}

fn version_form_text(v: &str, p: &str) -> String {
    format!(
        "the version `{v}` of `{p}` is not MAJOR.MINOR.PATCH with an optional suffix, each part \
         below 2^64; give the package a version such as `1.0.0`"
    )
}

fn root_path_text(f: &str) -> String {
    format!(
        "the path `{f}` is absolute or leaves the directory of the map; give a relative path \
         under that directory, without `..`"
    )
}

fn no_file_text(f: &str) -> String {
    format!(
        "the path `{f}` names no file; give the relative path of the package file, such as \
         `fifo/lib.si`"
    )
}

fn second_alias_text(p: &str, a: &str) -> String {
    format!("the package `{p}` has the alias `{a}` twice; give each dependency its own alias")
}

fn unknown_index_text(a: &str, p: &str, i: usize) -> String {
    format!(
        "the alias `{a}` of `{p}` names the index {i}, but the map has no such entry; give the \
         alias the index of a package entry"
    )
}

fn cycle_text(p: &str, q: &str) -> String {
    format!("the package `{p}` depends on itself through `{q}`; remove one dependency of the cycle")
}

fn digest_text(f: &str, c: &str, l: &str) -> String {
    format!(
        "the bytes of `{f}` have the digest {c}, but the map gives {l}; lock the packages again, \
         or restore the file"
    )
}

fn dir_digest_text(f: &str, c: &str, l: &str) -> String {
    format!(
        "the files of `{f}` have the digest {c}, but the map gives {l}; lock the packages again, \
         or restore the files"
    )
}

/// Step 3 of pass 0: the entries in file order. Each entry checks "Index order", "Package
/// name", "Version form", "Path out of the root", and "Path without a file", then "Second
/// package entry".
fn check_entries(entries: &[Entry]) -> Result<(), crate::Error> {
    let mut seen: BTreeMap<(&str, &str, &str), usize> = BTreeMap::new();
    for (k, e) in entries.iter().enumerate() {
        #[cfg(test)]
        {
            crate::counters::add(
                crate::counters::Count::Scanned,
                e.name.len() + e.version.len() + e.path.len(),
            );
            crate::counters::add(crate::counters::Count::Mapped, 2);
        }
        if e.index != k {
            return Err(error(e.index_pos, index_order_text(e.index, k)));
        }
        if !name_form(&e.name) {
            return Err(error(e.name_pos, package_name_text(&e.name)));
        }
        if !version_form(&e.version) {
            return Err(error(e.version_pos, version_form_text(&e.version, &e.name)));
        }
        if !path_form(&e.path) {
            return Err(error(e.path_pos, root_path_text(&e.path)));
        }
        if !file_form(&e.path) && !dir_form(&e.path) {
            return Err(error(e.path_pos, no_file_text(&e.path)));
        }
        let key = (e.name.as_str(), e.version.as_str(), e.source.as_str());
        if let Some(&i) = seen.get(&key) {
            return Err(error(e.index_pos, second_entry_text(i, k, e)));
        }
        seen.insert(key, k);
    }
    Ok(())
}

fn lean_index_text(i: usize) -> String {
    format!(
        "the Lean entry names the index {i}, but the map has no such package entry; give the \
         entry the index of a package entry"
    )
}

fn second_lean_text(i: usize) -> String {
    format!(
        "the map has two Lean entries for the package index {i}; keep one Lean entry for each \
         package"
    )
}

fn lean_namespace_text(n: &str) -> String {
    format!(
        "the Lean namespace `{n}` is not an ASCII identifier, or the compiler uses it; choose \
         another identifier for the namespace"
    )
}

fn lean_module_form_text(u: &str, n: &str) -> String {
    format!(
        "the Lean module `{u}` is not a dotted name of identifiers that starts with `{n}`; rename \
         the module so that its first part is `{n}`"
    )
}

fn lean_module_twice_text(u: &str) -> String {
    format!("the Lean module `{u}` is in the map twice; give each Lean module its own name")
}

fn lean_namespace_twice_text(n: &str) -> String {
    format!(
        "the Lean namespace `{n}` is in two `lean` entries; give each package its own namespace, \
         and keep Lean modules for one version of a package"
    )
}

/// The Lean namespaces that the compiler uses (section 6.2), as Lean `reservedNamespaces`.
const RESERVED_NAMESPACES: [&str; 7] = [
    "Silicon",
    "SiliconActual",
    "SiliconCertificate",
    "Lean",
    "Init",
    "Std",
    "Lake",
];

/// A Lean namespace: an ASCII identifier that the compiler does not use (section 11.6).
fn namespace_form(n: &str) -> bool {
    syntax::is_identifier(n) && !RESERVED_NAMESPACES.contains(&n)
}

/// A Lean module name: identifiers with a `.` between them, whose first part is `n`.
fn module_form(n: &str, u: &str) -> bool {
    u.split('.').next() == Some(n) && u.split('.').all(syntax::is_identifier)
}

/// The `lean` entries of step 3 in file order, after the package entries and before the extern
/// entries (section 6.2), as Lean `Package.checkLeans`. An entry checks "Lean index", then "Lean
/// namespace". Then each module checks "Lean module form", "Path out of the root", and "Path
/// without a file". Then the entry checks "Second Lean entry" and "Lean namespace twice", and each
/// module checks "Lean module twice".
fn check_leans(n: usize, leans: &[LeanEntry]) -> Result<(), crate::Error> {
    let mut indices = BTreeSet::new();
    let mut spaces = BTreeSet::new();
    let mut modules = BTreeSet::new();
    for l in leans {
        #[cfg(test)]
        {
            let names: usize = l.modules.iter().map(|u| u.name.len() + u.path.len()).sum();
            crate::counters::add(crate::counters::Count::Scanned, l.ns.len() + names);
            crate::counters::add(crate::counters::Count::Mapped, 2 + l.modules.len());
        }
        if l.index >= n {
            return Err(error(l.index_pos, lean_index_text(l.index)));
        }
        if !namespace_form(&l.ns) {
            return Err(error(l.ns_pos, lean_namespace_text(&l.ns)));
        }
        for u in &l.modules {
            if !module_form(&l.ns, &u.name) {
                return Err(error(u.name_pos, lean_module_form_text(&u.name, &l.ns)));
            }
            if !path_form(&u.path) {
                return Err(error(u.path_pos, root_path_text(&u.path)));
            }
            if !file_form(&u.path) {
                return Err(error(u.path_pos, no_file_text(&u.path)));
            }
        }
        if indices.contains(&l.index) {
            return Err(error(l.index_pos, second_lean_text(l.index)));
        }
        if spaces.contains(l.ns.as_str()) {
            return Err(error(l.ns_pos, lean_namespace_twice_text(&l.ns)));
        }
        for u in &l.modules {
            if !modules.insert(u.name.as_str()) {
                return Err(error(u.name_pos, lean_module_twice_text(&u.name)));
            }
        }
        indices.insert(l.index);
        spaces.insert(l.ns.as_str());
    }
    Ok(())
}

fn extern_name_text(n: &str, k: &str) -> String {
    format!(
        "the name `{n}` in the entry of `\"{k}\"` is not an ASCII identifier, or it is a core \
         keyword; choose an identifier that is not a core keyword"
    )
}

fn second_extern_text(k: &str) -> String {
    format!("the map has two entries for the extern key `\"{k}\"`; keep one entry for each key")
}

fn external_twice_text(n: &str, k: &str, w: &str) -> String {
    format!(
        "the external name `{n}` is in the entries of `\"{k}\"` and `\"{w}\"`; give each \
         extern its own external name"
    )
}

fn clock_reset_text(k: &str, n: &str) -> String {
    format!(
        "the entry of `\"{k}\"` gives the clock and the reset the name `{n}`; give the reset \
         port another name"
    )
}

fn port_twice_text(k: &str, u: &str) -> String {
    format!(
        "the entry of `\"{k}\"` gives two clock or reset ports the name `{u}`; give each port its \
         own name"
    )
}

/// A name of an extern entry: an ASCII identifier that is not a core keyword (section 5.6).
fn core_name(s: &str) -> bool {
    syntax::is_identifier(s) && !core_ir::text::is_keyword(s)
}

/// The names of an extern entry in field order: the external name, then the clock and the reset
/// of each field.
fn extern_names(x: &Extern) -> impl Iterator<Item = (&str, Pos)> {
    std::iter::once((x.name.as_str(), x.name_pos)).chain(x.ports().map(|(n, p)| (n.as_str(), *p)))
}

/// The extern entries of step 3 in file order, after the package entries. Each entry checks
/// "Extern name form" on each name in field order. Then it checks "Clock and reset with one
/// name" on each field in entry order, and "Extern port name twice" on the port names in entry
/// order (slice 6b). Then it checks "Second extern entry" and "External name twice".
fn check_externs(externs: &[Extern]) -> Result<(), crate::Error> {
    let mut keys = BTreeSet::new();
    let mut names: BTreeMap<&str, &str> = BTreeMap::new();
    for x in externs {
        #[cfg(test)]
        {
            let names: usize = extern_names(x).map(|(n, _)| n.len()).sum();
            crate::counters::add(crate::counters::Count::Scanned, names);
            crate::counters::add(crate::counters::Count::Mapped, 4);
        }
        for (n, p) in extern_names(x) {
            if !core_name(n) {
                return Err(error(p, extern_name_text(n, &x.key)));
            }
        }
        for (c, r) in x.fields() {
            if let (Some((c, _)), Some((r, p))) = (c, r)
                && c == r
            {
                return Err(error(*p, clock_reset_text(&x.key, r)));
            }
        }
        let mut seen = BTreeSet::new();
        for (n, p) in x.ports() {
            if !seen.insert(n.as_str()) {
                return Err(error(*p, port_twice_text(&x.key, n)));
            }
        }
        if keys.contains(x.key.as_str()) {
            return Err(error(x.key_pos, second_extern_text(&x.key)));
        }
        if let Some(k) = names.get(x.name.as_str()) {
            return Err(error(x.key_pos, external_twice_text(&x.name, k, &x.key)));
        }
        keys.insert(x.key.as_str());
        names.insert(&x.name, &x.key);
    }
    Ok(())
}

/// The aliases of the table of the package `p` in file order, for a map of `n` entries. Each
/// alias checks "Second alias", then "Unknown index".
fn check_table(n: usize, p: &str, aliases: &[Alias]) -> Result<(), crate::Error> {
    let mut seen = BTreeSet::new();
    for a in aliases {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Mapped, 2);
        if seen.contains(a.name.as_str()) {
            return Err(error(a.name_pos, second_alias_text(p, &a.name)));
        }
        if a.index >= n {
            return Err(error(a.index_pos, unknown_index_text(&a.name, p, a.index)));
        }
        seen.insert(a.name.as_str());
    }
    Ok(())
}

impl Parsed {
    /// The table of a node of the alias graph: the root (`None`) or a package.
    fn table(&self, node: Option<usize>) -> &[Alias] {
        match node {
            None => &self.root,
            Some(i) => self.entries.get(i).map_or(&[], |e| &e.aliases),
        }
    }

    /// The name of a node in a text: `root` for the root table (section 6.2).
    fn name_of(&self, node: Option<usize>) -> &str {
        match node {
            None => "root",
            Some(i) => self.entries.get(i).map_or("", |e| &e.name),
        }
    }
}

/// The state of the cycle walk, as Lean `Package.Walk`. The stack holds each node with the
/// index of its next alias. The other fields mark the visited packages and the packages on the
/// stack.
struct Walk {
    stack: Vec<(Option<usize>, usize)>,
    visited: Vec<bool>,
    on_stack: Vec<bool>,
}

impl Walk {
    /// Starts the walk at the package `i`.
    fn enter(&mut self, i: usize) {
        self.stack.push((Some(i), 0));
        self.visited[i] = true;
        self.on_stack[i] = true;
    }

    /// The depth-first walk from the stack (section 6.2, "Walk of the cycle check"). Each step
    /// follows one alias in file order or pops one node. The first alias that names a package
    /// on the stack is the back edge: its package is `{p}`, and its table is `{q}`. The aliases
    /// name existing entries after step 4.
    fn run(&mut self, m: &Parsed) -> Result<(), crate::Error> {
        while let Some(&(node, k)) = self.stack.last() {
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Walked, 1);
            let Some(a) = m.table(node).get(k) else {
                self.stack.pop();
                if let Some(i) = node {
                    self.on_stack[i] = false;
                }
                continue;
            };
            if let Some(top) = self.stack.last_mut() {
                top.1 = k + 1;
            }
            // `check_table` ran before the walk, so `i` is below the number of entries.
            let i = a.index;
            if self.on_stack[i] {
                return Err(error(
                    a.name_pos,
                    cycle_text(m.name_of(Some(i)), m.name_of(node)),
                ));
            }
            if !self.visited[i] {
                self.enter(i);
            }
        }
        Ok(())
    }
}

/// Step 5 of pass 0: the cycle check. The walk starts at the root table, then at each package
/// that it did not visit yet, in index order.
fn check_cycle(m: &Parsed) -> Result<(), crate::Error> {
    let n = m.entries.len();
    let mut walk = Walk {
        stack: vec![(None, 0)],
        visited: vec![false; n],
        on_stack: vec![false; n],
    };
    walk.run(m)?;
    for i in 0..n {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Walked, 1);
        if !walk.visited[i] {
            walk.enter(i);
            walk.run(m)?;
        }
    }
    Ok(())
}

/// Steps 2 to 5 of pass 0 (section 6.2), as Lean `Package.check`. First come the syntax and
/// the entries in file order. Then come the alias tables in file order, the root table first,
/// and then the cycle check. Steps 1 and 6 are the usage errors of the files, and step 7 is
/// `Map::check_digests`.
///
/// # Errors
/// Returns the first `S023` of these steps.
pub fn check(text: &str) -> Result<Map, crate::Error> {
    let parsed = parse_map(text)?;
    check_entries(&parsed.entries)?;
    check_leans(parsed.entries.len(), &parsed.leans)?;
    check_externs(&parsed.externs)?;
    let n = parsed.entries.len();
    check_table(n, "root", &parsed.root)?;
    for e in &parsed.entries {
        check_table(n, &e.name, &e.aliases)?;
    }
    check_cycle(&parsed)?;
    Ok(Map { parsed })
}

/// The ordered alias table of the aliases `aliases`.
/// The path of each package file and of each Lean module that the map text lists, relative to
/// the directory of the map. The list comes from the syntax alone, as Lean `Package.parseMap`
/// gives it, so a map that fails a later check of pass 0 still lists its files. A text that
/// does not parse lists no file.
#[must_use]
pub fn listed(text: &str) -> Vec<String> {
    let Ok(parsed) = parse_map(text) else {
        return Vec::new();
    };
    let leans = parsed.leans.into_iter().flat_map(|l| l.modules);
    parsed
        .entries
        .into_iter()
        .map(|e| e.path)
        .chain(leans.map(|u| u.path))
        .collect()
}

fn alias_map(aliases: Vec<Alias>) -> Aliases {
    #[cfg(test)]
    crate::counters::add(crate::counters::Count::Mapped, aliases.len());
    aliases.into_iter().map(|a| (a.name, a.index)).collect()
}

impl Map {
    /// The path of each package file in the map, in index order, relative to the directory of
    /// the map.
    pub fn paths(&self) -> impl Iterator<Item = &str> {
        self.parsed.entries.iter().map(|e| e.path.as_str())
    }

    /// The path of each Lean module of the `lean` entries in the map, in file order, relative to
    /// the directory of the map (slice 6a).
    pub fn lean_paths(&self) -> impl Iterator<Item = &str> {
        self.parsed
            .leans
            .iter()
            .flat_map(|l| &l.modules)
            .map(|u| u.path.as_str())
    }

    /// Step 7 of pass 0, as Lean `Package.checkDigests`: the digest of each package, in index
    /// order, then of each Lean module, in file order. `bytes` holds the bytes of each package
    /// file and the listing of each package directory (`listing`) in the order of `paths`, and
    /// `lean_bytes` the bytes of the Lean modules in the order of `lean_paths`.
    ///
    /// # Errors
    /// Returns "Digest of a file" or "Digest of a directory" for the first package or Lean
    /// module whose digest differs from its entry.
    pub fn check_digests(
        &self,
        bytes: &[Vec<u8>],
        lean_bytes: &[Vec<u8>],
    ) -> Result<(), crate::Error> {
        let packages = self
            .parsed
            .entries
            .iter()
            .map(|e| (&e.path, &e.digest, e.digest_pos))
            .zip(bytes);
        let modules = self
            .parsed
            .leans
            .iter()
            .flat_map(|l| &l.modules)
            .map(|u| (&u.path, &u.digest, u.digest_pos))
            .zip(lean_bytes);
        for ((f, l, p), b) in packages.chain(modules) {
            let c = sha256::hex(&sha256::hash(b));
            if c != *l {
                if f.ends_with('/') {
                    return Err(error(p, dir_digest_text(f, &c, l)));
                }
                return Err(error(p, digest_text(f, &c, l)));
            }
        }
        Ok(())
    }

    /// The workspace of the map with the files of the root and of each package, in the order of
    /// `paths`.
    #[must_use]
    pub fn workspace<T>(self, root: Vec<Member<T>>, files: Vec<Vec<Member<T>>>) -> Workspace<T> {
        let Parsed {
            root: table,
            entries,
            leans,
            externs,
        } = self.parsed;
        let packages = entries
            .into_iter()
            .zip(files)
            .map(|(e, members)| Pkg {
                id: PackageId {
                    name: e.name,
                    version: e.version,
                    source: e.source,
                    digest: e.digest,
                },
                path: e.path,
                aliases: alias_map(e.aliases),
                members,
            })
            .collect();
        Workspace {
            root,
            aliases: alias_map(table),
            packages,
            externs: externs
                .into_iter()
                .map(|x| {
                    #[cfg(test)]
                    {
                        crate::counters::add(crate::counters::Count::Scanned, x.key.len());
                        crate::counters::add(crate::counters::Count::Mapped, 1);
                    }
                    (x.key.clone(), x)
                })
                .collect::<Externs>(),
            namespaces: leans.into_iter().map(|l| (l.index, l.ns)).collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write;

    /// The workspace of `map` with a package file for each package and a one-file root.
    fn files<T>(map: Map, root: T, files: Vec<T>) -> Workspace<T> {
        let files = files.into_iter().map(|f| vec![Member::file(f)]).collect();
        map.workspace(vec![Member::file(root)], files)
    }

    /// The first `S023` of steps 2 to 5 with its file, line, and column, or `ok`, as the Lean
    /// tests of `Package.check` print it.
    fn run(text: &str) -> String {
        match check(text) {
            Ok(_) => "ok".to_owned(),
            Err(e) => format!(
                "{} {}:{}:{} {}",
                e.code, e.pos.file, e.pos.line, e.pos.col, e.message
            ),
        }
    }

    /// The maps of the Lean tests in `Test/Package.lean` with their results. A pair of faults
    /// shows the order of the checks.
    const CASES: &[(&str, &str)] = &[
        // map0
        (
            "",
            "S023 0:1:1 expected `(` in the dependency map; write each entry in the form of section 11.6",
        ),
        // map1
        ("(deps (root (aliases)))", "ok"),
        // map2
        (
            "(deps (root (aliases))",
            "S023 0:1:23 expected `(` or `)` in the dependency map; write each entry in the form of section 11.6",
        ),
        // map3
        (
            "(deps (root (aliases)) (extern \"k\" x (clock) (reset) (deps)))",
            "ok",
        ),
        // map4
        (
            "(deps (root (aliases)))\nx",
            "S023 0:2:1 expected the end of the file in the dependency map; write each entry in the form of section 11.6",
        ),
        // map5
        (
            "(deps (root (aliases)) (package 0 \"abc",
            "S023 0:1:35 expected a string in the dependency map; write each entry in the form of section 11.6",
        ),
        // map6
        (
            "(deps (root (aliases)) (package 0 \"a\nb\"",
            "S023 0:1:35 expected a string in the dependency map; write each entry in the form of section 11.6",
        ),
        // map7
        (
            "(deps (root (aliases)) (package 0 \"a\\b\" ",
            "S023 0:1:35 expected a string in the dependency map; write each entry in the form of section 11.6",
        ),
        // map8
        (
            "(deps \"x",
            "S023 0:1:7 expected a string in the dependency map; write each entry in the form of section 11.6",
        ),
        // map9
        (
            "(deps (root (aliases)) (package 0 \"a\" \"1.0.0\" \"s\" AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA \"a.si\" (aliases)))",
            "S023 0:1:51 expected a digest in the dependency map; write each entry in the form of section 11.6",
        ),
        // map10
        (
            "(deps (root (aliases)) (package 0 \"a\" \"1.0.0\" \"s\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a.si\" (aliases)))",
            "S023 0:1:51 expected a digest in the dependency map; write each entry in the form of section 11.6",
        ),
        // map11
        (
            "(deps (root (aliases)) (package 01 \"a\"",
            "S023 0:1:33 expected an index in the dependency map; write each entry in the form of section 11.6",
        ),
        // map12
        (
            "(deps (root (aliases)) (package 4294967296 \"a\"",
            "S023 0:1:33 expected an index in the dependency map; write each entry in the form of section 11.6",
        ),
        // map13
        (
            "(deps (root (aliases (1a 0))))",
            "S023 0:1:23 expected a name in the dependency map; write each entry in the form of section 11.6",
        ),
        // map14
        (
            "(deps (root (aliases (a 0) x)))",
            "S023 0:1:28 expected `(` or `)` in the dependency map; write each entry in the form of section 11.6",
        ),
        // map15
        (
            "(deps (root (aliases (a 0 1))))",
            "S023 0:1:27 expected `)` in the dependency map; write each entry in the form of section 11.6",
        ),
        // map16
        (
            "(deps (root (aliases (a \"0\"))))",
            "S023 0:1:25 expected an index in the dependency map; write each entry in the form of section 11.6",
        ),
        // map17
        (
            "(deps (rot (aliases)))",
            "S023 0:1:8 expected `root` in the dependency map; write each entry in the form of section 11.6",
        ),
        // map18
        (
            "; a comment (deps\n(deps (root ; x\n (aliases)))\t\r\n",
            "ok",
        ),
        // map19
        (
            "(deps (root (aliases))\n(package 0 \"deps\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"deps/lib.si\" (aliases (deps 1) (root 1)))\n(package 1 \"root\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"root/lib.si\" (aliases)))",
            "ok",
        ),
        // map20
        (
            "(deps (root (aliases))\n(package 1 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:2:10 the entry has the index 1, but the next index is 0; number the entries 0, 1, 2, and so on, in file order",
        ),
        // map21
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases))\n(package 0 \"b\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases)))",
            "S023 0:3:10 the entry has the index 0, but the next index is 1; number the entries 0, 1, 2, and so on, in file order",
        ),
        // map22
        (
            "(deps (root (aliases))\n(package 0 \"axi-lite\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi-lite/lib.si\" (aliases)))",
            "S023 0:2:12 the package name `axi-lite` is not an ASCII identifier of at most 64 bytes, or it is a keyword; rename the package to an identifier that is not a keyword",
        ),
        // map23
        (
            "(deps (root (aliases))\n(package 0 \"module\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"module/lib.si\" (aliases)))",
            "S023 0:2:12 the package name `module` is not an ASCII identifier of at most 64 bytes, or it is a keyword; rename the package to an identifier that is not a keyword",
        ),
        // map24
        (
            "(deps (root (aliases))\n(package 0 \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/lib.si\" (aliases)))",
            "S023 0:2:12 the package name `aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa` is not an ASCII identifier of at most 64 bytes, or it is a keyword; rename the package to an identifier that is not a keyword",
        ),
        // map25
        (
            "(deps (root (aliases))\n(package 0 \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/lib.si\" (aliases)))",
            "ok",
        ),
        // map26
        (
            "(deps (root (aliases))\n(package 0 \"\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/lib.si\" (aliases)))",
            "S023 0:2:12 the package name `` is not an ASCII identifier of at most 64 bytes, or it is a keyword; rename the package to an identifier that is not a keyword",
        ),
        // map27
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:2:16 the version `1.0` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each part below 2^64; give the package a version such as `1.0.0`",
        ),
        // map28
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"01.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:2:16 the version `01.0.0` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each part below 2^64; give the package a version such as `1.0.0`",
        ),
        // map29
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0_x\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:2:16 the version `1.0.0_x` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each part below 2^64; give the package a version such as `1.0.0`",
        ),
        // map30
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"18446744073709551616.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:2:16 the version `18446744073709551616.0.0` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each part below 2^64; give the package a version such as `1.0.0`",
        ),
        // map31
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:2:16 the version `1.0.0.0` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each part below 2^64; give the package a version such as `1.0.0`",
        ),
        // map32
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"v1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:2:16 the version `v1.0.0` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each part below 2^64; give the package a version such as `1.0.0`",
        ),
        // map33
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:2:16 the version `` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each part below 2^64; give the package a version such as `1.0.0`",
        ),
        // map34
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"0.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "ok",
        ),
        // map35
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0-rc.1\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "ok",
        ),
        // map36
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0+build-7\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "ok",
        ),
        // map37
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"18446744073709551615.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "ok",
        ),
        // map38
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.2.3-\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "ok",
        ),
        // map39
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/abs/lib.si\" (aliases)))",
            "S023 0:2:98 the path `/abs/lib.si` is absolute or leaves the directory of the map; give a relative path under that directory, without `..`",
        ),
        // map40
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/../lib.si\" (aliases)))",
            "S023 0:2:98 the path `a/../lib.si` is absolute or leaves the directory of the map; give a relative path under that directory, without `..`",
        ),
        // map41
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"..\" (aliases)))",
            "S023 0:2:98 the path `..` is absolute or leaves the directory of the map; give a relative path under that directory, without `..`",
        ),
        // map42
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/./lib.si\" (aliases)))",
            "ok",
        ),
        // map43
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"..a/lib.si\" (aliases)))",
            "ok",
        ),
        // map44
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a..b/c\" (aliases)))",
            "ok",
        ),
        // map45
        (
            "(deps (root (aliases))\n(package 0 \"axi\" \"1.0.0\" \"registry+main\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi/lib.si\" (aliases))\n(package 1 \"axi\" \"1.0.0\" \"registry+main\" bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb \"b.si\" (aliases)))",
            "S023 0:3:10 the entries 0 and 1 both give the package `axi@1.0.0` from `registry+main`; keep one entry, and point each alias at its index",
        ),
        // map46
        (
            "(deps (root (aliases))\n(package 0 \"axi\" \"1.0.0\" \"registry+main\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi/lib.si\" (aliases))\n(package 1 \"axi\" \"1.0.0\" \"path+axi\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi/lib.si\" (aliases))\n(package 2 \"axi\" \"1.0.1\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi/lib.si\" (aliases)))",
            "ok",
        ),
        // map47
        (
            "(deps (root (aliases))\n(package 1 \"a-b\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a-b/lib.si\" (aliases)))",
            "S023 0:2:10 the entry has the index 1, but the next index is 0; number the entries 0, 1, 2, and so on, in file order",
        ),
        // map48
        (
            "(deps (root (aliases))\n(package 0 \"a-b\" \"x\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/p\" (aliases)))",
            "S023 0:2:12 the package name `a-b` is not an ASCII identifier of at most 64 bytes, or it is a keyword; rename the package to an identifier that is not a keyword",
        ),
        // map49
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"x\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/p\" (aliases)))",
            "S023 0:2:16 the version `x` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each part below 2^64; give the package a version such as `1.0.0`",
        ),
        // map50
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases))\n(package 1 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/p\" (aliases)))",
            "S023 0:3:98 the path `/p` is absolute or leaves the directory of the map; give a relative path under that directory, without `..`",
        ),
        // map51
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"x\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases))\n(package 0 \"b\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases)))",
            "S023 0:2:16 the version `x` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each part below 2^64; give the package a version such as `1.0.0`",
        ),
        // map52
        (
            "(deps (root (aliases (a 0) (a 0)))\n(package 0 \"a-b\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a-b/lib.si\" (aliases)))",
            "S023 0:2:12 the package name `a-b` is not an ASCII identifier of at most 64 bytes, or it is a keyword; rename the package to an identifier that is not a keyword",
        ),
        // map53
        (
            "(deps (root (aliases (a 0) (a 0)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:1:29 the package `root` has the alias `a` twice; give each dependency its own alias",
        ),
        // map54
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (x 1) (y 1) (x 1)))\n(package 1 \"b\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases)))",
            "S023 0:2:131 the package `a` has the alias `x` twice; give each dependency its own alias",
        ),
        // map55
        (
            "(deps (root (aliases (a 5)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:1:25 the alias `a` of `root` names the index 5, but the map has no such entry; give the alias the index of a package entry",
        ),
        // map56
        (
            "(deps (root (aliases (a 0) (a 7)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:1:29 the package `root` has the alias `a` twice; give each dependency its own alias",
        ),
        // map57
        (
            "(deps (root (aliases (a 7) (a 0)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))",
            "S023 0:1:25 the alias `a` of `root` names the index 7, but the map has no such entry; give the alias the index of a package entry",
        ),
        // map58
        (
            "(deps (root (aliases (b 0)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (c 9))))",
            "S023 0:2:121 the alias `c` of `a` names the index 9, but the map has no such entry; give the alias the index of a package entry",
        ),
        // map59
        (
            "(deps (root (aliases (b 3)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (a 0))))",
            "S023 0:1:25 the alias `b` of `root` names the index 3, but the map has no such entry; give the alias the index of a package entry",
        ),
        // map60
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (me 0))))",
            "S023 0:2:119 the package `a` depends on itself through `a`; remove one dependency of the cycle",
        ),
        // map61
        (
            "(deps (root (aliases (a 0)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (b 1)))\n(package 1 \"b\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases (a 0))))",
            "S023 0:3:119 the package `a` depends on itself through `b`; remove one dependency of the cycle",
        ),
        // map62
        (
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (b 1)))\n(package 1 \"b\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases (a 0))))",
            "S023 0:3:119 the package `a` depends on itself through `b`; remove one dependency of the cycle",
        ),
        // map63
        (
            "(deps (root (aliases (c 2)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (b 1)))\n(package 1 \"b\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases (a 0)))\n(package 2 \"c\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"c/lib.si\" (aliases (z 2))))",
            "S023 0:4:119 the package `c` depends on itself through `c`; remove one dependency of the cycle",
        ),
        // map64
        (
            "(deps (root (aliases (d 0) (g 1)))\n(package 0 \"dma\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"dma/lib.si\" (aliases (axi 2)))\n(package 1 \"gpu\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"gpu/lib.si\" (aliases (axi 2)))\n(package 2 \"axi\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi/lib.si\" (aliases)))",
            "ok",
        ),
        // map65
        (
            "(deps (root (aliases (a 0)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (b 1) (c 2)))\n(package 1 \"b\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases (c 2)))\n(package 2 \"c\" \"1.0.0\" \"path+x\" aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"c/lib.si\" (aliases (b 1))))",
            "S023 0:4:119 the package `b` depends on itself through `c`; remove one dependency of the cycle",
        ),
    ];

    #[test]
    fn each_map_gives_the_result_of_lean() {
        for (text, want) in CASES {
            assert_eq!(run(text), *want, "{text:?}");
        }
    }

    /// The map of a chain of `n` packages, each with an alias of the next, as Lean `chain`.
    fn ext(entries: &str) -> String {
        format!("(deps (root (aliases)) {entries})")
    }

    fn syntax_text(col: usize, expected: &str) -> String {
        format!(
            "S023 0:1:{col} expected {expected} in the dependency map; write each entry in the form of section 11.6"
        )
    }

    #[test]
    fn extern_entries_parse_as_lean_does() {
        let sram = "(extern \"vendor::sram\" sram_1024x32 (clock CLK) (reset) (deps (rdata ()) (q (a b))))";
        assert_eq!(run(&ext(sram)), "ok");
        let a64 = "a".repeat(64);
        let cases = [
            (
                format!(
                    "(extern \"k\" x (clock) (reset) (deps)) (package 0 \"a\" \"1.0.0\" \"s\" {a64} \"a.si\" (aliases))"
                ),
                syntax_text(63, "`extern`"),
            ),
            (
                "(foo)".to_owned(),
                syntax_text(25, "`package` or `lean` or `extern`"),
            ),
            (
                "(extern \"k\" x (clock \"c\") (reset) (deps))".to_owned(),
                syntax_text(45, "a name or `)`"),
            ),
            (
                "(extern \"k\" x (clock) (reset) (deps (q \"a\")))".to_owned(),
                syntax_text(63, "`(`"),
            ),
            (
                "(extern \"k\" x (clock) (reset) (deps (q (\"a\"))))".to_owned(),
                syntax_text(64, "a name or `)`"),
            ),
            (
                "(extern \"k\" x (clock) (deps))".to_owned(),
                syntax_text(47, "`reset`"),
            ),
        ];
        for (entries, expected) in cases {
            assert_eq!(run(&ext(&entries)), expected, "{entries}");
        }
    }

    #[test]
    fn a_checked_map_keeps_its_extern_entries() {
        let text = ext("(extern \"k\" x (clock C) (reset) (deps (q (a b)) (r ())))");
        let Ok(map) = check(&text) else {
            panic!("the map must check")
        };
        let w = files(map, (), Vec::new());
        let Some(x) = w.externs.get("k") else {
            panic!("the entry of `k` is missing")
        };
        let deps: Vec<_> = x
            .deps
            .iter()
            .map(|d| {
                (
                    d.output.as_str(),
                    d.inputs.iter().map(|i| i.0.as_str()).collect::<Vec<_>>(),
                )
            })
            .collect();
        assert_eq!(
            (
                x.name.as_str(),
                x.clock.as_ref().map(|c| c.0.as_str()),
                x.reset.is_none(),
                deps
            ),
            (
                "x",
                Some("C"),
                true,
                vec![("q", vec!["a", "b"]), ("r", vec![])]
            )
        );
    }

    #[test]
    fn domain_and_crossing_fields_parse_and_check() {
        let text = ext(
            "(extern \"k\" x (domain a (clock A) (reset)) (domain b (clock B) (reset R)) \
             (deps (q ())) (crossing d a b))",
        );
        let Ok(map) = check(&text) else {
            panic!("the map must check")
        };
        let w = files(map, (), Vec::new());
        let Some(x) = w.externs.get("k") else {
            panic!("the entry of `k` is missing")
        };
        let domains: Vec<_> = x
            .domains
            .iter()
            .map(|d| {
                (
                    d.name.as_str(),
                    d.clock.as_ref().map(|c| c.0.as_str()),
                    d.reset.as_ref().map(|r| r.0.as_str()),
                )
            })
            .collect();
        let crossings: Vec<_> = x
            .crossings
            .iter()
            .map(|c| (c.input.as_str(), c.src.as_str(), c.dst.as_str()))
            .collect();
        assert_eq!(
            (x.clock.is_none(), x.reset.is_none(), domains, crossings),
            (
                true,
                true,
                vec![("a", Some("A"), None), ("b", Some("B"), Some("R"))],
                vec![("d", "a", "b")]
            )
        );
        let cases = [
            (
                "(extern \"k\" x (foo) (reset) (deps))",
                syntax_text(39, "`clock` or `domain`"),
            ),
            (
                "(extern \"k\" x (domain a (clock A) (reset)) (clock B) (reset) (deps))",
                syntax_text(68, "`domain` or `deps`"),
            ),
            (
                "(extern \"k\" x (clock) (reset) (deps) x)",
                syntax_text(61, "`(` or `)`"),
            ),
            (
                "(extern \"k\" x (clock) (reset) (deps) (cross d a b))",
                syntax_text(62, "`crossing`"),
            ),
            (
                "(extern \"k\" x (domain a (clock A) (reset R)) (domain b (clock B) (reset A)) (deps))",
                "S023 0:1:96 the entry of `\"k\"` gives two clock or reset ports the name `A`; give each port its own name".to_owned(),
            ),
            (
                "(extern \"k\" x (domain a (clock A) (reset A)) (domain b (clock B) (reset)) (deps))",
                "S023 0:1:65 the entry of `\"k\"` gives the clock and the reset the name `A`; give the reset port another name".to_owned(),
            ),
        ];
        for (entries, expected) in cases {
            assert_eq!(run(&ext(entries)), expected, "{entries}");
        }
    }

    #[test]
    fn extern_entries_have_their_own_checks() {
        let form = |col: usize, n: &str| {
            format!(
                "S023 0:1:{col} the name `{n}` in the entry of `\"k\"` is not an ASCII identifier, or it is a core keyword; choose an identifier that is not a core keyword"
            )
        };
        let cases = [
            ("(extern \"k\" module (clock) (reset) (deps))", form(36, "module")),
            ("(extern \"k\" x (clock reg) (reset) (deps))", form(45, "reg")),
            ("(extern \"k\" fn (clock wire) (reset if) (deps))", "ok".to_owned()),
            (
                "(extern \"k\" x (clock C) (reset C) (deps))",
                "S023 0:1:55 the entry of `\"k\"` gives the clock and the reset the name `C`; give the reset port another name".to_owned(),
            ),
            (
                "(extern \"k\" x (clock) (reset) (deps)) (extern \"k\" y (clock) (reset) (deps))",
                "S023 0:1:70 the map has two entries for the extern key `\"k\"`; keep one entry for each key".to_owned(),
            ),
            (
                "(extern \"k\" x (clock) (reset) (deps)) (extern \"w\" x (clock) (reset) (deps))",
                "S023 0:1:70 the external name `x` is in the entries of `\"k\"` and `\"w\"`; give each extern its own external name".to_owned(),
            ),
        ];
        for (entries, expected) in cases {
            assert_eq!(run(&ext(entries)), expected, "{entries}");
        }
        // The name form of an entry comes before "Second extern entry".
        let late = ext(
            "(extern \"k\" x (clock) (reset) (deps)) (extern \"k\" mux (clock) (reset) (deps))",
        );
        assert!(run(&late).starts_with("S023 0:1:74 the name `mux`"));
    }

    fn chain(n: usize) -> String {
        let digest = "a".repeat(64);
        let mut text = "(deps (root (aliases (p 0)))".to_owned();
        for i in 0..n {
            let next = (i + 1) % n;
            let _ = write!(
                text,
                "\n(package {i} \"p{i}\" \"1.0.0\" \"path+x\" {digest} \"p{i}/lib.si\" (aliases (n {next})))"
            );
        }
        text.push(')');
        text
    }

    #[test]
    fn a_long_chain_back_to_its_start_is_a_cycle() {
        assert_eq!(
            run(&chain(200)),
            "S023 0:201:127 the package `p0` depends on itself through `p199`; remove one \
             dependency of the cycle"
        );
    }

    /// The walk keeps its own stack, so a very long chain uses no call stack.
    #[test]
    fn a_very_long_chain_needs_no_call_stack() {
        let text = chain(20_000);
        let got = run(&text);
        assert!(got.starts_with("S023 0:20001:"), "{got}");
    }

    /// The SHA-256 of the bytes `abc`.
    const ABC: &str = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";

    /// A map of two packages with the digests `d0` and `d1`, as Lean `digestMap`.
    fn digest_map(d0: &str, d1: &str) -> String {
        format!(
            "(deps (root (aliases (a 0)))\n(package 0 \"a\" \"1.0.0\" \"s\" {d0} \"a.si\" \
             (aliases (x 1)))\n(package 1 \"b\" \"1.0.0\" \"s\" {d1} \"b.si\" (aliases)))"
        )
    }

    /// Step 7 on two files with the bytes `abc`, as Lean `digestRun`.
    fn digest_run(d0: &str, d1: &str) -> String {
        let bytes = [b"abc".to_vec(), b"abc".to_vec()];
        match check(&digest_map(d0, d1)).and_then(|m| m.check_digests(&bytes, &[])) {
            Ok(()) => "ok".to_owned(),
            Err(e) => format!(
                "{} {}:{}:{} {}",
                e.code, e.pos.file, e.pos.line, e.pos.col, e.message
            ),
        }
    }

    #[test]
    fn the_digests_come_in_index_order_at_the_digest_of_the_entry() {
        let zeros = "0".repeat(64);
        let ones = "1".repeat(64);
        assert_eq!(digest_run(ABC, ABC), "ok");
        assert_eq!(
            digest_run(ABC, &zeros),
            format!(
                "S023 0:3:28 the bytes of `b.si` have the digest {ABC}, but the map gives {zeros}; \
                 lock the packages again, or restore the file"
            )
        );
        assert_eq!(
            digest_run(&ones, &zeros),
            format!(
                "S023 0:2:28 the bytes of `a.si` have the digest {ABC}, but the map gives {ones}; \
                 lock the packages again, or restore the file"
            )
        );
    }

    /// A map with the package path `f`, as Lean `pathMap`.
    fn path_map(f: &str) -> String {
        format!(
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" {} \"{f}\" \
             (aliases)))",
            "a".repeat(64)
        )
    }

    /// The forms of a directory path (section 11.6, F83), as the Lean tests of `pathMap`.
    #[test]
    fn a_path_with_a_last_slash_names_a_package_directory() {
        for f in ["a/", "a/b/", "a.si/"] {
            assert_eq!(run(&path_map(f)), "ok", "{f}");
        }
        for f in ["./", "a/./", "a//", "a/b//"] {
            assert_eq!(run(&path_map(f)), err_at(2, 98, &no_file_text(f)), "{f}");
        }
        for f in ["../a/", "/a/"] {
            assert_eq!(run(&path_map(f)), err_at(2, 98, &root_path_text(f)), "{f}");
        }
    }

    /// The SHA-256 of the listing of one member `a.si` with the bytes `abc` (section 11.6).
    const ABC_LISTING: &str = "18d00d6d27ae969731b30ee778e23245cbe66f398ca1e3cc5d675285cb31ac3c";

    /// A map of a package directory `a/` and a package file `b.si`, as Lean `dirMap`.
    fn dir_map(d0: &str, d1: &str) -> String {
        format!(
            "(deps (root (aliases (a 0)))\n(package 0 \"a\" \"1.0.0\" \"s\" {d0} \"a/\" \
             (aliases (x 1)))\n(package 1 \"b\" \"1.0.0\" \"s\" {d1} \"b.si\" (aliases)))"
        )
    }

    /// Step 7 on `dir_map` with the listing of `a.si` and the bytes `abc`, as Lean
    /// `dirDigestRun`.
    fn dir_digest_run(d0: &str, d1: &str) -> String {
        let bytes = [
            crate::listing(&[("a.si", b"abc".as_slice())]),
            b"abc".to_vec(),
        ];
        match check(&dir_map(d0, d1)).and_then(|m| m.check_digests(&bytes, &[])) {
            Ok(()) => "ok".to_owned(),
            Err(e) => format!(
                "{} {}:{}:{} {}",
                e.code, e.pos.file, e.pos.line, e.pos.col, e.message
            ),
        }
    }

    #[test]
    fn a_package_directory_has_the_digest_of_its_listing() {
        let listing = crate::listing(&[("a.si", b"abc".as_slice())]);
        assert_eq!(listing, format!("{ABC}  a.si\n").into_bytes());
        assert_eq!(sha256::hex(&sha256::hash(&listing)), ABC_LISTING);
        assert!(crate::listing(&[]).is_empty());
        let zeros = "0".repeat(64);
        assert_eq!(dir_digest_run(ABC_LISTING, ABC), "ok");
        assert_eq!(
            dir_digest_run(&zeros, ABC),
            format!(
                "S023 0:2:28 the files of `a/` have the digest {ABC_LISTING}, but the map gives \
                 {zeros}; lock the packages again, or restore the files"
            )
        );
        assert_eq!(
            dir_digest_run(ABC_LISTING, &zeros),
            format!(
                "S023 0:3:28 the bytes of `b.si` have the digest {ABC}, but the map gives {zeros}; \
                 lock the packages again, or restore the file"
            )
        );
    }

    /// Rules 1, 2, and 3 of the discovery (section 11.6, F83), as the Lean tests of
    /// `isMember` and `memberForm`.
    #[test]
    fn a_member_has_a_lowercase_name_that_ends_with_si() {
        for n in [
            "alu.si",
            "csr_file.si",
            "a1.si",
            "alu.SI",
            "Alu.si",
            "lib.si",
            "x-y.si",
        ] {
            assert!(crate::is_member(n.as_bytes()), "{n}");
        }
        for n in [
            "._csr.si",
            ".#alu.si",
            "_draft.si",
            "README.md",
            "si",
            "a.sx",
        ] {
            assert!(!crate::is_member(n.as_bytes()), "{n}");
        }
        assert!(crate::is_member(b"a\xff.si"));
        let a64 = format!("{}.si", "a".repeat(64));
        for n in ["alu.si", "csr_file.si", "a1.si", "a_.si", a64.as_str()] {
            assert!(crate::member_form(n), "{n}");
        }
        let a65 = format!("{}.si", "a".repeat(65));
        for n in [
            "alu.SI",
            "Alu.si",
            "csr-file.si",
            "lib.si",
            "std.si",
            "fn.si",
            "module.si",
            "1a.si",
            "_a.si",
            ".si",
            "a.b.si",
            "a\u{fffd}.si",
            a65.as_str(),
        ] {
            assert!(!crate::member_form(n), "{n}");
        }
    }

    /// The file table of a workspace with a root directory and a package directory (F83), as
    /// the Lean test of `Workspace.table`.
    #[test]
    fn the_file_table_gives_the_path_and_the_stem_of_a_member() {
        let map = check(&dir_map(ABC, ABC)).unwrap();
        let member = |n: &str, f| Member {
            name: Some(n.to_owned()),
            file: f,
        };
        let w = map.workspace(
            vec![member("top.si", "r")],
            vec![vec![member("csr.si", "f0")], vec![Member::file("f1")]],
        );
        let info = |package: usize, path: &str, stem: Option<&str>| crate::FileInfo {
            package,
            path: Some(path.to_owned()),
            stem: stem.map(str::to_owned),
        };
        assert_eq!(
            w.table(),
            [
                info(0, "top.si", Some("top")),
                info(1, "a/csr.si", Some("csr")),
                info(2, "b.si", None)
            ]
        );
        assert_eq!(w.path(0).as_deref(), Some("top.si"));
    }

    /// A map of two packages with the `lean` entries `rest`, as Lean `lean2`.
    fn lean2(rest: &str) -> String {
        let a64 = "a".repeat(64);
        let pkg = |i: usize, n: &str| {
            format!("(package {i} \"{n}\" \"1.0.0\" \"s\" {a64} \"{n}.si\" (aliases))")
        };
        format!(
            "(deps (root (aliases))\n{}\n{}\n{rest})",
            pkg(0, "a"),
            pkg(1, "b")
        )
    }

    /// A module of a `lean` entry, as Lean `modLine`.
    fn module(u: &str, f: &str) -> String {
        format!("(module \"{u}\" \"{f}\" {})", "a".repeat(64))
    }

    fn err_at(line: usize, col: usize, message: &str) -> String {
        format!("S023 0:{line}:{col} {message}")
    }

    /// The `lean` entries of slice 6a: the cases of the Lean tests of `Test/Package.lean`.
    #[test]
    fn lean_entries_check_as_lean_does() {
        let two = format!(
            "(lean 0 Demo {} {})\n(lean 1 Other)",
            module("Demo", "d/Demo.lean"),
            module("Demo.A.B", "d/Demo/A/B.lean")
        );
        assert_eq!(run(&lean2(&two)), "ok");
        let map = check(&lean2(&format!(
            "(lean 1 Demo {})",
            module("Demo.A", "d/A.lean")
        )));
        let paths: Vec<_> = map
            .as_ref()
            .map(|m| m.lean_paths().collect())
            .unwrap_or_default();
        assert_eq!(paths, ["d/A.lean"]);
        assert_eq!(
            run(&ext("(extern \"k\" x (clock) (reset) (deps)) (lean 0 D)")),
            syntax_text(63, "`extern`")
        );
        assert_eq!(
            run(&ext("(lean 0 D) (package)")),
            syntax_text(36, "`lean` or `extern`")
        );
        assert_eq!(run(&ext("(lean 0 1D)")), syntax_text(32, "a name"));
        assert_eq!(run(&ext("(lean 0 D (mod))")), syntax_text(35, "`module`"));
        assert_eq!(
            run(&lean2("(lean 2 Lean)")),
            err_at(4, 7, &lean_index_text(2))
        );
        for n in RESERVED_NAMESPACES {
            assert_eq!(
                run(&lean2(&format!("(lean 0 {n})"))),
                err_at(4, 9, &lean_namespace_text(n))
            );
        }
        let one = |u: &str, f: &str| lean2(&format!("(lean 0 Demo {})", module(u, f)));
        assert_eq!(
            run(&one("Other.A", "d/A.lean")),
            err_at(4, 22, &lean_module_form_text("Other.A", "Demo"))
        );
        assert_eq!(
            run(&one("Demo..A", "d/A.lean")),
            err_at(4, 22, &lean_module_form_text("Demo..A", "Demo"))
        );
        assert_eq!(
            run(&one("Demo.A", "../A.lean")),
            err_at(4, 31, &root_path_text("../A.lean"))
        );
        assert_eq!(
            run(&one("Demo.A", "d/")),
            err_at(4, 31, &no_file_text("d/"))
        );
        assert_eq!(
            run(&lean2(&format!(
                "(lean 0 Demo)\n(lean 0 Demo {})",
                module("X", "d/A.lean")
            ))),
            err_at(5, 22, &lean_module_form_text("X", "Demo"))
        );
        assert_eq!(
            run(&lean2("(lean 0 Demo)\n(lean 0 Demo)")),
            err_at(5, 7, &second_lean_text(0))
        );
        assert_eq!(
            run(&lean2("(lean 0 Demo)\n(lean 1 Demo)")),
            err_at(5, 9, &lean_namespace_twice_text("Demo"))
        );
        let twice = format!(
            "(lean 0 Demo {} {})",
            module("Demo.A", "a.lean"),
            module("Demo.A", "b.lean")
        );
        assert_eq!(
            run(&lean2(&twice)),
            err_at(4, 114, &lean_module_twice_text("Demo.A"))
        );
        assert_eq!(
            run(&lean2(&format!(
                "(lean 0 Demo)\n(lean 1 Demo {})",
                module("Demo.A", "a.lean")
            ))),
            err_at(5, 9, &lean_namespace_twice_text("Demo"))
        );
        assert_eq!(
            run(&lean2(
                "(lean 0 Lean)\n(extern \"k\" x (clock) (reset) (deps))\n\
                 (extern \"k\" y (clock) (reset) (deps))"
            )),
            err_at(4, 9, &lean_namespace_text("Lean"))
        );
    }

    /// Step 7 with the digests of two Lean modules after the package file, as Lean
    /// `leanDigestRun`.
    fn lean_digest_run(d0: &str, d1: &str, pkg: &str) -> String {
        let text = format!(
            "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"s\" {pkg} \"a.si\" \
             (aliases))\n(lean 0 D (module \"D.A\" \"A.lean\" {d0}) (module \"D.B\" \"B.lean\" {d1})))"
        );
        let abc = [b"abc".to_vec()];
        let leans = [b"abc".to_vec(), b"abc".to_vec()];
        match check(&text).and_then(|m| m.check_digests(&abc, &leans)) {
            Ok(()) => "ok".to_owned(),
            Err(e) => err_at(e.pos.line, e.pos.col, &e.message),
        }
    }

    #[test]
    fn the_digests_of_the_lean_modules_come_after_the_package_files() {
        let (zeros, ones, twos) = ("0".repeat(64), "1".repeat(64), "2".repeat(64));
        assert_eq!(lean_digest_run(ABC, ABC, ABC), "ok");
        assert_eq!(
            lean_digest_run(&ones, &zeros, ABC),
            err_at(3, 34, &digest_text("A.lean", ABC, &ones))
        );
        assert_eq!(
            lean_digest_run(ABC, &zeros, ABC),
            err_at(3, 123, &digest_text("B.lean", ABC, &zeros))
        );
        assert_eq!(
            lean_digest_run(&ones, ABC, &twos),
            err_at(2, 28, &digest_text("a.si", ABC, &twos))
        );
    }

    #[test]
    fn a_checked_map_makes_the_workspace_in_index_order() {
        let map = check(&digest_map(ABC, ABC)).unwrap();
        assert_eq!(map.paths().collect::<Vec<_>>(), ["a.si", "b.si"]);
        let w = files(map, "r", vec!["f0", "f1"]);
        assert_eq!(w.files().copied().collect::<Vec<_>>(), ["r", "f0", "f1"]);
        assert_eq!(
            (
                w.path(0).as_deref(),
                w.path(1).as_deref(),
                w.path(2).as_deref(),
                w.path(3).as_deref()
            ),
            (None, Some("a.si"), Some("b.si"), None)
        );
        let names: Vec<&str> = w.packages.iter().map(|p| p.id.name.as_str()).collect();
        assert_eq!(names, ["a", "b"]);
        assert_eq!(w.aliases.get("a"), Some(&0));
        assert_eq!(w.packages[0].aliases.get("x"), Some(&1));
        assert!(w.packages[1].aliases.is_empty());
    }

    #[test]
    fn a_single_file_is_the_workspace_of_its_root() {
        let w = Workspace::from("r");
        assert_eq!(w.files().copied().collect::<Vec<_>>(), ["r"]);
        assert!(w.packages.is_empty() && w.aliases.is_empty());
        assert_eq!(w.path(0), None);
    }

    #[test]
    fn try_map_gives_each_file_its_index_and_stops_at_the_first_error() {
        let map = check(&digest_map(ABC, ABC)).unwrap();
        let w = files(map, 10, vec![20, 30]);
        let shifted = w
            .borrowed()
            .try_map(|file, x| Ok::<_, ()>(x + file))
            .unwrap();
        assert_eq!(shifted.files().copied().collect::<Vec<_>>(), [10, 21, 32]);
        let mut seen = Vec::new();
        let failed = w.try_map(|file, _| {
            seen.push(file);
            if file == 1 { Err(file) } else { Ok(()) }
        });
        assert_eq!((failed.err(), seen), (Some(1), vec![0, 1]));
    }
}
