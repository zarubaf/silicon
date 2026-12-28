// SPDX-License-Identifier: Apache-2.0
//! The packages of the Silicon front end (section 4.4 of the front-end spec): SHA-256 for the
//! digest names, the dependency map with the checks of pass 0, and the workspace.

mod check;
#[cfg(test)]
mod counters;
mod map;
pub mod sha256;
#[cfg(test)]
mod tests_scaling;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use syntax::Pos;

pub use check::{Map, check, listed};

/// The name `x` of an item of the package with the number `pkg` in a type or a value, as Lean
/// `Package.mark`. The package `i` of the map has the number `i + 1`, and the root has 0
/// (`Workspace::table`). An item of a package carries a mark of its package before its name: the
/// character U+0001, the number in decimal, and the character U+0002. A message replaces the mark
/// with the prefix of the package (`Workspace::expand`), and a serialization with its token
/// (`unmark`). The root has no mark. Thus a type of the root keeps its form, and two items of one
/// name in two packages have two names. The lexer rejects each control character, so no source
/// name holds a mark.
#[must_use]
pub fn mark(pkg: usize, x: &str) -> Cow<'_, str> {
    if pkg == 0 {
        Cow::Borrowed(x)
    } else {
        Cow::Owned(format!("\u{1}{pkg}\u{2}{x}"))
    }
}

/// The value of a nonempty string of decimal digits, as Lean `String.toNat?`.
fn digits(f: &str) -> Option<usize> {
    if f.is_empty() || !f.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    f.parse().ok()
}

/// The name of an item of a member of a directory (section 7.1, F83), as Lean
/// `Package.stemmed`. The mark of the stem `s` is the character U+0003, the stem, and the
/// character U+0004, which takes the place of `s::`. Thus the mark has the length of the text
/// that it stands for, and a bound of a message counts the same bytes. A message prints the stem
/// only where its reader writes it (`expand_in`).
#[must_use]
pub fn stemmed(s: &str, x: &str) -> String {
    format!("\u{3}{s}\u{4}{x}")
}

/// The package number and the name without its mark of a name that `mark` gives, as Lean
/// `Package.unmark`. A name without a mark is of the root, the package 0. The name has `s::` in
/// place of the mark of each stem (`stemmed`), as Lean `Package.plainName` gives it, so no
/// serialization holds a mark. The mark and `s::` have one length.
#[must_use]
pub fn unmark(x: &str) -> (usize, Cow<'_, str>) {
    let (pkg, name) = package_of(x);
    let plain = if name.contains(['\u{3}', '\u{4}']) {
        Cow::Owned(name.replace('\u{3}', "").replace('\u{4}', "::"))
    } else {
        Cow::Borrowed(name)
    };
    (pkg, plain)
}

/// The package number and the rest of a name that `mark` gives.
fn package_of(x: &str) -> (usize, &str) {
    let Some(rest) = x.strip_prefix('\u{1}') else {
        return (0, x);
    };
    let Some((file, name)) = rest.split_once('\u{2}') else {
        return (0, x);
    };
    if rest.contains('\u{1}') || name.contains('\u{2}') {
        return (0, x);
    }
    match digits(file) {
        Some(k) => (k, name),
        None => (0, x),
    }
}

/// The prefix of the package with the number `pkg` at the level `level` (section 5.6, message
/// form of a dependency type), as Lean `Package.prefixAt`. `ids` holds the `PackageId` of each
/// package in index order. Level 1 is the package name of the map, level 2 adds `@` and the
/// version, and level 3 adds the source in parentheses.
fn prefix_at(ids: &[PackageId], level: u8, pkg: usize) -> String {
    let Some(p) = pkg.checked_sub(1).and_then(|k| ids.get(k)) else {
        return String::new();
    };
    match level {
        1 => p.name.clone(),
        2 => format!("{}@{}", p.name, p.version),
        _ => format!("{}@{}({})", p.name, p.version, p.source),
    }
}

/// A piece of a message, as Lean `Package.Piece`: text, or the name of an item with its
/// package and its stem.
enum Piece<'a> {
    Text(&'a str),
    Name(usize, Option<&'a str>, &'a str),
}

/// The name at the start of `s`, as Lean `Package.nameAt`: its identifier characters, and the
/// text after them.
fn name_at(s: &str) -> (&str, &str) {
    let end = s
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .unwrap_or(s.len());
    s.split_at(end)
}

/// The parts of the text `t` after the start of a mark of a stem (U+0003), as Lean
/// `Package.afterStem`. They are the stem, the name of the item after the mark, and the text
/// after them. The bound of a message
/// can cut a mark inside its stem (section 5.6). A cut mark has no U+0004 after its stem, so it
/// gives no name, and the text after the rest of its stem stays.
fn after_stem(t: &str) -> (Option<(&str, &str)>, &str) {
    let (s, rest) = name_at(t);
    match rest.strip_prefix('\u{4}') {
        Some(z) => {
            let (x, after) = name_at(z);
            (Some((s, x)), after)
        }
        None => (None, rest),
    }
}

/// The pieces of the text `t` of the package `pkg`, as Lean `Package.stemPieces`: the text
/// before the first mark of a stem, then for each mark of a stem the name of the item of `pkg`
/// that follows it and the text after the name (`after_stem`).
fn stem_pieces<'a>(pkg: usize, t: &'a str, out: &mut Vec<Piece<'a>>) {
    let mut parts = t.split('\u{3}');
    out.push(Piece::Text(parts.next().unwrap_or_default()));
    for part in parts {
        let (name, after) = after_stem(part);
        if let Some((s, x)) = name {
            out.push(Piece::Name(pkg, Some(s), x));
        }
        out.push(Piece::Text(after));
    }
}

/// The pieces of a message `s`, as Lean `Package.pieces`. A mark of a package gives the package
/// of the name after it, and a mark of a stem right after it belongs to that name. Each other
/// mark of a stem names an item of the root. The rest of a cut mark of a package is its digits,
/// and they print nothing.
fn pieces(s: &str) -> Vec<Piece<'_>> {
    let mut out = Vec::new();
    let mut parts = s.split('\u{1}');
    stem_pieces(0, parts.next().unwrap_or_default(), &mut out);
    for part in parts {
        let Some((f, rest)) = part.split_once('\u{2}') else {
            out.push(Piece::Text(
                part.trim_start_matches(|c: char| c.is_ascii_digit()),
            ));
            continue;
        };
        match (digits(f), rest.strip_prefix('\u{3}')) {
            (Some(k), Some(stemmed)) => {
                let (name, after) = after_stem(stemmed);
                if let Some((st, x)) = name {
                    out.push(Piece::Name(k, Some(st), x));
                }
                stem_pieces(0, after, &mut out);
            }
            (Some(k), None) => {
                let (x, after) = name_at(rest);
                out.push(Piece::Name(k, None, x));
                stem_pieces(0, after, &mut out);
            }
            (None, _) => stem_pieces(0, rest, &mut out),
        }
    }
    out
}

/// The message `s` as its reader writes it (section 5.6, F83), as Lean `Package.expandIn`. `own` is
/// the stem of the member of the root in which the message stands, if it stands in one. An item of
/// that member prints its bare name, unless the name is a prelude type name (`syntax::TYPE_NAMES`).
/// Such an item keeps its stem, so it never prints as the prelude type. An item of another member
/// of the root prints `stem::x`. An item of a package prints `<prefix>::x`. The member comes after
/// the prefix only when two items of that package print one text. The message takes the lowest
/// level at which no two packages print one head. The head of an item of a package is its prefix
/// with its member, and the head of an item of the root is its stem when it prints one. Pass 0
/// rejects two entries with one name, version, and source, so level 3 always separates them. The
/// work is linear in the length of `s` and the prefixes, times a logarithm.
#[must_use]
pub fn expand_in<'a>(ids: &[PackageId], own: Option<&str>, s: &'a str) -> Cow<'a, str> {
    if !s.contains(['\u{1}', '\u{3}']) {
        return Cow::Borrowed(s);
    }
    let ps = pieces(s);
    let mut stems: BTreeMap<(usize, &str), BTreeSet<Option<&str>>> = BTreeMap::new();
    for p in &ps {
        if let Piece::Name(k, st, x) = p {
            stems.entry((*k, *x)).or_default().insert(*st);
        }
    }
    let head = |level: u8, k: usize, st: Option<&str>, x: &str| -> Option<String> {
        if k == 0 {
            return st
                .filter(|s| Some(*s) != own || syntax::TYPE_NAMES.contains(&x))
                .map(str::to_owned);
        }
        let prefix = prefix_at(ids, level, k);
        let twice = stems.get(&(k, x)).is_some_and(|set| set.len() > 1);
        match st {
            Some(m) if twice => Some(format!("{prefix}::{m}")),
            _ => Some(prefix),
        }
    };
    let apart = |level: u8| {
        let mut owner: BTreeMap<String, usize> = BTreeMap::new();
        ps.iter().all(|p| match p {
            Piece::Name(k, st, x) => {
                head(level, *k, *st, x).is_none_or(|h| *owner.entry(h).or_insert(*k) == *k)
            }
            Piece::Text(_) => true,
        })
    };
    let level = (1..3).find(|&l| apart(l)).unwrap_or(3);
    let mut out = String::with_capacity(s.len());
    for p in &ps {
        match p {
            Piece::Text(t) => out.push_str(t),
            Piece::Name(k, st, x) => {
                if let Some(h) = head(level, *k, *st, x) {
                    out.push_str(&h);
                    out.push_str("::");
                }
                out.push_str(x);
            }
        }
    }
    Cow::Owned(out)
}

/// Rule 2 of the discovery (section 11.6, F83), as Lean `Package.isMember`: a name that does not
/// start with `.` or `_` and ends with `.si`, in any case, is a member. It reads bytes, so it also
/// takes a name that is not UTF-8.
#[must_use]
pub fn is_member(name: &[u8]) -> bool {
    let end = name.len().saturating_sub(3);
    !name.starts_with(b".")
        && !name.starts_with(b"_")
        && name
            .get(end..)
            .is_some_and(|e| e.eq_ignore_ascii_case(b".si"))
}

/// Rule 3 of the discovery (section 11.6, F83), as Lean `Package.memberForm`: a member name
/// matches `[a-z][a-z0-9_]*\.si`, and its stem is not a keyword, not `std`, not `lib`, and at most
/// 64 bytes.
#[must_use]
pub fn member_form(name: &str) -> bool {
    let Some(stem) = name.strip_suffix(".si") else {
        return false;
    };
    let mut chars = stem.bytes();
    chars.next().is_some_and(|c| c.is_ascii_lowercase())
        && chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_')
        && stem.len() <= 64
        && syntax::SyntaxKind::keyword(stem).is_none()
        && stem != "std"
        && stem != "lib"
}

/// The listing of a package directory (section 11.6, F83), as Lean `Package.listing`: one line
/// for each member in member order. A line is the SHA-256 of the member in 64 lowercase
/// hexadecimal digits, two spaces, the name, and LF. The digest of the directory is the SHA-256
/// of the listing.
#[must_use]
pub fn listing(members: &[(&str, &[u8])]) -> Vec<u8> {
    let mut out = Vec::new();
    for (name, bytes) in members {
        out.extend_from_slice(sha256::hex(&sha256::hash(bytes)).as_bytes());
        out.extend_from_slice(b"  ");
        out.extend_from_slice(name.as_bytes());
        out.push(b'\n');
    }
    out
}

/// The code of pass 0 (section 6.1 of the front-end spec).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    /// A rule of the dependency map is broken.
    S023,
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Code::S023 => "S023",
        })
    }
}

/// An error of pass 0. Its position is in the map, with the file index 0 (section 6.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub code: Code,
    pub pos: Pos,
    pub message: String,
}

/// The `PackageId` of a package entry (section 7.1), as Lean `Package.Id`: the name, the
/// version, the canonical source identity, and the content digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageId {
    pub name: String,
    pub version: String,
    pub source: String,
    pub digest: String,
}

impl PackageId {
    /// The serialization of the `PackageId` (section 7.1), as Lean `Package.Id.serialize`: for
    /// example `(package "axi" "1.8.0" "registry+main" <64 hex>)`. A string of the map has no
    /// `"`, no `\`, and no control character, so it needs no escape.
    #[must_use]
    pub fn serialize(&self) -> String {
        format!(
            "(package \"{}\" \"{}\" \"{}\" {})",
            self.name, self.version, self.source, self.digest
        )
    }
}

/// An alias table (section 9.7): an ordered map from an alias to a package index.
pub type Aliases = BTreeMap<String, usize>;

/// A `deps` entry of an extern entry, as Lean `Package.Dep`: an output and its inputs, each name
/// with the position of its token in the map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dep {
    pub output: String,
    pub output_pos: Pos,
    pub inputs: Vec<(String, Pos)>,
}

/// A `domain` field of an extern entry (slice 6b), as Lean `Package.DomainField`: the name of a
/// domain formal, and the clock and the reset port names of that domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainField {
    pub name: String,
    pub name_pos: Pos,
    pub clock: Option<(String, Pos)>,
    pub reset: Option<(String, Pos)>,
}

/// A `crossing` field of an extern entry (slice 6b), as Lean `Package.Crossing`: the input and
/// the domains `FROM` (`src`) and `TO` (`dst`), each name with the position of its token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Crossing {
    pub input: String,
    pub input_pos: Pos,
    pub src: String,
    pub src_pos: Pos,
    pub dst: String,
    pub dst_pos: Pos,
}

/// The clock and the reset port names of one field of an extern entry.
pub type Field<'a> = (&'a Option<(String, Pos)>, &'a Option<(String, Pos)>);

/// An extern entry of the map (section 11.6), as Lean `Package.Extern`: the key, the external
/// name, the clock and the reset port names, and the `deps` field. Each name has the position of
/// its token in the map. An entry with `domain` fields (slice 6b) has them in `domains`, and no
/// `clock` and no `reset`. `crossings` holds the `crossing` fields in entry order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Extern {
    pub key: String,
    pub key_pos: Pos,
    pub name: String,
    pub name_pos: Pos,
    pub clock: Option<(String, Pos)>,
    pub reset: Option<(String, Pos)>,
    pub deps: Vec<Dep>,
    pub domains: Vec<DomainField>,
    pub crossings: Vec<Crossing>,
}

impl Extern {
    /// The clock and the reset port names of each field, in entry order, as Lean
    /// `Extern.fields`: one pair for the form of slice 5b, else one pair for each `domain` field.
    #[must_use]
    pub fn fields(&self) -> Vec<Field<'_>> {
        if self.domains.is_empty() {
            vec![(&self.clock, &self.reset)]
        } else {
            self.domains.iter().map(|d| (&d.clock, &d.reset)).collect()
        }
    }

    /// The clock and the reset port names in entry order, as Lean `Extern.ports`.
    pub(crate) fn ports(&self) -> impl Iterator<Item = &(String, Pos)> {
        self.fields()
            .into_iter()
            .flat_map(|(c, r)| c.iter().chain(r.iter()))
    }
}

/// The extern entries of a map by their keys. Pass 0 makes each key unique.
pub type Externs = BTreeMap<String, Extern>;

/// A file of a package or of the root, as Lean `Package.Member`: the name of a member of a
/// directory (section 11.6, F83), and the content of the file. A package file and a one-file
/// root have no name.
pub struct Member<T> {
    pub name: Option<String>,
    pub file: T,
}

impl<T> Member<T> {
    /// A package file or a one-file root: a file with no member name.
    pub fn file(file: T) -> Member<T> {
        Member { name: None, file }
    }
}

/// A package of a workspace, as Lean `Package.Pkg`: its `PackageId`, the path of its entry in
/// the map, its alias table, and its files in member order. A package file has one file.
pub struct Pkg<T> {
    pub id: PackageId,
    pub path: String,
    pub aliases: Aliases,
    pub members: Vec<Member<T>>,
}

/// The entry of a file in the file table of a workspace (section 9.7), as Lean
/// `Package.FileInfo`. It holds the number of its package (`mark`), the path of its error line
/// (section 6.2), and the stem of a member of a directory (section 11.6). A one-file root has no
/// path, and a file that is no member has no stem.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FileInfo {
    pub package: usize,
    pub path: Option<String>,
    pub stem: Option<String>,
}

/// A workspace (section 9.7 of the front-end spec), as Lean `Package.Workspace`: the files of
/// the root with its alias table, the packages in index order, and the extern entries.
/// `namespaces` maps the index of each package with a `lean` entry to its Lean namespace (slice
/// 6a). `T` is the content of a file, for example its parse. A command without a dependency map
/// has a workspace with the root only.
pub struct Workspace<T> {
    pub root: Vec<Member<T>>,
    pub aliases: Aliases,
    pub packages: Vec<Pkg<T>>,
    pub externs: Externs,
    pub namespaces: BTreeMap<usize, String>,
}

/// A single file is the workspace of its root, as the Lean coercion gives it.
impl<T> From<T> for Workspace<T> {
    fn from(root: T) -> Workspace<T> {
        Workspace::of_root(vec![Member::file(root)])
    }
}

/// The files `ms` with a reference to the content of each file.
fn borrow<T>(ms: &[Member<T>]) -> Vec<Member<&T>> {
    ms.iter()
        .map(|m| Member {
            name: m.name.clone(),
            file: &m.file,
        })
        .collect()
}

impl<T> Workspace<T> {
    /// The workspace of the files `root` of a root alone, with no dependency map: a one-file root
    /// or a root directory.
    #[must_use]
    pub fn of_root(root: Vec<Member<T>>) -> Workspace<T> {
        Workspace {
            root,
            aliases: Aliases::new(),
            packages: Vec::new(),
            externs: Externs::new(),
            namespaces: BTreeMap::new(),
        }
    }

    /// The content of each file in index order (section 9.7), as Lean `Workspace.files`: the
    /// files of the root, then the files of each package in the order of the map. The files of a
    /// directory are in member order.
    pub fn files(&self) -> impl Iterator<Item = &T> {
        self.root
            .iter()
            .chain(self.packages.iter().flat_map(|p| &p.members))
            .map(|m| &m.file)
    }

    /// The content of each file of the root, in member order, as Lean `Workspace.rootFiles`.
    pub fn root_files(&self) -> impl Iterator<Item = &T> {
        self.root.iter().map(|m| &m.file)
    }

    /// The file table by file index (section 9.7), as Lean `Workspace.table`: the package of
    /// each file, the path of its error line, and its stem. The files of the root have the
    /// package 0, and the files of the package `i` have the package `i + 1`. A package file has
    /// its path in the map. A member has the path of its directory in the map and then its name,
    /// and a member of a root directory has its name (section 6.2, F83).
    #[must_use]
    pub fn table(&self) -> Vec<FileInfo> {
        let info = |package: usize, dir: Option<&str>, m: &Member<T>| match &m.name {
            Some(n) => FileInfo {
                package,
                path: Some(format!("{}{n}", dir.unwrap_or_default())),
                stem: Some(n.strip_suffix(".si").unwrap_or(n).to_owned()),
            },
            None => FileInfo {
                package,
                path: dir.map(str::to_owned),
                stem: None,
            },
        };
        let packages = self.packages.iter().enumerate();
        self.root
            .iter()
            .map(|m| info(0, None, m))
            .chain(
                packages.flat_map(|(i, p)| {
                    p.members.iter().map(move |m| info(i + 1, Some(&p.path), m))
                }),
            )
            .collect()
    }

    /// The path of the error line of the file with the index `file`, as Lean
    /// `Workspace.path?`: its path in the file table. A one-file root has none.
    #[must_use]
    pub fn path(&self, file: usize) -> Option<String> {
        self.table().into_iter().nth(file)?.path
    }

    /// The message `s` at a position in the file `reader`, as Lean `Workspace.expand`
    /// (`expand_in`). The reader is a member of the root when its file is one.
    #[must_use]
    pub fn expand<'a>(&self, reader: usize, s: &'a str) -> Cow<'a, str> {
        let own = self
            .table()
            .into_iter()
            .nth(reader)
            .filter(|f| f.package == 0)
            .and_then(|f| f.stem);
        let ids: Vec<PackageId> = self.packages.iter().map(|p| p.id.clone()).collect();
        expand_in(&ids, own.as_deref(), s)
    }

    /// The workspace with a reference to the content of each file.
    #[must_use]
    pub fn borrowed(&self) -> Workspace<&T> {
        Workspace {
            root: borrow(&self.root),
            aliases: self.aliases.clone(),
            packages: self
                .packages
                .iter()
                .map(|p| Pkg {
                    id: p.id.clone(),
                    path: p.path.clone(),
                    aliases: p.aliases.clone(),
                    members: borrow(&p.members),
                })
                .collect(),
            externs: self.externs.clone(),
            namespaces: self.namespaces.clone(),
        }
    }

    /// Applies `f` to the file index and the content of each file, in index order, as Lean
    /// `Workspace.mapM` in `Except`. The first error stops the walk.
    ///
    /// # Errors
    /// Returns the first error of `f`.
    pub fn try_map<U, E>(
        self,
        mut f: impl FnMut(usize, T) -> Result<U, E>,
    ) -> Result<Workspace<U>, E> {
        let mut next = 0;
        let mut members = |ms: Vec<Member<T>>| -> Result<Vec<Member<U>>, E> {
            ms.into_iter()
                .map(|m| {
                    let file = f(next, m.file)?;
                    next += 1;
                    Ok(Member { name: m.name, file })
                })
                .collect()
        };
        let root = members(self.root)?;
        let mut packages = Vec::with_capacity(self.packages.len());
        for p in self.packages {
            packages.push(Pkg {
                id: p.id,
                path: p.path,
                aliases: p.aliases,
                members: members(p.members)?,
            });
        }
        Ok(Workspace {
            root,
            aliases: self.aliases,
            packages,
            externs: self.externs,
            namespaces: self.namespaces,
        })
    }
}
