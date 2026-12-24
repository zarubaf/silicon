// SPDX-License-Identifier: Apache-2.0
//! A typed program in a dependency (front-end spec 9.7 and 11.6, ADR 0035).
//!
//! The workspace moves each item into one package and marks the top `pub`.
//! The root file imports the package and holds a module with the name and
//! the parameters of the top. That module can call a function of the
//! package, then it instantiates the top of the package and forwards each
//! port with the loop of the wrapper `W0`. Thus the top selection, the
//! ports, and the twin stay those of the one file. In the package, an
//! emitted name gets the package prefix, an item the package token, and a
//! position the field `(file "<path>")` of section 8.2. A frame of the
//! call in the root has no field. The generator computes the
//! digests, the token, and the prefix with its own code, not with the code of
//! `package` or `elab`.

use sha2::{Digest, Sha256};

use super::attach::Attach;
use super::build::BuildFault;
use super::emitted::{ROOT, digest16};
use super::eval::Fault;
use super::external::External;
use super::mutate::Mutant;
use super::program::{Item, Program, SExpr, STy, Stmt, int, module_of, render_items};
use super::records::records;

/// The alias of the package in the root file.
pub(crate) const ALIAS: &str = "a";
/// The path of the map, relative to the root file.
const MAP: &str = "lib.deps";

/// The package of the items of a walk of the records: its token, the prefix
/// of its emitted names, and the field of a position in its file. A walk of
/// a module of the root that calls into the package has the text of the
/// root: its calls are in the root, so their frames have no field.
pub(crate) struct Origin {
    pub(crate) token: String,
    pub(crate) prefix: String,
    pub(crate) file: String,
    pub(crate) caller: Option<String>,
}

impl Origin {
    /// The root: the token `root`, no prefix, and no field.
    pub(crate) fn root() -> Origin {
        Origin {
            token: ROOT.to_owned(),
            prefix: String::new(),
            file: String::new(),
            caller: None,
        }
    }
}

/// A program in a dependency. The root file starts with the `DEPS` line of
/// the suites, so each runner passes the map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Workspace {
    pub root: String,
    /// The package file and the map: the path of each, relative to the root
    /// file, and its text.
    pub files: Vec<(String, String)>,
    /// The record lines that `observe` prints for the root file.
    pub records: Vec<String>,
    /// The line that `contract` prints for the root file, or an empty text
    /// for a root without an attachment.
    pub contract: String,
}

impl Program {
    /// The workspace of the program.
    ///
    /// # Errors
    ///
    /// A walk of the records that faults is a fault of the builder.
    pub fn workspace(&self) -> Result<Workspace, BuildFault> {
        self.workspace_of(true, None, Extern::None, Attach::None)
    }

    /// The workspace with an attachment on the module of the root, and the
    /// `lean` entry of the package in the map. The program draws the Lean
    /// namespace, the arguments, and whether the entry lists a module.
    ///
    /// # Errors
    ///
    /// As `workspace`.
    pub fn contract_workspace(&self) -> Result<Workspace, BuildFault> {
        self.workspace_of(true, None, Extern::None, Attach::Valid)
    }

    /// The workspace with an extern in the root file: its entry is in the
    /// map, and the module of the root instantiates it and reads its output.
    /// The program draws the port type, the `deps` form, and the reset name
    /// of the entry. A top with no clock gets an extern with no domain. The
    /// twin and `run` skip it, because the interpreters reject an extern
    /// (`E014`). Only `validate` checks it.
    ///
    /// # Errors
    ///
    /// As `workspace`.
    pub fn extern_workspace(&self) -> Result<Workspace, BuildFault> {
        self.workspace_of(true, None, Extern::Plain, Attach::None)
    }

    /// The package name, which is also its alias in the map, the import
    /// name of the root file, and the source of the package, the path of the
    /// package file, and whether the root reaches the top through the
    /// package `mid`. All vary with the program. A path can hold a space,
    /// which a string of the map permits (section 11.6).
    fn naming(&self) -> (&'static str, String, bool) {
        let pick = usize::from(Sha256::digest(self.text().as_bytes())[0]);
        let name = ["lib", "axi", "dma2"][pick % 3];
        let file = format!("{name}{}/lib.si", ["", "-1", " v2"][pick / 3 % 3]);
        (name, file, pick / 9 % 2 == 1)
    }

    /// The workspace with the top `pub` or not, and the import name `import`,
    /// else the package name. `ext` is the extern of the root, and `attach`
    /// is the attachment of its module.
    fn workspace_of(
        &self,
        public: bool,
        import: Option<&str>,
        ext: Extern,
        attach: Attach,
    ) -> Result<Workspace, BuildFault> {
        let (name, file, chain) = self.naming();
        // The root forwards a top with one domain or none.
        if !self.ports.domains.is_empty() {
            return Err(BuildFault(Fault::Type));
        }
        let (params, clocked, _) =
            module_of(&self.items, &self.top).ok_or(BuildFault(Fault::Type))?;
        // The call names the function by a path, in the plain form or in the receiver form
        // (ADR 0046), as the program draws it.
        let receiver = Sha256::digest(self.text().as_bytes())[1] % 2 == 1;
        let (callee, calls) =
            root_calls(&self.items, receiver).map_or((None, Vec::new()), |(f, c)| (Some(f), c));
        let mark = |item: &Item| match item {
            Item::Module { name, .. } if public && *name == self.top => "pub ",
            Item::MutFn(f) if callee.as_ref() == Some(&f.name) => "pub ",
            _ => "",
        };
        let package: String = self
            .items
            .iter()
            .map(|item| mark(item).to_owned() + &render_items(std::slice::from_ref(item)))
            .collect();
        let content = Sha256::digest(package.as_bytes());
        // The version comes from the digest, so it varies with the program. A
        // suffix goes only into the digest of the prefix.
        let [a, b, c, s] = content.first_chunk::<4>().copied().unwrap_or_default();
        let (a, b) = (a % 3, b % 12);
        let suffix = ["", "-rc.1", "+b5"][usize::from(s % 3)];
        let version = format!("{a}.{b}.{c}{suffix}");
        let token = format!("(package \"{name}\" \"{version}\" \"path+{name}\" {content:x})");
        let origin = Origin {
            prefix: format!("{name}${a}_{b}_{c}r$0h{}$", digest16(&token)),
            token,
            file: format!("(file \"{file}\") "),
            caller: None,
        };
        let args: Vec<SExpr> = params.iter().map(|(n, _)| SExpr::Name(n.clone())).collect();
        let module = |body| Item::Module {
            name: self.top.clone(),
            params: params.to_vec(),
            clocked,
            domains: Vec::new(),
            body,
        };
        let forward = |alias: &str| {
            let top = format!("{alias}::{}", self.top);
            let ports = Vec::new();
            let inst = "u0".to_owned();
            vec![
                Stmt::Instance(inst.clone(), top, args.clone()),
                Stmt::Forward { inst, ports },
            ]
        };
        // A chain: the root instantiates the top of `mid`, which forwards
        // the top of the package.
        let via = if chain { "m" } else { ALIAS };
        let external = match ext {
            Extern::None => None,
            Extern::Plain => Some(External::draw(&content, clocked)),
            Extern::Looped => Some(External::draw(&content, clocked).looped()),
        };
        let used = external.as_ref().map_or_else(Vec::new, External::uses);
        let attached = attach.draw(&content, &origin.token, params, &self.args);
        let attached = attached.map_err(BuildFault)?;
        // The clause stands before the body, which the first ` {` opens.
        let body = [calls.clone(), forward(via), used].concat();
        let top = render_items(&[module(body)]).replacen(" {", &(attached.clause + " {"), 1);
        let mut root = format!(
            "// DEPS {MAP}\nimport {} as {ALIAS};\n{}{}{top}",
            import.unwrap_or(name),
            if chain { "import mid as m;\n" } else { "" },
            external.as_ref().map_or_else(String::new, External::item)
        );
        if let Some(f) = &callee {
            root = root
                .replace(&format!("= {f}("), &format!("= {ALIAS}::{f}("))
                .replace(&format!(".{f}("), &format!(".{ALIAS}::{f}("));
        }
        let mid = chain.then(|| {
            format!(
                "import {name} as {ALIAS};\npub {}",
                render_items(&[module(forward(ALIAS))])
            )
        });
        let mid_entry = mid.as_ref().map_or(String::new(), |mid| {
            let digest = Sha256::digest(mid.as_bytes());
            format!("\n  (package 1 \"mid\" \"1.0.0\" \"path+mid\" {digest:x} \"mid/lib.si\" (aliases ({name} 0)))")
        });
        // The `lean` entry comes before the entry of the extern.
        let ext_entry = external.as_ref().map_or_else(String::new, External::entry);
        let ext_entry = attached.entry + &ext_entry;
        let map = format!(
            "(deps\n  (root (aliases ({name} 0){}))\n  (package 0 \"{name}\" \"{version}\" \"path+{name}\" {content:x} \"{file}\" (aliases)){mid_entry}{ext_entry})\n",
            if chain { " (mid 1)" } else { "" }
        );
        let mid = mid.map(|mid| ("mid/lib.si".to_owned(), mid));
        let files = [(file, package)]
            .into_iter()
            .chain(mid)
            .chain(attached.file);
        let calls = callee.is_some().then(|| module(calls));
        let lines = self.workspace_records(calls, &root, &origin)?;
        Ok(Workspace {
            root,
            files: files.chain([(MAP.to_owned(), map)]).collect(),
            records: lines,
            contract: attached.line,
        })
    }
}

impl Program {
    /// The records of a workspace with the root file `root` and the package
    /// `origin`. `calls` is the module of the root with only its calls into
    /// the package. They run before its instance. The walk of the calls
    /// checks no tuple: the module of the root is no module of the builder.
    fn workspace_records(
        &self,
        calls: Option<Item>,
        root: &str,
        origin: &Origin,
    ) -> Result<Vec<String>, BuildFault> {
        let top = (self.top.as_str(), self.args.as_slice());
        let text = self.text();
        let mut lines = Vec::new();
        if let Some(calls) = calls {
            let walk = Origin {
                file: origin.file.clone(),
                caller: Some(root.to_owned()),
                ..Origin::root()
            };
            let mut items = vec![calls];
            items.extend(self.items.iter().cloned());
            lines = records(&items, &text, top, &[], &walk).map_err(BuildFault)?;
        }
        let package = records(&self.items, &text, top, &self.contexts, origin);
        lines.extend(package.map_err(BuildFault)?);
        Ok(lines)
    }
}

/// The name of the first function of `items` with a `mut` formal of type
/// `Int` that runs a `diagnostic`, and the statements of the root that call
/// it at the sample (0, 0) of the builder, in the receiver form if
/// `receiver`. The record of the call thus has a frame in the root.
fn root_calls(items: &[Item], receiver: bool) -> Option<(String, Vec<Stmt>)> {
    let f = items.iter().find_map(|item| match item {
        Item::MutFn(f) if f.root == STy::Int && f.diag.is_some() => Some(f.name.clone()),
        _ => None,
    })?;
    let call = Stmt::MutCall {
        name: "q2".to_owned(),
        root: "q1".to_owned(),
        f: f.clone(),
        args: vec![int(0)],
        receiver,
    };
    let root = Stmt::MutLet("q1".to_owned(), STy::Int, int(0));
    Some((f, vec![root, call]))
}

/// The extern in the root file of a workspace.
#[derive(Clone, Copy)]
enum Extern {
    /// No extern.
    None,
    /// An extern with no loop.
    Plain,
    /// An extern whose input `a` reads its output.
    Looped,
}

/// The first report line that the generator predicts for a mutant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Prediction {
    /// The whole line, with its text.
    Line(String),
    /// The start of the line, up to and including the `": "` after the
    /// position. The spec gives no text, so the text is free.
    Position(String),
}

/// A mutation of a workspace. `Private` and `Unknown` are `S003` of the first
/// file of pass 3 that they change, and `Loop` is `S020`. The kinds of an
/// attachment are `S003` of pass 3 and `S010` at the start of the top
/// instantiation, which always runs. The workspace has no other error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkspaceMutation {
    /// The top of the package has no `pub` ("Private item").
    Private,
    /// The root imports `q0`, which the map does not hold ("Unknown
    /// dependency").
    Unknown,
    /// The input `a` of the extern reads its output `y`, and `y` depends on
    /// `a`. The cycle is `S020` at the `instance` statement of the extern.
    Loop,
    /// The proof path of the attachment has three parts, one part, or a
    /// first part that is no import alias ("Contract path").
    ContractPath,
    /// The map has no `lean` entry for the package of the contract
    /// ("Contract without Lean modules").
    NoLean,
    /// The first argument of the proof is the type `Bool` ("Contract
    /// argument type").
    ContractArg,
}

/// The mutant `kind` of the workspace of `program`, and the first line of
/// the report of both front ends. `S003` and `S010` have the text and the
/// position of the front-end spec, section 6.2. `S020` has the position only.
///
/// # Errors
///
/// A walk of the records that faults is a fault of the builder.
pub fn mutate_workspace(
    program: &Program,
    kind: WorkspaceMutation,
) -> Result<(Mutant, Workspace, Prediction), BuildFault> {
    let (top, name) = (&program.top, program.naming().0);
    let attached = |attach| program.workspace_of(true, None, Extern::None, attach);
    // The error is at the end of the text `at` if `skip`, else at its start.
    // It is at the end for the second part of the path and the name after
    // `import`, and at the start for a statement. The report of `S020` ends
    // after the position, because the front-end spec gives no text for it.
    let (workspace, what, at, skip, code, text) = match kind {
        WorkspaceMutation::Private => (
            program.workspace_of(false, None, Extern::None, Attach::None)?,
            format!("the top `{top}` of the package is private"),
            format!("instance u0 = {ALIAS}::"),
            true,
            "S003",
            format!("`{top}` is private to the package `{name}`; mark it `pub` in `{name}`, or use a `pub` item"),
        ),
        WorkspaceMutation::Unknown => (
            program.workspace_of(true, Some("q0"), Extern::None, Attach::None)?,
            "the root imports the unknown dependency `q0`".to_owned(),
            "import ".to_owned(),
            true,
            "S003",
            "`q0` is not a dependency of this package; add it to the aliases of the package in the dependency map".to_owned(),
        ),
        WorkspaceMutation::Loop => (
            program.workspace_of(true, None, Extern::Looped, Attach::None)?,
            "the input `a` of the extern reads its output `y`, and the entry `(y ())` of the map becomes `(y (a))`".to_owned(),
            "instance ex = ".to_owned(),
            false,
            "S020",
            String::new(),
        ),
        WorkspaceMutation::ContractPath => {
            let workspace = attached(Attach::Path)?;
            let path = (workspace.root.split_once("using ").and_then(|(_, rest)| rest.split_once('(')))
                .map_or_else(String::new, |(path, _)| path.to_owned());
            (
                workspace,
                format!("the proof path of the attachment is `{path}`"),
                "using ".to_owned(),
                true,
                "S003",
                format!("`{path}` is not a path `a::Name` with an import alias `a`; name the contract and the proof through the import of their package"),
            )
        }
        WorkspaceMutation::NoLean => (
            attached(Attach::NoLean)?,
            "the map has no `lean` entry for the package of the contract".to_owned(),
            "conforms ".to_owned(),
            true,
            "S003",
            format!("the package `{name}` has no Lean modules in the dependency map; add a `lean` entry for `{name}` to the map"),
        ),
        WorkspaceMutation::ContractArg => (
            attached(Attach::Arg)?,
            "the first argument of the proof of the attachment is the type `Bool`".to_owned(),
            format!("using {ALIAS}::P0("),
            true,
            "S010",
            "an argument of a contract or a proof is a `Bool`, an integer, a `UInt[W]`, an `SInt[W]`, a `String`, `()`, or an array, a record, or a tuple of two or more of them, not a value of `Type`; pass such a static value".to_owned(),
        ),
    };
    // The first file in index order that holds `at`: the root, then each
    // package. A position in a package prints its path (section 6.2).
    let files = (workspace.files.iter()).map(|(path, text)| (format!("{path}:"), text));
    let (file, line, col) = std::iter::once((String::new(), &workspace.root))
        .chain(files)
        .find_map(|(file, text)| {
            let mut lines = text.lines().enumerate();
            lines.find_map(|(n, l)| {
                l.find(&at)
                    .map(|c| (file.clone(), n + 1, c + at.len() * usize::from(skip) + 1))
            })
        })
        .ok_or(BuildFault(Fault::Type))?;
    let line = format!("error[{code}]: {file}{line}:{col}: {text}");
    let report = if text.is_empty() {
        Prediction::Position(line)
    } else {
        Prediction::Line(line)
    };
    let mutant = Mutant {
        text: workspace.root.clone(),
        what,
        expect: Some(code),
    };
    Ok((mutant, workspace, report))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::tests::program;

    /// The text of a prediction.
    fn line_of(p: &Prediction) -> &str {
        let (Prediction::Line(s) | Prediction::Position(s)) = p;
        s
    }

    /// Whether `map` is one form: its parentheses close only at its end.
    fn one_form(map: &str) -> bool {
        let map = map.trim_end();
        let mut depth = 0;
        for (i, c) in map.char_indices() {
            depth += match c {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            if depth == 0 && i + 1 < map.len() {
                return false;
            }
        }
        depth == 0
    }

    #[test]
    fn the_map_holds_the_digest_of_the_package_file() {
        let p = program();
        let (name, path, chain) = p.naming();
        let w = p.workspace().unwrap();
        let [(file, package), .., (map_path, map)] = w.files.as_slice() else {
            panic!("{:?}", w.files);
        };
        assert_eq!((file, map_path.as_str()), (&path, MAP));
        let content = format!("{:x}", Sha256::digest(package.as_bytes()));
        assert!(
            map.contains(&format!(" {content} \"{path}\" (aliases)))")),
            "{map}"
        );
        assert!(map.contains(&format!("(root (aliases ({name} 0)")), "{map}");
        assert!(one_form(map), "{map}");
        assert!(!one_form("(deps (root (aliases)))\n (package)"));
        assert!(package.contains("pub module M0("), "{package}");
        let head = format!("// DEPS lib.deps\nimport {name} as a;\n");
        assert!(w.root.starts_with(&head), "{}", w.root);
        let via = if chain { "m" } else { "a" };
        let instance = format!("instance u0 = {via}::M0(");
        assert!(w.root.contains(&instance), "{}", w.root);
    }

    /// A call in the root gives a frame without the file field, at the
    /// path of the call, and its record has the field of the package.
    #[test]
    fn a_call_in_the_root_gives_a_frame_without_the_file_field_and_names_vary() {
        use proptest::strategy::{Strategy, ValueTree};
        let mut runner = proptest::test_runner::TestRunner::deterministic();
        let (mut found, mut chains, mut names) = (0, 0, std::collections::BTreeSet::new());
        for _ in 0..64 {
            let Ok(p) = crate::typed().new_tree(&mut runner).unwrap().current() else {
                continue;
            };
            // A top with domains has no workspace.
            if !p.ports().domains.is_empty() {
                continue;
            }
            names.insert(p.naming());
            let w = p.workspace().unwrap();
            if let Some((_, mid)) = w.files.iter().find(|(path, _)| path == "mid/lib.si") {
                chains += 1;
                let digest = format!("{:x}", Sha256::digest(mid.as_bytes()));
                let map = &w.files.last().unwrap().1;
                assert!(one_form(map), "{map}");
                assert!(
                    map.contains(&format!(" {digest} \"mid/lib.si\" (aliases (")),
                    "{map}"
                );
                assert!(w.root.contains("import mid as m;\n") && w.root.contains("= m::M0("));
                assert!(
                    mid.contains("pub module M0(") && mid.contains("= a::M0("),
                    "{mid}"
                );
            }
            let Some((n, line)) = (w.root.lines().enumerate()).find(|(_, l)| l.contains("= a::k"))
            else {
                continue;
            };
            found += 1;
            let col = line.find("a::").unwrap() + 1;
            let f = line[col + 2..].split('(').next().unwrap();
            let frame = format!("((call {f} {} {col}", n + 1);
            assert!(
                (w.records.iter()).any(|r| r
                    .starts_with(&format!("(record (file \"{}\") ", p.naming().1))
                    && r.contains(&frame)),
                "{frame} in {:?}",
                w.records
            );
        }
        assert!(found >= 2, "{found} programs call into the package");
        assert!(chains >= 2, "{chains} programs reach the top through `mid`");
        // Each name and each form of the path occurs, also a path with a
        // space.
        assert_eq!(
            names
                .iter()
                .map(|n| n.0)
                .collect::<std::collections::BTreeSet<_>>()
                .len(),
            3
        );
        assert!(names.iter().any(|n| n.1.contains(' ')), "{names:?}");
        assert!(names.iter().any(|n| n.1.contains("-1/")), "{names:?}");
    }

    /// A call in the root names the function of the package by a path, also in the receiver
    /// form (ADR 0046), and the frame of a receiver call is at its receiver.
    #[test]
    fn a_call_in_the_root_names_the_package_function_by_a_path_after_the_dot() {
        use proptest::strategy::{Strategy, ValueTree};
        let mut runner = proptest::test_runner::TestRunner::deterministic();
        let (mut plain, mut receiver) = (0, 0);
        for _ in 0..64 {
            let Ok(p) = crate::typed().new_tree(&mut runner).unwrap().current() else {
                continue;
            };
            if !p.ports().domains.is_empty() {
                continue;
            }
            let w = p.workspace().unwrap();
            plain += usize::from(w.root.contains("= a::k"));
            let Some((n, line)) = (w.root.lines().enumerate()).find(|(_, l)| l.contains(".a::k"))
            else {
                continue;
            };
            receiver += 1;
            let col = line.find("q1.a::").unwrap() + 1;
            let f = line[col + 5..].split('(').next().unwrap();
            let frame = format!("((call {f} {} {col}", n + 1);
            assert!(
                (w.records.iter()).any(|r| r.contains(&frame)),
                "{frame} in {:?}",
                w.records
            );
        }
        assert!(
            plain >= 1 && receiver >= 1,
            "{plain} plain, {receiver} receiver"
        );
    }

    /// The extern of a workspace has each port type, each `deps` form, and
    /// both domains over 256 programs, and its text has the one form.
    #[test]
    fn an_extern_workspace_draws_the_type_the_deps_form_and_the_domain() {
        use proptest::strategy::{Strategy, ValueTree};
        let mut runner = proptest::test_runner::TestRunner::deterministic();
        let mut seen = std::collections::BTreeMap::<String, usize>::new();
        for _ in 0..256 {
            let Ok(p) = crate::typed().new_tree(&mut runner).unwrap().current() else {
                continue;
            };
            // A top with domains has no workspace.
            if !p.ports().domains.is_empty() {
                continue;
            }
            let plain = p.workspace().unwrap();
            let w = p.extern_workspace().unwrap();
            assert_eq!(w.files[0], plain.files[0]);
            let map = &w.files.last().unwrap().1;
            assert!(one_form(map), "{map}");
            let entry = map.lines().find(|l| l.contains("(extern ")).unwrap();
            assert!(entry.contains("\"k::ext\" ext_core "), "{map}");
            let clocked = p.ports().clocked;
            let domain = w.root.contains("extern module Ext() domains(clk)");
            assert!(domain || w.root.contains("extern module Ext() domains()"));
            assert!(clocked || !domain, "a top with no clock has no domain");
            assert!(w.root.contains("instance ex = Ext();"), "{}", w.root);
            assert!(w.root.contains("ey := ex.y;"), "{}", w.root);
            let ty = w
                .root
                .split("input a: ")
                .nth(1)
                .unwrap()
                .split(';')
                .next()
                .unwrap();
            let ty = ty.split('[').next().unwrap();
            let deps = entry
                .split("(deps")
                .nth(1)
                .unwrap()
                .trim_end_matches(')')
                .trim();
            let ports = if domain { "clock CK" } else { "clock)" };
            assert!(entry.contains(ports), "{entry}");
            // The input that `y` does not depend on reads `y`.
            assert_eq!(w.root.contains("ex.a := ex.y;"), deps == "(y (", "{entry}");
            assert_eq!(
                w.root.contains("ex.b := ex.y;"),
                !deps.is_empty(),
                "{entry}"
            );
            let reset = domain.then(|| format!("reset {}", entry.contains("(reset RST)")));
            let keys = [
                ty.to_owned(),
                format!("deps {deps}"),
                format!("clocked {clocked}"),
                format!("domain {domain} in a top with clock {clocked}"),
            ];
            for key in keys.into_iter().chain(reset) {
                *seen.entry(key).or_default() += 1;
            }
        }
        eprintln!("extern forms: {seen:?}");
        for key in [
            "Bool",
            "UInt",
            "SInt",
            "deps (y (a",
            "deps (y (",
            "deps ",
            "clocked true",
            "clocked false",
            "domain true in a top with clock true",
            "domain false in a top with clock true",
            "domain false in a top with clock false",
            "reset true",
            "reset false",
        ] {
            assert!(seen.get(key).copied().unwrap_or(0) >= 10, "{key}: {seen:?}");
        }
    }

    /// The attachment of the fixture: the contract takes the three
    /// parameters, and the line of `contract` holds their values.
    #[test]
    fn a_contract_workspace_attaches_to_the_root_and_predicts_the_line() {
        let p = program();
        let plain = p.workspace().unwrap();
        assert!(plain.contract.is_empty() && !plain.root.contains("conforms"));
        let w = p.contract_workspace().unwrap();
        assert_eq!(w.files[0], plain.files[0]);
        let header = "module M0(comptime P0: Nat, comptime P1: Int, comptime P2: Bool) conforms a::C0(P0, P1, P2) using a::P0(";
        assert!(w.root.contains(header), "{}", w.root);
        assert_eq!(w.root.matches("conforms").count(), 1);
        let map = &w.files.last().unwrap().1;
        assert!(one_form(map), "{map}");
        let (_, entry) = map.split_once("\n  (lean 0 ").unwrap();
        let namespace = entry.split([' ', ')']).next().unwrap();
        let package = map.lines().find(|l| l.contains("(package 0 ")).unwrap();
        let parts: Vec<&str> = package.split_whitespace().skip(2).take(4).collect();
        let token = format!("(package {}", parts.join(" "));
        let line = format!(
            "(attachment (contract {token}) \"{namespace}.C0\" ((int 3) (int -5) (bool true))) (proof {token}) \"{namespace}.P0\" ("
        );
        assert!(w.contract.starts_with(&line), "{} and {line}", w.contract);
        assert!(w.contract.ends_with(")))"), "{}", w.contract);
    }

    /// The forms of an attachment over 64 programs, and each mutant of it:
    /// the report is at the text that the mutant changed.
    #[test]
    fn the_attachments_vary_and_their_mutants_predict_the_report() {
        use proptest::strategy::{Strategy, ValueTree};
        let mut runner = proptest::test_runner::TestRunner::deterministic();
        let mut seen = std::collections::BTreeSet::new();
        for _ in 0..64 {
            let Ok(p) = crate::typed().new_tree(&mut runner).unwrap().current() else {
                continue;
            };
            // A top with domains has no workspace.
            if !p.ports().domains.is_empty() {
                continue;
            }
            let w = p.contract_workspace().unwrap();
            let map = &w.files.last().unwrap().1;
            assert!(one_form(map), "{map}");
            let entry = map.lines().find(|l| l.contains("(lean 0 ")).unwrap();
            let namespace = entry.split(' ').nth(4).unwrap().trim_end_matches(')');
            seen.insert(namespace.to_owned());
            seen.insert(format!("module {}", entry.contains("(module ")));
            // A listed module has its file, with the digest of the entry.
            let lean = w
                .files
                .iter()
                .find(|(path, _)| path.ends_with("/Spec.lean"));
            assert_eq!(lean.is_some(), entry.contains("(module "), "{entry}");
            if let Some((path, text)) = lean {
                let digest = format!("{:x}", Sha256::digest(text.as_bytes()));
                assert!(entry.contains(&format!("\"{path}\" {digest})")), "{entry}");
            }
            assert!(w.contract.contains(&format!("\"{namespace}.C0\"")));
            for kind in [
                WorkspaceMutation::ContractPath,
                WorkspaceMutation::NoLean,
                WorkspaceMutation::ContractArg,
            ] {
                let (mutant, m, report) = mutate_workspace(&p, kind).unwrap();
                assert!(matches!(report, Prediction::Line(_)), "{report:?}");
                let (code, text) = match kind {
                    WorkspaceMutation::ContractArg => ("S010", "Bool"),
                    WorkspaceMutation::NoLean => ("S003", "a::C0("),
                    _ => ("S003", ""),
                };
                assert_eq!(mutant.expect, Some(code));
                let at = line_of(&report)
                    .strip_prefix(&format!("error[{code}]: "))
                    .unwrap();
                let mut at = at.split(':');
                let line: usize = at.next().unwrap().parse().unwrap();
                let col: usize = at.next().unwrap().parse().unwrap();
                let rest = &m.root.lines().nth(line - 1).unwrap()[col - 1..];
                assert!(rest.starts_with(text), "{rest}");
                let map = &m.files.last().unwrap().1;
                assert_eq!(
                    map.contains("(lean "),
                    kind != WorkspaceMutation::NoLean,
                    "{map}"
                );
                if kind == WorkspaceMutation::ContractPath {
                    let path = rest.split('(').next().unwrap();
                    assert!(line_of(&report).contains(&format!(": `{path}` is not a path")));
                    seen.insert(path.to_owned());
                }
            }
        }
        for form in [
            "Demo",
            "Spec2",
            "ax_i",
            "module true",
            "module false",
            "a::x::P0",
            "P0",
            "q0::P0",
        ] {
            assert!(seen.contains(form), "{form}: {seen:?}");
        }
    }

    #[test]
    fn each_mutant_of_a_workspace_predicts_the_report_of_section_6_2() {
        let p = program();
        let (private, w, report) = mutate_workspace(&p, WorkspaceMutation::Private).unwrap();
        assert!(matches!(report, Prediction::Line(_)), "{report:?}");
        let report = line_of(&report);
        assert!(!w.files[0].1.contains("pub module"), "{}", w.files[0].1);
        let (at, text) = report["error[S003]: ".len()..].split_once(": ").unwrap();
        let mut at = at.rsplitn(3, ':');
        let (col, line) = (at.next().unwrap(), at.next().unwrap());
        let source = match at.next() {
            Some(path) => &w.files.iter().find(|(p, _)| p == path).unwrap().1,
            None => &private.text,
        };
        let line = source
            .lines()
            .nth(line.parse::<usize>().unwrap() - 1)
            .unwrap();
        let col: usize = col.parse().unwrap();
        assert!(line[..col - 1].ends_with("instance u0 = a::"), "{line}");
        assert_eq!(
            text,
            &format!(
                "`M0` is private to the package `{n}`; mark it `pub` in `{n}`, or use a `pub` item",
                n = p.naming().0
            )
        );
        let (unknown, _, report) = mutate_workspace(&p, WorkspaceMutation::Unknown).unwrap();
        let report = line_of(&report);
        assert!(unknown.text.contains("import q0 as a;"), "{}", unknown.text);
        assert_eq!(
            report,
            "error[S003]: 2:8: `q0` is not a dependency of this package; add it to the aliases of the package in the dependency map"
        );
        assert_eq!(
            (private.expect, unknown.expect),
            (Some("S003"), Some("S003"))
        );
    }

    /// The mutant `Loop` binds `a` to `y` under a `deps` form that lists `a`
    /// or has no entry, and it predicts `S020` at the `instance` statement of
    /// the extern, for each `deps` form that the digest draws.
    #[test]
    fn a_loop_mutant_binds_the_input_to_the_output_and_predicts_the_instance() {
        use proptest::strategy::{Strategy, ValueTree};
        let mut runner = proptest::test_runner::TestRunner::deterministic();
        let mut forms = std::collections::BTreeSet::new();
        for _ in 0..64 {
            let Ok(p) = crate::typed().new_tree(&mut runner).unwrap().current() else {
                continue;
            };
            // A top with domains has no workspace.
            if !p.ports().domains.is_empty() {
                continue;
            }
            let (mutant, w, report) = mutate_workspace(&p, WorkspaceMutation::Loop).unwrap();
            let map = &w.files.last().unwrap().1;
            assert!(!map.contains("(y ())"), "{map}");
            forms.insert(map.contains("(y (a))"));
            assert!(w.root.contains("ex.a := ex.y;"), "{}", w.root);
            assert_eq!(mutant.expect, Some("S020"));
            assert!(matches!(report, Prediction::Position(_)), "{report:?}");
            let at = &line_of(&report)["error[S020]: ".len()..];
            let (line, rest) = at.split_once(':').unwrap();
            let (col, _) = rest.split_once(':').unwrap();
            let line: usize = line.parse().unwrap();
            let line = w.root.lines().nth(line - 1).unwrap();
            let col: usize = col.parse().unwrap();
            assert!(
                line[col - 1..].starts_with("instance ex = Ext();"),
                "{line}"
            );
        }
        assert_eq!(forms.len(), 2, "{forms:?}");
    }
}
