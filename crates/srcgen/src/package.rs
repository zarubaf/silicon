// SPDX-License-Identifier: Apache-2.0
//! A typed program in a dependency (front-end spec 9.7 and 11.6, ADR 0035).
//!
//! The workspace moves each item into one package and marks the top `pub`.
//! The root file imports the package and holds a module with the name and
//! the parameters of the top. That module instantiates the top of the
//! package and forwards each port with the loop of the wrapper `W0`. Thus
//! the top selection, the ports, and the twin stay those of the one file.
//! Each record comes from the package: an emitted name gets the package
//! prefix, an item the package token, and a position in the package the
//! field `(file "lib/lib.si")` of section 8.2. The generator computes the
//! digests, the token, and the prefix with its own code, not with the code of
//! `package` or `elab`.

use sha2::{Digest, Sha256};

use super::build::BuildFault;
use super::emitted::{ROOT, digest16};
use super::eval::Fault;
use super::mutate::Mutant;
use super::program::{Item, Program, SExpr, Stmt, render_items};
use super::records::records;

/// The package name, which is also its alias in the map, the import name of
/// the root file, and the source of the package.
const NAME: &str = "lib";
const ALIAS: &str = "a";
const SOURCE: &str = "path+lib";
/// The paths of the package file and of the map, relative to the root file.
const FILE: &str = "lib/lib.si";
const MAP: &str = "lib.deps";

/// The package of the items of a walk of the records: its token, the prefix
/// of its emitted names, and the field of a position in its file.
pub(crate) struct Origin {
    pub(crate) token: String,
    pub(crate) prefix: String,
    pub(crate) file: String,
}

impl Origin {
    /// The root: the token `root`, no prefix, and no field.
    pub(crate) fn root() -> Origin {
        Origin {
            token: ROOT.to_owned(),
            prefix: String::new(),
            file: String::new(),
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
}

impl Program {
    /// The workspace of the program.
    ///
    /// # Errors
    ///
    /// A walk of the records that faults is a fault of the builder.
    pub fn workspace(&self) -> Result<Workspace, BuildFault> {
        self.workspace_of(true, NAME)
    }

    /// The workspace with the top `pub` or not, and the import name `import`.
    fn workspace_of(&self, public: bool, import: &str) -> Result<Workspace, BuildFault> {
        let top = self.items.iter().find_map(|item| match item {
            Item::Module {
                name,
                params,
                clocked,
                ..
            } if *name == self.top => Some((params.clone(), *clocked)),
            _ => None,
        });
        let (params, clocked) = top.ok_or(BuildFault(Fault::Type))?;
        let mark = |item: &Item| match item {
            Item::Module { name, .. } if public && *name == self.top => "pub ",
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
        let token = format!("(package \"{NAME}\" \"{version}\" \"{SOURCE}\" {content:x})");
        let origin = Origin {
            prefix: format!("{NAME}${a}_{b}_{c}r$0h{}$", digest16(&token)),
            token,
            file: format!("(file \"{FILE}\") "),
        };
        let map = format!(
            "(deps\n  (root (aliases ({NAME} 0)))\n  (package 0 \"{NAME}\" \"{version}\" \"{SOURCE}\" {content:x} \"{FILE}\" (aliases)))\n"
        );
        let args = params.iter().map(|(n, _)| SExpr::Name(n.clone())).collect();
        let wrapper = Item::Module {
            name: self.top.clone(),
            params,
            clocked,
            body: vec![
                Stmt::Instance("u0".to_owned(), format!("{ALIAS}::{}", self.top), args),
                Stmt::Forward {
                    inst: "u0".to_owned(),
                    ports: Vec::new(),
                },
            ],
        };
        let top = (self.top.as_str(), self.args.as_slice());
        Ok(Workspace {
            root: format!(
                "// DEPS {MAP}\nimport {import} as {ALIAS};\n{}",
                render_items(&[wrapper])
            ),
            files: vec![(FILE.to_owned(), package), (MAP.to_owned(), map)],
            records: records(&self.items, &self.text(), top, &self.contexts, &origin)
                .map_err(BuildFault)?,
        })
    }
}

/// A mutation of a workspace. Each is `S003` of the root file, the first
/// file of pass 3, and the workspace has no other error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkspaceMutation {
    /// The top of the package has no `pub` ("Private item").
    Private,
    /// The root imports `q0`, which the map does not hold ("Unknown
    /// dependency").
    Unknown,
}

/// The mutant `kind` of the workspace of `program`, and the first line of
/// the report of both front ends, with the text and the position of the
/// front-end spec, section 6.2.
///
/// # Errors
///
/// A walk of the records that faults is a fault of the builder.
pub fn mutate_workspace(
    program: &Program,
    kind: WorkspaceMutation,
) -> Result<(Mutant, Workspace, String), BuildFault> {
    let top = &program.top;
    // The error is at the text after `at`: the second part of the path, or
    // the name after `import`.
    let (workspace, what, at, text) = match kind {
        WorkspaceMutation::Private => (
            program.workspace_of(false, NAME)?,
            format!("the top `{top}` of the package is private"),
            format!("{ALIAS}::"),
            format!("`{top}` is private to the package `{NAME}`; mark it `pub` in `{NAME}`, or use a `pub` item"),
        ),
        WorkspaceMutation::Unknown => (
            program.workspace_of(true, "q0")?,
            "the root imports the unknown dependency `q0`".to_owned(),
            "import ".to_owned(),
            "`q0` is not a dependency of this package; add it to the aliases of the package in the dependency map".to_owned(),
        ),
    };
    let (line, col) = (workspace.root.lines().enumerate())
        .find_map(|(n, l)| l.find(&at).map(|c| (n + 1, c + at.len() + 1)))
        .ok_or(BuildFault(Fault::Type))?;
    let mutant = Mutant {
        text: workspace.root.clone(),
        what,
        expect: Some("S003"),
    };
    Ok((
        mutant,
        workspace,
        format!("error[S003]: {line}:{col}: {text}"),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::tests::program;

    #[test]
    fn the_map_holds_the_digest_of_the_package_file() {
        let w = program().workspace().unwrap();
        let [(file, package), (map_path, map)] = w.files.as_slice() else {
            panic!("{:?}", w.files);
        };
        assert_eq!((file.as_str(), map_path.as_str()), (FILE, MAP));
        let content = format!("{:x}", Sha256::digest(package.as_bytes()));
        assert!(
            map.contains(&format!(" {content} \"{FILE}\" (aliases)))")),
            "{map}"
        );
        assert!(package.contains("pub module M0("), "{package}");
        assert!(
            w.root
                .starts_with("// DEPS lib.deps\nimport lib as a;\nmodule M0(")
        );
        assert!(w.root.contains("instance u0 = a::M0("), "{}", w.root);
    }

    #[test]
    fn each_mutant_of_a_workspace_predicts_the_report_of_section_6_2() {
        let p = program();
        let (private, w, report) = mutate_workspace(&p, WorkspaceMutation::Private).unwrap();
        assert!(!w.files[0].1.contains("pub module"), "{}", w.files[0].1);
        let (at, text) = report["error[S003]: ".len()..].split_once(": ").unwrap();
        let (line, col) = at.split_once(':').unwrap();
        let line = private
            .text
            .lines()
            .nth(line.parse::<usize>().unwrap() - 1)
            .unwrap();
        let col: usize = col.parse().unwrap();
        assert!(line[..col - 1].ends_with("instance u0 = a::"), "{line}");
        assert_eq!(
            text,
            "`M0` is private to the package `lib`; mark it `pub` in `lib`, or use a `pub` item"
        );
        let (unknown, _, report) = mutate_workspace(&p, WorkspaceMutation::Unknown).unwrap();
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
}
