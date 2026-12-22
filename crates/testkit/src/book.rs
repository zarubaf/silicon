// SPDX-License-Identifier: Apache-2.0
//! The runner of the suite `tests/source/book` (testing guide, "Examples of the book"). The
//! suite has three kinds of file, and each kind has its own check:
//!
//! - An example is a `.si` file of a chapter directory. It runs as a file of the suite `run`.
//!   The interpreters reject an extern, so an example with an `extern module` runs as a file of
//!   the suite `check`, and it has no `STEP` line.
//! - A dependency map is a `.deps` file. The `DEPS` line of an example of its chapter names it.
//! - A package file is a `.si` file below a chapter directory. An example of its chapter that
//!   expects no error lists it in its map. That example elaborates, so both front ends read
//!   the package file, compare its digest, and check each of its items.

use std::path::{Path, PathBuf};

use crate::directive::{Marker, deps, expected_error};
use crate::{source, suite};

/// The suite whose runner takes an example.
#[derive(Debug, PartialEq, Eq)]
enum Runner {
    Run,
    Check,
}

/// The runner of the example `source`: `check` for an example with an `extern module` item,
/// else `run`.
///
/// # Errors
///
/// Returns a message when an example with an extern has a `STEP` line. The runner `check` does
/// not read `STEP` lines, so no test would compare them.
fn runner(source: &str) -> Result<Runner, String> {
    let is_extern = |line: &str| {
        line.trim_start_matches("pub ")
            .starts_with("extern module ")
    };
    if !source.lines().any(is_extern) {
        return Ok(Runner::Run);
    }
    if source
        .lines()
        .any(|line| line.trim_start().starts_with("// STEP"))
    {
        return Err(
            "an example with an `extern module` has a `STEP` line, but the interpreters reject an extern (`E014`), so no test runs the line; remove each `STEP` line"
                .to_owned(),
        );
    }
    Ok(Runner::Check)
}

/// An example of a chapter: its source, and the path and the text of its dependency map.
struct Example {
    source: String,
    map: Option<(PathBuf, String)>,
}

/// The examples of the chapter directory `chapter`: its `.si` files, each with its map.
fn examples(chapter: &Path) -> Result<Vec<Example>, String> {
    let error = |e: std::io::Error| format!("{}: {e}", chapter.display());
    let mut out = Vec::new();
    for entry in std::fs::read_dir(chapter).map_err(error)? {
        let path = entry.map_err(error)?.path();
        if path.extension() != Some("si".as_ref()) || !path.is_file() {
            continue;
        }
        let error = |e: std::io::Error| format!("{}: {e}", path.display());
        let source = std::fs::read_to_string(&path).map_err(error)?;
        let map = match deps(&source)? {
            Some(name) => {
                let map = chapter.join(name).canonicalize().map_err(error)?;
                let text = std::fs::read_to_string(&map).map_err(error)?;
                Some((map, text))
            }
            None => None,
        };
        out.push(Example { source, map });
    }
    Ok(out)
}

/// Whether the `DEPS` line of an example names the dependency map `map`.
fn names_map(examples: &[Example], map: &Path) -> bool {
    examples
        .iter()
        .any(|example| example.map.as_ref().is_some_and(|(path, _)| path == map))
}

/// Whether the test of an example reads the package file `file`. The map of the example lists
/// the file by its path relative to the map, and the example expects no error. An example that
/// expects an error can stop before a front end parses the package file.
///
/// # Errors
///
/// Returns a message when an `expected-error` line of an example is malformed.
fn reads_package(examples: &[Example], file: &Path) -> Result<bool, String> {
    for example in examples {
        let Some((map, text)) = &example.map else {
            continue;
        };
        let Some(entry) = map.parent().and_then(|dir| file.strip_prefix(dir).ok()) else {
            continue;
        };
        let listed = text.contains(&format!("\"{}\"", entry.display()));
        if listed && expected_error(&example.source, Marker::Si)?.is_none() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The `book` suite: the check of the file `file` of `tests/source/book`, by its kind. The
/// module comment gives the three kinds.
///
/// # Errors
///
/// Returns an error when an example fails its runner, when an example with an extern has a
/// `STEP` line, when no example names a dependency map, or when no example that expects no
/// error lists a package file in its map.
pub fn run(binary: &Path, file: &Path) -> datatest_stable::Result<()> {
    let root = Path::new(&suite::root("source", "book")).canonicalize()?;
    let file = file.canonicalize()?;
    let inner = file.strip_prefix(&root)?;
    let is_map = file.extension() == Some("deps".as_ref());
    if !is_map && inner.components().count() == 2 {
        let text = std::fs::read_to_string(&file)?;
        return match runner(&text).map_err(|e| format!("{}: {e}", file.display()))? {
            Runner::Run => source::run(binary, &file),
            Runner::Check => source::check(binary, &file),
        };
    }
    let chapter = root.join(inner.components().next().ok_or("a file of no chapter")?);
    let examples = examples(&chapter)?;
    if is_map {
        if names_map(&examples, &file) {
            return Ok(());
        }
        return Err(format!(
            "{}: no example of `{}` names this dependency map in its `DEPS` line, so no test reads it",
            file.display(),
            chapter.display()
        )
        .into());
    }
    if reads_package(&examples, &file)? {
        return Ok(());
    }
    Err(format!(
        "{}: no example of `{}` without an `expected-error` lists this package file in its dependency map, so no test elaborates it",
        file.display(),
        chapter.display()
    )
    .into())
}

#[cfg(test)]
mod tests {
    use super::*;

    const EXTERN: &str = "// TOP M()\nextern module X() = \"k\" {\n}\nmodule M() {\n}\n";

    fn example(source: &str, map: Option<(&str, &str)>) -> Example {
        Example {
            source: source.to_owned(),
            map: map.map(|(path, text)| (PathBuf::from(path), text.to_owned())),
        }
    }

    #[test]
    fn an_example_without_an_extern_runs() {
        let source = "// extern module in a comment\nmodule M() {\n}\n// STEP in=() out=()\n";
        assert_eq!(runner(source), Ok(Runner::Run));
    }

    #[test]
    fn an_example_with_an_extern_is_a_check_file() {
        assert_eq!(runner(EXTERN), Ok(Runner::Check));
        let public = EXTERN.replace("extern module", "pub extern module");
        assert_eq!(runner(&public), Ok(Runner::Check));
    }

    #[test]
    fn an_example_with_an_extern_has_no_step_line() {
        let source = format!("{EXTERN}// STEP in=(a 1) out=(q 2)\n");
        assert!(runner(&source).is_err_and(|e| e.contains("`STEP` line")));
    }

    #[test]
    fn a_map_needs_the_deps_line_of_an_example() {
        let examples = [
            example("module M() {\n}\n", None),
            example("// DEPS a.deps\n", Some(("/b/ch10/a.deps", "(deps)"))),
        ];
        assert!(names_map(&examples, Path::new("/b/ch10/a.deps")));
        assert!(!names_map(&examples, Path::new("/b/ch10/unused.deps")));
    }

    #[test]
    fn a_package_file_needs_the_map_of_an_example_without_an_error() {
        let map = "(deps (package 0 \"p\" \"1.0.0\" \"s\" 00 \"p/lib.si\" (aliases)))";
        let passes = example("// DEPS a.deps\n", Some(("/b/ch10/a.deps", map)));
        let fails = example(
            "// DEPS a.deps\n// expected-error S023 @-1\n",
            Some(("/b/ch10/a.deps", map)),
        );
        let file = Path::new("/b/ch10/p/lib.si");
        assert_eq!(reads_package(&[passes], file), Ok(true));
        assert_eq!(reads_package(&[fails], file), Ok(false));
        let other = example("// DEPS a.deps\n", Some(("/b/ch10/a.deps", map)));
        assert_eq!(
            reads_package(&[other], Path::new("/b/ch10/q/lib.si")),
            Ok(false)
        );
        assert_eq!(reads_package(&[], file), Ok(false));
    }
}
