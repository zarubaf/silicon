// SPDX-License-Identifier: Apache-2.0
//! The file suites of `tests/` (spec section 9). The crate `testkit` holds the
//! runners. Each module name gives the prefix of the test names, for example
//! `core::check::<file>`, and `cargo xtask lean-check` selects tests by it.

use std::path::Path;

/// The `silicon` binary of this crate.
fn silicon() -> &'static Path {
    Path::new(env!("CARGO_BIN_EXE_silicon"))
}

mod core {
    use std::path::Path;

    use super::silicon;

    pub fn check(file: &Path) -> datatest_stable::Result<()> {
        testkit::core::check(silicon(), file)
    }

    pub fn run(file: &Path) -> datatest_stable::Result<()> {
        testkit::core::run(silicon(), file)
    }

    pub fn lower(file: &Path) -> datatest_stable::Result<()> {
        testkit::core::lower(silicon(), file)
    }

    pub fn corpus(file: &Path) -> datatest_stable::Result<()> {
        testkit::core::corpus(silicon(), file)
    }
}

mod source {
    use std::path::Path;

    use super::silicon;

    pub fn parse(file: &Path) -> datatest_stable::Result<()> {
        testkit::source::parse(silicon(), file)
    }

    pub fn check(file: &Path) -> datatest_stable::Result<()> {
        testkit::source::check(silicon(), file)
    }

    pub fn run(file: &Path) -> datatest_stable::Result<()> {
        testkit::source::run(silicon(), file)
    }

    pub fn elab(file: &Path) -> datatest_stable::Result<()> {
        testkit::source::elab(silicon(), file)
    }

    pub fn budget(file: &Path) -> datatest_stable::Result<()> {
        testkit::source::budget(silicon(), file)
    }

    pub fn corpus(file: &Path) -> datatest_stable::Result<()> {
        testkit::source::corpus(silicon(), file)
    }

    /// An example of the book is a `run` file: source vectors, or one expected error. The
    /// interpreters reject an extern, so an example with an `extern module` is a `check` file.
    /// A file below a directory of its chapter is a package file, which has no top.
    pub fn book(file: &Path) -> datatest_stable::Result<()> {
        let root = Path::new(&testkit::root("source", "book")).canonicalize()?;
        let file = file.canonicalize()?;
        if file.strip_prefix(&root)?.components().count() > 2 {
            return Ok(package_file(&file)?);
        }
        let source = std::fs::read_to_string(&file)?;
        let is_extern = |line: &str| {
            line.trim_start_matches("pub ")
                .starts_with("extern module ")
        };
        if source.lines().any(is_extern) {
            testkit::source::check(silicon(), &file)
        } else {
            testkit::source::run(silicon(), &file)
        }
    }

    /// Checks that an example of the book names the package file `file` in its dependency map.
    /// Pass 0 then reads the file and compares its digest in the test of that example. The
    /// examples are the files of the directory above the directory of the package.
    fn package_file(file: &Path) -> Result<(), String> {
        let error = |e: std::io::Error| format!("{}: {e}", file.display());
        let examples = file.parent().and_then(Path::parent).unwrap_or(file);
        for entry in std::fs::read_dir(examples).map_err(error)? {
            let example = entry.map_err(error)?.path();
            if example.extension() != Some("si".as_ref()) {
                continue;
            }
            let source = std::fs::read_to_string(&example).map_err(error)?;
            let Some(map) = testkit::source::deps_flags(&example, &source)?.pop() else {
                continue;
            };
            let entry = file.strip_prefix(examples).map_err(|e| e.to_string())?;
            let entry = format!("\"{}\"", entry.display());
            if std::fs::read_to_string(map)
                .map_err(error)?
                .contains(&entry)
            {
                return Ok(());
            }
        }
        Err(format!(
            "{}: no example of `{}` names this package file in its dependency map",
            file.display(),
            examples.display()
        ))
    }
}

datatest_stable::harness! {
    { test = core::check, root = testkit::root("core", "check"), pattern = r"\.sil$" },
    { test = core::run, root = testkit::root("core", "run"), pattern = r"\.sil$" },
    { test = core::lower, root = testkit::root("core", "lower"), pattern = r"\.sil$" },
    { test = core::corpus, root = testkit::root("core", "corpus"), pattern = r"\.sil$" },
    { test = source::parse, root = testkit::root("source", "parse"), pattern = r"\.si$" },
    { test = source::check, root = testkit::root("source", "check"), pattern = r"\.si$" },
    { test = source::run, root = testkit::root("source", "run"), pattern = r"\.si$" },
    { test = source::elab, root = testkit::root("source", "elab"), pattern = r"\.si$" },
    { test = source::budget, root = testkit::root("source", "budget"), pattern = r"\.si$" },
    { test = source::corpus, root = testkit::root("source", "corpus"), pattern = r"\.si$" },
    { test = source::book, root = testkit::root("source", "book"), pattern = r"\.si$" },
}
