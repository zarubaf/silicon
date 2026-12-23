// SPDX-License-Identifier: Apache-2.0
//! Runs `silicon certify` on each file of `tests/source/certify/` with the pinned Lean
//! (contracts spec, sections 3, 8, and 9). The Rust command elaborates and validates, then it
//! runs the checker `silicon-check certify` and prints its output, so each test runs both.
//! The examples of chapter 12 of the book in `tests/source/book/ch12/` run in the same way, so
//! the book shows only a certificate and an error that the checker gives.
//!
//! A file with an `expected-error` line must fail with that code, on that line, and with the
//! message of its `expected-message` line, which it must have. A failed run must delete an
//! earlier certificate. A file without an `expected-error` line must print `ok`, and its
//! certificate must pass `FileCheck` with the prefix `CERT`.
//! Each `// DETAIL: ` line names a text that the output must hold. Before each run, `OUT.lean/`
//! is the directory of an earlier run, with its marker. It holds a symbolic link to a directory
//! outside it, and the file there must stay.
//!
//! Budget: each run builds the Lean modules of its map and replays them in the kernel, so it
//! takes some seconds. The recipe prints the time of each run.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use anyhow::{Context, Result, anyhow};
use testkit::{Expected, Marker};

use crate::repo::Repo;
use crate::silicon;

/// The suite of the checker, relative to the root.
const SUITE: &str = "tests/source/certify";

/// The directory of the examples of the book, relative to the root.
const BOOK: &str = "tests/source/book";

/// True when the tracked file `path` is an example of the book that runs through `certify`: a
/// `.si` file directly in the chapter directory `testkit::book::CERTIFY`.
pub fn is_book_test(path: &Path) -> bool {
    path.parent() == Some(&Path::new(BOOK).join(testkit::book::CERTIFY))
        && path.extension() == Some("si".as_ref())
}

/// True when the tracked file `path` is a test of the checker: a `.si` file directly in its
/// suite, or an example of the book that runs through `certify`.
fn is_test(path: &Path) -> bool {
    let in_suite = path.parent() == Some(Path::new(SUITE));
    is_book_test(path) || in_suite && path.extension() == Some("si".as_ref())
}

/// The text of a certificate that a run must delete or replace.
const STALE: &str = "(certificate 0\nstale\n";

/// The name and the text of the marker of `OUT.lean/` (contracts spec, section 9). The checker
/// clears only a directory with this file.
const MARKER: (&str, &str) = ("silicon-certify.marker", "silicon-certify 1\n");

/// Checks the result of one run against the expected error, or the certificate of a success.
fn judge(
    want: Option<&Expected>,
    exit: Option<i32>,
    stdout: &str,
    cert: Option<&str>,
) -> std::result::Result<(), String> {
    // Each output ends with one line feed, also after the detail lines of an error (contracts
    // spec, section 8.6).
    if !stdout.ends_with('\n') || stdout.ends_with("\n\n") {
        return Err(format!(
            "the output does not end with exactly one line feed:\n{stdout:?}"
        ));
    }
    if let Some(want) = want {
        let first = stdout.lines().next().unwrap_or("");
        let prefix = format!("error[{}]: {}:", want.code, want.line);
        if exit != Some(1) || !first.starts_with(&prefix) {
            return Err(format!(
                "expected `{prefix}`, exit {exit:?}, output:\n{stdout}"
            ));
        }
        let Some(message) = &want.message else {
            return Err("the file has no `expected-message` line".to_owned());
        };
        let found = first.splitn(4, ':').nth(3).unwrap_or("").trim_start();
        if found != message {
            return Err(format!("expected the message `{message}`, found `{found}`"));
        }
        if cert.is_some() {
            return Err("a failed run leaves a certificate".to_owned());
        }
        return Ok(());
    }
    if exit != Some(0) || stdout != "ok\n" {
        return Err(format!("expected `ok`, exit {exit:?}, output:\n{stdout}"));
    }
    match cert {
        Some(text) if text != STALE => Ok(()),
        _ => Err("the run writes no certificate".to_owned()),
    }
}

/// The texts of the `// DETAIL: ` lines of `source`: each must be in the output of the run.
fn details(source: &str) -> impl Iterator<Item = &str> {
    source.lines().filter_map(|l| l.strip_prefix("// DETAIL: "))
}

/// Runs `FileCheck --check-prefix=CERT` on the certificate `text` with the checks of `file`.
fn file_check(file: &Path, text: &str) -> Result<std::result::Result<(), String>> {
    use std::io::Write as _;
    let mut child = Command::new("FileCheck")
        .arg("--check-prefix=CERT")
        .arg(file)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .context("cannot run FileCheck")?;
    child
        .stdin
        .take()
        .context("FileCheck has no input")?
        .write_all(text.as_bytes())?;
    let out = child.wait_with_output()?;
    Ok(if out.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&out.stderr).into_owned())
    })
}

/// Runs `silicon certify` on the file `name` (relative to the root), with the output prefix in
/// `dir`.
fn certify(
    repo: &Repo,
    silicon: &Path,
    dir: &Path,
    name: &Path,
) -> Result<std::result::Result<(), String>> {
    let file = repo.root.join(name);
    let source = repo.read(name)?;
    let want = testkit::expected_error(&source, Marker::Si).map_err(|e| anyhow!("{e}"))?;
    let top = testkit::top(&source).map_err(|e| anyhow!("{e}"))?;
    let deps = testkit::source::deps_flags(&file, &source).map_err(|e| anyhow!("{e}"))?;
    let stem = name.file_stem().context("a test has no name")?;
    // Two suites can hold a file of one name, so each suite has its own directory.
    let dir = &dir.join(name.parent().and_then(Path::file_name).unwrap_or_default());
    std::fs::create_dir_all(dir)?;
    let out: PathBuf = dir.join(stem);
    let cert = out.with_extension("cert");
    std::fs::write(&cert, STALE).with_context(|| format!("cannot write {}", cert.display()))?;
    // An earlier `OUT.lean/` holds a symbolic link to a directory outside it. The delete of
    // `OUT.lean/` must remove the link, not the file of the link (contracts spec, section 8.1).
    let kept = dir.join(format!("kept-{}", stem.to_string_lossy()));
    std::fs::create_dir_all(&kept)?;
    std::fs::write(kept.join("file"), "kept\n")?;
    let tree = out.with_extension("lean");
    std::fs::create_dir_all(&tree)?;
    std::fs::write(tree.join(MARKER.0), MARKER.1)?;
    let link = tree.join("link");
    let _ = std::fs::remove_file(&link);
    std::os::unix::fs::symlink(&kept, &link)?;
    // The checker takes its toolchain from its own install, so a `LEAN_SYSROOT` that names an
    // empty directory must change nothing (contracts spec, section 8.1).
    let run = testkit::bins::silicon(silicon)
        .env("LEAN_SYSROOT", dir)
        .arg("certify")
        .arg(&file)
        .arg("--top")
        .arg(&top)
        .arg(&out)
        .args(&deps)
        .output()
        .with_context(|| format!("cannot run {}", silicon.display()))?;
    let stdout = String::from_utf8_lossy(&run.stdout);
    let text = std::fs::read_to_string(&cert).ok();
    if !kept.join("file").exists() {
        return Ok(Err(
            "the delete of `OUT.lean/` removes the file of a link".to_owned()
        ));
    }
    if let Some(missing) = details(&source).find(|d| !stdout.contains(d)) {
        return Ok(Err(format!(
            "the output has no detail `{missing}`:\n{stdout}"
        )));
    }
    if let Err(e) = judge(want.as_ref(), run.status.code(), &stdout, text.as_deref()) {
        let stderr = String::from_utf8_lossy(&run.stderr);
        return Ok(Err(format!("{e}\nstderr:\n{stderr}")));
    }
    match (want, text) {
        (None, Some(text)) => file_check(&file, &text),
        _ => Ok(Ok(())),
    }
}

/// Runs the checker on each test of the suite and prints one line for each with its time.
/// Returns whether each test passed and at least one ran.
pub fn run(repo: &Repo) -> Result<bool> {
    let Some(silicon) = silicon::build(&repo.root)? else {
        return Ok(false);
    };
    let build = Command::new("lake")
        .args(["-d", "lean", "build"])
        .current_dir(&repo.root)
        .status()
        .context("cannot run lake")?;
    if !build.success() {
        return Ok(false);
    }
    let dir = tempfile::tempdir().context("cannot make a temporary directory")?;
    let mut names: Vec<_> = repo
        .files
        .iter()
        .map(|f| f.path.clone())
        .filter(|p| is_test(p))
        .collect();
    names.sort();
    let mut passed = true;
    for name in &names {
        let start = Instant::now();
        let result = certify(repo, &silicon, dir.path(), name)?;
        let seconds = start.elapsed().as_secs_f64();
        match result {
            Ok(()) => println!("PASS {} ({seconds:.1} s)", name.display()),
            Err(why) => {
                passed = false;
                println!("FAIL {} ({seconds:.1} s)\n{why}", name.display());
            }
        }
    }
    Ok(passed && !names.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn error(message: Option<&str>) -> Expected {
        Expected {
            code: "C008".to_owned(),
            file: None,
            line: 4,
            message: message.map(str::to_owned),
        }
    }

    #[test]
    fn an_expected_error_passes_with_its_line_and_message() {
        let out = "error[C008]: 4:36: the proof uses `sorryAx`\ndetail\n";
        let want = error(Some("the proof uses `sorryAx`"));
        assert_eq!(judge(Some(&want), Some(1), out, None), Ok(()));
        assert!(judge(Some(&error(Some("another"))), Some(1), out, None).is_err());
        assert!(judge(Some(&error(None)), Some(1), "error[C008]: 5:1: x\n", None).is_err());
    }

    #[test]
    fn an_output_ends_with_exactly_one_line_feed() {
        let want = error(Some("x"));
        let out = "error[C008]: 4:36: x\ndetail\n";
        assert_eq!(judge(Some(&want), Some(1), out, None), Ok(()));
        let empty_end = "error[C008]: 4:36: x\ndetail\n\n";
        assert!(judge(Some(&want), Some(1), empty_end, None).is_err());
        assert!(judge(Some(&want), Some(1), "error[C008]: 4:36: x", None).is_err());
        assert!(judge(None, Some(0), "ok\n\n", Some("(certificate 1)\n")).is_err());
    }

    #[test]
    fn an_expected_error_needs_its_message() {
        let out = "error[C008]: 4:36: x\n";
        assert!(judge(Some(&error(None)), Some(1), out, None).is_err());
    }

    #[test]
    fn a_detail_line_names_a_text_of_the_output() {
        let source = "// DETAIL: schema_eq\n// TOP M()\n// DETAIL: b\n";
        assert_eq!(details(source).collect::<Vec<_>>(), ["schema_eq", "b"]);
    }

    #[test]
    fn a_test_is_a_source_file_directly_in_a_suite() {
        assert!(is_test(Path::new("tests/source/certify/counter.si")));
        assert!(is_test(Path::new("tests/source/book/ch12/counter.si")));
        for other in [
            "tests/source/certify/counter.deps",
            "tests/source/certify/demo/lib.si",
            "tests/source/book/ch12/spec/lib.si",
            "tests/source/book/ch01/counter.si",
        ] {
            assert!(!is_test(Path::new(other)), "{other}");
        }
    }

    #[test]
    fn a_failed_run_must_delete_the_certificate() {
        let out = "error[C008]: 4:36: x\n";
        assert!(judge(Some(&error(None)), Some(1), out, Some(STALE)).is_err());
    }

    #[test]
    fn a_success_needs_ok_and_a_new_certificate() {
        assert_eq!(
            judge(None, Some(0), "ok\n", Some("(certificate 1)\n")),
            Ok(())
        );
        assert!(judge(None, Some(0), "ok\n", Some(STALE)).is_err());
        assert!(judge(None, Some(1), "ok\n", Some("(certificate 1)\n")).is_err());
    }
}
