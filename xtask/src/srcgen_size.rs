// SPDX-License-Identifier: Apache-2.0
//! The rule `srcgen-size`: the non-test code of `srcgen` stays small next to the non-test code of
//! `elab`.
//!
//! `srcgen` is the test oracle of `elab`. An oracle as large as the code under test is a trust
//! problem, because nobody can review it as a spec.

use std::path::Path;

use anyhow::Result;

use crate::repo::Repo;
use crate::subset::walk_crate;
use crate::violation::{Severity, Violation};

const RULE: &str = "srcgen-size";
const ORACLE: &str = "srcgen";
const SUBJECT: &str = "elab";

/// The most percent of the non-test lines of `elab` that the non-test lines of `srcgen` may reach.
/// Measured at the introduction of the rule: 22763 lines in `srcgen`, 27662 lines in `elab`, 82.3%, rounded up to 83. The count is the one of the rule `elab-subset`: the lines of
/// the files that the module tree of the crate reaches, without the items that carry
/// `#[cfg(test)]`. The architecture review of issue #413 counted whole files and got 95%, which
/// is a different measure. Lower this value when `srcgen` shrinks. Do not raise it.
const CEILING_PERCENT: usize = 83;

/// The non-test lines of the crate `name`, or 0 when its root file is not tracked.
fn non_test_lines(repo: &Repo, name: &str) -> Result<usize> {
    let root = format!("crates/{name}/src/lib.rs");
    if !repo.files.iter().any(|f| f.path == Path::new(&root)) {
        return Ok(0);
    }
    let mut total = 0;
    let missing = walk_crate(repo, &root, RULE, |_, found| {
        total += found.non_test_lines;
        Vec::new()
    })?;
    // A module without a file means a count that is too low.
    anyhow::ensure!(
        missing.is_empty(),
        "a module of the crate `{name}` has no file"
    );
    Ok(total)
}

/// The message of the failure, or `None` when `oracle` lines stay within the ceiling of `subject`.
fn failure(oracle: usize, subject: usize, ceiling: usize) -> Option<String> {
    if oracle == 0 || subject == 0 {
        return Some(format!(
            "the non-test code of `{ORACLE}` has {oracle} lines and the non-test code of `{SUBJECT}` has {subject} lines: a crate is missing or renamed, so the ratio has no meaning"
        ));
    }
    if oracle * 100 <= ceiling * subject {
        return None;
    }
    // Round the ratio up, so that a ratio above the ceiling never shows as the ceiling.
    let tenths = (oracle * 1000).div_ceil(subject);
    Some(format!(
        "the non-test code of `{ORACLE}` has {oracle} lines and the non-test code of `{SUBJECT}` has {subject} lines: the ratio is {}.{}%, above the ceiling of {ceiling}%; shrink `{ORACLE}` (see #413)",
        tenths / 10,
        tenths % 10
    ))
}

pub fn check(repo: &Repo) -> Result<Vec<Violation>> {
    let oracle = non_test_lines(repo, ORACLE)?;
    let subject = non_test_lines(repo, SUBJECT)?;
    Ok(failure(oracle, subject, CEILING_PERCENT)
        .map(|message| Violation {
            path: Path::new("crates").join(ORACLE),
            line: None,
            rule: RULE,
            severity: Severity::Error,
            message,
        })
        .into_iter()
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn at_or_below_the_ceiling_passes() {
        assert_eq!(failure(84, 100, 84), None);
        assert_eq!(failure(10, 100, 84), None);
    }

    #[test]
    fn above_the_ceiling_fails_with_both_counts() {
        let message = failure(8430, 10000, 84).unwrap_or_default();
        for part in [
            "8430 lines",
            "10000 lines",
            "84.3%",
            "ceiling of 84%",
            "#413",
        ] {
            assert!(message.contains(part), "{part} missing in {message}");
        }
    }

    #[test]
    fn a_ratio_just_above_the_ceiling_does_not_show_as_the_ceiling() {
        let message = failure(8401, 10000, 84).unwrap_or_default();
        assert!(message.contains("84.1%"), "{message}");
    }

    #[test]
    fn a_missing_crate_fails() {
        for (oracle, subject) in [(0, 100), (100, 0), (0, 0)] {
            let message = failure(oracle, subject, 84).unwrap_or_default();
            assert!(message.contains("missing or renamed"), "{message}");
        }
    }

    #[test]
    fn counts_only_non_test_lines_of_the_crate() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        std::fs::create_dir_all(dir.join("crates/srcgen/src")).unwrap();
        let write = |p: &str, t: &str| std::fs::write(dir.join(p), t).unwrap();
        write(
            "crates/srcgen/src/lib.rs",
            "mod a;\n#[cfg(test)]\nmod b;\n#[cfg(test)]\nmod tests {\n    fn t() {}\n}\n",
        );
        write("crates/srcgen/src/a.rs", "fn a() {}\nfn b() {}\n");
        write(
            "crates/srcgen/src/b.rs",
            "fn t() {}\nfn u() {}\nfn v() {}\n",
        );
        let file = |p: &str| crate::repo::TrackedFile {
            path: p.into(),
            is_symlink: false,
            is_executable: false,
        };
        let repo = Repo::from_parts(
            dir.to_path_buf(),
            vec![
                file("crates/srcgen/src/lib.rs"),
                file("crates/srcgen/src/a.rs"),
                file("crates/srcgen/src/b.rs"),
            ],
        );
        assert_eq!(non_test_lines(&repo, "srcgen").unwrap(), 3);
        assert_eq!(non_test_lines(&repo, "elab").unwrap(), 0);
    }
}
