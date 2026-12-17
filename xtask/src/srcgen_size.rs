// SPDX-License-Identifier: Apache-2.0
//! The rule `srcgen-size`: the non-test code of `srcgen` stays small next to the non-test code of
//! `elab`.
//!
//! `srcgen` is the test oracle of `elab`. An oracle as large as the code under test is a trust
//! problem, because nobody can review it as a spec.

use std::path::Path;

use anyhow::Result;

use crate::repo::Repo;
use crate::spec_texts::scan::rust_non_test;
use crate::violation::{Severity, Violation};

const RULE: &str = "srcgen-size";
const ORACLE: &str = "srcgen";
const SUBJECT: &str = "elab";

/// The most percent of the non-test lines of `elab` that the non-test lines of `srcgen` may reach.
/// The value is the ratio at the architecture review of issue #413, rounded up to a whole percent.
/// Lower it when `srcgen` shrinks. Do not raise it.
const CEILING_PERCENT: usize = 84;

/// The lines of the non-test Rust code of the crate in `crates/<name>`.
fn non_test_lines(repo: &Repo, name: &str) -> Result<usize> {
    let prefix = format!("crates/{name}/");
    let mut total = 0;
    for file in &repo.files {
        let Some(path) = file.path.to_str().filter(|p| p.starts_with(&prefix)) else {
            continue;
        };
        if let Some(text) = rust_non_test(path, &repo.read(&file.path)?) {
            total += text.lines().count();
        }
    }
    Ok(total)
}

/// The message of the failure, or `None` when `oracle` lines stay within the ceiling of `subject`.
fn over_ceiling(oracle: usize, subject: usize, ceiling: usize) -> Option<String> {
    if oracle * 100 <= ceiling * subject {
        return None;
    }
    let ratio = oracle * 100 / subject.max(1);
    Some(format!(
        "the non-test code of `{ORACLE}` has {oracle} lines and the non-test code of `{SUBJECT}` has {subject} lines: the ratio is {ratio}%, above the ceiling of {ceiling}%; shrink `{ORACLE}` (see #413)"
    ))
}

pub fn check(repo: &Repo) -> Result<Vec<Violation>> {
    let oracle = non_test_lines(repo, ORACLE)?;
    let subject = non_test_lines(repo, SUBJECT)?;
    Ok(over_ceiling(oracle, subject, CEILING_PERCENT)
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
        assert_eq!(over_ceiling(84, 100, 84), None);
        assert_eq!(over_ceiling(10, 100, 84), None);
    }

    #[test]
    fn above_the_ceiling_fails_with_both_counts() {
        let message = over_ceiling(85, 100, 84).unwrap_or_default();
        for part in ["85 lines", "100 lines", "85%", "84%", "#413"] {
            assert!(message.contains(part), "{part} missing in {message}");
        }
    }

    #[test]
    fn counts_only_non_test_lines_of_the_crate() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        std::fs::create_dir_all(dir.join("crates/srcgen/src")).unwrap();
        std::fs::create_dir_all(dir.join("crates/elab/src")).unwrap();
        let write = |p: &str, t: &str| std::fs::write(dir.join(p), t).unwrap();
        write(
            "crates/srcgen/src/lib.rs",
            "a\nb\n\n#[cfg(test)]\nmod tests {\n    x\n}\n",
        );
        write("crates/srcgen/src/tests_x.rs", "t\nt\nt\n");
        write("crates/elab/src/lib.rs", "a\n");
        let file = |p: &str| crate::repo::TrackedFile {
            path: p.into(),
            is_symlink: false,
            is_executable: false,
        };
        let repo = Repo::from_parts(
            dir.to_path_buf(),
            vec![
                file("crates/srcgen/src/lib.rs"),
                file("crates/srcgen/src/tests_x.rs"),
                file("crates/elab/src/lib.rs"),
            ],
        );
        assert_eq!(non_test_lines(&repo, "srcgen").unwrap(), 2);
        assert_eq!(non_test_lines(&repo, "elab").unwrap(), 1);
    }
}
