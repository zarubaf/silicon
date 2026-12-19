// SPDX-License-Identifier: Apache-2.0
//! Commit conventions and the "refactor first, then change behavior" rule.

use std::collections::BTreeMap;
use std::ops::RangeInclusive;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

const TYPES: &[&str] = &[
    "feat", "fix", "refactor", "perf", "test", "docs", "build", "ci", "chore", "style", "revert",
];
const FIXED_SCOPES: &[&str] = &["lean", "doc", "adr", "ci", "xtask", "design"];
const MAX_SUBJECT: usize = 72;
const FORBIDDEN_TRAILER_VALUES: &[&str] = &[
    "claude",
    "codex",
    "gpt",
    "noreply@anthropic.com",
    "noreply@openai.com",
];
/// Trailer keys that link a commit to an agent session.
const FORBIDDEN_TRAILER_KEYS: &[&str] = &["claude-session"];

/// Scopes a commit may name: workspace members plus the fixed list.
pub fn allowed_scopes() -> Result<Vec<String>> {
    let metadata = cargo_metadata::MetadataCommand::new()
        .no_deps()
        .exec()
        .context("reading cargo metadata")?;
    let mut scopes: Vec<String> = metadata
        .workspace_packages()
        .iter()
        .map(|p| p.name.to_string())
        .collect();
    scopes.extend(FIXED_SCOPES.iter().map(|s| (*s).to_owned()));
    Ok(scopes)
}

/// Parses `type(scope)!: text`. Returns `None` when the subject is malformed,
/// else the scope, which is empty when the subject names none.
fn parse_subject(subject: &str) -> Option<&str> {
    let (head, text) = subject.split_once(": ")?;
    if text.trim().is_empty() {
        return None;
    }
    let head = head.strip_suffix('!').unwrap_or(head);
    let (kind, scope) = match head.split_once('(') {
        Some((kind, rest)) => (kind, rest.strip_suffix(')').filter(|s| !s.is_empty())?),
        None => (head, ""),
    };
    if !TYPES.contains(&kind) || scope.contains(['(', ')']) {
        return None;
    }
    Some(scope)
}

/// True when `word` occurs in `text` with no alphanumeric neighbor.
fn contains_word(text: &str, word: &str) -> bool {
    text.match_indices(word).any(|(i, _)| {
        let before = text[..i].chars().next_back();
        let after = text[i + word.len()..].chars().next();
        !before.is_some_and(char::is_alphanumeric) && !after.is_some_and(char::is_alphanumeric)
    })
}

/// Splits a lowercase line into a trailer key and value. Git accepts
/// spaces and tabs between the key and the colon.
fn trailer(lower: &str) -> Option<(&str, &str)> {
    let (key, value) = lower.split_once(':')?;
    Some((key.trim_end_matches([' ', '\t']), value))
}

/// Checks a commit message. Returns one problem string per violation.
pub fn check_message(msg: &str, scopes: &[String]) -> Vec<String> {
    let mut problems = Vec::new();
    let subject = msg.lines().next().unwrap_or("");
    match parse_subject(subject) {
        None => problems.push(format!(
            "[commit-subject] not a Conventional Commit `type(scope): subject`: {subject:?}"
        )),
        Some(scope) if !scope.is_empty() && !scopes.iter().any(|s| s == scope) => {
            problems.push(format!("[commit-scope] unknown scope `{scope}`"));
        }
        Some(_) => {}
    }
    let length = subject.chars().count();
    if length > MAX_SUBJECT {
        problems.push(format!(
            "[commit-length] subject has {length} characters; the limit is {MAX_SUBJECT}"
        ));
    }
    for line in msg.lines() {
        let lower = line.to_lowercase();
        let trailer = trailer(&lower);
        if let Some(("co-authored-by", value)) = trailer
            && FORBIDDEN_TRAILER_VALUES
                .iter()
                .any(|f| contains_word(value, f))
        {
            problems.push(format!(
                "[commit-attribution] agent attribution trailer: {line:?}"
            ));
        }
        if let Some((key, _)) = trailer
            && FORBIDDEN_TRAILER_KEYS.contains(&key)
        {
            problems.push(format!(
                "[commit-attribution] agent session trailer: {line:?}"
            ));
        }
        if lower
            .trim_start_matches(|c: char| !c.is_alphanumeric())
            .starts_with("generated with")
        {
            problems.push(format!(
                "[commit-attribution] generated-with line: {line:?}"
            ));
        }
    }
    problems
}

/// Directories of shared test data. Each file there is an oracle: an input
/// with its expectation inline (`; expected-error`, `; STEP`, `; CHECK`) or
/// beside it. `source` holds the suites of the source front end, and `inventory`
/// holds the reviewed check inventories `lec.txt` and `diff.txt`. Any change to
/// such a file counts, so no list of forms can drift from the harnesses.
const ORACLE_DIRS: &[&str] = &["source", "core", "inventory"];

/// True for the Rust files that only hold tests: `tests.rs`, `tests_*.rs`,
/// and any `.rs` file below a `tests` directory. A test module inside a
/// source file is a test region instead, which `check_regions` reads.
fn is_rust_test_file(path: &Path) -> bool {
    let name = path.file_name().map(|n| n.to_string_lossy());
    path.extension().is_some_and(|e| e == "rs")
        && (name.is_some_and(|n| n == "tests.rs" || n.starts_with("tests_"))
            || path.iter().any(|p| p == "tests"))
}

/// True for test expectation files: snapshots, Rust test files, and files of
/// the shared test data directories `tests/{source,core,inventory}/`.
pub fn is_expectation(path: &Path) -> bool {
    let parts: Vec<_> = path.iter().map(|p| p.to_string_lossy()).collect();
    is_rust_test_file(path)
        || parts.iter().any(|p| p == "snapshots")
        // Three components: `tests`, the directory, and a file below it.
        || parts
            .windows(3)
            .any(|w| w[0] == "tests" && ORACLE_DIRS.contains(&&*w[1]))
}

/// The directories of the Lean test modules. Each file there holds only tests.
const LEAN_TEST_DIRS: &[&str] = &["lean/Silicon/Core/Test", "lean/Silicon/Source/Test"];

fn is_lean_test(path: &Path) -> bool {
    LEAN_TEST_DIRS.iter().any(|d| path.starts_with(d))
}

fn is_test_code(path: &Path) -> bool {
    path.iter().any(|p| p == "tests") || is_lean_test(path)
}

/// The changed lines of one file in a commit: the number and the text of each removed line in
/// the old file, and of each added line in the new file. A path is `None` for a file that the
/// commit adds or deletes.
#[derive(Debug, Default)]
struct FileChange {
    old: Option<PathBuf>,
    new: Option<PathBuf>,
    removed: Vec<(usize, String)>,
    added: Vec<(usize, String)>,
}

/// The path of a `---` or `+++` line of a patch, without its `a/` or `b/` prefix.
fn patch_path(rest: &str) -> Option<PathBuf> {
    (rest != "/dev/null").then(|| PathBuf::from(rest.get(2..).unwrap_or_default()))
}

/// Splits the output of `git diff-tree -p -U0` into one change per file. The counts of each hunk
/// header tell the content lines from the file headers, so a removed line that starts with `--`
/// is not a header.
fn parse_patch(patch: &str) -> Vec<FileChange> {
    let mut files: Vec<FileChange> = Vec::new();
    let (mut old_line, mut new_line, mut old_left, mut new_left) = (0, 0, 0, 0);
    for line in patch.lines() {
        if old_left + new_left > 0 {
            let Some(file) = files.last_mut() else { break };
            if let Some(text) = line.strip_prefix('-') {
                file.removed.push((old_line, text.to_owned()));
                (old_line, old_left) = (old_line + 1, old_left - 1);
            } else if let Some(text) = line.strip_prefix('+') {
                file.added.push((new_line, text.to_owned()));
                (new_line, new_left) = (new_line + 1, new_left - 1);
            }
        } else if line.starts_with("diff --git ") {
            files.push(FileChange::default());
        } else if let (Some(rest), Some(file)) = (line.strip_prefix("--- "), files.last_mut()) {
            file.old = patch_path(rest);
        } else if let (Some(rest), Some(file)) = (line.strip_prefix("+++ "), files.last_mut()) {
            file.new = patch_path(rest);
        } else if let Some(hunk) = line.strip_prefix("@@ -") {
            let mut ranges = hunk.split(' ').take(2).map(|r| {
                let r = r.trim_start_matches('+');
                let (start, count) = r.split_once(',').unwrap_or((r, "1"));
                (start.parse().unwrap_or(0), count.parse().unwrap_or(0))
            });
            (old_line, old_left) = ranges.next().unwrap_or_default();
            (new_line, new_left) = ranges.next().unwrap_or_default();
        }
    }
    files
}

/// The words of a line that carry an expectation: string literals, numbers, error codes such as
/// `S004`, `true` and `false`, and the assertion words `assert…` and `guard` (of Lean `#guard`).
/// A string runs to the end of the line when the line does not close it.
fn values(line: &str) -> Vec<&str> {
    let mut found = Vec::new();
    let mut rest = line;
    while let Some(c) = rest.chars().next() {
        let len = if c == '"' {
            let mut escaped = false;
            rest[1..]
                .find(|ch| {
                    let end = ch == '"' && !escaped;
                    escaped = ch == '\\' && !escaped;
                    end
                })
                .map_or(rest.len(), |i| i + 2)
        } else if c.is_alphanumeric() || c == '_' {
            rest.find(|ch: char| !ch.is_alphanumeric() && ch != '_')
                .unwrap_or(rest.len())
        } else {
            c.len_utf8()
        };
        let word = &rest[..len];
        let code = word.len() > 1
            && word.starts_with(|ch: char| ch.is_ascii_uppercase())
            && word[1..].bytes().all(|b| b.is_ascii_digit());
        if c == '"'
            || c.is_ascii_digit()
            || code
            || ["true", "false", "guard"].contains(&word)
            || word.starts_with("assert")
        {
            found.push(word);
        }
        rest = &rest[len..];
    }
    found
}

/// The line ranges of the test regions of `path` at revision `rev`: the whole file for a Lean
/// test module, the items with `#[cfg(test)]` for another Rust source file, and none for any
/// other file. The path rules cover the test files that `is_expectation` and `is_test_code` name.
/// A Rust file that does not parse has no test region: a commit inside a branch may hold one, and
/// the build of the head finds it.
fn test_regions(dir: &Path, rev: &str, path: &Path) -> Result<Vec<RangeInclusive<usize>>> {
    if is_lean_test(path) {
        return Ok(std::iter::once(1..=usize::MAX).collect());
    }
    if path.extension().is_none_or(|e| e != "rs") {
        return Ok(Vec::new());
    }
    let text = git(dir, &["show", &format!("{rev}:{}", path.display())])?;
    Ok(crate::subset::scan_source(&text)
        .map(|found| found.test_items)
        .unwrap_or_default())
}

/// Splits `lines` into the texts inside `regions` and the count of the lines outside them.
fn split_lines<'a>(
    lines: &'a [(usize, String)],
    regions: &[RangeInclusive<usize>],
) -> (Vec<&'a str>, usize) {
    let inside: Vec<&str> = lines
        .iter()
        .filter(|(n, _)| regions.iter().any(|r| r.contains(n)))
        .map(|(_, text)| text.as_str())
        .collect();
    let outside = lines.len() - inside.len();
    (inside, outside)
}

/// The values that the removed lines of the test regions hold more often than the added lines.
fn lost_values<'a>(removed: &[&'a str], added: &[&str]) -> Vec<&'a str> {
    let mut count: BTreeMap<&str, isize> = BTreeMap::new();
    for value in added.iter().flat_map(|l| values(l)) {
        *count.entry(value).or_default() += 1;
    }
    let mut lost = Vec::new();
    for value in removed.iter().flat_map(|l| values(l)) {
        let left = count.entry(value).or_default();
        if *left > 0 {
            *left -= 1;
        } else {
            lost.push(value);
        }
    }
    lost
}

/// Checks the test regions of the files a commit changes: the Lean test modules and the items
/// with `#[cfg(test)]`. A commit changes an expectation there when a removed line holds a value
/// that no added line of the same file brings back. A renamed helper or a new argument keeps
/// each value, so it passes.
fn check_regions(dir: &Path, sha: &str, commit_type: &str) -> Result<Vec<String>> {
    let diff = git(
        dir,
        &[
            "diff-tree",
            "--root",
            "-r",
            "-p",
            "-U0",
            "-M",
            "--no-commit-id",
            "--no-color",
            "--src-prefix=a/",
            "--dst-prefix=b/",
            sha,
        ],
    )?;
    let mut lost = Vec::new();
    let mut other = false;
    for file in parse_patch(&diff) {
        let path = file.new.as_ref().or(file.old.as_ref());
        if path.is_some_and(|p| is_expectation(p) || (is_test_code(p) && !is_lean_test(p))) {
            continue;
        }
        let regions = |rev: &str, path: &Option<PathBuf>, lines: &[(usize, String)]| match path {
            Some(p) if !lines.is_empty() => test_regions(dir, rev, p),
            _ => Ok(Vec::new()),
        };
        let old = regions(&format!("{sha}^"), &file.old, &file.removed)?;
        let new = regions(sha, &file.new, &file.added)?;
        let (removed, removed_out) = split_lines(&file.removed, &old);
        let (added, added_out) = split_lines(&file.added, &new);
        other |= removed_out + added_out > 0;
        if let Some(p) = path {
            let values = lost_values(&removed, &added);
            lost.extend(values.into_iter().map(|v| (p.clone(), v.to_owned())));
        }
    }
    let Some((path, value)) = lost.first() else {
        return Ok(Vec::new());
    };
    let shown: String = value.chars().take(60).collect();
    let what = format!(
        "removes {} value(s) of a test region, the first `{shown}` in {}",
        lost.len(),
        path.display()
    );
    let mut problems = Vec::new();
    if commit_type == "refactor" {
        problems.push(format!(
            "[commit-refactor-expectations] a refactor commit {what}"
        ));
    }
    if other {
        problems.push(format!(
            "[commit-expectations-code] a commit with non-test code {what}"
        ));
    }
    Ok(problems)
}

/// Checks the files a commit changes against its type.
pub fn check_paths(commit_type: &str, paths: &[PathBuf]) -> Vec<String> {
    let mut problems = Vec::new();
    let has_expectation = paths.iter().any(|p| is_expectation(p));
    if commit_type == "refactor" && has_expectation {
        problems.push(
            "[commit-refactor-expectations] a refactor commit must not change test expectations"
                .to_owned(),
        );
    }
    let has_lean = paths.iter().any(|p| p.starts_with("lean"));
    let has_crates = paths.iter().any(|p| p.starts_with("crates"));
    if has_lean && has_crates {
        problems.push(
            "[commit-spec-impl] a commit must not change `lean/` and `crates/` together".to_owned(),
        );
    }
    let has_other = paths.iter().any(|p| !is_expectation(p) && !is_test_code(p));
    if has_expectation && has_other {
        problems.push("[commit-expectations-code] a commit must not change test expectations and non-test code".to_owned());
    }
    problems
}

fn commit_type(msg: &str) -> &str {
    let subject = msg.lines().next().unwrap_or("");
    let end = subject
        .find(|c: char| !c.is_ascii_lowercase())
        .unwrap_or(subject.len());
    &subject[..end]
}

/// Checks one message file, for the `commit-msg` hook. Returns the problems.
pub fn check_message_file(file: &Path) -> Result<Vec<String>> {
    let msg =
        std::fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
    Ok(check_message(&strip_comments(&msg), &allowed_scopes()?))
}

/// Drops git comment lines and everything after the scissors line.
fn strip_comments(raw: &str) -> String {
    raw.lines()
        .take_while(|l| !l.starts_with("# ------------------------ >8"))
        .filter(|l| !l.starts_with('#'))
        .collect::<Vec<_>>()
        .join("\n")
}

/// The git revision range that `commit-check` covers for `base`.
/// An empty base or GitHub's all-zeros SHA (a new branch) selects the whole history up to `HEAD`.
pub fn range_for_base(base: &str) -> String {
    let base = base.trim();
    if base.is_empty() || base.bytes().all(|b| b == b'0') {
        "HEAD".to_string()
    } else {
        format!("{base}..HEAD")
    }
}

/// Checks every non-merge commit in `range`. Returns `sha: problem` lines.
pub fn check_range(dir: &Path, range: &str, scopes: &[String]) -> Result<Vec<String>> {
    let shas = git(dir, &["log", "--no-merges", "--format=%H", "-z", range])?;
    let mut problems = Vec::new();
    for sha in shas.split('\0').filter(|s| !s.is_empty()) {
        let msg = git(dir, &["log", "-1", "--format=%B", sha])?;
        let names = git(
            dir,
            &[
                "diff-tree",
                "--root",
                "--no-commit-id",
                "--name-only",
                "-r",
                "-z",
                sha,
            ],
        )?;
        let paths: Vec<PathBuf> = names
            .split('\0')
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .collect();
        let mut found = check_message(&msg, scopes);
        found.extend(check_paths(commit_type(&msg), &paths));
        found.extend(check_regions(dir, sha, commit_type(&msg))?);
        let short = &sha[..sha.len().min(7)];
        problems.extend(found.into_iter().map(|p| format!("{short}: {p}")));
    }
    Ok(problems)
}

fn git(dir: &Path, args: &[&str]) -> Result<String> {
    let out = crate::gitcmd::git()
        .args(args)
        .current_dir(dir)
        .output()
        .context("running git")?;
    if !out.status.success() {
        bail!(
            "git {args:?} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(String::from_utf8(out.stdout)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testgit::run;

    fn scopes() -> Vec<String> {
        ["xtask", "lean"].map(String::from).to_vec()
    }

    fn paths(list: &[&str]) -> Vec<PathBuf> {
        list.iter().map(PathBuf::from).collect()
    }

    #[test]
    fn accepts_conventional_subjects() {
        assert!(check_message("feat(xtask): add x", &scopes()).is_empty());
        assert!(check_message("feat!: x", &scopes()).is_empty());
    }

    fn fired(problems: &[String], rule: &str) -> bool {
        problems.iter().any(|p| p.starts_with(&format!("[{rule}]")))
    }

    #[test]
    fn regenerated_with_is_not_attribution() {
        let msg = "test: x\n\nSnapshots regenerated with insta";
        assert!(check_message(msg, &scopes()).is_empty());
    }

    #[test]
    fn emoji_generated_with_is_attribution() {
        let msg =
            "feat: x\n\n\u{1F916} Generated with [Claude Code](https://claude.com/claude-code)";
        assert!(fired(&check_message(msg, &scopes()), "commit-attribution"));
    }

    #[test]
    fn trailer_matching_uses_whole_words() {
        for bad in [
            "co-authored-by: claude <x@y>",
            "Co-Authored-By: Codex <c@x>",
            "Co-Authored-By: Bot <noreply@openai.com>",
            "Co-Authored-By: GPT-5 <x@y>",
            "Co-Authored-By : Claude <x@y>",
        ] {
            let msg = format!("feat: x\n\n{bad}");
            assert!(
                fired(&check_message(&msg, &scopes()), "commit-attribution"),
                "{bad}"
            );
        }
        let ok = "feat: x\n\nCo-Authored-By: Egypt Smith <e@x>";
        assert!(check_message(ok, &scopes()).is_empty());
    }

    #[test]
    fn breaking_marker_with_scope_passes() {
        assert!(check_message("feat(xtask)!: x", &scopes()).is_empty());
    }

    #[test]
    fn default_revert_subject_fails_closed() {
        let problems = check_message("Revert \"feat(x): y\"", &scopes());
        assert!(fired(&problems, "commit-subject"));
    }

    #[test]
    fn scissors_line_ends_the_message() {
        let raw = "feat: x\n# comment\n# ------------------------ >8 ------------------------\nGenerated with diff";
        assert_eq!(strip_comments(raw), "feat: x");
    }

    #[test]
    fn oracle_directory_needs_a_file_below_it() {
        assert!(!is_expectation(Path::new("tests/core")));
        assert!(!is_expectation(Path::new("docs/check/a.sil")));
        assert!(!is_expectation(Path::new("tests/other/a.sil")));
    }

    #[test]
    fn rejects_non_conventional_subject() {
        assert!(fired(&check_message("Add x", &scopes()), "commit-subject"));
    }

    #[test]
    fn rejects_unknown_scope() {
        assert!(fired(
            &check_message("feat(unknown): x", &scopes()),
            "commit-scope"
        ));
    }

    #[test]
    fn rejects_long_subject() {
        let ok = format!("feat: {}", "a".repeat(72 - 6));
        let long = format!("feat: {}", "a".repeat(72 - 5));
        assert!(check_message(&ok, &scopes()).is_empty());
        assert_eq!(long.chars().count(), 73);
        assert!(fired(&check_message(&long, &scopes()), "commit-length"));
    }

    #[test]
    fn rejects_agent_attribution() {
        let claude = "feat: x\n\nCo-Authored-By: Claude <noreply@anthropic.com>";
        assert!(fired(
            &check_message(claude, &scopes()),
            "commit-attribution"
        ));
        let generated = "feat: x\n\nGenerated with a tool";
        assert!(fired(
            &check_message(generated, &scopes()),
            "commit-attribution"
        ));
    }

    #[test]
    fn session_trailer_is_attribution() {
        for trailer in [
            "Claude-Session: https://claude.ai/code/session_x",
            "claude-session: anything",
            "Claude-Session : x",
            "Claude-Session\t: x",
        ] {
            let msg = format!("feat: x\n\n{trailer}");
            assert!(
                fired(&check_message(&msg, &scopes()), "commit-attribution"),
                "{trailer}"
            );
        }
        let prose = "feat: x\n\nThe Claude-Session: trailer is attribution.";
        assert!(check_message(prose, &scopes()).is_empty());
    }

    #[test]
    fn allows_human_co_author() {
        let msg = "feat: x\n\nCo-Authored-By: Ada <ada@x>";
        assert!(check_message(msg, &scopes()).is_empty());
    }

    #[test]
    fn recognizes_expectations() {
        assert!(is_expectation(Path::new("crates/a/snapshots/x.snap")));
        for dir in ["check", "run", "lower", "corpus"] {
            assert!(is_expectation(Path::new(&format!(
                "tests/core/{dir}/a.sil"
            ))));
            assert!(!is_expectation(Path::new(&format!("tests/{dir}/a.sil"))));
        }
        assert!(is_expectation(Path::new(
            "tests/core/corpus/b/expected/o.v"
        )));
        assert!(!is_expectation(Path::new("tests/si/check/a.si")));
        assert!(is_expectation(Path::new("tests/core/check/a.sil")));
        assert!(is_expectation(Path::new("tests/source/parse/c.si")));
        assert!(!is_expectation(Path::new("crates/a/src/lib.rs")));
        assert!(!is_expectation(Path::new(
            "crates/a/src/tests_not_rust.txt"
        )));
    }

    #[test]
    fn rust_test_files_are_expectations() {
        for path in [
            "crates/a/src/tests.rs",
            "crates/a/src/build/tests.rs",
            "crates/a/src/tests_eval.rs",
            "crates/driver/tests/run.rs",
            "crates/driver/tests/deep/run.rs",
        ] {
            assert!(is_expectation(Path::new(path)), "{path}");
        }
        for path in [
            "crates/a/src/lib.rs",
            "crates/a/src/contests.rs",
            "crates/a/src/testsuite.rs",
            "crates/a/src/tests",
            "crates/driver/tests/data.txt",
        ] {
            assert!(!is_expectation(Path::new(path)), "{path}");
        }
        // A test file with a source file in one commit is flagged.
        let mixed = [
            PathBuf::from("crates/a/src/build/tests.rs"),
            PathBuf::from("crates/a/src/build/mod.rs"),
        ];
        assert!(
            check_paths("feat", &mixed)
                .iter()
                .any(|p| p.contains("commit-expectations-code"))
        );
        let alone = [PathBuf::from("crates/a/src/build/tests.rs")];
        assert!(check_paths("test", &alone).is_empty());
    }

    #[test]
    fn oracle_files_are_flagged_for_every_change_kind() {
        // Add, delete, and content change all list the file by name.
        for dir in ["check", "run", "lower", "corpus"] {
            let p = paths(&[&format!("tests/core/{dir}/a.sil"), "crates/a/src/lib.rs"]);
            assert!(fired(&check_paths("feat", &p), "commit-expectations-code"));
            let p = paths(&[&format!("tests/core/{dir}/a.sil")]);
            assert!(fired(
                &check_paths("refactor", &p),
                "commit-refactor-expectations"
            ));
            assert!(check_paths("test", &p).is_empty());
        }
    }

    fn range_problems(
        setup: &[(&str, &str)],
        change: &[(&str, Option<&str>)],
        msg: &str,
    ) -> Vec<String> {
        let tmp = tempfile::tempdir().unwrap();
        let d = tmp.path();
        init(d);
        for (f, body) in setup {
            std::fs::create_dir_all(d.join(f).parent().unwrap()).unwrap();
            std::fs::write(d.join(f), body).unwrap();
        }
        run(d, &["add", "."]);
        run(d, &["commit", "--quiet", "-m", "feat: base"]);
        for (f, body) in change {
            match body {
                Some(b) => {
                    std::fs::create_dir_all(d.join(f).parent().unwrap()).unwrap();
                    std::fs::write(d.join(f), b).unwrap();
                }
                None => std::fs::remove_file(d.join(f)).unwrap(),
            }
        }
        run(d, &["add", "-A"]);
        run(d, &["commit", "--quiet", "-m", msg]);
        check_range(d, "HEAD~1..HEAD", &scopes()).unwrap()
    }

    #[test]
    fn range_flags_add_delete_and_edit_of_oracle_files_with_code() {
        for dir in ["check", "run", "lower", "corpus"] {
            let f = format!("tests/core/{dir}/a.sil");
            let base = [(f.as_str(), "; x\n"), ("code.rs", "a")];
            let changes: [Vec<(&str, Option<&str>)>; 3] = [
                vec![(f.as_str(), Some("; y\n")), ("code.rs", Some("b"))],
                vec![(f.as_str(), None), ("code.rs", Some("b"))],
                vec![
                    ("tests/new.sil", Some("; z")),
                    (f.as_str(), Some("; y\n")),
                    ("code.rs", Some("b")),
                ],
            ];
            for change in changes {
                let p = range_problems(&base, &change, "feat: x");
                assert!(
                    p.iter().any(|l| l.contains("[commit-expectations-code]")),
                    "{p:?}"
                );
            }
            let only = range_problems(&base, &[(f.as_str(), Some("; y\n"))], "test: x");
            assert!(only.is_empty(), "{only:?}");
            let refactor = range_problems(&base, &[(f.as_str(), Some("; y\n"))], "refactor: x");
            assert!(
                refactor
                    .iter()
                    .any(|l| l.contains("[commit-refactor-expectations]"))
            );
        }
    }

    const LIB: &str = "crates/a/src/lib.rs";
    const LIB_BASE: &str = "pub fn f() -> u8 {\n    1\n}\n\n#[cfg(test)]\nmod tests {\n    fn helper() -> u8 {\n        super::f()\n    }\n\n    #[test]\n    fn t() {\n        assert_eq!(helper(), 1, \"one\");\n    }\n}\n";
    const LEAN_TEST: &str = "lean/Silicon/Source/Test/Parse.lean";
    const LEAN_BASE: &str = "#guard fails \"extern x\" .S004 1 1\n#guard ok \"x\"\n";

    fn fired_in(problems: &[String], rule: &str) -> bool {
        problems.iter().any(|p| p.contains(&format!("[{rule}]")))
    }

    #[test]
    fn values_are_literals_codes_and_assertions() {
        assert_eq!(
            values(r#"#guard fails "a \"b\" c" .S004 1 1 -- x"#),
            ["guard", r#""a \"b\" c""#, "S004", "1", "1"]
        );
        assert_eq!(
            values("assert_eq!(helper(x2), true, \"open"),
            ["assert_eq", "true", "\"open"]
        );
        assert!(values("let y = Sha16::f(a, b); // S x").is_empty());
    }

    #[test]
    fn a_removed_line_that_starts_with_dashes_is_content() {
        let patch = "diff --git a/x.lean b/x.lean\n--- a/x.lean\n+++ b/x.lean\n@@ -3,2 +3,0 @@\n--- a comment\n-#guard x\n@@ -9 +7 @@\n-a\n+b\n";
        let files = parse_patch(patch);
        assert_eq!(files.len(), 1);
        assert_eq!(files[0].old, Some(PathBuf::from("x.lean")));
        assert_eq!(
            files[0].removed,
            [
                (3, "-- a comment".into()),
                (4, "#guard x".into()),
                (9, "a".into())
            ]
        );
        assert_eq!(files[0].added, [(7, "b".into())]);
    }

    #[test]
    fn a_new_test_next_to_new_code_passes() {
        let lib = LIB_BASE.replace(
            "\n#[cfg(test)]",
            "\npub fn g() -> u8 {\n    2\n}\n\n#[cfg(test)]",
        );
        let lib = lib.replace(
            "    #[test]\n    fn t()",
            "    #[test]\n    fn u() {\n        assert_eq!(super::g(), 2);\n    }\n\n    #[test]\n    fn t()",
        );
        let p = range_problems(&[(LIB, LIB_BASE)], &[(LIB, Some(&lib))], "feat: x");
        assert!(p.is_empty(), "{p:?}");
    }

    #[test]
    fn a_changed_assertion_with_code_fails() {
        let lib = LIB_BASE
            .replace("    1\n", "    2\n")
            .replace("), 1,", "), 2,");
        let p = range_problems(&[(LIB, LIB_BASE)], &[(LIB, Some(&lib))], "feat: x");
        assert!(fired_in(&p, "commit-expectations-code"), "{p:?}");
        assert!(p[0].contains("`1`"), "{p:?}");
        // The same change of the test alone is a test commit.
        let test = LIB_BASE.replace("\"one\"", "\"uno\"");
        let p = range_problems(&[(LIB, LIB_BASE)], &[(LIB, Some(&test))], "test: x");
        assert!(p.is_empty(), "{p:?}");
    }

    #[test]
    fn a_value_moved_out_of_the_test_module_is_lost() {
        let lib = LIB_BASE
            .replace("    1\n}", "    1\n}\n\npub const ONE: &str = \"one\";")
            .replace(", \"one\"", "");
        let p = range_problems(&[(LIB, LIB_BASE)], &[(LIB, Some(&lib))], "feat: x");
        assert!(fired_in(&p, "commit-expectations-code"), "{p:?}");
    }

    #[test]
    fn a_deleted_lean_guard_with_lean_code_fails() {
        let base = [
            (LEAN_TEST, LEAN_BASE),
            ("lean/Silicon/Source/Parse.lean", "a\n"),
        ];
        let change = [
            (LEAN_TEST, Some("#guard ok \"x\"\n")),
            ("lean/Silicon/Source/Parse.lean", Some("b\n")),
        ];
        let p = range_problems(&base, &change, "feat(lean): x");
        assert!(fired_in(&p, "commit-expectations-code"), "{p:?}");
        // A new guard next to the new code passes.
        let grown = format!("{LEAN_BASE}#guard ok \"y\"\n");
        let change = [
            (LEAN_TEST, Some(grown.as_str())),
            ("lean/Silicon/Source/Parse.lean", Some("b\n")),
        ];
        let p = range_problems(&base, &change, "feat(lean): x");
        assert!(p.is_empty(), "{p:?}");
    }

    #[test]
    fn a_test_commit_may_change_lean_guards() {
        let change = [(LEAN_TEST, Some("#guard fails \"extern x\" .S003 1 1\n"))];
        let p = range_problems(&[(LEAN_TEST, LEAN_BASE)], &change, "test(lean): x");
        assert!(p.is_empty(), "{p:?}");
        let p = range_problems(&[(LEAN_TEST, LEAN_BASE)], &change, "refactor(lean): x");
        assert!(fired_in(&p, "commit-refactor-expectations"), "{p:?}");
    }

    #[test]
    fn a_refactor_may_rename_a_helper_of_the_tests() {
        let lib = LIB_BASE.replace("helper", "assist");
        let p = range_problems(&[(LIB, LIB_BASE)], &[(LIB, Some(&lib))], "refactor: x");
        assert!(p.is_empty(), "{p:?}");
        // A changed value is no rename.
        let lib = lib.replace("\"one\"", "\"uno\"");
        let p = range_problems(&[(LIB, LIB_BASE)], &[(LIB, Some(&lib))], "refactor: x");
        assert!(fired_in(&p, "commit-refactor-expectations"), "{p:?}");
    }

    #[test]
    fn a_lean_test_module_is_test_code() {
        let p = paths(&[LEAN_TEST, "tests/core/check/a.sil"]);
        assert!(check_paths("test", &p).is_empty());
        assert!(!is_expectation(Path::new(LEAN_TEST)));
        assert!(!is_test_code(Path::new("lean/Silicon/Source/Parse.lean")));
    }

    #[test]
    fn refactor_must_not_change_expectations() {
        let p = paths(&["crates/a/snapshots/x.snap"]);
        assert!(fired(
            &check_paths("refactor", &p),
            "commit-refactor-expectations"
        ));
    }

    #[test]
    fn lean_and_crates_do_not_mix() {
        let p = paths(&["lean/A.lean", "crates/a/src/lib.rs"]);
        assert!(fired(&check_paths("feat", &p), "commit-spec-impl"));
    }

    #[test]
    fn test_commit_may_change_expectations_alone() {
        let p = paths(&["crates/a/snapshots/x.snap"]);
        assert!(check_paths("test", &p).is_empty());
    }

    #[test]
    fn expectations_and_code_do_not_mix() {
        let p = paths(&["crates/a/snapshots/x.snap", "crates/a/src/lib.rs"]);
        assert!(fired(&check_paths("feat", &p), "commit-expectations-code"));
    }

    #[test]
    fn inventories_are_expectations() {
        assert!(is_expectation(Path::new("tests/inventory/lec.txt")));
        let p = paths(&["tests/inventory/diff.txt", "xtask/src/diff.rs"]);
        assert!(fired(&check_paths("feat", &p), "commit-expectations-code"));
    }

    fn init(dir: &Path) {
        run(dir, &["init", "--quiet"]);
        run(dir, &["config", "user.email", "t@example.com"]);
        run(dir, &["config", "user.name", "t"]);
        run(dir, &["config", "commit.gpgsign", "false"]);
    }

    fn commit(dir: &Path, file: &str, msg: &str) {
        std::fs::write(dir.join(file), msg).unwrap();
        run(dir, &["add", "."]);
        run(dir, &["commit", "--quiet", "-m", msg]);
    }

    #[test]
    fn range_includes_root_commit() {
        let tmp = tempfile::tempdir().unwrap();
        init(tmp.path());
        commit(tmp.path(), "a", "bad root");
        let problems = check_range(tmp.path(), "HEAD", &scopes()).unwrap();
        assert_eq!(problems.len(), 1, "{problems:?}");
    }

    #[test]
    fn merge_commits_skipped() {
        let tmp = tempfile::tempdir().unwrap();
        let d = tmp.path();
        init(d);
        commit(d, "a", "feat: a");
        run(d, &["checkout", "--quiet", "-b", "side"]);
        commit(d, "b", "feat: b");
        run(d, &["checkout", "--quiet", "-"]);
        commit(d, "c", "feat: c");
        run(
            d,
            &["merge", "--quiet", "--no-ff", "-m", "Merge side", "side"],
        );
        assert!(check_range(d, "HEAD", &scopes()).unwrap().is_empty());
    }

    #[test]
    fn range_for_base_selects_history() {
        assert_eq!(range_for_base("main"), "main..HEAD");
        assert_eq!(range_for_base(""), "HEAD");
        assert_eq!(range_for_base(&"0".repeat(40)), "HEAD");
    }

    #[test]
    fn zero_base_checks_root_and_normal_base_checks_tail() {
        let tmp = tempfile::tempdir().unwrap();
        let d = tmp.path();
        init(d);
        commit(d, "a", "bad root");
        commit(d, "b", "feat: b");
        let zeros = range_for_base(&"0".repeat(40));
        assert_eq!(check_range(d, &zeros, &scopes()).unwrap().len(), 1);
        let tail = range_for_base("HEAD~1");
        assert!(check_range(d, &tail, &scopes()).unwrap().is_empty());
    }

    #[test]
    fn empty_range_passes() {
        let tmp = tempfile::tempdir().unwrap();
        init(tmp.path());
        commit(tmp.path(), "a", "feat: a");
        assert!(
            check_range(tmp.path(), "HEAD..HEAD", &scopes())
                .unwrap()
                .is_empty()
        );
    }
}
