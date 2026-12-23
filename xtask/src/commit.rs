// SPDX-License-Identifier: Apache-2.0
//! Commit conventions and the "refactor first, then change behavior" rule.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::RangeInclusive;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

const TYPES: &[&str] = &[
    "feat", "fix", "refactor", "perf", "test", "docs", "build", "ci", "chore", "style", "revert",
];
const FIXED_SCOPES: &[&str] = &["lean", "lib", "doc", "adr", "ci", "xtask", "design"];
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
/// holds the reviewed check inventories `lec.txt` and `diff.txt`. `sec` holds
/// the pairs of `cargo xtask sec`. Any change to such a file counts, so no
/// list of forms can drift from the harnesses.
const ORACLE_DIRS: &[&str] = &["source", "core", "inventory", "sec"];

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
/// the shared test data directories `tests/{source,core,inventory,sec}/`.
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
/// commit adds or deletes. A gap is the line after which a hunk inserts lines in the old file
/// (`old_gaps`) or deletes lines in the new file (`new_gaps`): a multi-line value around a gap
/// changes too.
#[derive(Debug, Default)]
pub(crate) struct FileChange {
    old: Option<PathBuf>,
    new: Option<PathBuf>,
    pub(crate) removed: Vec<(usize, String)>,
    pub(crate) added: Vec<(usize, String)>,
    old_gaps: Vec<usize>,
    new_gaps: Vec<usize>,
}

impl FileChange {
    /// The path of the file after the change, or before it for a deleted file. `None` for a
    /// change without content lines, such as a move or a binary file.
    pub(crate) fn path(&self) -> Option<&Path> {
        self.new.as_deref().or(self.old.as_deref())
    }

    /// The path before the change and the path after it. They differ for a move with an edit.
    pub(crate) fn paths(&self) -> impl Iterator<Item = &Path> {
        self.old.iter().chain(&self.new).map(PathBuf::as_path)
    }
}

/// The path of a `---` or `+++` line of a patch, without its `a/` or `b/` prefix. Git ends the
/// line with a tab when the path holds a space, and it quotes a path with a `"`, a `\\`, or a
/// control character.
fn patch_path(rest: &str) -> Option<PathBuf> {
    let rest = rest.strip_suffix('\t').unwrap_or(rest);
    if rest == "/dev/null" {
        return None;
    }
    let path = match rest.strip_prefix('"').and_then(|r| r.strip_suffix('"')) {
        Some(quoted) => unquote(quoted),
        None => rest.as_bytes().to_vec(),
    };
    let path = String::from_utf8_lossy(path.get(2..).unwrap_or_default()).into_owned();
    Some(PathBuf::from(path))
}

/// The bytes of a path that git quotes in the C style: `\\`, `\"`, the letter escapes, and three
/// octal digits for any other byte.
fn unquote(quoted: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let mut bytes = quoted.bytes();
    while let Some(b) = bytes.next() {
        if b != b'\\' {
            out.push(b);
            continue;
        }
        let Some(e) = bytes.next() else { break };
        out.push(match e {
            b'a' => 7,
            b'b' => 8,
            b't' => b'\t',
            b'n' => b'\n',
            b'v' => 11,
            b'f' => 12,
            b'r' => b'\r',
            b'0'..=b'7' => {
                let rest: Vec<u8> = bytes.by_ref().take(2).collect();
                rest.iter().fold(e - b'0', |n, d| {
                    n.wrapping_mul(8).wrapping_add(d.wrapping_sub(b'0'))
                })
            }
            other => other,
        });
    }
    out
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
            if let Some(file) = files.last_mut() {
                if old_left == 0 {
                    file.old_gaps.push(old_line);
                }
                if new_left == 0 {
                    file.new_gaps.push(new_line);
                }
            }
        }
    }
    files
}

/// The words that carry an expectation beside the literals: `true` and `false`, and the
/// assertion word `guard` (of Lean `#guard`).
const VALUE_WORDS: &[&str] = &["true", "false", "guard"];

/// The test attributes. They count only right after `#[`, so `#[cfg(test)]` is no value.
const TEST_ATTRIBUTES: &[&str] = &["test", "ignore", "should_panic"];

/// True for a word that carries an expectation: a number, an error code such as `S004`, an
/// assertion word `assert…`, or one of `VALUE_WORDS`.
fn is_value_word(word: &str) -> bool {
    let code = word.len() > 1
        && word.starts_with(|c: char| c.is_ascii_uppercase())
        && word[1..].bytes().all(|b| b.is_ascii_digit());
    word.starts_with(|c: char| c.is_ascii_digit())
        || code
        || word.starts_with("assert")
        || VALUE_WORDS.contains(&word)
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80
}

/// The end of the block comment that opens at `i` with `/` and `mark` (`*` in Rust, `-` in
/// Lean). Both languages nest block comments.
fn block_end(b: &[u8], mut i: usize, mark: u8) -> usize {
    let mut depth = 0;
    while i < b.len() {
        if b[i] == b'/' && b.get(i + 1) == Some(&mark) {
            depth += 1;
            i += 2;
        } else if b[i] == mark && b.get(i + 1) == Some(&b'/') {
            depth -= 1;
            i += 2;
            if depth == 0 {
                return i;
            }
        } else {
            i += 1;
        }
    }
    b.len()
}

/// The end of the string whose body starts at `i`, after its `"`.
fn string_end(b: &[u8], mut i: usize) -> usize {
    while i < b.len() {
        match b[i] {
            b'\\' => i += 2,
            b'"' => return i + 1,
            _ => i += 1,
        }
    }
    b.len()
}

/// The end of a Rust raw string `r#"…"#`, `br#"…"#`, or `cr#"…"#` that starts at `i`, or `None`
/// when none starts there.
fn raw_string_end(b: &[u8], i: usize) -> Option<usize> {
    if i > 0 && is_word_byte(b[i - 1]) {
        return None;
    }
    let i = i + usize::from(matches!(b[i], b'b' | b'c'));
    if b.get(i) != Some(&b'r') {
        return None;
    }
    let hashes = b[i + 1..].iter().take_while(|&&c| c == b'#').count();
    if b.get(i + 1 + hashes) != Some(&b'"') {
        return None;
    }
    let close: Vec<u8> = std::iter::once(b'"')
        .chain(std::iter::repeat_n(b'#', hashes))
        .collect();
    let body = i + 2 + hashes;
    Some(
        b[body..]
            .windows(close.len())
            .position(|w| w == close)
            .map_or(b.len(), |p| body + p + close.len()),
    )
}

/// The end of a character literal that starts at `i`, or `None` for a lifetime or a Lean prime.
fn char_end(text: &str, i: usize) -> Option<usize> {
    let rest = &text[i + 1..];
    if let Some(escaped) = rest.strip_prefix('\\') {
        // The escaped character can be a quote, as in `'\''`.
        return escaped.get(1..)?.find('\'').map(|p| i + p + 4);
    }
    let c = rest.chars().next()?;
    rest[c.len_utf8()..]
        .starts_with('\'')
        .then(|| i + 2 + c.len_utf8())
}

/// The values of a Rust or Lean source text, each with the lines that it spans: the string and
/// character literals and the words of `is_value_word`. The scan skips the comments (`//`, `--`,
/// `/* */`, `/- -/`) and keeps each string whole, also one that spans lines, so a change of any
/// line of a string changes its value.
fn values(text: &str) -> Vec<(RangeInclusive<usize>, &str)> {
    let b = text.as_bytes();
    let (mut i, mut line) = (0, 1);
    let mut found = Vec::new();
    while i < b.len() {
        let rest = &b[i..];
        let (end, value) = if rest.starts_with(b"//") || rest.starts_with(b"--") {
            let len = rest.iter().position(|&c| c == b'\n').unwrap_or(rest.len());
            (i + len, false)
        } else if rest.starts_with(b"/*") || rest.starts_with(b"/-") {
            (block_end(b, i, rest[1]), false)
        } else if b[i] == b'"' {
            (string_end(b, i + 1), true)
        } else if let Some(end) = raw_string_end(b, i) {
            (end, true)
        } else if let Some(end) = (b[i] == b'\'').then(|| char_end(text, i)).flatten() {
            (end, true)
        } else if is_word_byte(b[i]) {
            let len = rest
                .iter()
                .position(|&c| !is_word_byte(c))
                .unwrap_or(rest.len());
            let word = &text[i..i + len];
            let attribute = TEST_ATTRIBUTES.contains(&word) && b[..i].ends_with(b"#[");
            (i + len, attribute || is_value_word(word))
        } else {
            (i + 1, false)
        };
        let piece = &text[i..end];
        let last = line + piece.matches('\n').count();
        if value {
            found.push((line..=last, piece));
        }
        (i, line) = (end, last);
    }
    found
}

/// The test regions of one side of a changed file. `also_code` marks a file that does not parse
/// or is not UTF-8: each of its lines counts as a test line and as a line of non-test code.
struct Regions {
    lines: Vec<RangeInclusive<usize>>,
    also_code: bool,
}

impl Regions {
    fn contains(&self, line: usize) -> bool {
        self.lines.iter().any(|r| r.contains(&line))
    }
}

/// The test regions of `path` at revision `rev`, with the text of the file when it has a
/// region: the whole file for a Lean test module, the items, statements, and expressions with
/// `#[cfg(test)]` for another Rust source file, and none for any other file. The path rules
/// cover the test files that `is_expectation` and `is_test_code` name.
fn test_regions(dir: &Path, rev: &str, path: &Path) -> Result<(Regions, Option<String>)> {
    let whole = || std::iter::once(1..=usize::MAX).collect();
    let none = Regions {
        lines: Vec::new(),
        also_code: false,
    };
    let rust = path.extension().is_some_and(|e| e == "rs");
    if !is_lean_test(path) && !rust {
        return Ok((none, None));
    }
    let bytes = git_bytes(dir, &["show", &format!("{rev}:{}", path.display())])?;
    let Ok(text) = String::from_utf8(bytes.clone()) else {
        let regions = Regions {
            lines: whole(),
            also_code: true,
        };
        return Ok((regions, Some(String::from_utf8_lossy(&bytes).into_owned())));
    };
    let regions = if is_lean_test(path) {
        Regions {
            lines: whole(),
            also_code: false,
        }
    } else {
        match crate::subset::scan_source(&text) {
            Ok(found) => Regions {
                lines: found.test_items,
                also_code: false,
            },
            Err(_) => Regions {
                lines: whole(),
                also_code: true,
            },
        }
    };
    Ok((regions, Some(text)))
}

/// Reads one side of a changed file: pushes the values inside a test region that the changed
/// `lines` touch, or that span a gap of the other side, to `out`. Returns true when a changed
/// line is non-test code.
fn read_side(
    dir: &Path,
    rev: &str,
    path: &Path,
    lines: &[(usize, String)],
    gaps: &[usize],
    out: &mut Vec<(String, PathBuf)>,
) -> Result<bool> {
    if lines.is_empty() && gaps.is_empty() {
        return Ok(false);
    }
    let (regions, text) = test_regions(dir, rev, path)?;
    let changed: BTreeSet<usize> = lines
        .iter()
        .map(|(n, _)| *n)
        .filter(|n| regions.contains(*n))
        .collect();
    let code = regions.also_code || changed.len() < lines.len();
    for (span, value) in text.as_deref().map(values).unwrap_or_default() {
        let across = |g: &usize| span.start() <= g && g < span.end() && regions.contains(*g);
        if span.clone().any(|n| changed.contains(&n)) || gaps.iter().any(across) {
            out.push((value.to_owned(), path.to_owned()));
        }
    }
    Ok(code)
}

/// The test attributes that weaken a test when a commit adds them.
const INVERTED: &[&str] = &["ignore", "should_panic"];

/// The values that the commit loses: each value that the removed lines of the test regions hold
/// more often than the added lines, in any file of the commit, so a test that moves to another
/// file keeps its values. An added `ignore` turns a test off and an added `should_panic` turns
/// its pass into a failure, so each counts as a loss too.
fn lost_values(
    removed: &[(String, PathBuf)],
    added: &[(String, PathBuf)],
) -> Vec<(String, PathBuf)> {
    let mut count: BTreeMap<&str, (isize, &Path)> = BTreeMap::new();
    for (value, path) in removed {
        let entry = count.entry(value).or_insert((0, path));
        entry.0 += if INVERTED.contains(&value.as_str()) {
            -1
        } else {
            1
        };
    }
    for (value, path) in added {
        let entry = count.entry(value).or_insert((0, path));
        entry.0 += if INVERTED.contains(&value.as_str()) {
            1
        } else {
            -1
        };
    }
    count
        .into_iter()
        .filter(|(_, (n, _))| *n > 0)
        .flat_map(|(value, (n, path))| {
            std::iter::repeat_n((value.to_owned(), path.to_owned()), n.unsigned_abs())
        })
        .collect()
}

/// The changes between the revisions `revs`, one per file: the changes of one commit for one
/// revision, and the changes from the first tree to the second for two. The command asks for the
/// patch form that `parse_patch` reads. `--text` reads each file as text, so a `-diff` attribute
/// or a NUL byte hides no line of a file.
pub(crate) fn changed_files(dir: &Path, revs: &[&str]) -> Result<Vec<FileChange>> {
    let mut args = vec![
        "diff-tree",
        "--root",
        "-r",
        "-p",
        "-U0",
        "-M",
        "--text",
        "--no-commit-id",
        "--no-color",
        "--src-prefix=a/",
        "--dst-prefix=b/",
    ];
    args.extend(revs);
    // A file that is not UTF-8 keeps its line numbers in the lossy text.
    let diff = git_bytes(dir, &args)?;
    Ok(parse_patch(&String::from_utf8_lossy(&diff)))
}

/// Checks the test regions of the files a commit changes: the Lean test modules and the code
/// with `#[cfg(test)]`. A commit changes an expectation there when it loses a value. A renamed
/// helper or a new argument keeps each value, so it passes.
fn check_regions(dir: &Path, sha: &str, commit_type: &str) -> Result<Vec<String>> {
    let (mut removed, mut added) = (Vec::new(), Vec::new());
    let mut other = false;
    for file in changed_files(dir, &[sha])? {
        if file
            .path()
            .is_some_and(|p| is_expectation(p) || (is_test_code(p) && !is_lean_test(p)))
        {
            continue;
        }
        if let Some(old) = &file.old {
            let rev = format!("{sha}^");
            other |= read_side(dir, &rev, old, &file.removed, &file.old_gaps, &mut removed)?;
        }
        if let Some(new) = &file.new {
            other |= read_side(dir, sha, new, &file.added, &file.new_gaps, &mut added)?;
        }
    }
    let lost = lost_values(&removed, &added);
    let Some((value, path)) = lost.first() else {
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

/// The revision that `base` names. `None` for an empty base or GitHub's all-zeros SHA (a new
/// branch), which name no revision.
pub fn base_revision(base: &str) -> Option<&str> {
    let base = base.trim();
    (!base.is_empty() && !base.bytes().all(|b| b == b'0')).then_some(base)
}

/// The git revision range that `commit-check` covers for `base`.
/// A base that names no revision selects the whole history up to `HEAD`.
pub fn range_for_base(base: &str) -> String {
    match base_revision(base) {
        Some(base) => format!("{base}..HEAD"),
        None => "HEAD".to_string(),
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

pub(crate) fn git(dir: &Path, args: &[&str]) -> Result<String> {
    Ok(String::from_utf8(git_bytes(dir, args)?)?)
}

fn git_bytes(dir: &Path, args: &[&str]) -> Result<Vec<u8>> {
    // A path with a byte outside ASCII stays unquoted, so `git show` can read it.
    let out = crate::gitcmd::git()
        .args(["-c", "core.quotePath=false"])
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
    Ok(out.stdout)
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
            texts(r#"#guard fails "a \"b\" c" .S004 1 1 -- x"#),
            ["guard", r#""a \"b\" c""#, "S004", "1", "1"]
        );
        assert_eq!(
            texts("assert_eq!(helper(x2), true, \"open"),
            ["assert_eq", "true", "\"open"]
        );
        assert!(texts("let y = Sha16::f(a, b); // S x").is_empty());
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

    /// The problems of a commit that changes `LIB` from `LIB_BASE` to `lib`.
    fn lib_problems(lib: &str, msg: &str) -> Vec<String> {
        range_problems(&[(LIB, LIB_BASE)], &[(LIB, Some(lib))], msg)
    }

    fn texts(text: &str) -> Vec<&str> {
        values(text).into_iter().map(|(_, v)| v).collect()
    }

    #[test]
    fn values_skip_comments_and_keep_strings_whole() {
        assert_eq!(
            texts("a // assert!(1)\nb -- #guard 2\n/* \"x\" /* 3 */ 4 */ /- 5 -/ c 6"),
            ["6"]
        );
        let text = "x(\"a \\\n  b\", r#\"c\n\"d\"\n\"#, 'e', 'f)\n";
        let found = values(text);
        assert_eq!(found[0], (1..=2, "\"a \\\n  b\""));
        assert_eq!(found[1], (2..=4, "r#\"c\n\"d\"\n\"#"));
        assert_eq!(found[2], (4..=4, "'e'"));
        assert_eq!(found.len(), 3);
        assert_eq!(
            texts("#[test]\n#[ignore]\n#[should_panic]\nfn t() {}"),
            ["test", "ignore", "should_panic"]
        );
        assert!(texts("#[cfg(test)]\nuse a::test;\nfn ignore() {}").is_empty());
    }

    #[test]
    fn a_commented_out_assertion_is_lost() {
        let lib = LIB_BASE
            .replace("    1\n", "    1 + 0\n")
            .replace("        assert_eq!", "        // assert_eq!");
        assert!(fired_in(
            &lib_problems(&lib, "feat: x"),
            "commit-expectations-code"
        ));
        for guard in ["-- #guard ok \"x\"", "/- #guard ok \"x\" -/"] {
            let change = [(LEAN_TEST, Some(LEAN_BASE.replace("#guard ok \"x\"", guard)))];
            let change: Vec<_> = change.iter().map(|(f, b)| (*f, b.as_deref())).collect();
            let p = range_problems(&[(LEAN_TEST, LEAN_BASE)], &change, "refactor(lean): x");
            assert!(
                fired_in(&p, "commit-refactor-expectations"),
                "{guard}: {p:?}"
            );
        }
    }

    #[test]
    fn a_deleted_test_attribute_or_an_added_ignore_is_lost() {
        let lib = LIB_BASE.replace("    #[test]\n", "");
        let p = lib_problems(&lib, "refactor: x");
        assert!(fired_in(&p, "commit-refactor-expectations"), "{p:?}");
        let ignored = LIB_BASE.replace("    #[test]\n", "    #[test]\n    #[ignore]\n");
        let p = lib_problems(&ignored, "refactor: x");
        assert!(fired_in(&p, "commit-refactor-expectations"), "{p:?}");
        // To turn a test on again loses nothing.
        let p = range_problems(
            &[(LIB, ignored.as_str())],
            &[(LIB, Some(LIB_BASE))],
            "refactor: x",
        );
        assert!(p.is_empty(), "{p:?}");
    }

    #[test]
    fn a_changed_line_inside_a_string_changes_the_whole_string() {
        let base = LIB_BASE.replace(
            "        assert_eq!(helper(), 1, \"one\");",
            "        assert_eq!(\"a \\\n            b \\\n            c\", r#\"d\ne\nf\"#);",
        );
        for (from, to) in [("    b \\", "    x \\"), ("\ne\n", "\nx\n")] {
            let lib = base.replace(from, to);
            let p = range_problems(
                &[(LIB, base.as_str())],
                &[(LIB, Some(lib.as_str()))],
                "refactor: x",
            );
            assert!(fired_in(&p, "commit-refactor-expectations"), "{to}: {p:?}");
        }
        let lean = "#guard s == \"a\nb\nc\"\n";
        let change = [(LEAN_TEST, Some("#guard s == \"a\nx\nc\"\n"))];
        let p = range_problems(&[(LEAN_TEST, lean)], &change, "refactor(lean): x");
        assert!(fired_in(&p, "commit-refactor-expectations"), "{p:?}");
    }

    #[test]
    fn a_deleted_test_module_or_lean_test_file_with_code_fails() {
        let lib = LIB_BASE
            .split("\n#[cfg(test)]")
            .next()
            .unwrap()
            .replace("    1\n", "    2\n");
        assert!(fired_in(
            &lib_problems(&lib, "feat: x"),
            "commit-expectations-code"
        ));
        let base = [
            (LEAN_TEST, LEAN_BASE),
            ("lean/Silicon/Source/Parse.lean", "a\n"),
        ];
        let change = [
            (LEAN_TEST, None),
            ("lean/Silicon/Source/Parse.lean", Some("b\n")),
        ];
        let p = range_problems(&base, &change, "feat(lean): x");
        assert!(fired_in(&p, "commit-expectations-code"), "{p:?}");
    }

    #[test]
    fn a_test_module_that_moves_to_another_file_keeps_its_values() {
        let (code, tests) = LIB_BASE.split_at(LIB_BASE.find("#[cfg(test)]").unwrap());
        let change = [(LIB, Some(code)), ("crates/a/src/other.rs", Some(tests))];
        let p = range_problems(&[(LIB, LIB_BASE)], &change, "refactor: x");
        assert!(p.is_empty(), "{p:?}");
        // A renamed file with a renamed helper keeps its values too.
        let renamed = LIB_BASE.replace("helper", "assist");
        let change = [
            (LIB, None),
            ("crates/a/src/core.rs", Some(renamed.as_str())),
        ];
        let p = range_problems(&[(LIB, LIB_BASE)], &change, "refactor: x");
        assert!(p.is_empty(), "{p:?}");
    }

    #[test]
    fn each_line_of_a_rust_file_that_does_not_parse_is_test_and_code() {
        let bad = "crates/a/src/bad.rs";
        let base = "fn f( {\n    assert!(x, \"one\");\n";
        let p = range_problems(
            &[(bad, base)],
            &[(bad, Some(&base.replace("one", "two")))],
            "feat: x",
        );
        assert!(fired_in(&p, "commit-expectations-code"), "{p:?}");
    }

    #[test]
    fn removed_lines_read_the_old_regions_and_added_lines_the_new() {
        // New code above the module moves its lines down past the old module, so the sides
        // must not swap.
        let lib =
            format!("{}\n", "pub fn g() {}\n".repeat(5)) + &LIB_BASE.replace("), 1,", "), 2,");
        let p = lib_problems(&lib, "feat: x");
        assert!(fired_in(&p, "commit-expectations-code"), "{p:?}");
    }

    #[test]
    fn a_path_with_a_space_or_a_non_ascii_letter_is_read() {
        for path in ["crates/a/src/ü.rs", "crates/a/src/a b.rs"] {
            let lib = LIB_BASE
                .replace("    1\n", "    2\n")
                .replace("), 1,", "), 2,");
            let p = range_problems(&[(path, LIB_BASE)], &[(path, Some(&lib))], "feat: x");
            assert!(fired_in(&p, "commit-expectations-code"), "{path}: {p:?}");
        }
        assert_eq!(patch_path("b/a b.rs\t"), Some(PathBuf::from("a b.rs")));
    }

    /// The problems of a refactor commit that changes `LIB` from `base` to `lib`.
    fn refactor_problems(base: &str, lib: &str) -> Vec<String> {
        range_problems(&[(LIB, base)], &[(LIB, Some(lib))], "refactor: x")
    }

    #[test]
    fn a_line_inserted_into_or_deleted_from_a_string_changes_it() {
        let base = LIB_BASE.replace(
            "        assert_eq!(helper(), 1, \"one\");",
            "        assert_eq!(\"a \\\n            b \\\n            c\", \"d\");",
        );
        let inserted = base.replace("    b \\\n", "    b \\\n            x \\\n");
        let p = refactor_problems(&base, &inserted);
        assert!(fired_in(&p, "commit-refactor-expectations"), "{p:?}");
        let deleted = base.replace("            b \\\n", "");
        let p = refactor_problems(&base, &deleted);
        assert!(fired_in(&p, "commit-refactor-expectations"), "{p:?}");
        let lean = "#guard s == \"a\nb\"\n";
        let change = [(LEAN_TEST, Some("#guard s == \"a\nx\nb\"\n"))];
        let p = range_problems(&[(LEAN_TEST, lean)], &change, "refactor(lean): x");
        assert!(fired_in(&p, "commit-refactor-expectations"), "{p:?}");
    }

    #[test]
    fn an_added_should_panic_is_lost() {
        let lib = LIB_BASE.replace("    #[test]\n", "    #[test]\n    #[should_panic]\n");
        let p = refactor_problems(LIB_BASE, &lib);
        assert!(fired_in(&p, "commit-refactor-expectations"), "{p:?}");
    }

    #[test]
    fn raw_byte_strings_and_escaped_quotes_are_one_value() {
        assert_eq!(
            texts(r##"x(br#"a"b"#, cr"c", '\'', '\u{41}', 2)"##),
            [r##"br#"a"b"#"##, r#"cr"c""#, r"'\''", r"'\u{41}'", "2"]
        );
    }

    #[test]
    fn a_quoted_path_is_read() {
        assert_eq!(
            patch_path(r#""b/a\"b\\c\303\274\t.rs""#),
            Some(PathBuf::from("a\"b\\cü\t.rs"))
        );
        for path in ["crates/a/src/q\"x.rs", "crates/a/src/b\\x.rs"] {
            let lib = LIB_BASE
                .replace("    1\n", "    2\n")
                .replace("), 1,", "), 2,");
            let p = range_problems(&[(path, LIB_BASE)], &[(path, Some(&lib))], "feat: x");
            assert!(fired_in(&p, "commit-expectations-code"), "{path}: {p:?}");
        }
    }

    #[test]
    fn a_rust_file_that_is_not_utf8_is_test_and_code() {
        let tmp = tempfile::tempdir().unwrap();
        let d = tmp.path();
        init(d);
        let file = d.join("lib.rs");
        let bytes = |v: &str| {
            let text = format!(
                "fn f() {{ {v} }}\n#[cfg(test)]\nmod t {{\n    fn a() {{ assert!(\"{v}\"); }}\n}}\n// "
            );
            let mut bytes = text.into_bytes();
            bytes.push(0xff);
            bytes
        };
        let base = bytes("one");
        std::fs::write(&file, &base).unwrap();
        run(d, &["add", "."]);
        run(d, &["commit", "--quiet", "-m", "feat: base"]);
        std::fs::write(&file, bytes("two")).unwrap();
        run(d, &["commit", "--quiet", "-am", "feat: x"]);
        let p = check_range(d, "HEAD~1..HEAD", &scopes()).unwrap();
        assert!(fired_in(&p, "commit-expectations-code"), "{p:?}");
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
        assert!(is_expectation(Path::new("tests/sec/self/map.txt")));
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
