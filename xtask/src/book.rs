// SPDX-License-Identifier: Apache-2.0
//! The rule `book-examples`: each `si` and each `lean` code block of the book equals a tested
//! file.
//!
//! The source runner of `testkit` runs each `.si` file of `tests/source/book/` in both front
//! ends. A code block that equals its file thus cannot show code that the front ends do not
//! accept, or an error that they do not report. A `.lean` file there is a Lean module of a
//! dependency map of an example of chapter 12, and `cargo xtask certify` builds it. The rule
//! `lean-layout` rejects each other `.lean` file there.
//!
//! The rule accepts one form of a code block, so that no block escapes the compare: a fence of
//! backticks at the start of its line. Each other form fails.

use std::collections::BTreeSet;
use std::path::Path;

use anyhow::Result;

use crate::repo::Repo;
use crate::violation::{Severity, Violation};

const RULE: &str = "book-examples";
/// The directory of the chapters.
pub const BOOK: &str = "doc/book";
/// The directory of the examples. A reference of a block is relative to it.
const EXAMPLES: &str = "tests/source/book";

/// A language of a code block that the rule compares with a file.
#[derive(Debug, PartialEq, Eq)]
pub struct Language {
    /// The first word of the info string of a fence.
    name: &'static str,
    /// The start of the marker line that begins a region, before the name of the region.
    begin: &'static str,
    /// The start of the marker line that ends a region.
    end: &'static str,
    /// The Pygments lexer for a block of the language on the site of the book.
    pub lexer: &'static str,
    /// Other words for the language. A fence with such a word is a problem: a renderer colors
    /// the block as the language, and the rule does not compare it.
    aliases: &'static [&'static str],
}

impl Language {
    /// True if the first word `word` of an info string is not the name of the language, but a
    /// reader or a renderer takes it for the language: the name in another case or after
    /// marks such as `{.`, the name before a mark such as `,`, or an alias.
    fn looks_like(&self, word: &str) -> bool {
        let bare = word
            .trim_start_matches(|c: char| !c.is_ascii_alphanumeric())
            .to_ascii_lowercase();
        let named = bare
            .strip_prefix(self.name)
            .is_some_and(|rest| !rest.starts_with(|c: char| c.is_ascii_alphanumeric()));
        word != self.name && (named || self.aliases.contains(&bare.as_str()))
    }
}

/// The languages of the checked blocks. Pygments has no lexer for Silicon. Silicon shares its
/// comments, its numbers, `comptime`, the builtins with `@`, and operators such as `+%` with
/// Zig, so the site takes the lexer of Zig. A marker line of a Lean file is a Lean line comment.
const LANGUAGES: &[Language] = &[
    Language {
        name: "si",
        begin: "// BEGIN ",
        end: "// END ",
        lexer: "zig",
        aliases: &["silicon"],
    },
    Language {
        name: "lean",
        begin: "-- BEGIN ",
        end: "-- END ",
        lexer: "lean4",
        aliases: &["lean3", "lean4"],
    },
];

/// The message for a fence that does not start its line.
const AT_START: &str =
    "a fence of the book starts its line; remove the indent or the `>` before it";

/// A problem of a chapter, with its 1-based line.
pub type Problem = (usize, String);

/// A checked code block: the 1-based line of its opening fence, its language, the reference of
/// its info string, and its lines.
#[derive(Debug, PartialEq, Eq)]
struct Block<'a> {
    line: usize,
    language: &'static Language,
    reference: &'a str,
    body: Vec<&'a str>,
}

/// A code block of any language: the 1-based line of its opening fence, the first word of its
/// info string, and its lines. A checked block in the form that the rule compares also has its
/// language and its reference.
#[derive(Debug, PartialEq, Eq)]
pub struct Fence<'a> {
    pub line: usize,
    pub language: &'a str,
    pub reference: Option<(&'static Language, &'a str)>,
    pub body: Vec<&'a str>,
}

/// The checked code blocks of the Markdown text `text` that the rule compares, and the problems
/// of its fences.
fn scan(text: &str) -> (Vec<Block<'_>>, Vec<Problem>) {
    let (fences, problems) = fences(text);
    let blocks = fences
        .into_iter()
        .filter_map(|fence| {
            let (language, reference) = fence.reference?;
            Some(Block {
                line: fence.line,
                language,
                reference,
                body: fence.body,
            })
        })
        .collect();
    (blocks, problems)
}

/// The code blocks of the Markdown text `text`, and the problems of its fences. A fence is
/// a problem if the rule cannot be sure that it reads the block as a Markdown renderer does:
/// a tilde fence, a fence after an indent or a `>`, a fence without its closing fence, and an
/// info string whose first word looks like a checked language, for example `si,ignore`, `Lean`,
/// or `lean4`, and is not the one form `si FILE` or `si FILE#REGION`.
pub fn fences(text: &str) -> (Vec<Fence<'_>>, Vec<Problem>) {
    let mut blocks = Vec::new();
    let mut problems = Vec::new();
    // The open fence: its backticks and its block.
    let mut open: Option<(usize, Fence)> = None;
    for (i, line) in text.lines().enumerate() {
        let at = i + 1;
        let bare = line.trim_start_matches([' ', '\t', '>']);
        let moved = bare.len() != line.len();
        if bare.starts_with("~~~") {
            problems.push((
                at,
                "a tilde fence is not supported in the book; use a fence of backticks".to_owned(),
            ));
            continue;
        }
        let ticks = bare.len() - bare.trim_start_matches('`').len();
        let info = bare[ticks..].trim();
        if open.is_some() {
            let closes = open
                .as_ref()
                .is_some_and(|(width, _)| ticks >= *width && info.is_empty());
            if closes {
                if moved {
                    problems.push((at, AT_START.to_owned()));
                }
                blocks.extend(open.take().map(|(_, block)| block));
            } else if let Some((_, block)) = &mut open {
                block.body.push(line);
            }
            continue;
        }
        if ticks < 3 {
            continue;
        }
        let mut words = info.split_whitespace();
        let language = words.next().unwrap_or_default();
        let mut reference = None;
        if moved {
            problems.push((at, AT_START.to_owned()));
        } else if let Some(checked) = LANGUAGES.iter().find(|l| l.name == language) {
            let name = checked.name;
            match (words.next(), words.next()) {
                (Some(file), None) => reference = Some((checked, file)),
                (None, _) => problems.push((
                    at,
                    format!(
                        "a `{name}` block names no file; write the fence as ```{name} FILE or ```{name} FILE#REGION, with a file of `{EXAMPLES}/`"
                    ),
                )),
                _ => problems.push((
                    at,
                    format!("a `{name}` block has one word after `{name}`: FILE or FILE#REGION"),
                )),
            }
        } else if let Some(near) = LANGUAGES.iter().find(|l| l.looks_like(language)) {
            problems.push((
                at,
                format!(
                    "the language `{language}` is not supported; write `{}`, then a space, then the file",
                    near.name
                ),
            ));
        }
        let block = Fence {
            line: at,
            language,
            reference,
            body: Vec::new(),
        };
        open = Some((ticks, block));
    }
    if let Some((_, block)) = open {
        problems.push((block.line, "the fence has no closing fence".to_owned()));
    }
    (blocks, problems)
}

/// The name of the marker line `line` of the kind `kind`, the `begin` or the `end` of a
/// language. A marker line holds the kind and one name of ASCII letters, digits, `_`, and `-`, and no other text. Each other
/// comment is a usual line of the file.
fn marker<'a>(line: &'a str, kind: &str) -> Option<&'a str> {
    let name = line.trim().strip_prefix(kind)?;
    let valid = !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-');
    valid.then_some(name)
}

/// The regions of an example: the name, the index of the first line, and the index after the
/// last line. A region does not hold another region, and a name occurs once.
fn regions<'a>(
    lines: &[&'a str],
    language: &Language,
) -> Result<Vec<(&'a str, usize, usize)>, String> {
    let mut out: Vec<(&str, usize, usize)> = Vec::new();
    let mut open: Option<(&str, usize)> = None;
    for (i, line) in lines.iter().enumerate() {
        if let Some(name) = marker(line, language.begin) {
            if let Some((outer, _)) = open {
                return Err(format!(
                    "starts the region `{name}` on line {} inside the region `{outer}`",
                    i + 1
                ));
            }
            if out.iter().any(|(other, _, _)| *other == name) {
                return Err(format!("has the region `{name}` more than one time"));
            }
            open = Some((name, i + 1));
        } else if let Some(name) = marker(line, language.end) {
            match open.take() {
                Some((started, from)) if started == name => out.push((name, from, i)),
                _ => {
                    return Err(format!(
                        "ends the region `{name}` on line {} without its start",
                        i + 1
                    ));
                }
            }
        }
    }
    match open {
        Some((name, _)) => Err(format!("does not end the region `{name}`")),
        None => Ok(out),
    }
}

/// The lines of the example `text` of the language `language` that a block shows: the lines of
/// the region `region`, or the whole file without its marker lines.
fn shown<'a>(
    text: &'a str,
    region: Option<&str>,
    language: &Language,
) -> Result<Vec<&'a str>, String> {
    let lines: Vec<&str> = text.lines().collect();
    let regions = regions(&lines, language)?;
    match region {
        None => Ok(lines
            .iter()
            .copied()
            .filter(|l| marker(l, language.begin).is_none() && marker(l, language.end).is_none())
            .collect()),
        Some(name) => regions
            .iter()
            .find(|(other, _, _)| *other == name)
            .map(|&(_, from, to)| lines[from..to].to_vec())
            .ok_or_else(|| format!("has no region `{name}`")),
    }
}

/// The problems of the chapter `text`. `example` gives the text of the file of
/// `tests/source/book/` with a given relative path, or `None` if git does not track it. `used`
/// gets the path of each file that a block names.
fn problems(
    text: &str,
    example: &dyn Fn(&str) -> Result<Option<String>>,
    used: &mut BTreeSet<String>,
) -> Result<Vec<Problem>> {
    let (blocks, mut out) = scan(text);
    for block in blocks {
        let (path, region) = match block.reference.split_once('#') {
            Some((path, region)) => (path, Some(region)),
            None => (block.reference, None),
        };
        let Some(file) = example(path)? else {
            out.push((
                block.line,
                format!("`{EXAMPLES}/{path}` is not a tracked file"),
            ));
            continue;
        };
        used.insert(path.to_owned());
        let want = match shown(&file, region, block.language) {
            Ok(want) => want,
            Err(reason) => {
                out.push((block.line, format!("`{EXAMPLES}/{path}` {reason}")));
                continue;
            }
        };
        if want == block.body {
            continue;
        }
        let at = want
            .iter()
            .zip(&block.body)
            .position(|(w, b)| w != b)
            .unwrap_or(want.len().min(block.body.len()));
        let side = |lines: &[&str]| {
            lines
                .get(at)
                .map_or_else(|| "no line".to_owned(), |l| format!("`{l}`"))
        };
        out.push((
            block.line + 1 + at,
            format!(
                "the block differs from `{EXAMPLES}/{}`: the block has {}, and the file has {}",
                block.reference,
                side(&block.body),
                side(&want)
            ),
        ));
    }
    out.sort();
    Ok(out)
}

pub fn check(repo: &Repo) -> Result<Vec<Violation>> {
    let example = |path: &str| {
        let path = Path::new(EXAMPLES).join(path);
        if repo.files.iter().any(|f| f.path == path && !f.is_symlink) {
            repo.read(&path).map(Some)
        } else {
            Ok(None)
        }
    };
    let violation = |path: &Path, line, message| Violation {
        path: path.to_path_buf(),
        line,
        rule: RULE,
        severity: Severity::Error,
        message,
    };
    let mut out = Vec::new();
    let mut used = BTreeSet::new();
    for file in &repo.files {
        let chapter = file.path.starts_with(BOOK)
            && file.path.extension() == Some("md".as_ref())
            && !file.is_symlink;
        if !chapter {
            continue;
        }
        for (line, message) in problems(&repo.read(&file.path)?, &example, &mut used)? {
            out.push(violation(&file.path, Some(line), message));
        }
    }
    // An example that no chapter shows is a test of nothing in the book.
    for file in &repo.files {
        let shown = file
            .path
            .strip_prefix(EXAMPLES)
            .is_ok_and(|rest| used.contains(&*rest.to_string_lossy()));
        if file.path.starts_with(EXAMPLES) && file.path.extension() == Some("si".as_ref()) && !shown
        {
            out.push(violation(
                &file.path,
                None,
                format!(
                    "no `si` block of `{BOOK}/` shows this file; show it in a chapter, or remove it"
                ),
            ));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::TrackedFile;

    /// The language of Silicon.
    const SI: &Language = &LANGUAGES[0];
    const BEGIN: &str = SI.begin;
    const END: &str = SI.end;

    const FILE: &str = "// A counter.\n// TOP C()\n// BEGIN module\nmodule C() {\n    reg r: Bool = false;\n}\n// END module\n// BEGIN steps\n// STEP in=() out=()\n// END steps\n";

    /// The problems of `chapter` when `a.si` holds `FILE` and no other file exists.
    fn found(chapter: &str) -> Vec<(usize, String)> {
        problems(
            chapter,
            &|path| Ok((path == "a.si").then(|| FILE.to_owned())),
            &mut BTreeSet::new(),
        )
        .unwrap()
    }

    /// The one problem of `chapter`: its line, and a check that its message holds `part`.
    fn one(chapter: &str, part: &str) -> usize {
        let got = found(chapter);
        assert_eq!(got.len(), 1, "{got:?}");
        assert!(got[0].1.contains(part), "{}", got[0].1);
        got[0].0
    }

    #[test]
    fn a_block_equal_to_its_region_passes() {
        let chapter = "# T\n\n```si a.si#module\nmodule C() {\n    reg r: Bool = false;\n}\n```\n";
        assert_eq!(found(chapter), []);
        assert_eq!(found("```si a.si#steps\n// STEP in=() out=()\n```\n"), []);
    }

    #[test]
    fn a_block_equal_to_its_file_without_the_markers_passes() {
        let chapter = "```si a.si\n// A counter.\n// TOP C()\nmodule C() {\n    reg r: Bool = false;\n}\n// STEP in=() out=()\n```\n";
        assert_eq!(found(chapter), []);
    }

    #[test]
    fn a_block_keeps_the_indent_of_its_lines() {
        let chapter = "```si a.si#module\nmodule C() {\nreg r: Bool = false;\n}\n```\n";
        assert_eq!(one(chapter, "the block differs"), 3);
    }

    #[test]
    fn a_block_with_no_file_fails() {
        assert_eq!(
            one("text\n\n```si\nmodule C() {}\n```\n", "names no file"),
            3
        );
    }

    #[test]
    fn a_block_with_a_missing_file_fails() {
        let got = found("```si b.si\nmodule C() {}\n```\n");
        assert_eq!(
            got,
            [(
                1,
                "`tests/source/book/b.si` is not a tracked file".to_owned()
            )]
        );
    }

    #[test]
    fn a_block_with_a_missing_region_fails() {
        one(
            "```si a.si#none\nmodule C() {}\n```\n",
            "has no region `none`",
        );
    }

    #[test]
    fn a_block_that_differs_fails_at_its_first_different_line() {
        let chapter = "\n```si a.si#module\nmodule C() {\n    reg r: Bool = true;\n}\n```\n";
        let got = found(chapter);
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].0, 4);
        assert!(
            got[0].1.contains("`    reg r: Bool = true;`"),
            "{}",
            got[0].1
        );
        assert!(
            got[0].1.contains("`    reg r: Bool = false;`"),
            "{}",
            got[0].1
        );
    }

    #[test]
    fn a_block_that_is_too_short_or_too_long_fails() {
        let short = "```si a.si#module\nmodule C() {\n    reg r: Bool = false;\n```\n";
        assert_eq!(one(short, "the block has no line"), 4);
        let long = "```si a.si#steps\n// STEP in=() out=()\n}\n```\n";
        one(long, "the file has no line");
    }

    #[test]
    fn a_tilde_fence_fails() {
        let got = found("~~~si a.si\nmodule X() {}\n~~~\n");
        assert_eq!(got.iter().map(|p| p.0).collect::<Vec<_>>(), [1, 3]);
        assert!(got.iter().all(|p| p.1.contains("tilde fence")), "{got:?}");
        // A tilde block must not hide a later block of backticks.
        let hidden = "~~~text\n\n```si a.si#steps\n// STEP wrong\n```\n";
        let got = found(hidden);
        assert_eq!(got.len(), 2, "{got:?}");
        assert!(got[0].1.contains("tilde fence"));
        assert!(got[1].1.contains("the block differs"));
    }

    #[test]
    fn a_fence_that_is_open_at_the_end_fails() {
        let chapter = "text\n\n```si a.si#steps\n// STEP in=() out=()\n";
        assert_eq!(one(chapter, "no closing fence"), 3);
        assert_eq!(one("```text\nx\n", "no closing fence"), 1);
    }

    #[test]
    fn a_tab_after_the_language_still_gives_a_checked_block() {
        assert_eq!(found("```si\ta.si#steps\n// STEP in=() out=()\n```\n"), []);
        one(
            "```si\ta.si#steps\n// STEP wrong\n```\n",
            "the block differs",
        );
    }

    #[test]
    fn another_form_of_the_language_si_fails() {
        for info in ["si,ignore a.si", "si{.x} a.si", "si:a.si"] {
            let chapter = format!("```{info}\nmodule X() {{}}\n```\n");
            assert_eq!(one(&chapter, "is not supported"), 1, "{info}");
        }
        one(
            "```si a.si extra\nmodule X() {}\n```\n",
            "one word after `si`",
        );
    }

    /// A Lean module of an example, with one region.
    const LEAN: &str = "-- A contract.\n-- BEGIN spec\ndef C : Nat :=\n  4\n-- END spec\n";

    /// The problems of `chapter` when `a.lean` holds `LEAN` and no other file exists.
    fn found_lean(chapter: &str) -> Vec<(usize, String)> {
        problems(
            chapter,
            &|path| Ok((path == "a.lean").then(|| LEAN.to_owned())),
            &mut BTreeSet::new(),
        )
        .unwrap()
    }

    #[test]
    fn a_lean_block_equals_its_region_or_its_file() {
        assert_eq!(
            found_lean("```lean a.lean#spec\ndef C : Nat :=\n  4\n```\n"),
            []
        );
        assert_eq!(
            found_lean("```lean a.lean\n-- A contract.\ndef C : Nat :=\n  4\n```\n"),
            []
        );
        let got = found_lean("```lean a.lean#spec\ndef C : Nat :=\n  5\n```\n");
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].0, 3);
        assert!(got[0].1.contains("the block differs"), "{}", got[0].1);
    }

    #[test]
    fn a_lean_block_has_the_one_form_of_a_checked_block() {
        let none = found_lean("```lean\ndef C : Nat := 4\n```\n");
        assert!(
            none[0].1.contains("a `lean` block names no file"),
            "{none:?}"
        );
        let other = found_lean("```lean,ignore a.lean\ndef C : Nat := 4\n```\n");
        assert!(
            other[0].1.contains("write `lean`, then a space"),
            "{other:?}"
        );
        // A renderer colors a block of the language `lean4` as Lean, so the rule rejects it.
        let alias = found_lean("```lean4\ndef C : Nat := 4\n```\n");
        assert_eq!(alias.len(), 1, "{alias:?}");
        assert!(alias[0].1.contains("is not supported"), "{alias:?}");
    }

    #[test]
    fn a_word_that_looks_like_a_checked_language_fails() {
        for info in [
            "lean3",
            "Lean",
            "LEAN a.lean",
            "{.lean}",
            ".lean",
            "lean:a",
            "SI a.si",
            "{.si}",
            "silicon",
        ] {
            let chapter = format!("```{info}\ndef C : Nat := 5\n```\n");
            let got = found_lean(&chapter);
            assert_eq!(got.len(), 1, "{info}: {got:?}");
            assert!(got[0].1.contains("is not supported"), "{info}: {got:?}");
        }
        // Another language that starts with the letters of a checked one stays.
        for info in ["sil", "sh", "simple", "leanprover", "text", "systemverilog"] {
            assert_eq!(found_lean(&format!("```{info}\nx\n```\n")), [], "{info}");
        }
    }

    #[test]
    fn a_marker_line_has_the_comment_of_its_language() {
        // A marker line of Silicon is a usual line of a Lean file.
        let text = "// BEGIN a\n-- BEGIN b\nx\n-- END b\n// END a\n";
        let lean = &LANGUAGES[1];
        assert_eq!(shown(text, Some("b"), lean).unwrap(), ["x"]);
        assert_eq!(
            shown(text, None, lean).unwrap(),
            ["// BEGIN a", "x", "// END a"]
        );
        assert!(shown(text, Some("a"), lean).is_err());
    }

    #[test]
    fn a_fence_after_a_quote_mark_or_an_indent_fails() {
        for chapter in [
            "> ```si a.si\n> module X() {}\n> ```\n",
            "- Item:\n\n  ```si a.si#steps\n  // STEP in=() out=()\n  ```\n",
            "\t```text\n\t```\n",
        ] {
            let got = found(chapter);
            assert!(!got.is_empty(), "{chapter}");
            assert!(
                got.iter().all(|p| p.1.contains("starts its line")),
                "{got:?}"
            );
        }
        // A renderer closes a block at an indented fence, so the rule cannot read on in the block.
        let closing = "```si a.si#steps\n// STEP in=() out=()\n  ```\n";
        assert_eq!(one(closing, "starts its line"), 3);
    }

    #[test]
    fn other_languages_are_not_compared_and_a_longer_fence_holds_a_fence() {
        let chapter = "```text\n```si\n```\n\n````md\n```si\nx\n```\n````\n\n```sil\n(design X)\n```\n\n```sh\nsilicon\n```\n";
        assert_eq!(scan(chapter), (Vec::new(), Vec::new()));
    }

    #[test]
    fn a_marker_line_has_one_name_and_no_other_text() {
        assert_eq!(marker("  // BEGIN a-1_b", BEGIN), Some("a-1_b"));
        assert_eq!(marker("// END a", END), Some("a"));
        for line in [
            "// BEGIN",
            "// BEGIN a b",
            "// BEGIN of the list.",
            "// BEGINa",
            "x // BEGIN a",
        ] {
            assert_eq!(marker(line, BEGIN), None, "{line}");
        }
        // Such a comment is a usual line: the whole file and a region both show it.
        let text = "// BEGIN of the list.\n// BEGIN a\n// END of the list.\n// END a\n";
        assert_eq!(
            shown(text, None, SI).unwrap(),
            ["// BEGIN of the list.", "// END of the list."]
        );
        assert_eq!(shown(text, Some("a"), SI).unwrap(), ["// END of the list."]);
    }

    #[test]
    fn a_file_with_malformed_regions_fails_for_each_block_of_it() {
        for (text, part) in [
            (
                "// BEGIN a\n// END a\n// BEGIN a\n// END a\n",
                "more than one time",
            ),
            ("// END a\n// BEGIN a\n", "without its start"),
            (
                "// BEGIN a\n// BEGIN b\n// END b\n// END a\n",
                "inside the region `a`",
            ),
            (
                "// BEGIN a\n// BEGIN b\n// END a\n// END b\n",
                "inside the region `a`",
            ),
            ("// BEGIN a\nx\n", "does not end the region `a`"),
        ] {
            for region in [None, Some("a")] {
                let error = shown(text, region, SI).unwrap_err();
                assert!(error.contains(part), "{error}");
            }
        }
    }

    #[test]
    fn the_check_reads_tracked_chapters_and_fails_on_an_example_that_no_block_shows() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        std::fs::create_dir_all(dir.join("doc/book")).unwrap();
        std::fs::create_dir_all(dir.join("tests/source/book/ch01")).unwrap();
        let write = |p: &str, t: &str| std::fs::write(dir.join(p), t).unwrap();
        write(
            "doc/book/01.md",
            "```si ch01/a.si#steps\n// STEP in=() out=()\n```\n\n```si b.si\n```\n",
        );
        write("doc/other.md", "```si\n```\n");
        write("tests/source/book/ch01/a.si", FILE);
        write("tests/source/book/b.si", "");
        write("tests/source/book/unused.si", FILE);
        let file = |p: &str| TrackedFile {
            path: p.into(),
            is_symlink: false,
            is_executable: false,
        };
        let repo = Repo::from_parts(
            dir.to_path_buf(),
            vec![
                file("doc/book/01.md"),
                file("doc/other.md"),
                file("tests/source/book/ch01/a.si"),
                file("tests/source/book/unused.si"),
                file("tests/source/book/README.md"),
            ],
        );
        let got: Vec<String> = check(&repo)
            .unwrap()
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(
            got,
            [
                "doc/book/01.md:5: [book-examples] `tests/source/book/b.si` is not a tracked file",
                "tests/source/book/unused.si: [book-examples] no `si` block of `doc/book/` shows this file; show it in a chapter, or remove it",
            ]
        );
    }
}
