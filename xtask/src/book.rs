// SPDX-License-Identifier: Apache-2.0
//! The rule `book-examples`: each `si` code block of the book equals a tested file.
//!
//! The source runner of `testkit` runs each file of `tests/source/book/` in both front ends. A
//! code block that equals its file thus cannot show code that the front ends do not accept, or
//! an error that they do not report.

use std::path::Path;

use anyhow::Result;

use crate::repo::Repo;
use crate::violation::{Severity, Violation};

const RULE: &str = "book-examples";
/// The directory of the chapters.
const BOOK: &str = "doc/book";
/// The directory of the examples. A reference of a block is relative to it.
const EXAMPLES: &str = "tests/source/book";
/// The language of a checked block.
const LANGUAGE: &str = "si";
const BEGIN: &str = "// BEGIN ";
const END: &str = "// END ";

/// A `si` code block: the 1-based line of its opening fence, the text after the language in its
/// info string, and its lines.
#[derive(Debug, PartialEq, Eq)]
struct Block<'a> {
    line: usize,
    reference: &'a str,
    body: Vec<&'a str>,
}

/// The number of backticks of a fence line and its info string, or `None` for another line.
fn fence(line: &str) -> Option<(usize, &str)> {
    let rest = line.trim_start();
    let ticks = rest.len() - rest.trim_start_matches('`').len();
    (ticks >= 3).then(|| (ticks, rest[ticks..].trim()))
}

/// The number of spaces at the start of `line`.
fn spaces(line: &str) -> usize {
    line.len() - line.trim_start_matches(' ').len()
}

/// The `si` code blocks of the Markdown text `text`. A block in a list item loses the indent of
/// its fence.
fn blocks(text: &str) -> Vec<Block<'_>> {
    let mut out = Vec::new();
    // The open fence: its backticks, its indent, and its block if the language is `si`.
    let mut open: Option<(usize, usize, Option<Block>)> = None;
    for (i, line) in text.lines().enumerate() {
        let fenced = fence(line);
        let closes = matches!(
            (&open, fenced),
            (Some((ticks, _, _)), Some((closing, ""))) if closing >= *ticks
        );
        if closes {
            out.extend(open.take().and_then(|(_, _, block)| block));
            continue;
        }
        match &mut open {
            Some((_, indent, Some(block))) => {
                let cut = spaces(line);
                block.body.push(&line[cut.min(*indent)..]);
            }
            Some(_) => {}
            None => {
                if let Some((ticks, info)) = fenced {
                    let (language, reference) = info.split_once(' ').unwrap_or((info, ""));
                    let block = (language == LANGUAGE).then(|| Block {
                        line: i + 1,
                        reference: reference.trim(),
                        body: Vec::new(),
                    });
                    open = Some((ticks, spaces(line), block));
                }
            }
        }
    }
    out
}

/// True for a line that starts or ends a region.
fn is_marker(line: &str) -> bool {
    let line = line.trim();
    line.starts_with(BEGIN) || line.starts_with(END)
}

/// The lines of the example `text` that a block shows: the whole file, or the lines between
/// `// BEGIN name` and `// END name` for the region `name`. The marker lines of each region are
/// not part of the result, so regions can nest.
fn shown<'a>(text: &'a str, region: Option<&str>) -> Result<Vec<&'a str>, String> {
    let lines: Vec<&str> = text.lines().collect();
    let (from, to) = match region {
        None => (0, lines.len()),
        Some(name) => {
            let position = |marker: String| {
                let mut found = (0..lines.len()).filter(|&i| lines[i].trim() == marker);
                match (found.next(), found.next()) {
                    (Some(at), None) => Ok(at),
                    (None, _) => Err(format!("has no line `{marker}`")),
                    _ => Err(format!("has more than one line `{marker}`")),
                }
            };
            let begin = position(format!("{BEGIN}{name}"))?;
            let end = position(format!("{END}{name}"))?;
            if end < begin {
                return Err(format!("ends the region `{name}` before its start"));
            }
            (begin + 1, end)
        }
    };
    Ok(lines[from..to]
        .iter()
        .copied()
        .filter(|l| !is_marker(l))
        .collect())
}

/// The problems of the chapter `text`, each with its 1-based line. `example` gives the text of
/// the file of `tests/source/book/` with a given relative path, or `None` if git does not track
/// it.
fn problems(
    text: &str,
    example: &dyn Fn(&str) -> Result<Option<String>>,
) -> Result<Vec<(usize, String)>> {
    let mut out = Vec::new();
    for block in blocks(text) {
        if block.reference.is_empty() {
            out.push((
                block.line,
                format!(
                    "a `{LANGUAGE}` block names no file; write the fence as ```{LANGUAGE} FILE or ```{LANGUAGE} FILE#REGION, with a file of `{EXAMPLES}/`"
                ),
            ));
            continue;
        }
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
        let want = match shown(&file, region) {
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
    let mut out = Vec::new();
    for file in &repo.files {
        let chapter = file.path.starts_with(BOOK)
            && file.path.extension() == Some("md".as_ref())
            && !file.is_symlink;
        if !chapter {
            continue;
        }
        for (line, message) in problems(&repo.read(&file.path)?, &example)? {
            out.push(Violation {
                path: file.path.clone(),
                line: Some(line),
                rule: RULE,
                severity: Severity::Error,
                message,
            });
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::TrackedFile;

    const FILE: &str = "// A counter.\n// TOP C()\n// BEGIN module\nmodule C() {\n    // BEGIN body\n    reg r: Bool = false;\n    // END body\n}\n// END module\n// STEP in=() out=()\n";

    /// The problems of `chapter` when `a.si` holds `FILE` and no other file exists.
    fn found(chapter: &str) -> Vec<(usize, String)> {
        problems(chapter, &|path| {
            Ok((path == "a.si").then(|| FILE.to_owned()))
        })
        .unwrap()
    }

    #[test]
    fn a_block_equal_to_its_region_passes() {
        let chapter = "# T\n\n```si a.si#module\nmodule C() {\n    reg r: Bool = false;\n}\n```\n";
        assert_eq!(found(chapter), []);
    }

    #[test]
    fn a_block_equal_to_its_file_without_the_markers_passes() {
        let chapter = "```si a.si\n// A counter.\n// TOP C()\nmodule C() {\n    reg r: Bool = false;\n}\n// STEP in=() out=()\n```\n";
        assert_eq!(found(chapter), []);
    }

    #[test]
    fn a_nested_region_keeps_its_indent() {
        assert_eq!(
            found("```si a.si#body\n    reg r: Bool = false;\n```\n"),
            []
        );
        assert_eq!(
            found("```si a.si#body\nreg r: Bool = false;\n```\n").len(),
            1
        );
    }

    #[test]
    fn a_block_with_no_file_fails() {
        let got = found("text\n\n```si\nmodule C() {}\n```\n");
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].0, 3);
        assert!(got[0].1.contains("names no file"), "{}", got[0].1);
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
        let got = found("```si a.si#none\nmodule C() {}\n```\n");
        assert_eq!(got.len(), 1);
        assert!(
            got[0].1.contains("has no line `// BEGIN none`"),
            "{}",
            got[0].1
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
        let short = found("```si a.si#module\nmodule C() {\n    reg r: Bool = false;\n```\n");
        assert_eq!(short.len(), 1);
        assert_eq!(short[0].0, 4);
        assert!(
            short[0].1.contains("the block has no line"),
            "{}",
            short[0].1
        );
        let long = found("```si a.si#body\n    reg r: Bool = false;\n}\n```\n");
        assert_eq!(long.len(), 1);
        assert!(long[0].1.contains("the file has no line"), "{}", long[0].1);
    }

    #[test]
    fn a_region_with_two_starts_or_a_wrong_order_fails() {
        let twice = "// BEGIN a\n// BEGIN a\n// END a\n";
        assert!(
            shown(twice, Some("a"))
                .unwrap_err()
                .contains("more than one")
        );
        let order = "// END a\n// BEGIN a\n";
        assert!(
            shown(order, Some("a"))
                .unwrap_err()
                .contains("before its start")
        );
    }

    #[test]
    fn only_si_blocks_count_and_a_longer_fence_holds_a_fence() {
        let chapter = "```text\n```si\n```\n\n````md\n```si\nx\n```\n````\n\n```sh\nsilicon\n```\n";
        assert_eq!(blocks(chapter), []);
        assert_eq!(found(chapter), []);
    }

    #[test]
    fn a_block_in_a_list_loses_the_indent_of_its_fence() {
        let chapter = "- Item:\n\n  ```si a.si#body\n      reg r: Bool = false;\n  ```\n";
        assert_eq!(found(chapter), []);
    }

    #[test]
    fn the_check_reads_only_tracked_chapters_and_tracked_examples() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        std::fs::create_dir_all(dir.join("doc/book")).unwrap();
        std::fs::create_dir_all(dir.join("tests/source/book")).unwrap();
        let write = |p: &str, t: &str| std::fs::write(dir.join(p), t).unwrap();
        write(
            "doc/book/01.md",
            "```si a.si#body\n    reg r: Bool = false;\n```\n\n```si b.si\n```\n",
        );
        write("doc/other.md", "```si\n```\n");
        write("tests/source/book/a.si", FILE);
        write("tests/source/book/b.si", "");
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
                file("tests/source/book/a.si"),
            ],
        );
        let got = check(&repo).unwrap();
        assert_eq!(got.len(), 1);
        assert_eq!(
            got[0].to_string(),
            "doc/book/01.md:5: [book-examples] `tests/source/book/b.si` is not a tracked file"
        );
    }
}
