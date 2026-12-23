// SPDX-License-Identifier: Apache-2.0
//! The rule `doc-sentence-lines`: a document of `DOCUMENTS` has one sentence on each source line
//! of its prose.
//!
//! A diff then shows a changed word as one changed sentence, not as a full paragraph. The
//! formatter keeps the line breaks of a paragraph, but it does not choose their places, so this
//! rule does.
//!
//! Prose is each line outside a fenced code block that is not a table row, a heading, or HTML.
//! The rule reads a line after the marker of its list item. A line fails in two cases:
//!
//! - A sentence ends in the middle of the line: `.`, `?`, or `!`, then a space, then the start
//!   of a sentence. Text in a code span, in quotes, in parentheses, and in the brackets of a
//!   link does not count.
//! - The line does not end with `.`, `?`, `!`, or `:`, so a sentence continues on the next
//!   line. `ALLOWED_ITEMS` gives the list items that can end in another way.

use std::path::Path;
use std::sync::LazyLock;

use anyhow::Result;
use regex::Regex;

use crate::repo::Repo;
use crate::violation::{Severity, Violation};

const RULE: &str = "doc-sentence-lines";

/// The documents with one sentence on each source line.
const DOCUMENTS: &[&str] = &[
    "doc/design/2026-10-08-core-ir.md",
    "doc/design/2026-10-09-frontend.md",
    "doc/design/2026-12-19-contracts.md",
    "doc/design/2026-12-22-frontend-cost.md",
    "doc/design/2026-12-23-frontend-history.md",
];

/// The list items that need no sentence end, as patterns of the text after the marker: a
/// metadata item, and an item of a list that separates its items with `;`.
const ALLOWED_ITEMS: &[&str] = &[r"^(Status|Date): ", r";$"];

/// The character that stands for masked text. No document holds it.
const MASK: char = '\u{1}';

const MIDDLE: &str =
    "a sentence ends in the middle of the line; start a new line after each sentence";
const END: &str =
    "the line does not end with `.`, `?`, `!`, or `:`; write each sentence on one line";

static ALLOWED: LazyLock<Vec<Regex>> = LazyLock::new(|| {
    ALLOWED_ITEMS
        .iter()
        .map(|p| Regex::new(p).unwrap_or_else(|e| unreachable!("{e}")))
        .collect()
});

/// The end of a sentence, then a space, then the start of the next sentence: a capital letter,
/// a digit, a code span, or the start of a quote, of a bracket, or of an emphasis.
static SENTENCE_END: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new("[.?!][)\"”*_]* [A-Z0-9\"“(\\[*_\u{1}]").unwrap_or_else(|e| unreachable!("{e}"))
});

/// The marker of a list item at the start of a line.
static MARKER: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^(- |\d+\. )").unwrap_or_else(|e| unreachable!("{e}")));

/// Masks each code span of `chars`: a backtick run, the text, and the next run of that length.
fn mask_code(chars: &mut [char]) {
    let run = |chars: &[char], at: usize| chars[at..].iter().take_while(|c| **c == '`').count();
    let mut i = 0;
    while i < chars.len() {
        match chars[i] {
            '\\' => i += 2,
            '`' => {
                let width = run(chars, i);
                let mut scan = i + width;
                let mut close = None;
                while scan < chars.len() && close.is_none() {
                    let found = run(chars, scan);
                    if found == width {
                        close = Some(scan + width);
                    }
                    scan += found.max(1);
                }
                match close {
                    Some(end) => {
                        chars[i..end].fill(MASK);
                        i = end;
                    }
                    None => i += width,
                }
            }
            _ => i += 1,
        }
    }
}

/// Masks the text between each `open` and the `close` that pairs with it. The two marks stay,
/// and so does a sentence end before `close`: the pair can end a sentence, as in `(See 5.)`.
fn mask_pairs(chars: &mut [char], open: char, close: char) {
    let mut stack = Vec::new();
    for i in 0..chars.len() {
        if chars[i] == close
            && let Some(start) = stack.pop()
        {
            let end = i - usize::from(matches!(chars[i - 1], '.' | '?' | '!'));
            chars[start + 1..end].fill(MASK);
        } else if chars[i] == open {
            stack.push(i);
        }
    }
}

/// The line with each code span, each quote, each pair of parentheses, and each pair of
/// brackets masked. A link is a pair of brackets and a pair of parentheses.
fn masked(line: &str) -> String {
    let mut chars: Vec<char> = line.chars().collect();
    mask_code(&mut chars);
    for (open, close) in [('[', ']'), ('(', ')'), ('"', '"'), ('“', '”')] {
        mask_pairs(&mut chars, open, close);
    }
    chars.into_iter().collect()
}

/// The problem of one prose line, without its list marker. `item` tells that the line starts a
/// list item.
fn problem(text: &str, item: bool) -> Option<&'static str> {
    let mask = masked(text);
    if SENTENCE_END.is_match(&mask) {
        return Some(MIDDLE);
    }
    if item && ALLOWED.iter().any(|allowed| allowed.is_match(text)) {
        return None;
    }
    let end = mask.trim_end_matches([')', '"', '”', '*', '_']);
    (!end.ends_with(['.', '?', '!', ':'])).then_some(END)
}

/// The problems of the Markdown text `text`, each with its line from 1.
pub fn problems(text: &str) -> Vec<(usize, &'static str)> {
    let mut out = Vec::new();
    let mut in_fence = false;
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.starts_with("```") {
            in_fence = !in_fence;
            continue;
        }
        if in_fence || line.is_empty() || line.starts_with(['#', '|', '<']) {
            continue;
        }
        let body = MARKER.replace(line, "");
        if let Some(message) = problem(&body, body.len() != line.len()) {
            out.push((i + 1, message));
        }
    }
    out
}

pub fn check(repo: &Repo) -> Result<Vec<Violation>> {
    let mut out = Vec::new();
    for path in DOCUMENTS {
        let text = repo.read(Path::new(path))?;
        out.extend(
            problems(&text)
                .into_iter()
                .map(|(line, message)| Violation {
                    path: path.into(),
                    line: Some(line),
                    rule: RULE,
                    severity: Severity::Error,
                    message: message.to_owned(),
                }),
        );
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn passes(line: &str) -> bool {
        problems(line).is_empty()
    }

    fn fails_with(line: &str, message: &str) -> bool {
        problems(line) == [(1, message)]
    }

    #[test]
    fn one_sentence_on_a_line_passes() {
        assert!(passes("The loader reads only the root file."));
        assert!(passes(
            "Is the key static?\nThe rule says so!\nThese are the cases:"
        ));
        assert!(passes(
            "- The item has a rule.\n  Its second sentence is here.\n12. A step."
        ));
    }

    #[test]
    fn a_sentence_end_in_the_middle_fails() {
        for line in [
            "The loader reads the map. Elaboration reads no other file.",
            "Is the key static? The rule says so.",
            "- The item has a rule. Its second sentence is here.",
            "**The edge gate.** A register has an edge.",
            "The charge is 1. 2 nodes get it.",
            "The name is `a`. `b` is the type.",
            "The text is \"No field.\" The row has it.",
            "See the table (section 5.4.) The rows are there.",
        ] {
            assert!(fails_with(line, MIDDLE), "{line}");
        }
    }

    #[test]
    fn a_period_that_ends_no_sentence_passes() {
        for line in [
            "The field `a.b` and the call `x.len()` have the range `0..N`.",
            "The field a.b and the call x.len() have the range 0..N.",
            "The rule of section 7. applies, as v0.1. of the spec says.",
            "The rule is in section 7.",
            "The format is v0.1.",
            "The number 3.5 is no integer.",
        ] {
            assert!(passes(line), "{line}");
        }
    }

    #[test]
    fn masked_text_holds_no_sentence_end() {
        for line in [
            "The span `a. B` is code.",
            "The span `` a ` b. C `` has two backticks.",
            "The text \"No field. The row\" is a message.",
            "The text “No field. The row” is a message.",
            "The note (see section 7. The rule is there) is short.",
            "[The trust document. A link](../trust.md) records this.",
        ] {
            assert!(passes(line), "{line}");
        }
    }

    #[test]
    fn a_line_without_a_sentence_end_fails() {
        for line in [
            "The loader reads only the root file",
            "The loader reads only the root file,",
            "The loader reads the root file and `a.b`",
            "The list has these items;",
            "- An item with no end",
            "Status: accepted",
        ] {
            assert!(fails_with(line, END), "{line}");
        }
    }

    #[test]
    fn a_closing_mark_after_the_sentence_end_passes() {
        for line in [
            "(The rows are there.)",
            "The text is \"No field.\"",
            "**The edge gate.**",
            "- **Types.**",
            "The name is `a`.",
        ] {
            assert!(passes(line), "{line}");
        }
    }

    #[test]
    fn the_allowed_items_pass() {
        assert!(passes("- Status: accepted\n- Date: 2026-10-09"));
        assert!(passes("- a type: `a::E`;\n- a value: `a::x`."));
        assert!(fails_with("- State: accepted", END));
        assert!(fails_with("- Status: accepted. Date: none", MIDDLE));
    }

    #[test]
    fn code_tables_headings_and_html_are_no_prose() {
        let text = "## 4. Pipeline of the core. Second part\n\n```text\nno. End here\n```\n\n\
                    | Code | Case. Next |\n| -- | -- |\n| `S001` | A row. No end |\n\n\
                    <!-- vale off. Now -->\n";
        assert_eq!(problems(text), []);
        assert_eq!(problems("```\ncode\n```\nOne. Two.\n"), [(4, MIDDLE)]);
    }
}
