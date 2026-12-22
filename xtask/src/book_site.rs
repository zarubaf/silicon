// SPDX-License-Identifier: Apache-2.0
//! The site of the book: `cargo xtask book` renders `doc/book/` with Zensical.
//!
//! Zensical cannot build the site from `doc/book/` as it is:
//!
//! - It reads the word after the language of a fence as an option. A fence `si FILE` is not a
//!   code block to it, and the rest of the page breaks.
//! - It has no colors for Silicon.
//! - A link to a Markdown file outside its directory of pages is a broken link, and strict mode
//!   fails. A link to another file outside that directory has no target in the site.
//! - Its directory of pages and its output directory must be below its configuration file.
//!
//! Thus the command writes a copy of the book to `out/book/` and builds the site from the copy.
//! The copy differs from the book in two points. The opening fence of a `si` block names a near
//! lexer and gives the file as the title. The opening fence of a `lean` block names the lexer of
//! Lean 4 and gives the file as the title. A link that leaves the book goes to the repository.
//!
//! The configuration has no list of the chapters. Zensical makes the navigation from the files,
//! so the navigation holds each page.
//!
//! The command fails on each text that it cannot copy with a sure result: a fence that the rule
//! `book-examples` rejects, a link that leaves the book in another form than `](../PATH)` or
//! `](../PATH#HEADING)`, a fragment that names no heading of its Markdown file, and an image
//! outside the book. It also fails on a `mermaid` block, because the theme then loads a script
//! from another server. It changes no text in a code block or in a code span.
//!
//! Limit: a link to the repository shows the file of the branch `main`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;

use anyhow::{Context, Result};
use regex::Regex;

use crate::book::{self, BOOK, Problem};

/// The configuration of Zensical, in `doc/book/` and in the copy.
const CONFIG: &str = "zensical.toml";
/// The directory of the copy. Git ignores `out/`.
const STAGE: &str = "out/book";
/// The directory of the pages in the copy. The setting `docs_dir` of the configuration names it.
const PAGES: &str = "docs";
/// The address of a file of the repository, without its kind and its path.
const REPOSITORY: &str = "https://github.com/zarubaf/silicon";
const BRANCH: &str = "main";

/// How to write a link that starts with `../`.
const FORM: &str =
    "write a link that leaves the book as `[TEXT](../PATH)` or `[TEXT](../PATH#HEADING)`";

/// An inline link whose target starts with `../`: the text between its parentheses.
static LINK_UP: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"\]\(\s*(<?\.\./[^)]*)\)").unwrap_or_else(|e| unreachable!("{e}"))
});

/// The one form of a target that the command reads: a path, then an optional fragment.
static TARGET: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^(\.\./[^\s#<>]*)(?:#(\S*))?$").unwrap_or_else(|e| unreachable!("{e}"))
});

/// A link definition whose target starts with `../`.
static DEFINITION_UP: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^ {0,3}\[[^\]]+\]:\s*<?\.\./").unwrap_or_else(|e| unreachable!("{e}"))
});

/// What a path of the repository is. A Markdown file has its text, for the check of a fragment.
enum Target {
    Directory,
    File,
    Markdown(String),
}

/// The path of the repository that the link `target` names in a file of the directory `dir`.
/// `None` if the link leaves the repository.
fn resolve(dir: &Path, target: &str) -> Option<PathBuf> {
    let mut out = PathBuf::new();
    for part in dir.join(target).components() {
        match part {
            Component::Normal(name) => out.push(name),
            Component::CurDir => {}
            Component::ParentDir if out.pop() => {}
            _ => return None,
        }
    }
    Some(out)
}

/// The anchor that GitHub gives a heading with the text `heading`, before it numbers a second
/// equal anchor. `None` if the text can hold markup outside a code span: the function does not
/// read emphasis, links, HTML, escapes, and entities, so it gives no anchor for them.
fn slug(heading: &str) -> Option<String> {
    let mut out = String::new();
    let mut code = false;
    for c in heading.trim().chars() {
        match c {
            '`' => code = !code,
            ' ' | '-' => out.push('-'),
            '_' if code => out.push('_'),
            '*' | '_' | '[' | ']' | '<' | '>' | '\\' | '&' | '#' if !code => return None,
            c if c.is_alphanumeric() => out.extend(c.to_lowercase()),
            _ => {}
        }
    }
    (!code).then_some(out)
}

/// Checks that GitHub gives the anchor `fragment` to a heading of the Markdown text `text`. The
/// check reads a heading that starts its line with `#`. The error says why the check fails.
fn heading(text: &str, fragment: &str) -> Result<(), String> {
    let (fences, _) = book::fences(text);
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let mut unread = None;
    for (i, line) in text.lines().enumerate() {
        let at = i + 1;
        let title = line.trim_start_matches('#');
        let level = line.len() - title.len();
        let is_heading = (1..=6).contains(&level) && (title.is_empty() || title.starts_with(' '));
        if !is_heading || fences.iter().any(|f| lines(f).contains(&at)) {
            continue;
        }
        let Some(slug) = slug(title) else {
            unread.get_or_insert(at);
            continue;
        };
        let count = seen.entry(slug.clone()).or_insert(0);
        let anchor = if *count == 0 {
            slug
        } else {
            format!("{slug}-{count}")
        };
        *count += 1;
        if anchor == fragment {
            return Ok(());
        }
    }
    Err(match unread {
        Some(line) => format!(
            "no heading that the check can read has the anchor `#{fragment}`, and the check cannot read the heading on line {line} of the target; link to another heading, or write that heading as plain text"
        ),
        None => format!("the target has no heading with the anchor `#{fragment}`"),
    })
}

/// The lines of a code block, with its two fences.
fn lines(fence: &book::Fence) -> std::ops::RangeInclusive<usize> {
    fence.line..=fence.line + fence.body.len() + 1
}

/// The line `line` with a space for each byte in a code span. A byte offset in the result is
/// thus an offset in `line`, and a search in the result finds no text of a code span.
fn masked(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    while let Some(start) = rest.find('`') {
        let run = rest[start..].len() - rest[start..].trim_start_matches('`').len();
        let (head, after) = rest.split_at(start + run);
        out.push_str(head);
        // A code span ends at the next run of backticks with the same length.
        let mut from = 0;
        let mut close = None;
        while let Some(found) = after[from..].find('`') {
            let at = from + found;
            let width = after[at..].len() - after[at..].trim_start_matches('`').len();
            if width == run {
                close = Some(at);
                break;
            }
            from = at + width;
        }
        rest = match close {
            Some(at) => {
                out.extend(std::iter::repeat_n(' ', at));
                out.push_str(&after[at..at + run]);
                &after[at + run..]
            }
            None => after,
        };
    }
    out.push_str(rest);
    out
}

/// True if the `]` at the offset `close` of `masked` ends the text of an image.
fn is_image(masked: &str, close: usize) -> bool {
    let mut depth = 0_usize;
    for (i, c) in masked[..close].char_indices().rev() {
        match c {
            ']' => depth += 1,
            '[' if depth == 0 => return masked[..i].ends_with('!'),
            '[' => depth -= 1,
            _ => {}
        }
    }
    false
}

/// The address in the repository for the target `text` of a link in a file of the directory
/// `dir`. `Ok(None)` if the link stays in the book. The error says why the site cannot hold the
/// link. `image` is true if the link is an image.
fn address(
    text: &str,
    image: bool,
    dir: &Path,
    target: &dyn Fn(&Path) -> Option<Target>,
) -> Result<Option<String>, String> {
    let Some(parts) = TARGET.captures(text) else {
        return Err(format!(
            "the site does not support the form of the link `{text}`; {FORM}, without a title and without `<` and `>`"
        ));
    };
    let up = &parts[1];
    let fragment = parts.get(2).map(|m| m.as_str());
    let Some(path) = resolve(dir, up) else {
        return Err(format!("the link `{up}` leaves the repository"));
    };
    if path.starts_with(BOOK) {
        return Ok(None);
    }
    if image {
        return Err(format!(
            "the image `{up}` is outside the book, and the site cannot show it; put the image in `{BOOK}/`"
        ));
    }
    let view = match (target(&path), fragment) {
        (None, _) => return Err(format!("the link `{up}` names no file of the repository")),
        (Some(Target::Markdown(markdown)), Some(fragment)) => {
            heading(&markdown, fragment)
                .map_err(|reason| format!("the link `{text}`: {reason}"))?;
            "blob"
        }
        (Some(_), Some(_)) => {
            return Err(format!(
                "the link `{text}` has a fragment, but its target is not a Markdown file; remove the fragment"
            ));
        }
        (Some(Target::Directory), None) => "tree",
        (Some(_), None) => "blob",
    };
    let fragment = fragment.map(|f| format!("#{f}")).unwrap_or_default();
    Ok(Some(format!(
        "{REPOSITORY}/{view}/{BRANCH}/{}{fragment}",
        path.display()
    )))
}

/// The chapter `text` as Zensical can read it, and the problems that fail the build: a fence
/// that `book-examples` rejects, a `mermaid` block, and a link that the site cannot hold. `dir`
/// is the directory of the chapter in the repository. `target` tells what a path of the
/// repository is, or `None` if the path does not exist.
fn staged(
    text: &str,
    dir: &Path,
    target: &dyn Fn(&Path) -> Option<Target>,
) -> (String, Vec<Problem>) {
    let (fences, mut problems) = book::fences(text);
    // The theme loads Mermaid from another server when a page has a diagram.
    for fence in fences.iter().filter(|f| f.language.contains("mermaid")) {
        problems.push((
            fence.line,
            "a `mermaid` block makes the site load a script from another server; show the diagram in another form".to_owned(),
        ));
    }
    let mut out = String::with_capacity(text.len());
    for (i, line) in text.lines().enumerate() {
        let at = i + 1;
        match fences.iter().find(|f| lines(f).contains(&at)) {
            Some(fence) if fence.line == at => match fence.reference {
                Some((language, reference)) => {
                    let ticks = &line[..line.len() - line.trim_start_matches('`').len()];
                    let file = reference.split('#').next().unwrap_or_default();
                    out.extend([ticks, language.lexer, " title=\"", file, "\""]);
                }
                None => out.push_str(line),
            },
            Some(_) => out.push_str(line),
            None => {
                let mask = masked(line);
                if DEFINITION_UP.is_match(&mask) {
                    problems.push((
                        at,
                        format!("the site does not support a link definition that leaves the book; {FORM}"),
                    ));
                }
                let mut done = 0;
                for found in LINK_UP.captures_iter(&mask) {
                    let (Some(whole), Some(inner)) = (found.get(0), found.get(1)) else {
                        continue;
                    };
                    let image = is_image(&mask, whole.start());
                    match address(&line[inner.range()], image, dir, target) {
                        Ok(Some(address)) => {
                            out.push_str(&line[done..inner.start()]);
                            out.push_str(&address);
                            done = inner.end();
                        }
                        Ok(None) => {}
                        Err(message) => problems.push((at, message)),
                    }
                }
                out.push_str(&line[done..]);
            }
        }
        out.push('\n');
    }
    problems.sort_by_key(|(line, _)| *line);
    (out, problems)
}

/// The files below `dir`, relative to it. A missing directory has no files.
fn files(dir: &Path) -> Result<BTreeSet<PathBuf>> {
    let mut out = BTreeSet::new();
    let mut open = vec![PathBuf::new()];
    while let Some(relative) = open.pop() {
        let path = dir.join(&relative);
        if !path.exists() {
            continue;
        }
        for entry in
            std::fs::read_dir(&path).with_context(|| format!("reading {}", path.display()))?
        {
            let entry = entry?;
            let relative = relative.join(entry.file_name());
            if entry.path().is_dir() {
                open.push(relative);
            } else {
                out.insert(relative);
            }
        }
    }
    Ok(out)
}

/// Writes `bytes` to `path` if the file does not hold them. An unchanged file keeps its time, so
/// the preview server of Zensical does not build its page again.
fn write(path: &Path, bytes: &[u8]) -> Result<()> {
    if std::fs::read(path).is_ok_and(|old| old == bytes) {
        return Ok(());
    }
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir).with_context(|| format!("creating {}", dir.display()))?;
    }
    std::fs::write(path, bytes).with_context(|| format!("writing {}", path.display()))
}

/// Writes the copy of the book of the repository at `root`. Returns `false` if a chapter has a
/// problem. A file of the copy that the book does not hold any more goes away.
fn stage(root: &Path) -> Result<bool> {
    let book = root.join(BOOK);
    let pages = root.join(STAGE).join(PAGES);
    let target = |path: &Path| {
        let path = root.join(path);
        if path.is_dir() {
            Some(Target::Directory)
        } else if path.extension() == Some("md".as_ref()) {
            std::fs::read_to_string(&path).ok().map(Target::Markdown)
        } else {
            path.exists().then_some(Target::File)
        }
    };
    let mut passed = true;
    let mut kept = files(&book)?;
    // Zensical takes the configuration from above the pages.
    if kept.remove(Path::new(CONFIG)) {
        let source = book.join(CONFIG);
        let bytes =
            std::fs::read(&source).with_context(|| format!("reading {}", source.display()))?;
        write(&root.join(STAGE).join(CONFIG), &bytes)?;
    }
    for relative in &kept {
        let source = book.join(relative);
        if relative.extension() != Some("md".as_ref()) {
            let bytes =
                std::fs::read(&source).with_context(|| format!("reading {}", source.display()))?;
            write(&pages.join(relative), &bytes)?;
            continue;
        }
        let text = std::fs::read_to_string(&source)
            .with_context(|| format!("reading {}", source.display()))?;
        let chapter = Path::new(BOOK).join(relative);
        let dir = chapter.parent().unwrap_or(Path::new(BOOK));
        let (text, problems) = staged(&text, dir, &target);
        for (line, message) in problems {
            println!("{}:{line}: [book-site] {message}", chapter.display());
            passed = false;
        }
        write(&pages.join(relative), text.as_bytes())?;
    }
    for old in files(&pages)?.difference(&kept) {
        let old = pages.join(old);
        std::fs::remove_file(&old).with_context(|| format!("removing {}", old.display()))?;
    }
    Ok(passed)
}

/// Builds the site of the book in strict mode, or serves it for a preview if `serve` is true.
/// Returns `true` when each link has a target and Zensical passes.
pub fn run(root: &Path, serve: bool) -> Result<bool> {
    if !stage(root)? {
        return Ok(false);
    }
    // The preview server of Zensical has no strict mode.
    let mode: &[&str] = if serve {
        &["serve"]
    } else {
        &["build", "--strict"]
    };
    let status = Command::new("zensical")
        .args(mode)
        .arg("--config-file")
        .arg(root.join(STAGE).join(CONFIG))
        .status()
        .context("running zensical")?;
    Ok(status.success())
}

#[cfg(test)]
mod tests {
    use super::*;

    const TRUST: &str = "# Trust\n\n## Parts\n\n```sh\n# In a block\n```\n\n## The `silicon-check` commands: `run`, v0.1\n\n## Parts\n\n## A *new* part\n";

    /// The one problem of `chapter`: its line, and a check that its message holds `part`.
    fn one(chapter: &str, part: &str) -> usize {
        let (text, problems) = copy(chapter);
        assert_eq!(text, chapter);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].1.contains(part), "{}", problems[0].1);
        problems[0].0
    }

    /// The copy of `chapter` in `doc/book/`, when `doc/trust.md` and `tests/source/book/` exist.
    fn copy(chapter: &str) -> (String, Vec<Problem>) {
        staged(chapter, Path::new(BOOK), &|path| match path.to_str() {
            Some("doc/trust.md") => Some(Target::Markdown(TRUST.to_owned())),
            Some("tests/source/book") => Some(Target::Directory),
            Some("tests/source/book/a.si") => Some(Target::File),
            _ => None,
        })
    }

    #[test]
    fn a_si_fence_names_the_lexer_and_the_file() {
        let chapter = "# T\n\n```si ch01/a.si#module\nmodule C() {}\n```\n\n````si b.si\nx\n````\n";
        let want = "# T\n\n```zig title=\"ch01/a.si\"\nmodule C() {}\n```\n\n````zig title=\"b.si\"\nx\n````\n";
        assert_eq!(copy(chapter), (want.to_owned(), Vec::new()));
    }

    #[test]
    fn a_lean_fence_names_the_lexer_and_the_file() {
        let (text, problems) = copy("```lean ch12/a.lean#spec\ndef C : Nat := 4\n```\n");
        assert_eq!(
            text,
            "```lean4 title=\"ch12/a.lean\"\ndef C : Nat := 4\n```\n"
        );
        assert_eq!(problems, []);
    }

    #[test]
    fn a_block_of_another_language_stays() {
        let chapter = "```sh\nsilicon elab a.si\n```\n\n```text\nsi a.si\n```\n";
        assert_eq!(copy(chapter), (chapter.to_owned(), Vec::new()));
    }

    #[test]
    fn a_link_that_leaves_the_book_goes_to_the_repository() {
        let chapter = "See [trust](../trust.md#parts) and [the files](../../tests/source/book).\n";
        let want = "See [trust](https://github.com/zarubaf/silicon/blob/main/doc/trust.md#parts) and [the files](https://github.com/zarubaf/silicon/tree/main/tests/source/book).\n";
        assert_eq!(copy(chapter), (want.to_owned(), Vec::new()));
    }

    #[test]
    fn a_link_in_the_book_stays() {
        let chapter = "[a](01-a.md#b), [c](../book/02-c.md), and [d](https://example.org/../x).\n";
        assert_eq!(copy(chapter), (chapter.to_owned(), Vec::new()));
        let inner = staged("[a](../01-a.md)\n", &Path::new(BOOK).join("part"), &|_| {
            None
        });
        assert_eq!(inner, ("[a](../01-a.md)\n".to_owned(), Vec::new()));
    }

    #[test]
    fn a_link_without_a_target_is_a_problem() {
        let (text, problems) = copy("# T\n\n[a](../missing.md) [b](../../../x.md)\n");
        assert_eq!(text, "# T\n\n[a](../missing.md) [b](../../../x.md)\n");
        let lines: Vec<usize> = problems.iter().map(|(line, _)| *line).collect();
        assert_eq!(lines, [3, 3]);
        assert!(problems[0].1.contains("names no file"), "{}", problems[0].1);
        assert!(
            problems[1].1.contains("leaves the repository"),
            "{}",
            problems[1].1
        );
    }

    #[test]
    fn a_link_in_a_si_block_stays() {
        let chapter = "```si a.si\n// x[0](../trust.md)\n```\n";
        let want = "```zig title=\"a.si\"\n// x[0](../trust.md)\n```\n";
        assert_eq!(copy(chapter), (want.to_owned(), Vec::new()));
    }

    #[test]
    fn a_fragment_names_a_heading_of_its_markdown_file() {
        for fragment in [
            "trust",
            "parts",
            "parts-1",
            "the-silicon-check-commands-run-v01",
        ] {
            let chapter = format!("[a](../trust.md#{fragment})\n");
            let want = format!("[a]({REPOSITORY}/blob/{BRANCH}/doc/trust.md#{fragment})\n");
            assert_eq!(copy(&chapter), (want, Vec::new()));
        }
        assert_eq!(
            one(
                "\n[a](../trust.md#no-such-heading)\n",
                "cannot read the heading on line 13"
            ),
            2
        );
        assert_eq!(one("[a](../trust.md#in-a-block)\n", "no heading"), 1);
        assert_eq!(one("[a](../trust.md#)\n", "no heading"), 1);
        assert_eq!(
            one(
                "[a](../../tests/source/book/a.si#parts)\n",
                "not a Markdown file"
            ),
            1
        );
        assert_eq!(
            one(
                "[a](../../tests/source/book#parts)\n",
                "not a Markdown file"
            ),
            1
        );
    }

    #[test]
    fn a_heading_gets_the_anchor_of_github() {
        assert_eq!(
            slug(" Examples of the book").as_deref(),
            Some("examples-of-the-book")
        );
        assert_eq!(
            slug(" 4.5 The `elab_subset` rule (v0.1)").as_deref(),
            Some("45-the-elab_subset-rule-v01")
        );
        assert_eq!(
            slug(" Enums and `match`: a - b").as_deref(),
            Some("enums-and-match-a---b")
        );
        for unread in [
            " A *new* part",
            " snake_case",
            " [A link](x.md)",
            " A <b>",
            " R&D",
            " Open `code",
        ] {
            assert_eq!(slug(unread), None, "{unread}");
        }
        assert_eq!(heading("# A\n\n## A\n\n#hashtag\n", "a-1"), Ok(()));
        assert!(heading("# A\n\n#hashtag\n", "hashtag").is_err());
        let all_plain = heading("# A\n", "b").unwrap_err();
        assert!(
            all_plain.contains("the target has no heading"),
            "{all_plain}"
        );
    }

    #[test]
    fn a_link_in_a_code_span_or_in_a_code_block_stays() {
        let chapter = "Write `[a](../trust.md)` or ``x ` [a](../missing.md)``.\n\n```text\n[a](../missing.md \"t\")\n```\n\n````md\n```mermaid\n![a](../x.png)\n```\n````\n";
        assert_eq!(copy(chapter), (chapter.to_owned(), Vec::new()));
        let mixed = "[`a](b`](../trust.md) and `c` [d](../trust.md) `e\n";
        let want = format!(
            "[`a](b`]({REPOSITORY}/blob/{BRANCH}/doc/trust.md) and `c` [d]({REPOSITORY}/blob/{BRANCH}/doc/trust.md) `e\n"
        );
        assert_eq!(copy(mixed), (want, Vec::new()));
    }

    #[test]
    fn a_fence_that_book_examples_rejects_is_a_problem() {
        assert_eq!(
            one("# T\n\n```si\nmodule C() {}\n```\n", "names no file"),
            3
        );
        assert_eq!(one("~~~sh\n", "tilde fence"), 1);
        assert_eq!(one("text\n\n```sh\nsilicon\n", "no closing fence"), 3);
    }

    #[test]
    fn a_link_in_another_form_is_a_problem_that_names_the_form() {
        let form = "as `[TEXT](../PATH)` or `[TEXT](../PATH#HEADING)`";
        assert_eq!(one("[a](../trust.md \"Trust\")\n", form), 1);
        assert_eq!(one("[a](<../trust.md>)\n", form), 1);
        assert_eq!(one("[a][t]\n\n[t]: ../trust.md\n", form), 3);
        assert_eq!(one("[a][t]\n\n[t]: ../trust.md\n", "link definition"), 3);
    }

    #[test]
    fn an_image_outside_the_book_is_a_problem() {
        assert_eq!(
            one(
                "![a [b] c](../trust.md)\n",
                "the image `../trust.md` is outside the book"
            ),
            1
        );
        let inside = "![a](../book/a.png) and [![a](a.png)](01-a.md)\n";
        assert_eq!(copy(inside), (inside.to_owned(), Vec::new()));
    }

    #[test]
    fn a_mermaid_block_is_a_problem() {
        assert_eq!(
            one("# T\n\n```mermaid\ngraph LR\n```\n", "from another server"),
            3
        );
        assert_eq!(
            one("```{.mermaid}\ngraph LR\n```\n", "from another server"),
            1
        );
    }

    #[test]
    fn the_copy_follows_the_book() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let book = root.join(BOOK);
        std::fs::create_dir_all(&book).unwrap();
        std::fs::write(root.join("doc/trust.md"), "# Trust\n").unwrap();
        std::fs::write(book.join(CONFIG), "[project]\n").unwrap();
        std::fs::write(book.join("README.md"), "[t](../trust.md)\n").unwrap();
        std::fs::write(book.join("01-a.md"), "# A\n").unwrap();
        assert!(stage(root).unwrap());
        let copy = root.join(STAGE);
        assert_eq!(
            files(&copy).unwrap(),
            ["docs/01-a.md", "docs/README.md", "zensical.toml"]
                .map(PathBuf::from)
                .into()
        );
        assert_eq!(
            std::fs::read_to_string(copy.join("docs/README.md")).unwrap(),
            "[t](https://github.com/zarubaf/silicon/blob/main/doc/trust.md)\n"
        );

        std::fs::remove_file(book.join("01-a.md")).unwrap();
        std::fs::write(book.join("README.md"), "[t](../gone.md)\n").unwrap();
        assert!(!stage(root).unwrap());
        assert_eq!(
            files(&copy).unwrap(),
            ["docs/README.md", "zensical.toml"]
                .map(PathBuf::from)
                .into()
        );
    }
}
