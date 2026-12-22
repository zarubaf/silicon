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
//! lexer and gives the file as the title. A link that leaves the book goes to the repository.
//!
//! The configuration has no list of the chapters. Zensical makes the navigation from the files,
//! so the navigation holds each page.
//!
//! Limits: the command reads a link only in the form `](../PATH)`, also in a code block of
//! another language than `si`. A link to the repository shows the file of the branch `main`.

use std::collections::BTreeSet;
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
/// The Pygments lexer for a `si` block. Silicon shares its comments, its numbers, `comptime`,
/// the builtins with `@`, and operators such as `+%` with Zig.
const LEXER: &str = "zig";
/// The address of a file of the repository, without its kind and its path.
const REPOSITORY: &str = "https://github.com/zarubaf/silicon";
const BRANCH: &str = "main";

/// A link that starts with `../`: its path and its fragment.
static LINK_UP: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"\]\((\.\./[^()\s#]*)(#[^()\s]*)?\)").unwrap_or_else(|e| unreachable!("{e}"))
});

/// What a path of the repository is, as the address of the repository names it.
#[derive(Clone, Copy)]
enum Kind {
    File,
    Directory,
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

/// The chapter `text` as Zensical can read it, and the links that have no target. `dir` is the
/// directory of the chapter in the repository. `kind` tells what a path of the repository is, or
/// `None` if the path does not exist.
fn staged(text: &str, dir: &Path, kind: &dyn Fn(&Path) -> Option<Kind>) -> (String, Vec<Problem>) {
    let (blocks, _) = book::scan(text);
    let mut problems = Vec::new();
    let mut out = String::with_capacity(text.len());
    for (i, line) in text.lines().enumerate() {
        let at = i + 1;
        let block = blocks
            .iter()
            .find(|b| (b.line..=b.line + b.body.len()).contains(&at));
        match block {
            Some(block) if block.line == at => {
                let fence = &line[..line.len() - line.trim_start_matches('`').len()];
                let file = block.reference.split('#').next().unwrap_or_default();
                out.extend([fence, LEXER, " title=\"", file, "\""]);
            }
            Some(_) => out.push_str(line),
            None => out.push_str(&LINK_UP.replace_all(line, |found: &regex::Captures| {
                let fragment = found.get(2).map_or("", |m| m.as_str());
                let unchanged = found[0].to_owned();
                let Some(path) = resolve(dir, &found[1]) else {
                    problems.push((
                        at,
                        format!("the link `{}` leaves the repository", &found[1]),
                    ));
                    return unchanged;
                };
                if path.starts_with(BOOK) {
                    return unchanged;
                }
                let view = match kind(&path) {
                    Some(Kind::File) => "blob",
                    Some(Kind::Directory) => "tree",
                    None => {
                        problems.push((
                            at,
                            format!("the link `{}` names no file of the repository", &found[1]),
                        ));
                        return unchanged;
                    }
                };
                format!(
                    "]({REPOSITORY}/{view}/{BRANCH}/{}{fragment})",
                    path.display()
                )
            })),
        }
        out.push('\n');
    }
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

/// Writes the copy of the book of the repository at `root`. Returns `false` if a link has no
/// target. A file of the copy that the book does not hold any more goes away.
fn stage(root: &Path) -> Result<bool> {
    let book = root.join(BOOK);
    let pages = root.join(STAGE).join(PAGES);
    let kind = |path: &Path| {
        let path = root.join(path);
        path.exists().then(|| {
            if path.is_dir() {
                Kind::Directory
            } else {
                Kind::File
            }
        })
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
        let (text, problems) = staged(&text, dir, &kind);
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

    /// The copy of `chapter` in `doc/book/`, when `doc/trust.md` and `tests/source/book/` exist.
    fn copy(chapter: &str) -> (String, Vec<Problem>) {
        staged(chapter, Path::new(BOOK), &|path| match path.to_str() {
            Some("doc/trust.md") => Some(Kind::File),
            Some("tests/source/book") => Some(Kind::Directory),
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
