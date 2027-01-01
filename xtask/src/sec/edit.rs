// SPDX-License-Identifier: Apache-2.0
//! The edits of a side: a mutant of a root directory with no copy of the
//! directory in the repository. Each table `edit` of a side names a file of
//! its root directory, a text that occurs once in that file, and the text in
//! its place. The tool copies the directory into the work directory of the
//! pair and builds the side from the copy.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};

/// One edit: the text `find` occurs once in the file `file` of the root
/// directory, and `replace` takes its place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Edit {
    file: PathBuf,
    find: String,
    replace: String,
}

/// The edits of the table `side` of a pair file: its list `edit`.
pub(crate) fn parse(side: &toml::Table) -> Result<Vec<Edit>> {
    let Some(list) = side.get("edit") else {
        return Ok(Vec::new());
    };
    let list = list.as_array().context("`edit` is no list of tables")?;
    let text = |table: &toml::Table, key: &str| {
        let value = table.get(key).and_then(toml::Value::as_str);
        value
            .map(str::to_owned)
            .with_context(|| format!("an edit has no text `{key}`"))
    };
    let mut edits = Vec::new();
    for table in list {
        let table = table.as_table().context("`edit` is no list of tables")?;
        let find = text(table, "find")?;
        ensure!(!find.is_empty(), "an edit has an empty `find`");
        let replace = text(table, "replace")?;
        ensure!(
            find != replace,
            "an edit has a `replace` equal to its `find`"
        );
        edits.push(Edit {
            file: PathBuf::from(text(table, "file")?),
            find,
            replace,
        });
    }
    Ok(edits)
}

/// Copies the root directory `root` into the new directory `copy`, and
/// applies `edits` to the copy in their order. Returns the path of the copy
/// with its last `/`, the path of a root directory. A text `find` that does
/// not occur once is an error, so a change of the root shows as a fault of
/// the mutant, not as a mutant with no change.
pub(crate) fn apply(root: &Path, edits: &[Edit], copy: &Path) -> Result<PathBuf> {
    copied(root, copy)?;
    for edit in edits {
        let path = copy.join(&edit.file);
        std::fs::write(&path, edited(&read(copy, edit)?, edit)?)?;
    }
    Ok(PathBuf::from(format!("{}/", copy.display())))
}

/// Checks that `edits` apply to the root directory `root` in their order,
/// with no copy and no write: the check of a mutant that the run does not
/// build, such as a pair of an external set in a run with no reference.
pub(crate) fn check(root: &Path, edits: &[Edit]) -> Result<()> {
    let mut texts: BTreeMap<&Path, String> = BTreeMap::new();
    for edit in edits {
        let text = match texts.remove(edit.file.as_path()) {
            Some(text) => text,
            None => read(root, edit)?,
        };
        texts.insert(edit.file.as_path(), edited(&text, edit)?);
    }
    Ok(())
}

/// The text of the file of `edit` in the root directory `root`.
fn read(root: &Path, edit: &Edit) -> Result<String> {
    let name = edit.file.display();
    std::fs::read_to_string(root.join(&edit.file))
        .with_context(|| format!("the edit of `{name}`: no such file in the root"))
}

/// The text `text` of the file of `edit` with the edit. A text `find` that
/// does not occur once is an error.
fn edited(text: &str, edit: &Edit) -> Result<String> {
    let count = text.matches(&edit.find).count();
    ensure!(
        count == 1,
        "the edit of `{}`: its `find` occurs {count} times, not once",
        edit.file.display()
    );
    Ok(text.replacen(&edit.find, &edit.replace, 1))
}

/// Copies the directory `from` into the new directory `to`, with each
/// directory below it.
fn copied(from: &Path, to: &Path) -> Result<()> {
    std::fs::create_dir_all(to).with_context(|| format!("cannot make {}", to.display()))?;
    let entries =
        std::fs::read_dir(from).with_context(|| format!("cannot read {}", from.display()))?;
    for entry in entries {
        let entry = entry?;
        let target = to.join(entry.file_name());
        if entry.file_type()?.is_dir() {
            copied(&entry.path(), &target)?;
        } else {
            std::fs::copy(entry.path(), &target)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn side(text: &str) -> toml::Table {
        text.parse().unwrap()
    }

    #[test]
    fn a_side_lists_its_edits() {
        let table = side(
            "file = \"r/\"\n[[edit]]\nfile = \"a.si\"\nfind = \"x\"\nreplace = \"y\"\n\
             [[edit]]\nfile = \"b.si\"\nfind = \"'''\\n'''\"\nreplace = \"\"\n",
        );
        let edits = parse(&table).unwrap();
        assert_eq!(edits.len(), 2);
        assert_eq!(edits[1].file, Path::new("b.si"));
        assert_eq!((&*edits[1].find, &*edits[1].replace), ("'''\n'''", ""));
        assert_eq!(parse(&side("file = \"r/\"\n")).unwrap(), []);
        let error = |text: &str| parse(&side(text)).unwrap_err().to_string();
        assert_eq!(error("edit = 1\n"), "`edit` is no list of tables");
        assert_eq!(
            error("[[edit]]\nfile = \"a\"\nfind = \"x\"\n"),
            "an edit has no text `replace`"
        );
        assert_eq!(
            error("[[edit]]\nfile = \"a\"\nfind = \"\"\nreplace = \"y\"\n"),
            "an edit has an empty `find`"
        );
        assert_eq!(
            error("[[edit]]\nfile = \"a\"\nfind = \"x\"\nreplace = \"x\"\n"),
            "an edit has a `replace` equal to its `find`"
        );
    }

    #[test]
    fn an_edit_changes_a_copy_of_the_root_once() {
        let work = tempfile::tempdir().unwrap();
        let root = work.path().join("root");
        std::fs::create_dir_all(root.join("sub")).unwrap();
        std::fs::write(root.join("a.si"), "let a = 1;\nlet b = 2;\n").unwrap();
        std::fs::write(root.join("sub/c.si"), "c\n").unwrap();
        let edit = |file: &str, find: &str| Edit {
            file: PathBuf::from(file),
            find: find.to_owned(),
            replace: "let a = 3;".to_owned(),
        };
        let copy = work.path().join("copy");
        let path = apply(&root, &[edit("a.si", "let a = 1;")], &copy).unwrap();
        assert_eq!(path, PathBuf::from(format!("{}/", copy.display())));
        let read = |path: PathBuf| std::fs::read_to_string(path).unwrap();
        assert_eq!(read(copy.join("a.si")), "let a = 3;\nlet b = 2;\n");
        assert_eq!(read(copy.join("sub/c.si")), "c\n");
        assert_eq!(read(root.join("a.si")), "let a = 1;\nlet b = 2;\n");
        let error = |edits: &[Edit], to: &str| {
            let error = apply(&root, edits, &work.path().join(to)).unwrap_err();
            format!("{error:#}")
        };
        assert_eq!(
            error(&[edit("a.si", "let ")], "twice"),
            "the edit of `a.si`: its `find` occurs 2 times, not once"
        );
        assert_eq!(
            error(&[edit("a.si", "let c")], "never"),
            "the edit of `a.si`: its `find` occurs 0 times, not once"
        );
        assert!(
            error(&[edit("d.si", "x")], "absent").starts_with("the edit of `d.si`: no such file")
        );
    }

    #[test]
    fn a_check_applies_the_edits_in_their_order_and_writes_nothing() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("a.si"), "let a = 1;\n").unwrap();
        let edit = |file: &str, find: &str, replace: &str| Edit {
            file: PathBuf::from(file),
            find: find.to_owned(),
            replace: replace.to_owned(),
        };
        let first = edit("a.si", "a = 1", "a = 2");
        check(
            root.path(),
            &[first.clone(), edit("a.si", "a = 2", "a = 3")],
        )
        .unwrap();
        let text = std::fs::read_to_string(root.path().join("a.si")).unwrap();
        assert_eq!(text, "let a = 1;\n");
        let error = |edits: &[Edit]| format!("{:#}", check(root.path(), edits).unwrap_err());
        // A stale `find` occurs 0 times.
        assert_eq!(
            error(&[edit("a.si", "a = 9", "a = 3")]),
            "the edit of `a.si`: its `find` occurs 0 times, not once"
        );
        // The second edit reads the text of the first.
        assert_eq!(
            error(&[first.clone(), edit("a.si", "a = 1", "a = 3")]),
            "the edit of `a.si`: its `find` occurs 0 times, not once"
        );
        assert!(error(&[edit("b.si", "x", "y")]).starts_with("the edit of `b.si`: no such file"));
    }
}
