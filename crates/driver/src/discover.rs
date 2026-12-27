// SPDX-License-Identifier: Apache-2.0
//! The discovery of a root directory and of a package directory (front-end spec, section 11.6,
//! F83), as Lean `Cli.discover`. The entries sort by the bytes of their names in code, so the
//! order of the listing of the file system has no effect. Each broken rule is a usage error, and
//! the message names the path and the rule.

use std::fs;
use std::path::{Path, PathBuf};

/// A member of a directory: its name, its bytes, and its text.
pub struct Member {
    pub name: String,
    pub bytes: Vec<u8>,
    pub text: String,
}

/// The usage error at `path` for the rule `why`.
fn error(path: &Path, why: &str) -> String {
    format!("{}: {why}", path.display())
}

/// Rule 1: an entry whose name starts with `.` or `_` does not count.
fn ignored(name: &[u8]) -> bool {
    name.starts_with(b".") || name.starts_with(b"_")
}

/// An entry of a directory: the bytes of its name, the name if it is UTF-8, and its path.
struct Entry {
    bytes: Vec<u8>,
    name: Option<String>,
    path: PathBuf,
}

/// The entries of the directory `dir` in the byte order of their names.
fn entries(dir: &Path) -> Result<Vec<Entry>, String> {
    let mut out = Vec::new();
    for e in fs::read_dir(dir).map_err(|e| error(dir, &e.to_string()))? {
        let e = e.map_err(|e| error(dir, &e.to_string()))?;
        let name = e.file_name();
        out.push(Entry {
            bytes: name.as_encoded_bytes().to_vec(),
            name: name.to_str().map(str::to_owned),
            path: e.path(),
        });
    }
    out.sort_by(|a, b| a.bytes.cmp(&b.bytes));
    Ok(out)
}

/// The type of the entry at `path`, without following a link.
fn kind(path: &Path) -> Result<fs::FileType, String> {
    fs::symlink_metadata(path)
        .map(|m| m.file_type())
        .map_err(|e| error(path, &e.to_string()))
}

/// The texts of the usage errors, as Lean `Cli.notFileText` and its siblings.
const NOT_FILE: &str = "a member is not a regular file (rule 4); make it a file, or rename it \
                        without `.si`";
const LINK: &str = "a package directory holds a link (rule 6); remove the link, or copy its \
                    target into the directory";
const NESTED: &str = "a subdirectory of a package directory holds a `.si` file (rule 7); move the \
                      file out of the package directory, or start its name with `_`";
pub const NO_MEMBER: &str = "the directory has no member (rule 8); add a `.si` file to it";
const NAME_UTF8: &str = "the name is not valid UTF-8 (rule 10); rename the entry";
const TEXT_UTF8: &str = "a member is not valid UTF-8 (rule 10); save the file as UTF-8";
const ONE_MEMBER: &str = "a package directory has one member in this version (#840); keep one \
                          `.si` file, or start the names of the others with `_`";

/// The name of an entry that counts: it is valid UTF-8 (rule 10). Lean reads such a name with
/// U+FFFD, and the type of that name fails to read, so both front ends stop.
fn utf8(name: Option<String>, path: &Path) -> Result<String, String> {
    name.ok_or_else(|| error(path, NAME_UTF8))
}

/// Rule 7: the subdirectory `dir` and each subdirectory under it hold no `.si` entry and no link,
/// as Lean `Cli.checkSubdirectory`. The walk takes the entries of each directory in the order of
/// their names, and it enters a subdirectory when it meets it. It keeps its own stack of
/// directories, so a deep tree uses no call stack.
fn check_subdirectory(dir: &Path) -> Result<(), String> {
    let mut stack = vec![entries(dir)?.into_iter()];
    while let Some(level) = stack.last_mut() {
        let Some(Entry { bytes, name, path }) = level.next() else {
            stack.pop();
            continue;
        };
        if ignored(&bytes) {
            continue;
        }
        if package::is_member(&bytes) {
            return Err(error(&path, NESTED));
        }
        utf8(name, &path)?;
        let kind = kind(&path)?;
        if kind.is_symlink() {
            return Err(error(&path, LINK));
        }
        if kind.is_dir() {
            stack.push(entries(&path)?.into_iter());
        }
    }
    Ok(())
}

/// The members of the directory `dir` in member order (section 11.6, rules 1 to 10), as Lean
/// `Cli.discover`, with the same order of the checks. In this version a directory has one
/// member (#840).
///
/// # Errors
/// Returns the usage error of the first broken rule, or of a read that fails.
pub fn members(dir: &Path) -> Result<Vec<Member>, String> {
    let mut found = Vec::new();
    for Entry { bytes, name, path } in entries(dir)? {
        if ignored(&bytes) {
            continue;
        }
        let member = package::is_member(&bytes);
        if member && !name.as_deref().is_some_and(package::member_form) {
            let shown = String::from_utf8_lossy(&bytes);
            return Err(error(
                &path,
                &format!(
                    "`{shown}` is not a member name: use lowercase letters, digits, `_`, and \
                     `.si`, and no keyword, `std`, or `lib` (rule 3)"
                ),
            ));
        }
        let name = utf8(name, &path)?;
        let kind = kind(&path)?;
        if kind.is_symlink() {
            return Err(error(&path, LINK));
        }
        if member {
            if !kind.is_file() {
                return Err(error(&path, NOT_FILE));
            }
            found.push((name, path));
        } else if kind.is_dir() {
            check_subdirectory(&path)?;
        }
    }
    if found.is_empty() {
        return Err(error(dir, NO_MEMBER));
    }
    if found.len() > 1 {
        return Err(error(dir, ONE_MEMBER));
    }
    found
        .into_iter()
        .map(|(name, path)| {
            let bytes = fs::read(&path).map_err(|e| error(&path, &e.to_string()))?;
            let text = std::str::from_utf8(&bytes)
                .map_err(|_| error(&path, TEXT_UTF8))?
                .to_owned();
            Ok(Member { name, bytes, text })
        })
        .collect()
}
