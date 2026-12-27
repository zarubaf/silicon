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

/// The name of an entry that counts: it is valid UTF-8, because Lean reads such a name as a
/// name with U+FFFD, and the type of that name fails to read.
fn utf8(name: Option<String>, path: &Path) -> Result<String, String> {
    name.ok_or_else(|| error(path, "the name is not valid UTF-8 (rule 10)"))
}

/// Rule 7: the subdirectory `dir` and each subdirectory under it hold no `.si` entry and no link,
/// as Lean `Cli.checkSubdirectory`. The walk keeps its own stack, so a deep tree uses no call
/// stack.
fn check_subdirectory(dir: &Path) -> Result<(), String> {
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for Entry { bytes, name, path } in entries(&d)? {
            if ignored(&bytes) {
                continue;
            }
            utf8(name, &path)?;
            if package::is_member(&bytes) {
                return Err(error(
                    &path,
                    "a subdirectory of a package directory holds a `.si` file (rule 7)",
                ));
            }
            let kind = kind(&path)?;
            if kind.is_symlink() {
                return Err(error(&path, "a package directory holds a link (rule 6)"));
            }
            if kind.is_dir() {
                stack.push(path);
            }
        }
    }
    Ok(())
}

/// The members of the directory `dir` in member order (section 11.6, rules 1 to 10). In this
/// version a directory has one member (#840).
///
/// # Errors
/// Returns the usage error of the first broken rule, or of a read that fails.
pub fn members(dir: &Path) -> Result<Vec<Member>, String> {
    let mut found = Vec::new();
    for Entry { bytes, name, path } in entries(dir)? {
        if ignored(&bytes) {
            continue;
        }
        let name = utf8(name, &path)?;
        let member = package::is_member(&bytes);
        if member && !package::member_form(&name) {
            return Err(error(
                &path,
                &format!(
                    "`{name}` is not a member name: use lowercase letters, digits, `_`, and \
                     `.si`, and no keyword, `std`, or `lib` (rule 3)"
                ),
            ));
        }
        let kind = kind(&path)?;
        if kind.is_symlink() {
            return Err(error(&path, "a package directory holds a link (rule 6)"));
        }
        if member {
            if !kind.is_file() {
                return Err(error(&path, "a member is not a regular file (rule 4)"));
            }
            found.push((name, path));
        } else if kind.is_dir() {
            check_subdirectory(&path)?;
        }
    }
    if found.is_empty() {
        return Err(error(dir, "the directory has no member (rule 8)"));
    }
    if found.len() > 1 {
        return Err(error(
            dir,
            "a package directory has one member in this version (#840)",
        ));
    }
    found
        .into_iter()
        .map(|(name, path)| {
            let bytes = fs::read(&path).map_err(|e| error(&path, &e.to_string()))?;
            let text = std::str::from_utf8(&bytes)
                .map_err(|_| error(&path, "a member is not valid UTF-8 (rule 10)"))?
                .to_owned();
            Ok(Member { name, bytes, text })
        })
        .collect()
}
