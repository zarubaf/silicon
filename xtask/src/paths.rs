// SPDX-License-Identifier: Apache-2.0
//! Where the test data lives. Each reader asks here, so one move of a
//! directory touches one file.

use std::path::{Path, PathBuf};

#[cfg(test)]
use crate::repo::Repo;

/// The directory of the designs that LEC and the differential tests share.
pub fn corpus_dir() -> PathBuf {
    PathBuf::from("tests/core/corpus")
}

/// The directory of the source designs that LEC and the differential tests
/// share. Each check reads the elaboration of its `// TOP` line.
pub fn source_corpus_dir() -> PathBuf {
    PathBuf::from("tests/source/corpus")
}

/// The directories of the suites whose files hold source vectors. The
/// simulation of the emitted Verilog runs each file with a `STEP` line.
pub fn vector_dirs() -> [PathBuf; 3] {
    ["tests/source/run", "tests/source/book", "tests/source/lib"].map(PathBuf::from)
}

/// The inventory of the LEC checks.
pub fn lec_inventory() -> PathBuf {
    PathBuf::from("tests/inventory/lec.txt")
}

/// The inventory of the differential checks.
pub fn diff_inventory() -> PathBuf {
    PathBuf::from("tests/inventory/diff.txt")
}

/// The directory of the pairs of `cargo xtask sec`. Each directory below it
/// is one pair.
pub fn sec_dir() -> PathBuf {
    PathBuf::from("tests/sec")
}

/// The inventory of the results of `cargo xtask sec`.
pub fn sec_inventory() -> PathBuf {
    PathBuf::from("tests/inventory/sec.txt")
}

/// The inventory of the results of `cargo xtask sec --external` for the
/// external set `set`: `tests/inventory/sec-<name of the set>.txt`.
pub fn external_inventory(set: &Path) -> PathBuf {
    let name = set.file_name().unwrap_or_default().to_string_lossy();
    PathBuf::from(format!("tests/inventory/sec-{name}.txt"))
}

/// The inventory of the results of `cargo xtask cosim`.
pub fn cosim_inventory() -> PathBuf {
    PathBuf::from("tests/inventory/cosim.txt")
}

/// The repository that holds this source tree. Tests read the checked-in
/// data through it at run time.
#[cfg(test)]
pub fn this_repo() -> Repo {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    Repo::from_parts(root, Vec::new())
}

/// The text of the corpus design `name` of this source tree.
#[cfg(test)]
pub fn corpus_file(name: &str) -> String {
    let repo = this_repo();
    repo.read(&corpus_dir().join(name)).unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_paths_exist_in_this_tree() {
        let repo = this_repo();
        let [run, book, lib] = vector_dirs();
        for p in [
            corpus_dir(),
            source_corpus_dir(),
            run,
            book,
            lib,
            lec_inventory(),
            diff_inventory(),
            sec_dir(),
            sec_inventory(),
        ] {
            assert!(repo.root.join(&p).exists(), "{}", p.display());
        }
    }
}
