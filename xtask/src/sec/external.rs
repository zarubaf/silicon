// SPDX-License-Identifier: Apache-2.0
//! The external sets of pairs (#984). A directory of `tests/sec/` with a
//! manifest [`MANIFEST`] is a set whose reference the repository does not
//! hold, such as the Verilog that Chipyard generates (#673). The manifest
//! pins each file of the reference by its SHA-256, and their join in the
//! order of the manifest. A side whose file is the manifest reads the join.
//!
//! The normal run of `cargo xtask sec` runs no pair of a set. It checks the
//! guard of each set: the SHA-256 of the Verilog of the subject of one pair
//! of the set must equal the record of the last run with the reference. The
//! run `cargo xtask sec --external <set>` reads the reference from the
//! directory that the environment variable of the manifest names.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use anyhow::{Context, Result, bail, ensure};
use regex::Regex;
use sha2::{Digest as _, Sha256};

/// The file name of the manifest of a set.
pub(crate) const MANIFEST: &str = "reference.toml";

/// The manifest of a set: the files of the reference, and the record of the
/// last run with it.
#[derive(Debug)]
pub(crate) struct Manifest {
    /// The environment variable that names the directory of the files.
    pub(crate) variable: String,
    /// The name and the SHA-256 of each file, in the order of the join.
    files: Vec<(String, String)>,
    /// The SHA-256 of the join.
    joined: String,
    pub(crate) record: Record,
}

/// The record of the last run of a set with its reference.
#[derive(Debug)]
pub(crate) struct Record {
    /// The pair whose subject the guard builds.
    pub(crate) pair: String,
    /// The SHA-256 of the Verilog of that subject in the run.
    pub(crate) sha256: String,
    /// The summary of the results of the run, with no time.
    pub(crate) result: String,
}

/// The SHA-256 of `bytes`, in hexadecimal digits.
pub(crate) fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

/// A digest field of a name of the Verilog of `silicon build`, such as the
/// digest of a package in the name of each module of that package.
static NAME_DIGEST: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\$0h[0-9a-f]+").unwrap_or_else(|e| unreachable!("{e}")));

/// The SHA-256 of the Verilog `text` of the subject of a guard, with no
/// digest field in a name. The digest of a package covers each file of the
/// package, so a change of one member renames the modules of each other
/// member, with no change of their logic.
pub(crate) fn guard_digest(text: &str) -> String {
    sha256(NAME_DIGEST.replace_all(text, "$$0h").as_bytes())
}

/// A package prefix of a module name: the version, then the digest field.
static PACKAGE_DIGEST: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"\$[0-9]+_[0-9]+_[0-9]+r\$0h[0-9a-f]+\$").unwrap_or_else(|e| unreachable!("{e}"))
});

/// Checks that each digest field of a name of the Verilog `text` is the
/// digest of a package. [`guard_digest`] removes each field, so two modules
/// whose names differ only in another digest field, such as a digest of
/// arguments, would give one digest.
pub(crate) fn package_digests_only(text: &str) -> Result<()> {
    let all = NAME_DIGEST.find_iter(text).count();
    let packages = PACKAGE_DIGEST.find_iter(text).count();
    ensure!(
        all == packages,
        "the Verilog of the guard has {} digest fields in names that are no package digest, and the guard cannot remove them",
        all - packages
    );
    Ok(())
}

/// Reads the text `text` of a manifest.
pub(crate) fn manifest(text: &str) -> Result<Manifest> {
    let table: toml::Table = text.parse()?;
    let string = |table: &toml::Table, key: &str| {
        let value = table.get(key).and_then(toml::Value::as_str);
        value
            .map(str::to_owned)
            .with_context(|| format!("no text `{key}`"))
    };
    let digest = |table: &toml::Table, key: &str| {
        let value = string(table, key)?;
        let hex = value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
        ensure!(
            value.len() == 64 && hex,
            "`{key}` is no SHA-256 of 64 hexadecimal digits"
        );
        Ok(value)
    };
    let list = table.get("file").and_then(toml::Value::as_array);
    let list = list.context("no list `file`")?;
    let mut files = Vec::new();
    for file in list {
        let file = file.as_table().context("`file` is no list of tables")?;
        files.push((string(file, "name")?, digest(file, "sha256")?));
    }
    ensure!(!files.is_empty(), "the list `file` is empty");
    let run = table.get("run").and_then(toml::Value::as_table);
    let run = run.context("no table `run`")?;
    // A person reads the date and the commit of the run; the tool needs them present.
    string(run, "date")?;
    string(run, "commit")?;
    Ok(Manifest {
        variable: string(&table, "variable")?,
        files,
        joined: digest(&table, "joined")?,
        record: Record {
            pair: string(run, "pair")?,
            sha256: digest(run, "sha256")?,
            result: string(run, "result")?,
        },
    })
}

/// The directory of the reference files from the value `value` of the
/// environment variable `variable`, or `None` when the variable is unset or
/// empty: then the run skips. A value that names no directory is an error,
/// so a wrong path cannot pass as a skip.
pub(crate) fn located(variable: &str, value: Option<OsString>) -> Result<Option<PathBuf>> {
    let Some(dir) = value.filter(|v| !v.is_empty()).map(PathBuf::from) else {
        return Ok(None);
    };
    ensure!(
        dir.is_dir(),
        "the variable `{variable}` names no directory: {}",
        dir.display()
    );
    Ok(Some(dir))
}

/// The reference of `manifest`: the join of its files in the directory
/// `dir`, in their order. A file whose SHA-256 differs from the manifest is
/// an error that names the file, before any tool reads a file.
pub(crate) fn joined(manifest: &Manifest, dir: &Path) -> Result<Vec<u8>> {
    let mut joined = Vec::new();
    for (name, pinned) in &manifest.files {
        let path = dir.join(name);
        let bytes = std::fs::read(&path)
            .with_context(|| format!("cannot read the reference file {}", path.display()))?;
        let found = sha256(&bytes);
        if found != *pinned {
            bail!(
                "the reference file `{name}` has the SHA-256 {found}, and the manifest pins {pinned}"
            );
        }
        joined.extend(bytes);
    }
    let found = sha256(&joined);
    ensure!(
        found == manifest.joined,
        "the join of the reference files has the SHA-256 {found}, and the manifest pins {}",
        manifest.joined
    );
    Ok(joined)
}

/// The directories of the sets among the paths `files`, each from the root:
/// each directory below `sec` with a manifest.
pub(crate) fn sets<'a>(files: impl Iterator<Item = &'a Path>, sec: &Path) -> Vec<PathBuf> {
    let manifests = files.filter(|f| f.starts_with(sec) && f.ends_with(MANIFEST));
    manifests
        .filter_map(|f| f.parent().map(Path::to_path_buf))
        .collect()
}

/// The problems of the record `record` of the set `set`, whose guard pair
/// now has a subject with the SHA-256 `digest` and whose inventory gives the
/// summary `summary`. A new digest needs a new run with the reference.
pub(crate) fn stale(set: &Path, record: &Record, digest: &str, summary: &str) -> Vec<String> {
    let mut problems = Vec::new();
    let manifest = set.join(MANIFEST);
    let manifest = manifest.display();
    if digest != record.sha256 {
        problems.push(format!(
            "the subject of the pair `{}` has the SHA-256 {digest}, and the record of the last run with the reference in {manifest} has {}: run `cargo xtask sec --external {}` with the reference, and write its record into {manifest}",
            record.pair,
            record.sha256,
            set.display()
        ));
    }
    if summary != record.result {
        problems.push(format!(
            "the record of the last run in {manifest} gives `{}`, and the inventory of the set gives `{summary}`",
            record.result
        ));
    }
    problems
}

#[cfg(test)]
mod tests {
    use super::*;

    const A: &str = "ca978112ca1bbdcafac231b39a23dc4da786eff8147c4e72b9807785afee48bb";
    const B: &str = "3e23e8160039594a33894f6564e1b1348bbd7a0088d42c4acb73eeaed59c009d";
    /// The SHA-256 of `ab`.
    const AB: &str = "fb8e20fc2e4c3f248c60c39bd652f3c1347298bb977b8b4d5903b85055620603";

    fn text(joined: &str) -> String {
        format!(
            "variable = \"REF\"\njoined = \"{joined}\"\n[[file]]\nname = \"a.sv\"\nsha256 = \"{A}\"\n\
             [[file]]\nname = \"b.v\"\nsha256 = \"{B}\"\n\
             [run]\ndate = \"d\"\ncommit = \"c\"\npair = \"p\"\nsha256 = \"{A}\"\nresult = \"1 pairs\"\n"
        )
    }

    #[test]
    fn a_manifest_pins_the_files_and_the_join() {
        let manifest = manifest(&text(AB)).unwrap();
        assert_eq!(manifest.variable, "REF");
        assert_eq!(
            manifest.files,
            [
                ("a.sv".to_owned(), A.to_owned()),
                ("b.v".to_owned(), B.to_owned())
            ]
        );
        assert_eq!(
            (&*manifest.record.pair, &*manifest.record.result),
            ("p", "1 pairs")
        );
        let error = |text: &str| super::manifest(text).unwrap_err().to_string();
        assert_eq!(
            error(&text("AB")),
            "`joined` is no SHA-256 of 64 hexadecimal digits"
        );
        assert_eq!(
            error(&text(&AB.to_uppercase())),
            "`joined` is no SHA-256 of 64 hexadecimal digits"
        );
        assert_eq!(error("variable = \"REF\"\n"), "no list `file`");
        assert_eq!(error("file = []\n"), "the list `file` is empty");
        assert_eq!(
            error(&text(AB).replace("[run]", "[other]")),
            "no table `run`"
        );
    }

    #[test]
    fn the_reference_is_the_join_of_its_files_in_their_order() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("a.sv"), "a").unwrap();
        std::fs::write(dir.path().join("b.v"), "b").unwrap();
        assert_eq!(sha256(b"a"), A);
        assert_eq!(sha256(b"ab"), AB);
        let manifest = manifest(&text(AB)).unwrap();
        assert_eq!(joined(&manifest, dir.path()).unwrap(), b"ab");
        // A file with another text is an error that names it.
        std::fs::write(dir.path().join("b.v"), "c").unwrap();
        let error = joined(&manifest, dir.path()).unwrap_err().to_string();
        assert_eq!(
            error,
            format!(
                "the reference file `b.v` has the SHA-256 {}, and the manifest pins {B}",
                sha256(b"c")
            )
        );
        // The join pins the order of the files.
        std::fs::write(dir.path().join("b.v"), "b").unwrap();
        let mut swapped = super::manifest(&text(AB)).unwrap();
        swapped.files.reverse();
        let error = joined(&swapped, dir.path()).unwrap_err().to_string();
        assert!(error.starts_with("the join of the reference files has the SHA-256"));
        std::fs::remove_file(dir.path().join("a.sv")).unwrap();
        let error = joined(&manifest, dir.path()).unwrap_err().to_string();
        assert!(error.starts_with("cannot read the reference file"));
    }

    #[test]
    fn the_guard_reads_no_digest_of_a_name() {
        let text = |digest: &str| format!("module rocket$0_1_0r$0h{digest}$Alu(\n  input a\n);\n");
        let one = guard_digest(&text("335533642d9aeda6"));
        assert_eq!(one, guard_digest(&text("0123456789abcdef")));
        assert_eq!(one, sha256(text("").as_bytes()));
        assert_ne!(
            one,
            guard_digest(&text("0123").replace("input a", "input b"))
        );
    }

    #[test]
    fn a_run_skips_only_with_no_variable() {
        let dir = tempfile::tempdir().unwrap();
        assert!(located("REF", None).unwrap().is_none());
        assert!(located("REF", Some(OsString::new())).unwrap().is_none());
        let absent = dir.path().join("absent");
        let error = located("REF", Some(absent.clone().into())).unwrap_err();
        assert_eq!(
            error.to_string(),
            format!(
                "the variable `REF` names no directory: {}",
                absent.display()
            )
        );
        let found = located("REF", Some(dir.path().into())).unwrap();
        assert_eq!(found.as_deref(), Some(dir.path()));
    }

    #[test]
    fn the_guard_takes_only_package_digests_out_of_names() {
        let package = "module rocket$0_1_0r$0h335533642d9aeda6$Alu();\n";
        package_digests_only(package).unwrap();
        let argument = format!("{package}module Queue$0h0123456789abcdef();\n");
        let error = package_digests_only(&argument).unwrap_err().to_string();
        assert!(error.starts_with("the Verilog of the guard has 1 digest fields"));
    }

    #[test]
    fn a_set_is_a_directory_of_sec_with_a_manifest() {
        let files = [
            "tests/sec/x/reference.toml",
            "tests/sec/x/p/pair.toml",
            "tests/inventory/reference.toml",
            "tests/sec/y/pair.toml",
        ]
        .map(Path::new);
        let sets = sets(files.into_iter(), Path::new("tests/sec"));
        assert_eq!(sets, [PathBuf::from("tests/sec/x")]);
    }

    #[test]
    fn a_new_subject_or_a_new_inventory_needs_a_new_record() {
        let record = manifest(&text(AB)).unwrap().record;
        let set = Path::new("tests/sec/x");
        assert_eq!(stale(set, &record, A, "1 pairs"), [""; 0]);
        let problems = stale(set, &record, B, "2 pairs");
        assert_eq!(problems.len(), 2);
        assert!(
            problems[0].starts_with(&format!("the subject of the pair `p` has the SHA-256 {B}"))
        );
        assert!(problems[0].ends_with(
            "run `cargo xtask sec --external tests/sec/x` with the reference, and write its record into tests/sec/x/reference.toml"
        ));
        assert_eq!(
            problems[1],
            "the record of the last run in tests/sec/x/reference.toml gives `1 pairs`, and the inventory of the set gives `2 pairs`"
        );
    }
}
