// SPDX-License-Identifier: Apache-2.0
//! The external sets of pairs (#984). A directory of `tests/sec/` with a
//! manifest [`MANIFEST`] is a set whose reference the repository does not
//! hold, such as the Verilog that Chipyard generates (#673). The manifest
//! pins each file of the reference by its SHA-256, and their join in the
//! order of the manifest. A side whose file is the manifest reads the join.
//!
//! The normal run of `cargo xtask sec` runs no pair of a set. It checks the
//! guard of each set against the record of the last run with the
//! reference: the SHA-256 of the Verilog of the subject of each pair with no
//! edit, and the SHA-256 of the pair files and the maps of the set (#1019,
//! #1005). The run `cargo xtask sec --external <set>` reads the reference
//! from the directory that the environment variable of the manifest names.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use anyhow::{Context, Result, bail, ensure};
use regex::Regex;
use sha2::{Digest as _, Sha256};

/// The file name of the manifest of a set.
pub(crate) const MANIFEST: &str = "reference.toml";

/// The manifest of a set: the files of the reference.
#[derive(Debug)]
pub(crate) struct Manifest {
    /// The environment variable that names the directory of the files.
    pub(crate) variable: String,
    /// The name and the SHA-256 of each file, in the order of the join.
    files: Vec<(String, String)>,
    /// The SHA-256 of the join.
    joined: String,
    /// The chain of the set, if it has one.
    pub(crate) chain: Option<Chain>,
}

/// A pair of a set whose subject the guard does not build, and the pair of
/// the normal run that proves that subject equal to the subject of a pair
/// that the guard builds. The manifest states why the chain is sound.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Chain {
    /// The name of the pair of the set.
    pub(crate) pair: String,
    /// The directory of the proof from the root, outside the set.
    pub(crate) proof: PathBuf,
}

/// The record of the last run of a set with its reference, or what the
/// guard finds now.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Record {
    /// The SHA-256 of the Verilog of the subject of each pair of the set
    /// with no edit, by the name of the pair ([`guard_digest`]). The pair of
    /// the chain has none.
    pub(crate) subjects: BTreeMap<String, String>,
    /// The SHA-256 of the pair files and the maps of the set and of the
    /// proof of its chain ([`files_digest`]).
    pub(crate) files: String,
    /// The summary of the results of the run, with no time, or the summary
    /// of the inventory of the set.
    pub(crate) result: String,
}

/// The SHA-256 of `bytes`, in hexadecimal digits.
pub(crate) fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

/// The digest field of a package prefix of a module name, after its version
/// field: `rocket$0_1_0r$0h<digest>$Alu` for the module `Alu` of the package
/// `rocket` 0.1.0 (`Prefix::of` of `elab::names`). Only a package prefix has
/// a version field, so a digest of arguments never matches.
static PACKAGE_DIGEST: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(\$[0-9]+_[0-9]+_[0-9]+r)\$0h[0-9a-f]+\$").unwrap_or_else(|e| unreachable!("{e}"))
});

/// The SHA-256 of the Verilog `text` of the subject of a guard, with no
/// digest of a package in a name. The digest of a package covers each file
/// of the package, so a change of one member renames the modules of each
/// other member, with no change of their logic. A digest of the arguments of
/// a module stays, because it tells two instantiations apart.
pub(crate) fn guard_digest(text: &str) -> String {
    sha256(PACKAGE_DIGEST.replace_all(text, "${1}$$0h$$").as_bytes())
}

/// The text of the key `key` of `table`.
fn string(table: &toml::Table, key: &str) -> Result<String> {
    let value = table.get(key).and_then(toml::Value::as_str);
    value
        .map(str::to_owned)
        .with_context(|| format!("no text `{key}`"))
}

/// The SHA-256 of the key `key` of `table`.
fn digest(table: &toml::Table, key: &str) -> Result<String> {
    let value = string(table, key)?;
    let hex = value
        .bytes()
        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
    ensure!(
        value.len() == 64 && hex,
        "`{key}` is no SHA-256 of 64 hexadecimal digits"
    );
    Ok(value)
}

/// Reads the text `text` of a manifest.
pub(crate) fn manifest(text: &str) -> Result<Manifest> {
    let table: toml::Table = text.parse()?;
    let list = table.get("file").and_then(toml::Value::as_array);
    let list = list.context("no list `file`")?;
    let mut files = Vec::new();
    for file in list {
        let file = file.as_table().context("`file` is no list of tables")?;
        files.push((string(file, "name")?, digest(file, "sha256")?));
    }
    ensure!(!files.is_empty(), "the list `file` is empty");
    let chain = match table.get("chain") {
        None => None,
        Some(chain) => {
            let chain = chain.as_table().context("`chain` is no table")?;
            Some(Chain {
                pair: string(chain, "pair")?,
                proof: PathBuf::from(string(chain, "proof")?),
            })
        }
    };
    Ok(Manifest {
        variable: string(&table, "variable")?,
        files,
        joined: digest(&table, "joined")?,
        chain,
    })
}

/// Reads the record of the last run, the table `run` of the text `text` of
/// a manifest. Only the guard reads it: a run with the reference makes a
/// new record.
pub(crate) fn record(text: &str) -> Result<Record> {
    let table: toml::Table = text.parse()?;
    let run = table.get("run").and_then(toml::Value::as_table);
    let run = run.context("no table `run`")?;
    // A person reads the date and the commit of the run; the tool needs them present.
    string(run, "date")?;
    string(run, "commit")?;
    let list = run.get("subjects").and_then(toml::Value::as_table);
    let list = list.context("no table `run.subjects`")?;
    let mut subjects = BTreeMap::new();
    for pair in list.keys() {
        subjects.insert(pair.clone(), digest(list, pair)?);
    }
    ensure!(!subjects.is_empty(), "the table `run.subjects` is empty");
    Ok(Record {
        subjects,
        files: digest(run, "files")?,
        result: string(run, "result")?,
    })
}

/// The text of the table `run` of a manifest for `record`, with the date
/// `date` and the commit `commit` of the run.
pub(crate) fn record_text(record: &Record, date: &str, commit: &str) -> String {
    let mut text = format!(
        "[run]\ndate = \"{date}\"\ncommit = \"{commit}\"\nresult = \"{}\"\nfiles = \"{}\"\n\n[run.subjects]\n",
        record.result, record.files
    );
    for (pair, digest) in &record.subjects {
        let _ = writeln!(text, "{pair} = \"{digest}\"");
    }
    text
}

/// The SHA-256 of the files `files`, each a path from the root and its
/// bytes, in their order. It is the SHA-256 of one line for each file, as
/// `sha256sum` prints it: the SHA-256 of the bytes, two spaces, and the
/// path. Thus a new name changes it too.
pub(crate) fn files_digest(files: &[(PathBuf, Vec<u8>)]) -> String {
    let mut lines = String::new();
    for (path, bytes) in files {
        let _ = writeln!(lines, "{}  {}", sha256(bytes), path.display());
    }
    sha256(lines.as_bytes())
}

/// The problem of the chain `chain` of the set `set` when the inventory
/// `inventory` of the normal run does not give `PASS` for its proof. The
/// audit of the normal run compares that inventory with the lines of the
/// run, so a proof that fails in the run also fails the run.
pub(crate) fn unproven(set: &Path, chain: &Chain, inventory: &str) -> Option<String> {
    let name = chain
        .proof
        .file_name()
        .unwrap_or_default()
        .to_string_lossy();
    let pass = format!("PASS {name}:");
    if inventory.lines().any(|line| line.starts_with(&pass)) {
        return None;
    }
    Some(format!(
        "the proof `{name}` of the chain of {} does not pass in {}, so the record does not cover the subject of the pair `{}`",
        set.join(MANIFEST).display(),
        crate::paths::sec_inventory().display(),
        chain.pair
    ))
}

/// The lines of the map text `text` that give the ports of the subject: each
/// `drop`, `free`, `tie`, and `constant` line of the subject, and the subject
/// port of each `port` line, with no comment and single spaces. A `constant`
/// line counts with its value, so the two maps of a chain claim one value.
fn subject_lines(text: &str) -> BTreeSet<String> {
    let mut lines = BTreeSet::new();
    for line in text.lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        match words.as_slice() {
            ["drop" | "free" | "tie" | "constant", "subject", ..] => {
                lines.insert(words.join(" "));
            }
            ["port", _, port, ..] => {
                lines.insert(format!("port {port}"));
            }
            _ => {}
        }
    }
    lines
}

/// The problem of the chain `chain` when the map `ours` of its pair and the
/// map `theirs` of its proof give other ports of the subject. Then the proof
/// does not compare each output that the pair compares. The problem names
/// the first line of one map with no partner in the other.
pub(crate) fn other_ports(chain: &Chain, ours: &str, theirs: &str) -> Option<String> {
    let (ours, theirs) = (subject_lines(ours), subject_lines(theirs));
    let first = ours.symmetric_difference(&theirs).next()?;
    Some(format!(
        "the maps of the pair `{}` and of the proof {} of the chain give other ports of the subject: the line `{first}` has no partner in the other map",
        chain.pair,
        chain.proof.display()
    ))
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

/// The problems of the record `record` of the set `set` against what the
/// guard finds now, `found`, with the summary of the inventory of the set.
/// Each difference of a digest needs a new run with the reference.
pub(crate) fn stale(set: &Path, record: &Record, found: &Record) -> Vec<String> {
    let manifest = set.join(MANIFEST);
    let manifest = manifest.display();
    let remedy = format!(
        "run `cargo xtask sec --external {}` with the reference, and write its record into {manifest}",
        set.display()
    );
    let mut problems = Vec::new();
    for (pair, digest) in &found.subjects {
        match record.subjects.get(pair) {
            Some(recorded) if recorded == digest => {}
            Some(recorded) => problems.push(format!(
                "the subject of the pair `{pair}` changed since the recorded run: its Verilog has the SHA-256 {digest}, and the record has {recorded}: {remedy}"
            )),
            None => problems.push(format!(
                "the subject of the pair `{pair}` has no SHA-256 in the record of the last run: {remedy}"
            )),
        }
    }
    for pair in record.subjects.keys() {
        if !found.subjects.contains_key(pair) {
            problems.push(format!(
                "the record of the last run names the subject of the pair `{pair}`, and the set has no pair `{pair}` with no edit: {remedy}"
            ));
        }
    }
    if found.files != record.files {
        problems.push(format!(
            "the pair files or the maps changed since the recorded run: they have the SHA-256 {}, and the record has {}: {remedy}",
            found.files, record.files
        ));
    }
    if found.result != record.result {
        problems.push(format!(
            "the record of the last run in {manifest} gives `{}`, and the inventory of the set gives `{}`",
            record.result, found.result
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
    fn the_guard_keeps_each_digest_of_arguments() {
        let text = |package: &str, argument: &str| {
            format!("module rocket$0_1_0r$0h{package}$Core$0h{argument}();\n")
        };
        let one = guard_digest(&text("335533642d9aeda6", "0123456789abcdef"));
        assert_eq!(
            one,
            guard_digest(&text("fb4dd22446910042", "0123456789abcdef"))
        );
        assert_ne!(
            one,
            guard_digest(&text("335533642d9aeda6", "fedcba9876543210"))
        );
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

    /// A record of the subjects `subjects` and the files digest `files`,
    /// with the result `1 pairs`.
    fn record_of(subjects: &[(&str, &str)], files: &str) -> Record {
        Record {
            subjects: subjects
                .iter()
                .map(|(pair, digest)| ((*pair).to_owned(), (*digest).to_owned()))
                .collect(),
            files: files.to_owned(),
            result: "1 pairs".to_owned(),
        }
    }

    #[test]
    fn a_manifest_can_name_a_chain() {
        let chain = "[chain]\npair = \"library\"\nproof = \"tests/sec/records\"\n";
        let found = manifest(&format!("{}{chain}", text(AB))).unwrap().chain;
        let chain = Chain {
            pair: "library".to_owned(),
            proof: PathBuf::from("tests/sec/records"),
        };
        assert_eq!(found, Some(chain));
        assert_eq!(manifest(&text(AB)).unwrap().chain, None);
        let error = manifest(&format!("chain = 1\n{}", text(AB))).unwrap_err();
        assert_eq!(error.to_string(), "`chain` is no table");
    }

    #[test]
    fn a_record_gives_a_digest_for_each_subject_and_one_for_the_files() {
        let one = record_of(&[("alu", A), ("pmp", B)], AB);
        let text = record_text(&one, "2027-01-01", "c0ffee");
        assert!(text.starts_with("[run]\ndate = \"2027-01-01\"\ncommit = \"c0ffee\"\n"));
        assert!(text.ends_with(&format!("[run.subjects]\nalu = \"{A}\"\npmp = \"{B}\"\n")));
        assert_eq!(record(&text).unwrap(), one);
        let error = |text: &str| record(text).unwrap_err().to_string();
        let empty = record_text(&record_of(&[], AB), "d", "c");
        assert_eq!(error(&empty), "the table `run.subjects` is empty");
        let bad = text.replace(&format!("pmp = \"{B}\""), "pmp = \"b\"");
        assert_eq!(error(&bad), "`pmp` is no SHA-256 of 64 hexadecimal digits");
        let none = text.replace("[run.subjects]", "[run.other]");
        assert_eq!(error(&none), "no table `run.subjects`");
        assert_eq!(error("[other]\n"), "no table `run`");
    }

    #[test]
    fn the_files_digest_covers_each_text_and_each_path() {
        let files = [
            (PathBuf::from("s/p/map.txt"), b"a".to_vec()),
            (PathBuf::from("s/p/pair.toml"), b"b".to_vec()),
        ];
        let lines = format!("{A}  s/p/map.txt\n{B}  s/p/pair.toml\n");
        assert_eq!(files_digest(&files), sha256(lines.as_bytes()));
        let mut renamed = files.clone();
        renamed[0].0 = PathBuf::from("s/q/map.txt");
        assert_ne!(files_digest(&renamed), files_digest(&files));
        let mut edited = files.clone();
        edited[0].1 = b"c".to_vec();
        assert_ne!(files_digest(&edited), files_digest(&files));
    }

    #[test]
    fn a_changed_subject_or_file_needs_a_new_record() {
        let set = Path::new("tests/sec/x");
        let recorded = record_of(&[("alu", A), ("pmp", A)], AB);
        assert_eq!(stale(set, &recorded, &recorded), [""; 0]);
        let remedy = "run `cargo xtask sec --external tests/sec/x` with the reference, and write its record into tests/sec/x/reference.toml";
        let found = record_of(&[("alu", A), ("pmp", B)], AB);
        assert_eq!(
            stale(set, &recorded, &found),
            [format!(
                "the subject of the pair `pmp` changed since the recorded run: its Verilog has the SHA-256 {B}, and the record has {A}: {remedy}"
            )]
        );
        let found = record_of(&[("alu", A), ("rvc", A)], B);
        assert_eq!(
            stale(set, &recorded, &found),
            [
                format!(
                    "the subject of the pair `rvc` has no SHA-256 in the record of the last run: {remedy}"
                ),
                format!(
                    "the record of the last run names the subject of the pair `pmp`, and the set has no pair `pmp` with no edit: {remedy}"
                ),
                format!(
                    "the pair files or the maps changed since the recorded run: they have the SHA-256 {B}, and the record has {AB}: {remedy}"
                ),
            ]
        );
        let mut found = record_of(&[("alu", A), ("pmp", A)], AB);
        found.result = "2 pairs".to_owned();
        assert_eq!(
            stale(set, &recorded, &found),
            [
                "the record of the last run in tests/sec/x/reference.toml gives `1 pairs`, and the inventory of the set gives `2 pairs`"
            ]
        );
    }

    #[test]
    fn the_proof_of_a_chain_must_pass_in_the_inventory() {
        let chain = Chain {
            pair: "library".to_owned(),
            proof: PathBuf::from("tests/sec/rocket_records"),
        };
        let set = Path::new("tests/sec/x");
        let pass = "PASS other: a proof\nPASS rocket_records: a proof by `abc pdr`\n";
        assert_eq!(unproven(set, &chain, pass), None);
        let problem = "the proof `rocket_records` of the chain of tests/sec/x/reference.toml does not pass in tests/inventory/sec.txt, so the record does not cover the subject of the pair `library`";
        let fail = "FAIL rocket_records: a counterexample\nPASS rocket_records_pdr: a proof\n";
        assert_eq!(unproven(set, &chain, fail).as_deref(), Some(problem));
        assert_eq!(unproven(set, &chain, "").as_deref(), Some(problem));
    }

    #[test]
    fn the_maps_of_a_chain_give_the_same_ports_of_the_subject() {
        let chain = Chain {
            pair: "library".to_owned(),
            proof: PathBuf::from("tests/sec/records"),
        };
        let ours = "# a comment\nport io_a a\ndrop subject b\ntie subject c 0\nfree subject d\n\
                    shared r q\ndrop reference e\n";
        let theirs =
            "port a_flat  a\nfree subject d\ntie subject c 0\ndrop subject b\nshared s q\n";
        assert_eq!(other_ports(&chain, ours, theirs), None);
        let weaker = theirs.replace("port a_flat  a", "drop subject a");
        assert_eq!(
            other_ports(&chain, ours, &weaker).as_deref(),
            Some(
                "the maps of the pair `library` and of the proof tests/sec/records of the chain give other ports of the subject: the line `drop subject a` has no partner in the other map"
            )
        );
        let tie = theirs.replace("tie subject c 0", "tie subject c 1");
        assert!(other_ports(&chain, ours, &tie).is_some());
    }

    #[test]
    fn the_maps_of_a_chain_claim_the_same_constants() {
        let chain = Chain {
            pair: "library".to_owned(),
            proof: PathBuf::from("tests/sec/records"),
        };
        let ours = "port io_a a\nconstant subject b 0\ndrop subject c\n";
        let theirs = "constant  subject b 0\nport a_flat a\ndrop subject c\n";
        assert_eq!(other_ports(&chain, ours, theirs), None);
        let other = theirs.replace("subject b 0", "subject b 1");
        assert_eq!(
            other_ports(&chain, ours, &other).as_deref(),
            Some(
                "the maps of the pair `library` and of the proof tests/sec/records of the chain give other ports of the subject: the line `constant subject b 0` has no partner in the other map"
            )
        );
        let unclaimed = "port a_flat a\ndrop subject c\n";
        assert!(other_ports(&chain, ours, unclaimed).is_some());
    }
}
