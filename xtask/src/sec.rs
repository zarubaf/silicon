// SPDX-License-Identifier: Apache-2.0
//! `cargo xtask sec`: the sequential equivalence of two modules, in the form
//! of the design of the Chipyard equivalence
//! (`doc/design/2026-12-22-chipyard-equivalence.md`, section 4). It is a
//! validation by external tools, not a proof in Lean.
//!
//! Each directory of `tests/sec/` with a file `pair.toml` is one pair. The
//! file names a reference and a subject, each with its top, its clock, and
//! its reset. A side with no key `reset` has no reset, and then the other
//! side has none too. The key `reset_low = true` marks a reset that acts on
//! 0. A side is a Verilog file, or a Silicon file that `silicon build` turns
//! into one. Each other port needs a partner of the same name, width, and
//! direction on the other side. The key `map` names the register map
//! ([`map`]). With the key `names = true`, the register map comes from the
//! Verilog name maps of two Silicon sides ([`names`]), and the lines of `map`
//! replace generated pairs.
//!
//! The command prints one line for each pair, with one of five classes:
//!
//! - `PASS`: an engine proves the obligation for all time, by an induction
//!   step or by `abc pdr`, and the cover holds. The pair has no start pair.
//! - `CONDITIONAL`: the same proof for a pair with a start relation. It holds
//!   only if each start pair holds equal values in cycle 1, and no engine
//!   proves that condition: the shared value of cycle 1 replaces the update
//!   of cycle 0, which can read the free start state. Rule 4 of the map is a
//!   necessary check of the condition, not a proof. Thus the class is no
//!   `PASS`.
//! - `FAIL`: a check with no engine finds a fault, or an engine gives a
//!   counterexample.
//! - `EXEMPT`: a check with no engine finds a fault, and the pair states a
//!   reason with the key `exempt`.
//! - `UNKNOWN`: no engine gives a result. A bounded check that passes is not
//!   a proof.
//!
//! The lines must equal the inventory `tests/inventory/sec.txt`.

mod engine;
mod map;
mod miter;
mod names;
mod pattern;
mod rtlil;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use anyhow::{Context, Result, anyhow, bail, ensure};
use core_ir::check::check;
use core_ir::text::parse;

use crate::repo::Repo;
use crate::{paths, silicon};
use engine::Status;

/// The engines of `sby` in the order of their runs. Each one gives a proof
/// for all time or no proof. The first result ends the runs.
const ENGINES: [&str; 2] = ["smtbmc yices", "abc pdr"];

/// One side of a pair.
struct Source {
    /// A `.sv` file, or a `.si` file for `silicon build`.
    file: PathBuf,
    /// The module of a `.sv` file, or the top selection of a `.si` file.
    top: String,
    clock: String,
    /// The reset input, if the side has one.
    reset: Option<String>,
    /// Whether the reset acts on 0.
    low: bool,
}

/// The file `pair.toml` of one pair.
struct Pair {
    sides: [Source; 2],
    map: Option<PathBuf>,
    /// Whether the register map comes from the Verilog name maps.
    names: bool,
    /// The engines of [`ENGINES`] that run.
    engines: Vec<String>,
    exempt: Option<String>,
}

/// Reads the text `text` of the file `pair.toml` in the directory `dir`.
fn pair(dir: &Path, text: &str) -> Result<Pair> {
    let table: toml::Table = text.parse()?;
    let string = |table: &toml::Table, key: &str| {
        let value = table.get(key).and_then(toml::Value::as_str);
        value
            .map(str::to_owned)
            .with_context(|| format!("no text `{key}`"))
    };
    let side = |key: &str| {
        let table = table.get(key).and_then(toml::Value::as_table);
        let table = table.with_context(|| format!("no table `{key}`"))?;
        let (file, top) = (dir.join(string(table, "file")?), string(table, "top")?);
        let clock = string(table, "clock")?;
        let reset = match table.get("reset") {
            None => None,
            Some(_) => Some(string(table, "reset")?),
        };
        let low = table.get("reset_low").and_then(toml::Value::as_bool);
        anyhow::Ok(Source {
            file,
            top,
            clock,
            reset,
            low: low.unwrap_or(false),
        })
    };
    let engines = match table.get("engines").and_then(toml::Value::as_array) {
        None => ENGINES.map(str::to_owned).to_vec(),
        Some(names) => names
            .iter()
            .map(|n| n.as_str().unwrap_or_default().to_owned())
            .collect(),
    };
    if let Some(engine) = engines.iter().find(|e| !ENGINES.contains(&e.as_str())) {
        bail!("`{engine}` is no engine");
    }
    let sides = [side("reference")?, side("subject")?];
    let map = string(&table, "map").ok().map(|file| dir.join(file));
    Ok(Pair {
        sides,
        map,
        names: table.get("names").and_then(toml::Value::as_bool) == Some(true),
        engines,
        exempt: string(&table, "exempt").ok(),
    })
}

/// The Verilog file and the top module of `source`. `silicon build` writes
/// the file of a Silicon source into `dir`.
fn emitted(source: &Source, silicon: &Path, dir: &Path) -> Result<(PathBuf, String)> {
    if source.file.extension().is_none_or(|e| e != "si") {
        return Ok((source.file.clone(), source.top.clone()));
    }
    let prefix = dir.join("emitted");
    let mut build = Command::new(silicon);
    build
        .arg("build")
        .arg(&source.file)
        .args(["--top", &source.top]);
    let out = build
        .arg("--no-validate")
        .arg("--out")
        .arg(&prefix)
        .output()?;
    let error = String::from_utf8_lossy(&out.stderr);
    ensure!(out.status.success(), "`silicon build` fails:\n{error}");
    let models = prefix.with_extension("models.sv");
    ensure!(
        !models.exists(),
        "the design has a memory: not in this version"
    );
    let sil = std::fs::read_to_string(prefix.with_extension("sil"))?;
    let design = parse(&sil).and_then(|ast| check(&ast));
    let design = design.map_err(|e| anyhow!("the core design of `build`: {e}"))?;
    let top = design.modules().get(design.top().index());
    let top = top.context("the core design of `build` has no top")?;
    Ok((prefix.with_extension("sv"), top.name().to_owned()))
}

/// Sets `unset` of each register of the side `read` that is in a start pair
/// of `pairs`, when a proof shows that the reset does not set it (rule 4).
/// `plain` is the RTLIL of the side, `index` the side, and `source` its pair
/// description. A side with no reset input has no reset that sets a
/// register. A register whose cone does not hold the reset has its proof
/// with no solver ([`rtlil::read_by`]). Each other register gets the query of
/// [`engine::reset_sets`].
fn prove_starts(
    dir: &Path,
    (index, source, plain): (usize, &Source, &str),
    pairs: &[map::Pair],
    read: &mut rtlil::Side,
) -> Result<()> {
    let names: Vec<&str> = read.registers.iter().map(|r| r.name.as_str()).collect();
    let known: BTreeSet<&str> = names.iter().copied().collect();
    let starts = pairs.iter().filter(|p| p.kind == map::Kind::Start);
    let starts = starts.map(|p| [p.reference.as_str(), p.subject.as_str()][index]);
    let starts: Vec<&str> = starts.filter(|s| known.contains(s)).collect();
    if starts.is_empty() {
        return Ok(());
    }
    let mut queried = Vec::new();
    if let Some(reset) = &source.reset {
        let readers = rtlil::read_by(plain, reset)?;
        queried.extend(starts.iter().filter(|s| readers.contains(**s)).copied());
    }
    let asked: BTreeSet<&str> = queried.iter().copied().collect();
    let mut proved: BTreeSet<&str> = starts
        .iter()
        .filter(|s| !asked.contains(*s))
        .copied()
        .collect();
    if let (Some(reset), false) = (&source.reset, queried.is_empty()) {
        let inputs = read.ports.iter().filter(|p| p.2);
        let inputs: Vec<(&str, usize)> = inputs.map(|p| (p.0.as_str(), p.1)).collect();
        let controls = (source.clock.as_str(), reset.as_str(), source.low);
        let proofs = engine::reset_sets(dir, index, controls, &inputs, &names, &queried)?;
        let found = queried.iter().zip(proofs).filter(|(_, proof)| *proof);
        proved.extend(found.map(|(start, _)| *start));
    }
    for register in &mut read.registers {
        register.unset = proved.contains(&register.name.as_str());
    }
    Ok(())
}

/// The register map of `pair` from the Verilog name maps of its two Silicon
/// sides, which `silicon build` writes into `dir`. A line of the file `map`
/// replaces the generated pairs of its registers. The clock and the reset of
/// each side must equal those of its map.
fn name_pairs(pair: &Pair, silicon: &Path, dir: &Path) -> Result<Vec<map::Pair>> {
    let mut maps = Vec::new();
    for source in &pair.sides {
        let (file, _) = emitted(source, silicon, dir)?;
        let map = std::fs::read_to_string(file.with_extension("svnames"));
        let side = names::side(&map.context("the key `names` needs two Silicon sides")?)?;
        ensure!(
            (&side.clock, Some(&side.reset)) == (&source.clock, source.reset.as_ref()),
            "the name map gives the clock `{}` and the reset `{}`",
            side.clock,
            side.reset
        );
        maps.push(side);
    }
    let [reference, subject] = maps.as_slice() else {
        bail!("a pair has two sides");
    };
    let hand = match &pair.map {
        Some(file) => map::parse(&std::fs::read_to_string(file)?)?,
        None => Vec::new(),
    };
    names::pairs(reference, subject, hand)
}

/// The result line of the pair `pair` with the name `name`. The files of
/// the tools go to `dir`.
fn compare(name: &str, pair: &Pair, silicon: &Path, dir: &Path) -> Result<String> {
    std::fs::create_dir_all(dir)?;
    let pairs = match &pair.map {
        _ if pair.names => name_pairs(pair, silicon, dir)?,
        Some(file) => map::parse(&std::fs::read_to_string(file)?)?,
        None => Vec::new(),
    };
    let mut sides = Vec::new();
    let mut faults = Vec::new();
    if pair.sides[0].reset.is_some() != pair.sides[1].reset.is_some() {
        faults.push("one side has a reset, and the other has none".to_owned());
    }
    for (index, source) in pair.sides.iter().enumerate() {
        let (file, top) = emitted(source, silicon, dir)?;
        let side = ["reference", "subject"][index];
        let plain = match engine::read_side(dir, &file, &top, index) {
            Ok(plain) => plain,
            Err(error) => {
                // The output of Yosys has paths, so it is not a part of the result line.
                println!("{error:#}");
                faults.push(format!("{side}: Yosys rejects the text"));
                continue;
            }
        };
        match rtlil::read(&plain, &source.clock, source.reset.as_deref())? {
            Ok(mut read) => {
                if let Some(reset) = &source.reset {
                    let probe = engine::reset_probe(dir, index, reset, !source.low)?;
                    rtlil::resets(&probe, &mut read)?;
                }
                prove_starts(dir, (index, source, &plain), &pairs, &mut read)?;
                sides.push(read);
            }
            Err(fault) => faults.push(format!("{side}: {fault}")),
        }
    }
    if let [reference, subject] = sides.as_slice() {
        faults.extend(miter::port_fault(&reference.ports, &subject.ports));
        faults.extend(map::faults(&pairs, reference, subject));
    }
    let ([reference, subject], true) = (sides.as_slice(), faults.is_empty()) else {
        let faults = faults.join("; ");
        return Ok(match &pair.exempt {
            Some(reason) => format!("EXEMPT {name}: no engine: {faults}; the reason: {reason}"),
            None => format!("FAIL {name}: no engine: {faults}"),
        });
    };
    ensure!(
        pair.exempt.is_none(),
        "the pair is exempt, and no check with no engine fails"
    );
    let controls = pair
        .sides
        .each_ref()
        .map(|s| (s.clock.as_str(), s.reset.as_deref(), s.low));
    let miter = miter::miter([reference, subject], controls, &pairs);
    engine::build(dir, &miter)?;
    let starts = pairs.iter().filter(|p| p.kind == map::Kind::Start);
    let starts: Vec<String> = starts
        .map(|p| format!("`{}`/`{}`", p.reference, p.subject))
        .collect();
    let record = format!(
        "the cover reaches cycle 2; the start relation: [{}]",
        starts.join(", ")
    );
    let (status, reached) = engine::sby(dir, "cover", "cover", ENGINES[0])?;
    if status == Status::Unknown {
        return Ok(format!(
            "UNKNOWN {name}: the cover run reached its time limit"
        ));
    }
    if status != Status::Pass || !reached.contains(&(miter::COVER.to_owned(), 2)) {
        return Ok(format!(
            "FAIL {name}: no trace reaches cycle 2: the assumption removes each trace"
        ));
    }
    for (index, solver) in pair.engines.iter().enumerate() {
        let (status, mut failed) = engine::sby(dir, &format!("prove{index}"), "prove", solver)?;
        // The first cycle with a difference, and an output before a pair.
        failed.sort_by_key(|(label, cycle)| (*cycle, label.starts_with("inv_")));
        match (status, failed.first()) {
            (Status::Pass, _) => {
                return Ok(proof_line(name, solver, !starts.is_empty(), &record));
            }
            (Status::Unknown, _) => {}
            (Status::Fail, None) => bail!("`{solver}` gives a counterexample with no assertion"),
            (Status::Fail, Some((label, cycle))) => {
                let what = miter.labels.iter().find(|(known, _)| known == label);
                let (_, what) = what.with_context(|| format!("`{label}` is no assertion"))?;
                let found =
                    format!("a counterexample of `{solver}`: {what} differs in cycle {cycle}");
                return Ok(format!("FAIL {name}: {found}; {record}"));
            }
        }
    }
    let (engines, depth) = (pair.engines.join("` or `"), engine::DEPTH);
    let found = format!("no proof by `{engines}`: a bounded check of {depth} cycles is no proof");
    Ok(format!("UNKNOWN {name}: {found}; {record}"))
}

/// The result line of a proof of the pair `name` by `solver`. A proof with
/// a start relation (`conditional`) holds only under the condition that each
/// start pair holds equal values in cycle 1, so it is no `PASS`.
fn proof_line(name: &str, solver: &str, conditional: bool, record: &str) -> String {
    if conditional {
        let condition = "if each start pair holds equal values in cycle 1";
        format!("CONDITIONAL {name}: a proof by `{solver}` {condition}; {record}")
    } else {
        format!("PASS {name}: a proof by `{solver}`; {record}")
    }
}

/// The count of the result lines `lines` and of each class. A `CONDITIONAL`
/// line is no `PASS`, and an `EXEMPT` line is no evidence: no engine ran on
/// its pair.
fn summary(lines: &[String]) -> String {
    let count = |class: &str| {
        let prefix = format!("{class} ");
        lines.iter().filter(|l| l.starts_with(&prefix)).count()
    };
    format!(
        "{} pairs: {} PASS, {} CONDITIONAL, {} FAIL, {} UNKNOWN, {} EXEMPT with no evidence",
        lines.len(),
        count("PASS"),
        count("CONDITIONAL"),
        count("FAIL"),
        count("UNKNOWN"),
        count("EXEMPT")
    )
}

/// The problems of the result lines `lines` against the inventory `text`.
/// An error is a problem also when the inventory lists it.
fn audit(text: &str, lines: &[String]) -> Vec<String> {
    let listed: Vec<&str> = text.lines().collect();
    let unlisted = |l: &&String| !listed.contains(&l.as_str()) || l.starts_with("ERROR ");
    let absent = listed
        .iter()
        .filter(|l| !lines.iter().any(|line| line == *l));
    let unlisted = lines.iter().filter(unlisted);
    let unlisted = unlisted.map(|l| format!("the inventory does not list this result: {l}"));
    let absent = absent.map(|l| format!("a result of the inventory did not occur: {l}"));
    unlisted.chain(absent).collect()
}

/// Compares each pair of `tests/sec/` and prints one line for each. Returns
/// the differences between the lines and the inventory.
pub fn run(repo: &Repo) -> Result<Vec<String>> {
    engine::require()?;
    let silicon = silicon::build(&repo.root)?.context("`silicon` does not build")?;
    let work = tempfile::tempdir().context("cannot make a temporary directory")?;
    let start = Instant::now();
    let mut lines = Vec::new();
    for file in repo.files.iter().map(|f| &f.path) {
        let (Some(dir), true) = (file.parent(), file.ends_with("pair.toml")) else {
            continue;
        };
        if !dir.starts_with(paths::sec_dir()) {
            continue;
        }
        let clock = Instant::now();
        let name = dir.file_name().unwrap_or_default().to_string_lossy();
        let pair = pair(&repo.root.join(dir), &repo.read(file)?);
        let line = pair.and_then(|pair| compare(&name, &pair, &silicon, &work.path().join(&*name)));
        let line = line.unwrap_or_else(|e| format!("ERROR {name}: {e:#}"));
        println!("{line} ({:.1} s)", clock.elapsed().as_secs_f64());
        lines.push(line);
    }
    ensure!(
        !lines.is_empty(),
        "no pair in {}",
        paths::sec_dir().display()
    );
    let seconds = start.elapsed().as_secs_f64();
    let inventory = paths::sec_inventory();
    println!(
        "sec: {} in {seconds:.1} s, against {}",
        summary(&lines),
        inventory.display()
    );
    Ok(audit(&repo.read(&inventory)?, &lines))
}

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;

    use super::*;

    /// The name of the register `index` of a chain: a long path, as in a
    /// flat hierarchy, so a comparison of two names reads many bytes.
    fn link(prefix: &str, index: usize) -> String {
        format!("{prefix}{}r{index:06}", "unit.stage.".repeat(8))
    }

    /// The cells and the wires of a chain of `count` registers of 8 bits,
    /// in the RTLIL that Yosys writes. Each register reads the one before it.
    /// Each even register has a reset through a `$mux`, and with `probe` its
    /// `D` input is 0, as after the reset probe.
    fn chain(prefix: &str, count: usize, probe: bool) -> String {
        let mut text = String::new();
        for index in 0..count {
            let name = link(prefix, index);
            let before = match index {
                0 => "\\d".to_owned(),
                _ => format!("\\{}", link(prefix, index - 1)),
            };
            let _ = writeln!(
                text,
                "  wire width 8 \\{name}\n  wire width 8 ${prefix}d{index}"
            );
            let d = match (index % 2, probe) {
                (0, true) => "8'00000000".to_owned(),
                (0, false) => format!("${prefix}d{index}"),
                _ => before.clone(),
            };
            let _ = write!(
                text,
                "  cell $dff ${prefix}f{index}\n    parameter \\WIDTH 8\n    \
                 parameter \\CLK_POLARITY 1'1\n    connect \\D {d}\n    \
                 connect \\Q \\{name}\n    connect \\CLK \\clock\n  end\n  \
                 cell $mux ${prefix}m{index}\n    parameter \\WIDTH 8\n    \
                 connect \\A {before}\n    connect \\B 8'00000000\n    \
                 connect \\S \\reset\n    connect \\Y ${prefix}d{index}\n  end\n"
            );
        }
        text
    }

    /// A side with a chain of `count` registers.
    fn chain_side(count: usize, probe: bool) -> String {
        let ports = "module \\m\n  wire input 1 \\clock\n  wire input 2 \\reset\n  \
                     wire width 8 input 3 \\d\n  wire width 8 output 4 \\q\n";
        let last = link("", count - 1);
        format!(
            "{ports}{}  connect \\q \\{last}\nend\n",
            chain("", count, probe)
        )
    }

    /// A guard against a step of the tool whose work grows with the square of
    /// the registers, such as a search of the text for each register. The
    /// steps with no Yosys run on 50,000 registers of long names: the reading
    /// of a side, the reset bits, the cone of rule 4, the map rules, the
    /// miter, and the cut. They take about 6 s in a debug build. A search of
    /// the miter text for each register made the cut alone take 28 minutes on
    /// one host, so the time limit of the test runner (5 minutes) stops the
    /// test, and it fails. The test asserts no time of its own. A search of
    /// the registers for each register costs less, and one such step alone
    /// can stay below the limit.
    #[test]
    fn the_steps_with_no_yosys_grow_with_the_registers_not_their_square() {
        const COUNT: usize = 50_000;
        let plain = chain_side(COUNT, false);
        let mut side = rtlil::read(&plain, "clock", Some("reset"))
            .unwrap()
            .unwrap();
        rtlil::resets(&chain_side(COUNT, true), &mut side).unwrap();
        let pair = |kind, index| map::Pair {
            kind,
            reference: link("", index),
            subject: link("", index),
        };
        // Each odd register has no reset in its cone, so rule 4 needs no Yosys.
        let pairs: Vec<map::Pair> = (0..COUNT)
            .map(|i| pair([map::Kind::Invariant, map::Kind::Start][i % 2], i))
            .collect();
        let source = Source {
            file: PathBuf::new(),
            top: "m".to_owned(),
            clock: "clock".to_owned(),
            reset: Some("reset".to_owned()),
            low: false,
        };
        prove_starts(Path::new("."), (0, &source, &plain), &pairs, &mut side).unwrap();
        let reset = side.registers.iter().filter(|r| !r.reset.contains(&false));
        assert_eq!(reset.count(), COUNT / 2);
        assert_eq!(map::faults(&pairs, &side, &side), [""; 0]);
        let controls = [("clock", Some("reset"), false); 2];
        let miter = miter::miter([&side, &side], controls, &pairs);
        assert_eq!(miter.labels.len(), 1 + COUNT / 2);
        let flat = format!(
            "module \\{}\n{}{}end\n",
            miter::TOP,
            chain("R.", COUNT, false),
            chain("S.", COUNT, false)
        );
        let cut = rtlil::cut(&flat, &miter.cuts).unwrap();
        assert_eq!(cut.matches(" \\view_").count(), 2 * COUNT);
    }

    #[test]
    fn a_pair_file_gives_the_sides_and_the_engines() {
        let side = "file = \"a.sv\"\ntop = \"B()\"\nclock = \"clock$0clk\"\nreset = \"rst\"\n";
        let text = format!("map = \"map.txt\"\n[reference]\n{side}[subject]\n{side}");
        let pair = pair(Path::new("tests/sec/name"), &text).unwrap();
        let subject = &pair.sides[1];
        assert_eq!(subject.file, Path::new("tests/sec/name/a.sv"));
        assert_eq!(
            (&*subject.top, &*subject.clock, subject.reset.as_deref()),
            ("B()", "clock$0clk", Some("rst"))
        );
        assert_eq!(pair.map, Some(PathBuf::from("tests/sec/name/map.txt")));
        assert!(!subject.low);
        let low = text.replace("rst\"\n[subject]", "rst\"\nreset_low = true\n[subject]");
        let low = super::pair(Path::new("p"), &low).unwrap();
        assert!(low.sides[0].low && !low.sides[1].low);
        let bare = super::pair(Path::new("p"), &text.replace("reset = \"rst\"\n", "")).unwrap();
        assert_eq!(bare.sides.map(|s| s.reset), [None, None]);
        assert_eq!(
            (pair.engines, pair.exempt),
            (ENGINES.map(str::to_owned).to_vec(), None)
        );
        let limited = format!("engines = [\"abc pdr\"]\nexempt = \"#1: why\"\n{text}");
        let pair = super::pair(Path::new("p"), &limited).unwrap();
        assert_eq!(
            (pair.engines, pair.exempt),
            (vec!["abc pdr".to_owned()], Some("#1: why".to_owned()))
        );
        let error = |text: &str| super::pair(Path::new("p"), text).err().unwrap().to_string();
        assert_eq!(error("[reference]\n"), "no text `file`");
        assert_eq!(
            error(&format!("engines = [\"smtbmc\"]\n{text}")),
            "`smtbmc` is no engine"
        );
    }

    #[test]
    fn a_proof_with_a_start_relation_is_conditional() {
        assert_eq!(
            proof_line("p", "abc pdr", false, "r"),
            "PASS p: a proof by `abc pdr`; r"
        );
        assert_eq!(
            proof_line("p", "abc pdr", true, "r"),
            "CONDITIONAL p: a proof by `abc pdr` if each start pair holds equal values in \
             cycle 1; r"
        );
        let lines = ["PASS a", "CONDITIONAL b", "UNKNOWN c", "UNKNOWN d"].map(str::to_owned);
        assert_eq!(
            summary(&lines),
            "4 pairs: 1 PASS, 1 CONDITIONAL, 0 FAIL, 2 UNKNOWN, 0 EXEMPT with no evidence"
        );
    }

    #[test]
    fn a_line_that_differs_from_the_inventory_is_a_problem() {
        let lines = ["PASS a: x".to_owned(), "FAIL b: y".to_owned()];
        assert_eq!(audit("PASS a: x\nFAIL b: y\n", &lines), [""; 0]);
        let problems = [
            "the inventory does not list this result: FAIL b: y",
            "a result of the inventory did not occur: PASS b: y",
        ];
        assert_eq!(audit("PASS a: x\nPASS b: y\n", &lines), problems);
        let error = ["ERROR a: x".to_owned()];
        assert_eq!(audit("ERROR a: x\n", &error).len(), 1);
    }
}
