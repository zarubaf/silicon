// SPDX-License-Identifier: Apache-2.0
//! `cargo xtask sec`: the sequential equivalence of two modules, in the form
//! of the design of the Chipyard equivalence
//! (`doc/design/2026-12-22-chipyard-equivalence.md`, section 4). It is a
//! validation by external tools, not a proof in Lean.
//!
//! Each directory of `tests/sec/` with a file `pair.toml` is one pair. The
//! file names a reference and a subject, each with its top, its clock, and
//! its reset. The key `clocks` of a side names more clock inputs, and the
//! two sides pair them by position (the design, section 4.10). A pair with a
//! register with an asynchronous reset runs in steps too, also with one clock
//! (section 4.11). A side with no key `reset` has no reset, and then the
//! other side has none too. The key `reset_low = true` marks a reset that
//! acts on 0. A side is a Verilog file, or a Silicon file that `silicon build` turns
//! into one. The key `deps` of a Silicon side names its dependency map, so the
//! side can import a package. Each other port needs a partner of the same
//! name, width, and direction on the other side. The key `map` names the register map
//! ([`map`]). With the key `names = true`, the register map comes from the
//! Verilog name maps of two Silicon sides ([`names`]), and the lines of `map`
//! replace generated pairs.
//!
//! The command prints one line for each pair, with one of four classes:
//!
//! - `PASS`: an engine proves the obligation for all time, by an induction
//!   step or by `abc pdr`, and the cover holds. The line lists the pairs of
//!   power-on values, because the claim holds for this witness, and the
//!   number of bits with no line on each side. It lists the outputs of the
//!   key `after_reset`, which the miter compares only after the reset of
//!   cycle 0 (the design, section 4.14).
//! - `FAIL`: a check with no engine finds a fault, or an engine gives a
//!   counterexample.
//! - `EXEMPT`: a check with no engine finds a fault, and the pair states a
//!   reason with the key `exempt`.
//! - `UNKNOWN`: no engine gives a result. A bounded check that passes is not
//!   a proof.
//!
//! The lines must equal the inventory `tests/inventory/sec.txt`.

mod child;
mod engine;
mod map;
mod miter;
mod names;
mod pattern;
mod rtlil;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use anyhow::{Context, Result, anyhow, bail, ensure};
use core_ir::check::check;
use core_ir::text::parse;

use crate::repo::Repo;
use crate::{paths, silicon};
use engine::Status;
use rtlil::{End, Use};

/// The engines of `sby` in the order of their runs. Each one gives a proof
/// for all time or no proof. The first result ends the runs.
const ENGINES: [&str; 2] = ["smtbmc yices", "abc pdr"];

/// One side of a pair.
struct Source {
    /// A `.sv` file, or a `.si` file for `silicon build`.
    file: PathBuf,
    /// The module of a `.sv` file, or the top selection of a `.si` file.
    top: String,
    /// The clock inputs. The first one is the clock of the reset.
    clocks: Vec<String>,
    /// The reset input, if the side has one.
    reset: Option<String>,
    /// Whether the reset acts on 0.
    low: bool,
    /// The dependency map of a `.si` file that imports a package.
    deps: Option<PathBuf>,
}

impl Source {
    /// The names of the clock inputs.
    fn clock_names(&self) -> Vec<&str> {
        self.clocks.iter().map(String::as_str).collect()
    }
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
    /// The outputs that the miter compares only after the reset of cycle 0
    /// (the design, section 4.14).
    after_reset: Vec<String>,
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
        let mut clocks = vec![string(table, "clock")?];
        if let Some(more) = table.get("clocks") {
            let more = more.as_array().context("`clocks` is no list")?;
            for name in more {
                clocks.push(name.as_str().context("a clock is no text")?.to_owned());
            }
        }
        let reset = match table.get("reset") {
            None => None,
            Some(_) => Some(string(table, "reset")?),
        };
        let low = table.get("reset_low").and_then(toml::Value::as_bool);
        let deps = match table.get("deps") {
            None => None,
            Some(_) => Some(dir.join(string(table, "deps")?)),
        };
        if deps.is_some() && file.extension().is_none_or(|e| e != "si") {
            bail!("`deps` names the dependency map of a `.si` side, and `{key}` is no `.si` file");
        }
        anyhow::Ok(Source {
            file,
            top,
            clocks,
            reset,
            low: low.unwrap_or(false),
            deps,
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
    let mut after_reset = Vec::new();
    if let Some(names) = table.get("after_reset") {
        let names = names.as_array().context("`after_reset` is no list")?;
        for name in names {
            let name = name
                .as_str()
                .context("an output of `after_reset` is no text")?;
            after_reset.push(name.to_owned());
        }
    }
    Ok(Pair {
        sides,
        map,
        names: table.get("names").and_then(toml::Value::as_bool) == Some(true),
        engines,
        exempt: string(&table, "exempt").ok(),
        after_reset,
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
    if let Some(deps) = &source.deps {
        build.arg("--deps").arg(deps);
    }
    let out = build
        .arg("--no-validate")
        .arg("--out")
        .arg(&prefix)
        .output()?;
    ensure!(
        out.status.success(),
        "`silicon build` fails:\n{}",
        build_error(&out.stdout, &out.stderr)
    );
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

/// The message of a failed `silicon build`. `silicon` prints a diagnostic of
/// the source on stdout and a fault of the tool on stderr, so the message
/// holds both.
fn build_error(stdout: &[u8], stderr: &[u8]) -> String {
    let text = [stdout, stderr].map(String::from_utf8_lossy).concat();
    text.trim_end().to_owned()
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
        let map = map.context("the key `names` needs two Silicon sides")?;
        let side = names::side(&map, source.reset.as_deref())?;
        ensure!(
            (Some(&side.clock), Some(&side.reset))
                == (source.clocks.first(), source.reset.as_ref()),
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

/// The faults of the stand-ins `children` on the two read sides `sides`:
/// each side with its RTLIL and the module of each stand-in. Takes the pins
/// of the stand-ins out of the ports of each side.
fn stand_in_faults(children: &[[&str; 2]], sides: [&mut Read; 2], pair: &Pair) -> Vec<String> {
    let mut faults = Vec::new();
    let mut edges = Vec::new();
    for (line, paths) in children.iter().enumerate() {
        if let Some(fault) = child::same([&sides[0].2[line], &sides[1].2[line]]) {
            faults.push(format!("the child `{}`/`{}`: {fault}", paths[0], paths[1]));
        }
        edges.extend(child::inside(line, &sides[0].2[line]));
    }
    for (index, side) in sides.into_iter().enumerate() {
        let (read, plain, kept) = side;
        let instances: Vec<(&str, &child::Kept)> =
            children.iter().map(|c| c[index]).zip(kept.iter()).collect();
        let (found, paths) = child::parent(plain, &pair.sides[index].clock_names(), &instances);
        let side = ["reference", "subject"][index];
        faults.extend(found.into_iter().map(|fault| format!("{side}: {fault}")));
        edges.extend(paths);
        let pins: BTreeSet<String> = instances
            .iter()
            .flat_map(|(path, kept)| kept.pins.iter().map(move |p| format!("{path}.{}", p.0)))
            .collect();
        read.ports.retain(|port| !pins.contains(&port.0));
    }
    if let Some((line, pin)) = child::cycle(&edges) {
        let [r, s] = children[line];
        faults.push(format!(
            "a combinational cycle through the pin `{pin}` of the child `{r}`/`{s}`"
        ));
    }
    faults
}

/// The stand-in of the instances `paths` of a child with one text, the
/// module `kept`: each pin has one name on both sides.
fn one_text<'a>(paths: [&'a str; 2], kept: &child::Kept) -> miter::Child<'a> {
    let pin = |(name, width, input): &rtlil::Port| miter::Pin {
        names: [name.clone(), name.clone()],
        width: *width,
        input: *input,
    };
    miter::Child {
        paths,
        pins: kept.pins.iter().map(pin).collect(),
    }
}

/// One side as the checks read it: the ports and the registers, the RTLIL,
/// and the module of each stand-in.
type Read = (rtlil::Side, String, Vec<child::Kept>);

/// Reads the two sides of `pair` with the stand-ins `children` into `dir`.
/// Returns each side that has no fault, the faults, and the causes of the
/// steps. With no cause, the engine has one step in each cycle.
fn read_sides(
    pair: &Pair,
    children: &[[&str; 2]],
    silicon: &Path,
    dir: &Path,
) -> Result<(Vec<Read>, Vec<String>, Vec<String>)> {
    let mut sides = Vec::new();
    let mut clocked = BTreeSet::new();
    let mut faults = Vec::new();
    if pair.sides[0].reset.is_some() != pair.sides[1].reset.is_some() {
        faults.push("one side has a reset, and the other has none".to_owned());
    }
    let [r, s] = pair.sides.each_ref().map(|s| s.clocks.len());
    if r != s {
        faults.push(format!(
            "the reference has {r} clocks, and the subject has {s}"
        ));
    }
    for (index, source) in pair.sides.iter().enumerate() {
        let (file, top) = emitted(source, silicon, dir)?;
        let side = ["reference", "subject"][index];
        let paths: Vec<&str> = children.iter().map(|c| c[index]).collect();
        let (plain, kept) = match engine::read_side(dir, &file, &top, index, &paths) {
            Ok(Ok(read)) => read,
            Ok(Err(fault)) => {
                faults.push(format!("{side}: {fault}"));
                continue;
            }
            Err(error) => {
                // The output of Yosys has paths, so it is not a part of the result line.
                println!("{error:#}");
                faults.push(format!("{side}: Yosys rejects the text"));
                continue;
            }
        };
        match rtlil::read(&plain, &source.clock_names(), source.reset.as_deref())? {
            Ok(read) => {
                clocked.extend(clock_causes(&read.clocked, &child_pins(&paths, &kept)));
                sides.push((read, plain, kept));
            }
            Err(fault) => faults.push(format!("{side}: {fault}")),
        }
    }
    // The causes of the steps (the design, sections 4.10, 4.11, and 4.12).
    let asynchronous = sides.iter().any(|(read, _, kept)| {
        let registers = &read.registers;
        registers.iter().any(|r| r.asynchronous.is_some()) || kept.iter().any(|k| k.asynchronous)
    });
    let causes = [
        (pair.sides[0].clocks.len() > 1, "more clocks"),
        (asynchronous, "an asynchronous reset"),
    ];
    let causes = causes.into_iter().filter(|c| c.0).map(|c| c.1.to_owned());
    Ok((sides, faults, causes.chain(clocked).collect()))
}

/// A pin of a child stand-in, by its port name on the side: the path of
/// the instance, the name of the pin, and whether the pin is a clock pin.
type ChildPin<'a> = (&'a str, &'a str, bool);

/// The pins of the stand-ins of `paths` with the modules `kept`.
fn child_pins<'a>(paths: &[&'a str], kept: &'a [child::Kept]) -> BTreeMap<String, ChildPin<'a>> {
    let mut pins = BTreeMap::new();
    for (path, kept) in paths.iter().zip(kept) {
        for (pin, _, _) in &kept.pins {
            let clock = kept.clocks.contains(pin);
            pins.insert(format!("{path}.{pin}"), (*path, pin.as_str(), clock));
        }
    }
    pins
}

/// The causes of the steps of the ends `clocked` of a side, each an output
/// port that a clock reaches, with whether it is the clock with no cell
/// between. `pins` gives the pins of the stand-ins. An output and each data
/// pin of a child need steps (the design, section 4.12).
fn clock_causes(clocked: &[(String, bool)], pins: &BTreeMap<String, ChildPin>) -> Vec<String> {
    let mut causes = Vec::new();
    for (port, direct) in clocked {
        let (end, cause) = match pins.get(port) {
            Some((_, _, true)) if *direct => (End::ChildClock, String::new()),
            Some((path, pin, _)) => (
                End::ChildData,
                format!("a clock at the pin `{pin}` of the child `{path}`"),
            ),
            None => (End::Output, "a clock at an output".to_owned()),
        };
        if end.rule(false) == Use::Steps && !causes.contains(&cause) {
            causes.push(cause);
        }
    }
    causes
}

/// The faults of the key `after_reset` of `pair`, whose reference has the
/// ports `ports`. Each name is an output. The window of the key is the reset
/// of cycle 0, so a pair with no reset cannot have the key.
fn after_reset_faults(pair: &Pair, ports: &[rtlil::Port]) -> Vec<String> {
    let mut faults = Vec::new();
    if !pair.after_reset.is_empty() && pair.sides[0].reset.is_none() {
        faults.push("the key `after_reset` needs a reset".to_owned());
    }
    for (at, name) in pair.after_reset.iter().enumerate() {
        if pair.after_reset[..at].contains(name) {
            faults.push(format!("`{name}` is twice in `after_reset`"));
        }
        if !ports.iter().any(|(port, _, input)| port == name && !input) {
            faults.push(format!("`{name}` of `after_reset` is no output"));
        }
    }
    faults
}

/// The record of a result: the cover, the mode with the `causes` of its
/// steps, the reset clock `clocks` of each side in steps, the power-on pairs
/// of `pairs`, the number of the bits `unpaired` of each side with no line,
/// and the stand-ins.
fn record(
    pair: &Pair,
    pairs: &[map::Pair],
    clocks: [&str; 2],
    causes: &[String],
    unpaired: [usize; 2],
) -> String {
    let shown = |child: bool| {
        let lines = pairs
            .iter()
            .filter(|p| (p.kind == map::Kind::Child) == child);
        let lines: Vec<String> = lines
            .map(|p| format!("`{}`/`{}`", p.reference, p.subject))
            .collect();
        lines.join(", ")
    };
    let mut record = "the cover reaches cycle 2".to_owned();
    // The reset holds until the first edge of the first clock, so that clock
    // is a part of the claim (the design, section 4.10).
    if causes.is_empty() {
        record.push_str("; one step in each cycle");
    } else {
        let causes = causes.join(" and ");
        let _ = write!(
            record,
            "; steps for {causes}; the reset clock: `{}`/`{}`",
            clocks[0], clocks[1]
        );
    }
    let _ = write!(record, "; the power-on pairs: [{}]", shown(false));
    // Each such bit has its own power-on value on its side (the design, section 4.13).
    let _ = write!(
        record,
        "; the bits with no line: {}/{}",
        unpaired[0], unpaired[1]
    );
    if pairs.iter().any(|p| p.kind == map::Kind::Child) {
        let _ = write!(record, "; the child stand-ins: [{}]", shown(true));
    }
    // A `PASS` does not cover these outputs in the reset of cycle 0.
    if !pair.after_reset.is_empty() {
        let names: Vec<String> = pair.after_reset.iter().map(|n| format!("`{n}`")).collect();
        let _ = write!(
            record,
            "; compared after the reset only: [{}]",
            names.join(", ")
        );
    }
    record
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
    let children: Vec<[&str; 2]> = pairs
        .iter()
        .filter(|p| p.kind == map::Kind::Child)
        .map(|p| [p.reference.as_str(), p.subject.as_str()])
        .collect();
    let (mut sides, mut faults, causes) = read_sides(pair, &children, silicon, dir)?;
    let steps = !causes.is_empty();
    if let [reference, subject] = sides.as_mut_slice() {
        faults.extend(stand_in_faults(&children, [reference, subject], pair));
        faults.extend(miter::port_fault(&reference.0.ports, &subject.0.ports));
        faults.extend(map::faults(&pairs, &reference.0, &subject.0));
        faults.extend(after_reset_faults(pair, &reference.0.ports));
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
    let clocks = pair.sides.each_ref().map(Source::clock_names);
    let step = if steps { "step" } else { "cycle" };
    let controls = [0, 1].map(|i| {
        let side = &pair.sides[i];
        (clocks[i].as_slice(), side.reset.as_deref(), side.low)
    });
    let stand_ins: Vec<miter::Child> = children
        .iter()
        .zip(&reference.2)
        .map(|(paths, kept)| one_text(*paths, kept))
        .collect();
    let sides = [&reference.0, &subject.0];
    let miter = miter::miter(
        sides,
        controls,
        &pairs,
        &stand_ins,
        &pair.after_reset,
        steps,
    );
    engine::build(dir, &miter)?;
    let unpaired = map::unpaired(&pairs, sides);
    let record = record(
        pair,
        &pairs,
        clocks.each_ref().map(|c| c[0]),
        &causes,
        unpaired,
    );
    let (status, reached) = engine::sby(dir, "cover", "cover", ENGINES[0], steps)?;
    if status == Status::Unknown {
        return Ok(format!(
            "UNKNOWN {name}: the cover run reached its time limit"
        ));
    }
    // With more clocks, the second edge of the first clock comes in a later step.
    if status != Status::Pass || !reached.iter().any(|(label, _)| label == miter::COVER) {
        return Ok(format!(
            "FAIL {name}: no trace reaches cycle 2: the assumption removes each trace"
        ));
    }
    for (index, solver) in pair.engines.iter().enumerate() {
        let run = format!("prove{index}");
        let (status, mut failed) = engine::sby(dir, &run, "prove", solver, steps)?;
        // The first cycle with a difference, and an output before a pair.
        failed.sort_by_key(|(label, cycle)| (*cycle, !label.starts_with("out_")));
        match (status, failed.first()) {
            (Status::Pass, _) => {
                return Ok(format!("PASS {name}: a proof by `{solver}`; {record}"));
            }
            (Status::Unknown, _) => {}
            (Status::Fail, None) => bail!("`{solver}` gives a counterexample with no assertion"),
            (Status::Fail, Some((label, cycle))) => {
                let what = miter.labels.iter().find(|(known, _)| known == label);
                let (_, what) = what.with_context(|| format!("`{label}` is no assertion"))?;
                let found =
                    format!("a counterexample of `{solver}`: {what} differs in {step} {cycle}");
                return Ok(format!("FAIL {name}: {found}; {record}"));
            }
        }
    }
    let (engines, depth) = (pair.engines.join("` or `"), engine::DEPTH);
    let found = format!("no proof by `{engines}`: a bounded check of {depth} {step}s is no proof");
    Ok(format!("UNKNOWN {name}: {found}; {record}"))
}

/// The count of the result lines `lines` and of each class. An `EXEMPT` line
/// is no evidence: no engine ran on its pair.
fn summary(lines: &[String]) -> String {
    let count = |class: &str| {
        let prefix = format!("{class} ");
        lines.iter().filter(|l| l.starts_with(&prefix)).count()
    };
    format!(
        "{} pairs: {} PASS, {} FAIL, {} UNKNOWN, {} EXEMPT with no evidence",
        lines.len(),
        count("PASS"),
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
    use super::*;

    /// The name of the register `index` of a chain: a long path, as in a
    /// flat hierarchy, so a comparison of two names reads many bytes.
    fn link(prefix: &str, index: usize) -> String {
        format!("{prefix}{}r{index:06}", "unit.stage.".repeat(8))
    }

    /// The cells and the wires of a chain of `count` registers of 8 bits,
    /// in the RTLIL that Yosys writes. Each register reads the one before it,
    /// and each even register has a reset through a `$mux`.
    fn chain(prefix: &str, count: usize) -> String {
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
            let d = match index % 2 {
                0 => format!("${prefix}d{index}"),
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
    fn chain_side(count: usize) -> String {
        let ports = "module \\m\n  wire input 1 \\clock\n  wire input 2 \\reset\n  \
                     wire width 8 input 3 \\d\n  wire width 8 output 4 \\q\n";
        let last = link("", count - 1);
        format!("{ports}{}  connect \\q \\{last}\nend\n", chain("", count))
    }

    /// A guard against a step of the tool whose work grows with the square of
    /// the registers, such as a search of the text for each register. The
    /// steps with no Yosys run on 50,000 registers of long names: the reading
    /// of a side, the map checks, the miter, and the cut. They take about 6 s in a debug build. A search of
    /// the miter text for each register made the cut alone take 28 minutes on
    /// one host, so the time limit of the test runner (5 minutes) stops the
    /// test, and it fails. The test asserts no time of its own. A search of
    /// the registers for each register costs less, and one such step alone
    /// can stay below the limit.
    #[test]
    fn the_steps_with_no_yosys_grow_with_the_registers_not_their_square() {
        const COUNT: usize = 50_000;
        let plain = chain_side(COUNT);
        let side = rtlil::read(&plain, &["clock"], Some("reset"))
            .unwrap()
            .unwrap();
        assert_eq!(side.registers.len(), COUNT);
        let pair = |kind, index| map::Pair::new(kind, &link("", index), &link("", index));
        let pairs: Vec<map::Pair> = (0..COUNT)
            .map(|i| pair([map::Kind::Invariant, map::Kind::PowerOn][i % 2], i))
            .collect();
        assert_eq!(map::faults(&pairs, &side, &side), [""; 0]);
        let controls = [(&["clock"][..], Some("reset"), false); 2];
        let miter = miter::miter([&side, &side], controls, &pairs, &[], &[], false);
        assert_eq!(miter.labels.len(), 1 + COUNT / 2);
        assert_eq!(miter.verilog.matches("assume (own_").count(), COUNT);
        let flat = format!(
            "module \\{}\n{}{}end\n",
            miter::TOP,
            chain("R.", COUNT),
            chain("S.", COUNT)
        );
        let cut = rtlil::cut(&flat, &miter.cuts).unwrap();
        assert_eq!(cut.matches(" \\view_").count(), 2 * COUNT);
    }

    #[test]
    fn a_data_pin_of_a_child_and_an_output_are_two_causes_of_the_steps() {
        let pins = BTreeMap::from([
            ("u.clk".to_owned(), ("u", "clk", true)),
            ("u.d".to_owned(), ("u", "d", false)),
            ("m.v.clk".to_owned(), ("m.v", "clk", true)),
        ]);
        let end = |port: &str, direct| (port.to_owned(), direct);
        assert!(clock_causes(&[end("u.clk", true)], &pins).is_empty());
        let causes = clock_causes(
            &[
                end("q", true),
                end("u.d", true),
                end("m.v.clk", false),
                end("p", false),
            ],
            &pins,
        );
        let expected = [
            "a clock at an output",
            "a clock at the pin `d` of the child `u`",
            "a clock at the pin `clk` of the child `m.v`",
        ];
        assert_eq!(causes, expected);
    }

    #[test]
    fn a_pair_file_gives_the_sides_and_the_engines() {
        let side = "file = \"a.sv\"\ntop = \"B()\"\nclock = \"clock$0clk\"\nreset = \"rst\"\n";
        let text = format!("map = \"map.txt\"\n[reference]\n{side}[subject]\n{side}");
        let pair = pair(Path::new("tests/sec/name"), &text).unwrap();
        let subject = &pair.sides[1];
        assert_eq!(subject.file, Path::new("tests/sec/name/a.sv"));
        assert_eq!(
            (&*subject.top, &*subject.clocks[0], subject.reset.as_deref()),
            ("B()", "clock$0clk", Some("rst"))
        );
        assert_eq!(pair.map, Some(PathBuf::from("tests/sec/name/map.txt")));
        assert!(!subject.low);
        let low = text.replace("rst\"\n[subject]", "rst\"\nreset_low = true\n[subject]");
        let low = super::pair(Path::new("p"), &low).unwrap();
        assert!(low.sides[0].low && !low.sides[1].low);
        let bare = super::pair(Path::new("p"), &text.replace("reset = \"rst\"\n", "")).unwrap();
        assert_eq!(bare.sides.map(|s| s.reset), [None, None]);
        assert_eq!(subject.deps, None);
        let deps = text.replace(
            "[subject]\nfile = \"a.sv\"\n",
            "[subject]\nfile = \"a.si\"\ndeps = \"../../lib/util.deps\"\n",
        );
        let deps = super::pair(Path::new("tests/sec/name"), &deps).unwrap();
        assert_eq!(
            deps.sides.map(|s| s.deps),
            [
                None,
                Some(PathBuf::from("tests/sec/name/../../lib/util.deps"))
            ]
        );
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
            error(&text.replace("[subject]\n", "[subject]\ndeps = \"u.deps\"\n")),
            "`deps` names the dependency map of a `.si` side, and `subject` is no `.si` file"
        );
        assert_eq!(
            error(&format!("engines = [\"smtbmc\"]\n{text}")),
            "`smtbmc` is no engine"
        );
    }

    #[test]
    fn a_failed_build_shows_the_diagnostic_on_stdout() {
        let error = build_error(b"error[S003]: 4:5: no `u` here\n", b"");
        assert_eq!(error, "error[S003]: 4:5: no `u` here");
        assert_eq!(build_error(b"a\n", b"b\n"), "a\nb");
    }

    #[test]
    fn a_pair_can_compare_outputs_after_the_reset_only() {
        let side = "file = \"a.sv\"\ntop = \"m\"\nclock = \"c\"\nreset = \"r\"\n";
        let text = format!("after_reset = [\"q\", \"p\"]\n[reference]\n{side}[subject]\n{side}");
        let pair = pair(Path::new("p"), &text).unwrap();
        assert_eq!(pair.after_reset, ["q", "p"]);
        let ports = [("q".to_owned(), 2, false), ("p".to_owned(), 1, true)];
        assert_eq!(
            after_reset_faults(&pair, &ports),
            ["`p` of `after_reset` is no output"]
        );
        let bare = super::pair(Path::new("p"), &text.replace("reset = \"r\"\n", "")).unwrap();
        assert_eq!(
            after_reset_faults(&bare, &ports)[0],
            "the key `after_reset` needs a reset"
        );
        let twice = super::pair(Path::new("p"), &text.replace("\"p\"]", "\"q\"]")).unwrap();
        assert_eq!(
            after_reset_faults(&twice, &ports),
            ["`q` is twice in `after_reset`"]
        );
        let error = |text: &str| super::pair(Path::new("p"), text).err().unwrap().to_string();
        assert_eq!(
            error(&text.replace("[\"q\", \"p\"]", "\"q\"")),
            "`after_reset` is no list"
        );
        assert_eq!(
            error(&text.replace("\"p\"]", "1]")),
            "an output of `after_reset` is no text"
        );
    }

    #[test]
    fn a_side_can_name_more_clocks() {
        let side = "file = \"a.sv\"\ntop = \"m\"\nclock = \"c\"\nclocks = [\"d\", \"e\"]\n";
        let text = format!("[reference]\n{side}[subject]\n{side}");
        let pair = pair(Path::new("p"), &text).unwrap();
        assert_eq!(pair.sides[1].clock_names(), ["c", "d", "e"]);
        let error = |text: &str| super::pair(Path::new("p"), text).err().unwrap().to_string();
        assert_eq!(
            error(&text.replace("[\"d\", \"e\"]", "\"d\"")),
            "`clocks` is no list"
        );
        assert_eq!(error(&text.replace("\"e\"]", "1]")), "a clock is no text");
    }

    #[test]
    fn the_summary_counts_each_class() {
        let lines = ["PASS a", "FAIL b", "UNKNOWN c", "UNKNOWN d"].map(str::to_owned);
        assert_eq!(
            summary(&lines),
            "4 pairs: 1 PASS, 1 FAIL, 2 UNKNOWN, 0 EXEMPT with no evidence"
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
