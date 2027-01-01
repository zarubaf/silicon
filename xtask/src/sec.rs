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
//! other side has none too. A side with no key `clock` has no clock and no
//! reset, and then the other side has none too. The key `reset_low = true`
//! marks a reset that acts on 0. A side is a Verilog file, or a Silicon
//! source that `silicon build` turns into one: a `.si` file, or a root
//! directory, whose path ends with `/` (ADR 0051, section 3.11). A path of
//! a directory without the last `/` is an error. The key `deps` of a Silicon
//! side names its dependency map, so the side can import a package. Each
//! other port needs a partner of the same width and direction on the other
//! side: the port of a `port` line of the map, or else the port of its name.
//! The key `map` names the register map ([`map`]). With the key `names =
//! true`, the register map comes from the Verilog name maps of two Silicon
//! sides ([`names`]), and the lines of `map` replace generated pairs. A
//! `child` line of the map can name another pair as the proof of the child
//! ([`proof`]), and one run of the tool runs each pair once. A port with no
//! partner is a port of one side: a `tie`, a `free`, or a `same-clock` line
//! binds such an input, and a `constant` line claims a value of such an
//! output ([`pins`]).
//!
//! The command prints one line for each pair, with one of four classes:
//!
//! - `PASS`: an engine proves the obligation for all time, by an induction
//!   step or by `abc pdr`, and the cover holds. The line lists the pairs of
//!   power-on values, because the claim holds for this witness, and the
//!   number of bits with no line on each side. It lists the outputs of the
//!   key `after_reset`, which the miter compares only after the reset of
//!   cycle 0 (the design, section 4.14). It lists each tie, each free input,
//!   each input on the net of a clock, each constant output, and the number
//!   of the other outputs of one side (section 4.16).
//! - `FAIL`: a check with no engine finds a fault, or an engine gives a
//!   counterexample.
//! - `EXEMPT`: a check with no engine finds a fault, and the pair states a
//!   reason with the key `exempt`.
//! - `UNKNOWN`: no engine gives a result. A bounded check that passes is not
//!   a proof.
//!
//! The lines must equal the inventory `tests/inventory/sec.txt`.

mod child;
mod edit;
mod engine;
mod external;
pub(crate) mod map;
mod miter;
mod names;
mod pattern;
pub(crate) mod pins;
mod process;
mod proof;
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
pub(crate) struct Source {
    /// A `.sv` file, or a `.si` file or a root directory for `silicon build`.
    pub(crate) file: PathBuf,
    /// The module of a `.sv` file, or the top selection of a Silicon side.
    top: String,
    /// The clock inputs. The first one is the clock of the reset.
    pub(crate) clocks: Vec<String>,
    /// The reset input, if the side has one.
    pub(crate) reset: Option<String>,
    /// Whether the reset acts on 0.
    pub(crate) low: bool,
    /// The dependency map of a Silicon side that imports a package.
    deps: Option<PathBuf>,
    /// Whether `silicon build` turns the side into Verilog ([`silicon_side`]).
    silicon: bool,
    /// The edits of a mutant of a root directory ([`edit`]).
    edits: Vec<edit::Edit>,
}

impl Source {
    /// The names of the clock inputs.
    fn clock_names(&self) -> Vec<&str> {
        self.clocks.iter().map(String::as_str).collect()
    }
}

/// The file `pair.toml` of one pair.
pub(crate) struct Pair {
    /// The directory of the pair.
    home: PathBuf,
    pub(crate) sides: [Source; 2],
    map: Option<PathBuf>,
    /// Whether the register map comes from the Verilog name maps.
    names: bool,
    /// The engines of [`ENGINES`] that run.
    engines: Vec<String>,
    exempt: Option<String>,
    /// The outputs that the miter compares only after the reset of cycle 0
    /// (the design, section 4.14).
    pub(crate) after_reset: Vec<String>,
}

/// Reads the text `text` of the file `pair.toml` in the directory `dir`.
pub(crate) fn pair(dir: &Path, text: &str) -> Result<Pair> {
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
        let mut clocks = Vec::new();
        if table.contains_key("clock") {
            clocks.push(string(table, "clock")?);
        }
        if let Some(more) = table.get("clocks") {
            ensure!(!clocks.is_empty(), "`{key}` has `clocks` and no `clock`");
            let more = more.as_array().context("`clocks` is no list")?;
            for name in more {
                clocks.push(name.as_str().context("a clock is no text")?.to_owned());
            }
        }
        let reset = match table.get("reset") {
            None => None,
            Some(_) => Some(string(table, "reset")?),
        };
        // The reset rule names the first clock (the design, section 4.10).
        ensure!(
            reset.is_none() || !clocks.is_empty(),
            "`{key}` has a `reset` and no `clock`"
        );
        let low = table.get("reset_low").and_then(toml::Value::as_bool);
        let deps = match table.get("deps") {
            None => None,
            Some(_) => Some(dir.join(string(table, "deps")?)),
        };
        let silicon = silicon_side(&file)?;
        if deps.is_some() && !silicon {
            bail!(
                "`deps` names the dependency map of a Silicon side, and `{key}` is no `.si` file \
                 and no directory"
            );
        }
        let edits = edit::parse(table)?;
        let root = file.as_os_str().as_encoded_bytes().ends_with(b"/");
        ensure!(
            edits.is_empty() || root,
            "`{key}` has an `edit` and is no root directory"
        );
        anyhow::Ok(Source {
            file,
            top,
            clocks,
            reset,
            low: low.unwrap_or(false),
            deps,
            silicon,
            edits,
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
        home: dir.to_owned(),
        sides,
        map,
        names: table.get("names").and_then(toml::Value::as_bool) == Some(true),
        engines,
        exempt: string(&table, "exempt").ok(),
        after_reset,
    })
}

/// Whether the side with the file `file` is a Silicon side, which `silicon
/// build` turns into Verilog: a `.si` file, or a root directory. The path
/// of a directory ends with `/`, as the path of a package directory of a
/// dependency map does (ADR 0051, section 3.1), so the text of the pair file
/// alone gives the kind of the side. A directory without the last `/` is an
/// error, also with the name `x.si`, so it never builds as a Silicon file or
/// reaches Yosys as a Verilog file.
fn silicon_side(file: &Path) -> Result<bool> {
    if file.as_os_str().as_encoded_bytes().ends_with(b"/") {
        return Ok(true);
    }
    ensure!(
        !file.is_dir(),
        "{} is a directory: the path of a root directory ends with `/`",
        file.display()
    );
    Ok(file.extension().is_some_and(|e| e == "si"))
}

/// The names of the two sides of a pair, in their order.
pub(crate) const SIDES: [&str; 2] = ["reference", "subject"];

/// The directory in `dir` where `silicon build` writes the side `index`.
/// Each side has its own, so a build that writes no file cannot leave the
/// files of the other side in the place of its own.
fn build_dir(dir: &Path, index: usize) -> Result<PathBuf> {
    let side = dir.join(SIDES[index]);
    std::fs::create_dir_all(&side).with_context(|| format!("cannot make {}", side.display()))?;
    Ok(side)
}

/// The Verilog file and the top module of `source`. `silicon build` writes
/// the file of a Silicon source into `dir`.
pub(crate) fn emitted(source: &Source, silicon: &Path, dir: &Path) -> Result<(PathBuf, String)> {
    if !source.silicon {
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
    build.arg("--no-validate").arg("--out").arg(&prefix);
    built(&mut build, engine::LIMIT)?;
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

/// Runs the `silicon build` of `build` with the time limit `limit`. A
/// failed build or a build at the limit is an error.
fn built(build: &mut Command, limit: std::time::Duration) -> Result<()> {
    let out = process::run(build, limit)?;
    let limit = limit.as_secs();
    ensure!(
        out.end != process::End::Limit,
        "`silicon build` does not end in its time limit of {limit} s"
    );
    ensure!(
        out.end == process::End::Code(0),
        "`silicon build` fails:\n{}",
        build_error(out.stdout.as_bytes(), out.stderr.as_bytes())
    );
    Ok(())
}

/// The message of a failed `silicon build`. `silicon` prints a diagnostic of
/// the source on stdout and a fault of the tool on stderr, so the message
/// holds both.
fn build_error(stdout: &[u8], stderr: &[u8]) -> String {
    let text = [stdout, stderr].map(String::from_utf8_lossy).concat();
    text.trim_end().to_owned()
}

/// The register map of `pair` from the Verilog name maps of its two Silicon
/// sides, which `silicon build` writes into `dir`. A line of `hand`, the
/// lines of the file `map`, replaces the generated pairs of its registers.
/// The clock and the reset of each side must equal those of its map.
fn name_pairs(
    pair: &Pair,
    silicon: &Path,
    dir: &Path,
    hand: Vec<map::Pair>,
) -> Result<Vec<map::Pair>> {
    let mut maps = Vec::new();
    for (index, source) in pair.sides.iter().enumerate() {
        let (file, _) = emitted(source, silicon, &build_dir(dir, index)?)?;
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
    names::pairs(reference, subject, hand)
}

/// A `child` line: the path of the instance on each side, and how the
/// stand-in is sound.
struct Line<'a> {
    paths: [&'a str; 2],
    kind: Stand,
}

/// Why a stand-in is sound: one text on the two sides, or the proof of the
/// child. A line whose proof the
/// tool refuses has a fault already.
enum Stand {
    OneText,
    Proof(Box<proof::Proof>),
    Refused,
}

/// The `child` lines of `pairs`, the lines of the map of `pair`. Runs the
/// pair of each proof with `runs`, and adds each fault of a proof to
/// `faults`.
fn child_lines<'a>(
    pairs: &'a [map::Pair],
    pair: &Pair,
    runs: &mut Runs,
    faults: &mut Vec<String>,
) -> Vec<Line<'a>> {
    let mut lines = Vec::new();
    for line in pairs.iter().filter(|p| p.kind == map::Kind::Child) {
        let paths = [line.reference.as_str(), line.subject.as_str()];
        let kind = match &line.proof {
            None => Stand::OneText,
            // The pair of a proof is in the directory of the parent pair.
            Some(name) => match runs.proof(&pair.home.with_file_name(name)) {
                Ok(found) => Stand::Proof(Box::new(found)),
                Err(fault) => {
                    faults.push(format!("the child `{}`/`{}`: {fault}", paths[0], paths[1]));
                    Stand::Refused
                }
            },
        };
        lines.push(Line { paths, kind });
    }
    lines
}

/// The faults of the instance paths `paths` of the `child` lines: a path
/// inside the instance of another line, on either side. The stand-in of
/// that line holds the instance, so no second stand-in can replace it. A
/// proof of the outer child covers it (the design, section 4.15).
fn inside_faults(paths: &[[&str; 2]]) -> Vec<String> {
    let mut faults = Vec::new();
    for inner in paths {
        for outer in paths {
            let within = |i: usize| inner[i].starts_with(&format!("{}.", outer[i]));
            if let Some(side) = (0..2).find(|i| within(*i)) {
                faults.push(format!(
                    "{}: the child `{}` is inside the stand-in `{}`",
                    SIDES[side], inner[side], outer[side]
                ));
            }
        }
    }
    faults
}

/// The stand-ins of the `child` lines `lines` on the two read sides `sides`,
/// and their faults. Takes the pins of the stand-ins out of the ports of
/// each side. The check of a cycle reads the paths of the modules of both
/// sides, with each pin by its name in the reference (the design, section
/// 4.15).
fn stand_ins<'a>(
    lines: &[Line<'a>],
    sides: [&mut Read; 2],
    clocks: [&[&str]; 2],
) -> (Vec<miter::Child<'a>>, Vec<String>) {
    let mut faults = Vec::new();
    // The paths of the reference, and the paths of the subject by its names.
    let (mut edges, mut subject) = (Vec::new(), Vec::new());
    let mut children = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let [r, s] = line.paths;
        let kept = [&sides[0].kept[index], &sides[1].kept[index]];
        let found = match &line.kind {
            Stand::OneText => child::same(kept).map_or(Ok(one_text(line.paths, kept[0])), Err),
            Stand::Proof(proof) => proof.pins(kept).map(|pins| miter::Child {
                paths: line.paths,
                pins,
            }),
            Stand::Refused => Ok(one_text(line.paths, kept[0])),
        };
        let child = found.unwrap_or_else(|fault| {
            faults.push(format!("the child `{r}`/`{s}`: {fault}"));
            one_text(line.paths, kept[0])
        });
        edges.extend(child::inside(index, kept[0]));
        subject.extend(child::inside(index, kept[1]));
        children.push(child);
    }
    for (index, side) in sides.into_iter().enumerate() {
        let instances: Vec<(&str, &child::Kept)> = lines
            .iter()
            .map(|l| l.paths[index])
            .zip(side.kept.iter())
            .collect();
        let (found, paths) = child::parent(&side.plain, clocks[index], &instances);
        let which = SIDES[index];
        faults.extend(found.into_iter().map(|fault| format!("{which}: {fault}")));
        faults.extend(first_clock_faults(lines, index, &side.plain, clocks[index]));
        faults.extend(clock_net_faults(lines, index, &side.plain));
        [&mut edges, &mut subject][index].extend(paths);
        let pins: BTreeSet<String> = instances
            .iter()
            .flat_map(|(path, kept)| kept.pins.iter().map(move |p| format!("{path}.{}", p.0)))
            .collect();
        side.side.ports.retain(|port| !pins.contains(&port.0));
    }
    // The name in the reference of a pin of the subject.
    let rename = |(line, name): child::Pin| {
        let pin = children[line].pins.iter().find(|p| p.names[1] == name);
        (line, pin.map_or(name, |p| p.names[0].clone()))
    };
    edges.extend(subject.into_iter().map(|(a, b)| (rename(a), rename(b))));
    if let Some((line, pin)) = child::cycle(&edges) {
        let [r, s] = lines[line].paths;
        faults.push(format!(
            "a combinational cycle through the pin `{pin}` of the child `{r}`/`{s}`"
        ));
    }
    (children, faults)
}

/// The faults of the side `index` of `lines`, a side with the RTLIL `plain`
/// and the clocks `clocks`. A proof with a reset assumes the reset until the
/// first rising edge of its first clock. The parent proves the reset in its
/// own cycle 0, so the first clock pin of such a child is the first clock of
/// the parent, with no cell between (the design, section 4.15).
fn first_clock_faults(lines: &[Line], index: usize, plain: &str, clocks: &[&str]) -> Vec<String> {
    let first = clocks.first().map_or(&[][..], std::slice::from_ref);
    let wires = rtlil::parse(plain).clock_wires(first);
    let mut faults = Vec::new();
    for line in lines {
        let Stand::Proof(proof) = &line.kind else {
            continue;
        };
        let (Some(_), Some(pins)) = (&proof.reset, &proof.first) else {
            continue;
        };
        let (path, pin) = (line.paths[index], &pins[index]);
        if !wires.contains(&format!("\\{path}.{pin}")) {
            let which = SIDES[index];
            faults.push(format!(
                "{which}: the pin `{pin}` of the child `{path}` is not the first clock, and the proof `{}` has a reset",
                proof.name
            ));
        }
    }
    faults
}

/// The faults of the side `index` of `lines`, a side with the RTLIL `plain`.
/// The proof of a child assumes each input of its `same-clock` lines on the
/// net of its clock. The parent must give the two pins of the instance one
/// net, with no cell between. The miter cannot check this in cycles, where
/// the engines read each clock as 0 (the design, section 4.16).
fn clock_net_faults(lines: &[Line], index: usize, plain: &str) -> Vec<String> {
    let module = rtlil::parse(plain);
    let mut faults = Vec::new();
    for line in lines {
        let Stand::Proof(proof) = &line.kind else {
            continue;
        };
        let path = line.paths[index];
        for solo in &proof.solos[index] {
            let pins::Bound::Clock(clock) = &solo.bound else {
                continue;
            };
            let net = module.group(&format!("\\{path}.{}", solo.name));
            if !net.contains(&format!("\\{path}.{clock}")) {
                let which = SIDES[index];
                faults.push(format!(
                    "{which}: the pins `{}` and `{clock}` of the child `{path}` are not one net, and the proof `{}` needs it",
                    solo.name, proof.name
                ));
            }
        }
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
        late: false,
        reset: None,
        only: None,
    };
    miter::Child {
        paths,
        pins: kept.pins.iter().map(pin).collect(),
    }
}

/// One side as the checks read it: the ports and the registers, the RTLIL,
/// the module of each stand-in, and the top module.
struct Read {
    side: rtlil::Side,
    plain: String,
    kept: Vec<child::Kept>,
    top: String,
}

/// Reads the two sides of `pair` with the stand-ins `children` into `dir`.
/// `clocks` names the clocks of each side: the clocks of the pair file, and
/// then the inputs of the `same-clock` lines. Returns each side that has no
/// fault, the faults, and the causes of the steps. With no cause, the engine
/// has one step in each cycle. A stand-in inside another stand-in is a
/// fault, and then no side is read ([`inside_faults`]).
fn read_sides(
    pair: &Pair,
    children: &[[&str; 2]],
    clocks: [&[&str]; 2],
    silicon: &Path,
    dir: &Path,
) -> Result<(Vec<Read>, Vec<String>, Vec<String>)> {
    // The reading cannot remove an instance inside a removed instance.
    let inside = inside_faults(children);
    if !inside.is_empty() {
        return Ok((Vec::new(), inside, Vec::new()));
    }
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
        let (file, top) = emitted(source, silicon, &build_dir(dir, index)?)?;
        let side = SIDES[index];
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
        match rtlil::read(&plain, clocks[index], source.reset.as_deref())? {
            Ok(side) => {
                clocked.extend(clock_causes(&side.clocked, &child_pins(&paths, &kept)));
                sides.push(Read {
                    side,
                    plain,
                    kept,
                    top,
                });
            }
            Err(fault) => faults.push(format!("{side}: {fault}")),
        }
    }
    // The causes of the steps (the design, sections 4.10, 4.11, and 4.12).
    let asynchronous = sides.iter().any(|read| {
        let registers = &read.side.registers;
        registers.iter().any(|r| r.asynchronous.is_some())
            || read.kept.iter().any(|k| k.asynchronous)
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
/// the ports of one side `solos`, the stand-ins of one text, and the
/// stand-ins with a proof `proofs`.
fn record(
    pair: &Pair,
    pairs: &[map::Pair],
    clocks: [&str; 2],
    causes: &[String],
    (unpaired, solos): ([usize; 2], [&[pins::Lone]; 2]),
    proofs: &[String],
) -> String {
    let shown = |child: bool| {
        let lines = pairs
            .iter()
            .filter(|p| (p.kind == map::Kind::Child) == child && p.proof.is_none());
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
    let one_text = |p: &map::Pair| p.kind == map::Kind::Child && p.proof.is_none();
    if pairs.iter().any(one_text) {
        let _ = write!(record, "; the child stand-ins: [{}]", shown(true));
    }
    // A `PASS` rests on these proofs (the design, section 4.15).
    if !proofs.is_empty() {
        let _ = write!(record, "; the child proofs: [{}]", proofs.join(", "));
    }
    // A `PASS` holds with these ties, for each value of the free inputs, and
    // it covers no output of one side with no claim (the design, section 4.16).
    record.push_str(&pins::shown(solos));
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

/// The register map of `pair` and its `port` lines: the lines of its file
/// `map`, and with the key `names`, the pairs from the name maps of its two
/// Silicon sides, which `silicon build` writes into `dir`.
pub(crate) fn register_map(pair: &Pair, silicon: &Path, dir: &Path) -> Result<map::Map> {
    let map = match &pair.map {
        Some(file) => map::parse(&std::fs::read_to_string(file)?)?,
        None => map::Map::default(),
    };
    let pairs = match map.pairs {
        hand if pair.names => name_pairs(pair, silicon, dir, hand)?,
        hand => hand,
    };
    Ok(map::Map {
        pairs,
        ports: map.ports,
        solos: map.solos,
    })
}

/// The proof that the pair `pair` with the name `name` gives as a child, from
/// its result line `line`, its two read sides `sides`, and its claim `claim`:
/// the mode, the number of the lines that pair power-on values, and the bits
/// with no line. `solos` holds the ports of one side of each side, and
/// `proofs` the names of the proofs of its children. The tops of the two
/// sides are read from `dir` now, once, so no later pair can change them.
fn proof_of(
    name: &str,
    line: &str,
    pair: &Pair,
    sides: [&Read; 2],
    dir: &Path,
    (mode, count, unpaired): (String, usize, [usize; 2]),
    (solos, proofs): ([Vec<pins::Lone>; 2], Vec<String>),
) -> Result<proof::Proof, String> {
    let read = [0, 1].map(|i| engine::top_kept(dir, i, &sides[i].top));
    let [Ok(top_r), Ok(top_s)] = read else {
        return Err(format!("the tops of the proof `{name}` cannot be read"));
    };
    let [r, s] = &pair.sides;
    let both = |a: &String, b: &String| [a.clone(), b.clone()];
    let mut pins: Vec<proof::Pin> = r
        .clocks
        .iter()
        .zip(&s.clocks)
        .map(|(a, b)| (both(a, b), 1, true))
        .collect();
    let reset = r
        .reset
        .as_ref()
        .zip(s.reset.as_ref())
        .map(|(a, b)| both(a, b));
    pins.extend(reset.clone().map(|names| (names, 1, true)));
    for (port, width, input) in &sides[0].side.ports {
        let partner = sides[1].side.names.get(port).unwrap_or(port);
        pins.push((both(port, partner), *width, *input));
    }
    Ok(proof::Proof {
        name: name.to_owned(),
        line: line.to_owned(),
        tops: [top_r, top_s],
        mode,
        pairs: count,
        pins,
        reset: reset.map(|names| (names, [r.low, s.low])),
        first: r
            .clocks
            .first()
            .zip(s.clocks.first())
            .map(|(a, b)| both(a, b)),
        late: pair.after_reset.clone(),
        unpaired,
        solos,
        proofs,
    })
}

/// The result line of the pair `pair` with the name `name`, and its proof
/// for a `PASS`. The files of the tools go to `dir`. `runs` runs the pair of
/// each proof that a `child` line names.
fn compare(
    name: &str,
    pair: &Pair,
    runs: &mut Runs,
    dir: &Path,
) -> Result<(String, Result<proof::Proof, String>)> {
    std::fs::create_dir_all(dir)?;
    let silicon = runs.silicon;
    let map::Map {
        pairs,
        ports,
        solos,
    } = register_map(pair, silicon, dir)?;
    let mut faults = Vec::new();
    let lines = child_lines(&pairs, pair, runs, &mut faults);
    let paths: Vec<[&str; 2]> = lines.iter().map(|l| l.paths).collect();
    // The inputs of the `same-clock` lines are clocks of their side (the design, section 4.16).
    let named = pair.sides.each_ref().map(Source::clock_names);
    let clocks = [0, 1].map(|i| [named[i].clone(), pins::clock_inputs(&solos, i)].concat());
    let clocks = [clocks[0].as_slice(), clocks[1].as_slice()];
    let (mut sides, found, causes) = read_sides(pair, &paths, clocks, silicon, dir)?;
    faults.extend(found);
    let mut children = Vec::new();
    let mut one_side: [Vec<pins::Lone>; 2] = Default::default();
    if let [reference, subject] = sides.as_mut_slice() {
        let (found, more) = stand_ins(&lines, [reference, subject], clocks);
        (children, faults) = (found, [faults, more].concat());
        let renamed = pins::rename(&reference.side.ports, &mut subject.side, &ports);
        let named = [named[0].as_slice(), named[1].as_slice()];
        let (found, more) = pins::one_side(
            [&mut reference.side.ports, &mut subject.side.ports],
            &solos,
            named,
        );
        (one_side, faults) = (found, [faults, more].concat());
        let ports = [&reference.side.ports, &subject.side.ports];
        faults.extend(renamed.or_else(|| pins::port_fault(ports[0], ports[1])));
        faults.extend(map::faults(&pairs, &reference.side, &subject.side));
        faults.extend(after_reset_faults(pair, &reference.side.ports));
    }
    let ([reference, subject], true) = (sides.as_slice(), faults.is_empty()) else {
        let faults = faults.join("; ");
        return Ok((
            match &pair.exempt {
                Some(reason) => format!("EXEMPT {name}: no engine: {faults}; the reason: {reason}"),
                None => format!("FAIL {name}: no engine: {faults}"),
            },
            Err(String::new()),
        ));
    };
    ensure!(
        pair.exempt.is_none(),
        "the pair is exempt, and no check with no engine fails"
    );
    let clocks = named;
    let controls = [0, 1].map(|i| {
        let side = &pair.sides[i];
        (clocks[i].as_slice(), side.reset.as_deref(), side.low)
    });
    let read = [&reference.side, &subject.side];
    let steps = !causes.is_empty();
    let solos = [one_side[0].as_slice(), one_side[1].as_slice()];
    let miter = miter::miter(
        read,
        controls,
        solos,
        &pairs,
        &children,
        &pair.after_reset,
        steps,
    );
    engine::build(dir, &miter)?;
    let unpaired = map::unpaired(&pairs, read);
    let (proofs, below): (Vec<String>, Vec<String>) = lines
        .iter()
        .filter_map(|line| match &line.kind {
            Stand::Proof(proof) => Some((proof.shown(line.paths), proof.name.clone())),
            Stand::OneText | Stand::Refused => None,
        })
        .unzip();
    let first = clocks
        .each_ref()
        .map(|c| c.first().copied().unwrap_or_default());
    let record = record(pair, &pairs, first, &causes, (unpaired, solos), &proofs);
    let line = prove(name, pair, dir, &miter, steps, &record)?;
    let mode = if steps {
        format!("steps, the reset clock: `{}`/`{}`", first[0], first[1])
    } else {
        "one step in each cycle".to_owned()
    };
    let count = pairs.iter().filter(|p| p.kind != map::Kind::Child).count();
    let proof = if line.starts_with("PASS ") {
        proof_of(
            name,
            &line,
            pair,
            [reference, subject],
            dir,
            (mode, count, unpaired),
            (one_side.clone(), below),
        )
    } else {
        Err(String::new())
    };
    Ok((line, proof))
}

/// The result line of the pair `pair` with the name `name` from its engine
/// runs on `miter` in `dir`, in steps with `steps`, with the record `record`.
fn prove(
    name: &str,
    pair: &Pair,
    dir: &Path,
    miter: &miter::Miter,
    steps: bool,
    record: &str,
) -> Result<String> {
    let step = if steps { "step" } else { "cycle" };
    let (status, reached) = engine::sby(dir, "cover", "cover", ENGINES[0], engine::DEPTH, steps)?;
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
        let pass = format!("PASS {name}: a proof by `{solver}`; {record}");
        // Only a `PASS` of a shorter run counts, and an error of `sby` in it is
        // an error of the pair.
        for depth in engine::shorter(solver) {
            let run = format!("prove{index}_{depth}");
            if engine::sby(dir, &run, "prove", solver, *depth, steps)?.0 == Status::Pass {
                return Ok(pass);
            }
        }
        let run = format!("prove{index}");
        let (status, mut failed) = engine::sby(dir, &run, "prove", solver, engine::DEPTH, steps)?;
        // The first cycle with a difference, and an output before a pair.
        failed.sort_by_key(|(label, cycle)| (*cycle, !label.starts_with("out_")));
        match (status, failed.first()) {
            (Status::Pass, _) => return Ok(pass),
            (Status::Unknown, _) => {}
            (Status::Fail, None) => bail!("`{solver}` gives a counterexample with no assertion"),
            (Status::Fail, Some((label, cycle))) => {
                let what = miter.labels.iter().find(|(known, _)| known == label);
                let (_, what) = what.with_context(|| format!("`{label}` is no assertion"))?;
                // The reset of a proof must be active, not equal on the two sides,
                // and a port of one side must hold its constant.
                let verb = match label.split('_').next() {
                    Some("reset") => "is not active",
                    Some("tie") => "is not its tie",
                    Some("const") => "is not its constant",
                    _ => "differs",
                };
                let found =
                    format!("a counterexample of `{solver}`: {what} {verb} in {step} {cycle}");
                return Ok(format!("FAIL {name}: {found}; {record}"));
            }
        }
    }
    let (engines, depth) = (pair.engines.join("` or `"), engine::DEPTH);
    let found = format!("no proof by `{engines}`: a bounded check of {depth} {step}s is no proof");
    Ok(format!("UNKNOWN {name}: {found}; {record}"))
}

/// The results of the pairs of one run of the tool, by the directory of each
/// pair. A pair runs once, also when it is the proof of a child (the design,
/// section 4.15). The work directory of a pair is its path below `sec`, so
/// two pairs never share one.
struct Runs<'a> {
    silicon: &'a Path,
    work: &'a Path,
    /// The directory of the pairs.
    sec: PathBuf,
    /// The directories of the pairs of each name.
    names: BTreeMap<String, Vec<PathBuf>>,
    /// The result line of each pair, and its proof or why it has none.
    done: BTreeMap<PathBuf, (String, Result<proof::Proof, String>)>,
    /// The manifest of the external set of the run and the file of its
    /// joined reference, with `--external` ([`external`]).
    reference: Option<(PathBuf, PathBuf)>,
}

impl<'a> Runs<'a> {
    /// The runs of the pairs below `sec` with the tool `silicon` and the work
    /// directory `work`, and with no result yet.
    fn new(
        silicon: &'a Path,
        work: &'a Path,
        sec: PathBuf,
        reference: Option<(PathBuf, PathBuf)>,
    ) -> Self {
        Runs {
            silicon,
            work,
            sec,
            names: BTreeMap::new(),
            done: BTreeMap::new(),
            reference,
        }
    }

    /// The result line of the pair of the directory `dir`, and its proof or
    /// why it has none. Two pairs with one name make the inventory ambiguous,
    /// so each of them fails with no engine.
    fn result(&mut self, dir: &Path) -> (String, Result<proof::Proof, String>) {
        if let Some(done) = self.done.get(dir) {
            return done.clone();
        }
        let name = dir.file_name().unwrap_or_default().to_string_lossy();
        let same = self.names.get(&*name).map_or(&[][..], Vec::as_slice);
        let done = if same.len() > 1 {
            let shown: Vec<String> = same.iter().map(|d| format!("`{}`", d.display())).collect();
            let line = format!(
                "FAIL {name}: no engine: the pairs {} have one name",
                shown.join(", ")
            );
            (line, Err(String::new()))
        } else {
            let found = dir.strip_prefix(&self.sec).map_err(anyhow::Error::from);
            let found = found.and_then(|below| {
                let pair = pair(dir, &std::fs::read_to_string(dir.join("pair.toml"))?)?;
                let work = self.work.join(below);
                let pair = prepared(pair, self.reference.as_ref(), &work)?;
                compare(&name, &pair, self, &work)
            });
            found.unwrap_or_else(|e| (format!("ERROR {name}: {e:#}"), Err(String::new())))
        };
        self.done.insert(dir.to_owned(), done.clone());
        done
    }

    /// The proof of the pair of the directory `dir`, or why it is no proof.
    /// The map of a proof can name the proofs of its own children, and their
    /// runs come first (the design, section 4.15). A proof on a cycle of the
    /// maps is no proof, and the tool refuses it before its run, so each run
    /// ends. The check reads only the maps, so each member of a cycle gets
    /// the same refusal in each order of the runs.
    fn proof(&mut self, dir: &Path) -> Result<proof::Proof, String> {
        let name = dir.file_name().unwrap_or_default().to_string_lossy();
        if let Some(cycle) = proof_cycle(dir) {
            let shown: Vec<String> = cycle
                .iter()
                .map(|d| format!("`{}`", d.file_name().unwrap_or_default().to_string_lossy()))
                .collect();
            return Err(format!(
                "the proofs {} are a cycle: no proof can rest on itself",
                shown.join(", ")
            ));
        }
        let Ok(text) = std::fs::read_to_string(dir.join("pair.toml")) else {
            return Err(format!(
                "`{name}` is no pair of the directory of the parent"
            ));
        };
        pair(dir, &text).map_err(|e| format!("the proof `{name}`: {e:#}"))?;
        let (line, proof) = self.result(dir);
        proof.map_err(|why| {
            let class = line.split_whitespace().next().unwrap_or_default();
            let gives = format!("the proof `{name}` gives `{class}`, not `PASS`");
            if why.is_empty() { gives } else { why }
        })
    }
}

/// The directories of the proofs that the map of the pair of the directory
/// `dir` names. A pair file or a map that the tool cannot read names none:
/// its run then names none either.
fn named_proofs(dir: &Path) -> Vec<PathBuf> {
    let text = std::fs::read_to_string(dir.join("pair.toml")).unwrap_or_default();
    let Ok(found) = pair(dir, &text) else {
        return Vec::new();
    };
    let map = found.map.and_then(|f| std::fs::read_to_string(f).ok());
    let map = map
        .and_then(|text| map::parse(&text).ok())
        .unwrap_or_default();
    let names = map.pairs.into_iter().filter_map(|p| p.proof);
    names.map(|name| dir.with_file_name(name)).collect()
}

/// A cycle of the proofs through the pair of the directory `dir`: the
/// directories from `dir` along the maps back to `dir`.
fn proof_cycle(dir: &Path) -> Option<Vec<PathBuf>> {
    fn search(at: &Path, path: &mut Vec<PathBuf>, seen: &mut BTreeSet<PathBuf>) -> bool {
        for next in named_proofs(at) {
            if next == path[0] {
                path.push(next);
                return true;
            }
            if seen.insert(next.clone()) {
                path.push(next.clone());
                if search(&next, path, seen) {
                    return true;
                }
                path.pop();
            }
        }
        false
    }
    let mut path = vec![dir.to_owned()];
    search(dir, &mut path, &mut BTreeSet::new()).then_some(path)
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
pub(crate) fn audit(text: &str, lines: &[String]) -> Vec<String> {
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

/// The directories of the pairs of `tests/sec/`, by their paths from the
/// root of `repo`: each directory with a file `pair.toml`, outside each
/// external set ([`external`]).
pub(crate) fn pair_dirs(repo: &Repo) -> Vec<PathBuf> {
    let sets = external::sets(
        repo.files.iter().map(|f| f.path.as_path()),
        &paths::sec_dir(),
    );
    let dirs = set_dirs(repo, &paths::sec_dir());
    let inside = |dir: &PathBuf| sets.iter().any(|set| dir.starts_with(set));
    dirs.into_iter().filter(|dir| !inside(dir)).collect()
}

/// The directories of the pairs below the directory `dir` of `repo`.
fn set_dirs(repo: &Repo, dir: &Path) -> Vec<PathBuf> {
    let files = repo.files.iter().map(|f| &f.path);
    let files = files.filter(|f| f.ends_with("pair.toml") && f.starts_with(dir));
    files
        .filter_map(|f| f.parent().map(Path::to_path_buf))
        .collect()
}

/// The pair `pair` as the tools read it, with the work directory `work`. A
/// side whose file is the manifest `reference.0` of an external set reads
/// its joined reference `reference.1`; with no such reference, it is an
/// error. A side with edits is a copy with the edits ([`edit`]).
pub(crate) fn prepared(
    mut pair: Pair,
    reference: Option<&(PathBuf, PathBuf)>,
    work: &Path,
) -> Result<Pair> {
    for (index, side) in pair.sides.iter_mut().enumerate() {
        let which = SIDES[index];
        if side
            .file
            .file_name()
            .is_some_and(|n| n == external::MANIFEST)
        {
            let found = reference.filter(|(manifest, _)| same_file(manifest, &side.file));
            let Some((_, joined)) = found else {
                bail!(
                    "the {which} is the external reference of {}: only `cargo xtask sec --external` reads it",
                    side.file.display()
                );
            };
            side.file.clone_from(joined);
        }
        if !side.edits.is_empty() {
            let copy = work.join(format!("{which}_edited"));
            side.file = edit::apply(&side.file, &side.edits, &copy)?;
        }
    }
    Ok(pair)
}

/// Whether the paths `a` and `b` name one existing file.
fn same_file(a: &Path, b: &Path) -> bool {
    match (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
        (Ok(a), Ok(b)) => a == b,
        _ => false,
    }
}

/// Runs the pairs of the directories `dirs` of `repo`, and prints one line
/// for each. `reference` is the reference of an external set.
fn lines(
    repo: &Repo,
    silicon: &Path,
    work: &Path,
    dirs: &[PathBuf],
    reference: Option<(PathBuf, PathBuf)>,
) -> Vec<String> {
    let mut runs = Runs::new(silicon, work, repo.root.join(paths::sec_dir()), reference);
    for dir in dirs {
        let name = dir
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        let below = dir.strip_prefix(paths::sec_dir()).unwrap_or(dir);
        runs.names.entry(name).or_default().push(below.to_owned());
    }
    let mut lines = Vec::new();
    for dir in dirs {
        let clock = Instant::now();
        let (line, _) = runs.result(&repo.root.join(dir));
        println!("{line} ({:.1} s)", clock.elapsed().as_secs_f64());
        lines.push(line);
    }
    lines
}

/// Compares each pair of `tests/sec/` outside the external sets, or with
/// `external`, each pair of that external set. Prints one line for each.
/// Returns the differences between the lines and the inventory, and the
/// problems of the guard of each external set.
pub fn run(repo: &Repo, external: Option<PathBuf>) -> Result<Vec<String>> {
    if let Some(set) = external {
        return run_external(repo, &set);
    }
    engine::require()?;
    let silicon = silicon::build(&repo.root)?.context("`silicon` does not build")?;
    let work = tempfile::tempdir().context("cannot make a temporary directory")?;
    let start = Instant::now();
    let lines = lines(repo, &silicon, work.path(), &pair_dirs(repo), None);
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
    let mut problems = audit(&repo.read(&inventory)?, &lines);
    let sets = external::sets(
        repo.files.iter().map(|f| f.path.as_path()),
        &paths::sec_dir(),
    );
    for set in &sets {
        let manifest = read_manifest(repo, set)?;
        let record = read_record(repo, set)?;
        let listed = repo.read(&paths::external_inventory(set))?;
        let listed: Vec<String> = listed.lines().map(str::to_owned).collect();
        let clock = Instant::now();
        let (found, faults) = guard(
            repo,
            &silicon,
            work.path(),
            set,
            &manifest,
            summary(&listed),
        )?;
        println!(
            "sec: the guard of {}: {} subjects in {:.1} s",
            set.display(),
            found.subjects.len(),
            clock.elapsed().as_secs_f64()
        );
        problems.extend(faults);
        problems.extend(external::stale(set, &record, &found));
    }
    Ok(problems)
}

/// The pairs of the external set `set` of `repo`, each with its name, and
/// the problems of the others: a pair file that the tool cannot read, or an
/// edit that does not apply. A run with no reference builds no mutant of the
/// set, so this check is the only sign of a stale `find` in that run.
fn set_pairs(repo: &Repo, set: &Path) -> (Vec<(String, Pair)>, Vec<String>) {
    let mut pairs = Vec::new();
    let mut problems = Vec::new();
    for dir in set_dirs(repo, set) {
        let name = dir.file_name().unwrap_or_default().to_string_lossy();
        let name = name.into_owned();
        let text = repo.read(&dir.join("pair.toml"));
        let found = text.and_then(|text| pair(&repo.root.join(&dir), &text));
        let found = found.and_then(|pair| {
            for side in &pair.sides {
                edit::check(&side.file, &side.edits)?;
            }
            Ok(pair)
        });
        match found {
            Ok(pair) => pairs.push((name, pair)),
            Err(e) => problems.push(format!("the pair `{name}` of {}: {e:#}", set.display())),
        }
    }
    (pairs, problems)
}

/// The manifest of the external set `set` of `repo`.
fn read_manifest(repo: &Repo, set: &Path) -> Result<external::Manifest> {
    let path = set.join(external::MANIFEST);
    external::manifest(&repo.read(&path)?)
        .with_context(|| format!("the manifest {}", path.display()))
}

/// The record of the last run of the external set `set` of `repo`.
fn read_record(repo: &Repo, set: &Path) -> Result<external::Record> {
    let path = set.join(external::MANIFEST);
    external::record(&repo.read(&path)?)
        .with_context(|| format!("the record of the last run in {}", path.display()))
}

/// What makes two Silicon sides one subject: the file, the top, and the
/// dependency map, each path in its canonical form.
type Subject = (PathBuf, String, Option<PathBuf>);

/// The subject of the Silicon side `source`.
fn subject(source: &Source) -> Result<Subject> {
    let canonical = |path: &Path| {
        std::fs::canonicalize(path).with_context(|| format!("cannot read {}", path.display()))
    };
    let deps = source.deps.as_deref().map(canonical).transpose()?;
    Ok((canonical(&source.file)?, source.top.clone(), deps))
}

/// What the guard of the external set `set` of `repo` with the manifest
/// `manifest` finds now, with the summary `result`, and the problems of the
/// set. The guard builds the subject of each pair with no edit into `work`,
/// once for each distinct subject, with no edit. The pair of the chain has
/// no digest. Each pair with an edit must edit a subject that the guard
/// builds or the subject of the chain, and the proof of the chain must
/// compare the subject of the chain with a subject that the guard builds.
/// The files are those of the set but its manifest, and those of the proof.
fn guard(
    repo: &Repo,
    silicon: &Path,
    work: &Path,
    set: &Path,
    manifest: &external::Manifest,
    result: String,
) -> Result<(external::Record, Vec<String>)> {
    let (pairs, mut problems) = set_pairs(repo, set);
    let chain = manifest.chain.as_ref();
    let mut built: BTreeMap<Subject, String> = BTreeMap::new();
    let mut subjects = BTreeMap::new();
    let mut chained = None;
    let mut edited = Vec::new();
    for (name, pair) in &pairs {
        let side = &pair.sides[1];
        if !side.silicon {
            problems.push(format!(
                "the pair `{name}` of {}: the subject is no Silicon side, so the guard cannot build it",
                set.display()
            ));
            continue;
        }
        let key = subject(side)?;
        if chain.is_some_and(|c| c.pair == *name) {
            chained = Some((key, pair.map.clone()));
        } else if !side.edits.is_empty() {
            edited.push((name, key));
        } else {
            let digest = if let Some(digest) = built.get(&key) {
                digest.clone()
            } else {
                let out = work.join("guard").join(set).join(name);
                std::fs::create_dir_all(&out)?;
                let (file, _) = emitted(side, silicon, &out)
                    .with_context(|| format!("the guard of the pair `{name}`"))?;
                let digest = external::guard_digest(&std::fs::read_to_string(file)?);
                built.insert(key, digest.clone());
                digest
            };
            subjects.insert(name.clone(), digest);
        }
    }
    if let Some(chain) = chain {
        match &chained {
            Some((key, map)) => {
                problems.extend(chain_problems(repo, chain, (key, map.as_deref()), &built)?);
                let inventory = repo.read(&paths::sec_inventory())?;
                problems.extend(external::unproven(set, chain, &inventory));
            }
            None => problems.push(format!(
                "the chain of {} names the pair `{}`, and the set has no such pair with a Silicon subject",
                set.join(external::MANIFEST).display(),
                chain.pair
            )),
        }
    }
    for (name, key) in edited {
        if !built.contains_key(&key) && chained.as_ref().map(|(k, _)| k) != Some(&key) {
            problems.push(format!(
                "the pair `{name}` of {}: its edits change a subject that the guard does not build",
                set.display()
            ));
        }
    }
    let mut named = Vec::new();
    for map in pairs.iter().filter_map(|(_, pair)| pair.map.as_deref()) {
        named.push(from_root(repo, map)?);
    }
    if let Some(chain) = chain
        && let Some(map) = &proof_pair(repo, chain)?.map
    {
        named.push(from_root(repo, map)?);
    }
    let mut files = Vec::new();
    for path in pinned(repo, set, chain.map(|c| c.proof.as_path()), &named) {
        let bytes = std::fs::read(repo.root.join(&path))
            .with_context(|| format!("cannot read {}", path.display()))?;
        files.push((path, bytes));
    }
    let found = external::Record {
        subjects,
        files: external::files_digest(&files),
        result,
    };
    Ok((found, problems))
}

/// The files that the record of the external set `set` of `repo` pins, in
/// their order: each file of the set but its manifest, then each file of the
/// directory `proof` of its chain, each group in the order of the paths.
/// Then each map of `named`, the maps that the pair files name, outside
/// these directories, and last the inventory of the set, whose lines the
/// record covers so, not only their count.
fn pinned(repo: &Repo, set: &Path, proof: Option<&Path>, named: &[PathBuf]) -> Vec<PathBuf> {
    let below = |dir: &Path| {
        let files = repo.files.iter().map(|f| f.path.clone());
        files.filter(|f| f.starts_with(dir)).collect::<Vec<_>>()
    };
    let mut pinned = below(set);
    pinned.retain(|f| *f != set.join(external::MANIFEST));
    if let Some(proof) = proof {
        pinned.extend(below(proof));
    }
    for map in named {
        if !pinned.contains(map) {
            pinned.push(map.clone());
        }
    }
    pinned.push(paths::external_inventory(set));
    pinned
}

/// The path from the root of `repo` of the map `map` of a pair.
fn from_root(repo: &Repo, map: &Path) -> Result<PathBuf> {
    let root = std::fs::canonicalize(&repo.root)?;
    let map =
        std::fs::canonicalize(map).with_context(|| format!("cannot read {}", map.display()))?;
    let below = map
        .strip_prefix(&root)
        .with_context(|| format!("{} is outside the repository", map.display()))?;
    Ok(below.to_owned())
}

/// The pair `proof` of the chain `chain` of `repo`.
fn proof_pair(repo: &Repo, chain: &external::Chain) -> Result<Pair> {
    let text = repo.read(&chain.proof.join("pair.toml"))?;
    pair(&repo.root.join(&chain.proof), &text)
        .with_context(|| format!("the proof {} of the chain", chain.proof.display()))
}

/// The problems of the chain `chain`, whose pair has the subject `key` and
/// the map `map`. Its proof must have `key` as its subject and a subject of
/// `built`, the subjects that the guard builds, as its reference. The two
/// maps must give the same ports of the subject ([`external::other_ports`]).
fn chain_problems(
    repo: &Repo,
    chain: &external::Chain,
    (key, map): (&Subject, Option<&Path>),
    built: &BTreeMap<Subject, String>,
) -> Result<Vec<String>> {
    let proof = proof_pair(repo, chain)?;
    let [reference, side] = &proof.sides;
    let mut problems = Vec::new();
    if subject(side)? != *key {
        problems.push(format!(
            "the subject of the proof {} of the chain is not the subject of the pair `{}`",
            chain.proof.display(),
            chain.pair
        ));
    }
    if !reference.silicon || !built.contains_key(&subject(reference)?) {
        problems.push(format!(
            "the reference of the proof {} of the chain is no subject that the guard builds",
            chain.proof.display()
        ));
    }
    let read = |map: Option<&Path>| {
        let map = map.context("a pair of a chain has no map")?;
        std::fs::read_to_string(map).with_context(|| format!("cannot read {}", map.display()))
    };
    let (ours, theirs) = (read(map)?, read(proof.map.as_deref())?);
    problems.extend(external::other_ports(chain, &ours, &theirs));
    Ok(problems)
}

/// Runs each pair of the external set `set` of `repo` with the reference of
/// its manifest. With no directory of the reference, prints `SKIPPED` and
/// runs nothing. A file of the reference with another SHA-256 is an error.
fn run_external(repo: &Repo, set: &Path) -> Result<Vec<String>> {
    let sets = external::sets(
        repo.files.iter().map(|f| f.path.as_path()),
        &paths::sec_dir(),
    );
    ensure!(
        sets.iter().any(|s| s == set),
        "{} is no external set: it has no tracked {} below {}",
        set.display(),
        external::MANIFEST,
        paths::sec_dir().display()
    );
    let manifest = read_manifest(repo, set)?;
    let variable = &manifest.variable;
    let Some(dir) = external::located(variable, std::env::var_os(variable))? else {
        println!(
            "SKIPPED {}: the variable `{variable}` is unset, so no pair of the set runs",
            set.display()
        );
        return Ok(Vec::new());
    };
    let joined = external::joined(&manifest, &dir)?;
    engine::require()?;
    let silicon = silicon::build(&repo.root)?.context("`silicon` does not build")?;
    let work = tempfile::tempdir().context("cannot make a temporary directory")?;
    let file = work.path().join("reference.sv");
    std::fs::write(&file, joined)?;
    let start = Instant::now();
    let reference = (repo.root.join(set).join(external::MANIFEST), file);
    let lines = lines(
        repo,
        &silicon,
        work.path(),
        &set_dirs(repo, set),
        Some(reference),
    );
    ensure!(!lines.is_empty(), "no pair in {}", set.display());
    let seconds = start.elapsed().as_secs_f64();
    let inventory = paths::external_inventory(set);
    let result = summary(&lines);
    println!(
        "sec: {result} in {seconds:.1} s, against {}",
        inventory.display()
    );
    let mut problems = audit(&repo.read(&inventory)?, &lines);
    let (found, faults) = guard(repo, &silicon, work.path(), set, &manifest, result)?;
    problems.extend(faults);
    let head = crate::repo::git(&repo.root, &["rev-parse", "HEAD"])?;
    let changed = crate::repo::git(
        &repo.root,
        &["status", "--porcelain", "--untracked-files=no"],
    )?;
    let mark = if changed.is_empty() { "" } else { "+" };
    let date = Command::new("date").args(["-u", "+%F"]).output()?.stdout;
    let commit = format!("{}{mark}", String::from_utf8_lossy(&head).trim());
    println!(
        "sec: the record of this run, for the table `run` of {}:\n{}",
        set.join(external::MANIFEST).display(),
        external::record_text(&found, String::from_utf8_lossy(&date).trim(), &commit)
    );
    Ok(problems)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_silicon_build_at_its_time_limit_is_an_error() {
        let mut build = Command::new("python3");
        build.args(["-c", "import time; time.sleep(60)"]);
        let error = built(&mut build, std::time::Duration::from_secs(1)).unwrap_err();
        let error = format!("{error:#}");
        assert!(
            error.contains("`silicon build` does not end in its time limit of 1 s"),
            "{error}"
        );
    }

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
        let miter = miter::miter(
            [&side, &side],
            controls,
            [&[], &[]],
            &pairs,
            &[],
            &[],
            false,
        );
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
            "`deps` names the dependency map of a Silicon side, and `subject` is no `.si` file \
             and no directory"
        );
        assert_eq!(
            error(&format!("engines = [\"smtbmc\"]\n{text}")),
            "`smtbmc` is no engine"
        );
    }

    #[test]
    fn a_side_can_be_a_root_directory() {
        let side = |file: &str| {
            format!("file = \"{file}\"\ndeps = \"r.deps\"\ntop = \"R()\"\nclock = \"c\"\n")
        };
        let text = format!("[reference]\n{}[subject]\n{}", side("a.si"), side("../r/"));
        let pair = pair(Path::new("tests/sec/name"), &text).unwrap();
        let subject = &pair.sides[1];
        assert_eq!(subject.file.to_str(), Some("tests/sec/name/../r/"));
        assert!(subject.silicon && pair.sides[0].silicon);
        assert_eq!(
            subject.deps.as_deref(),
            Some(Path::new("tests/sec/name/r.deps"))
        );
        assert!(!silicon_side(Path::new("tests/sec/name/../r")).unwrap());
        assert!(!silicon_side(Path::new("a.sv")).unwrap());
        assert!(super::pair(Path::new("p"), &text.replace("../r/", "../r")).is_err());
        let root = tempfile::tempdir().unwrap();
        let bare = text
            .replace("../r/", "r")
            .replace("deps = \"r.deps\"\n", "");
        std::fs::create_dir(root.path().join("r")).unwrap();
        std::fs::create_dir(root.path().join("x.si")).unwrap();
        // A directory without the last `/` fails also with `deps`, and also
        // with the name of a Silicon file.
        let named = [
            bare,
            text.replace("../r/", "r"),
            text.replace("../r/", "x.si"),
        ];
        for text in named {
            let error = super::pair(root.path(), &text).err().unwrap().to_string();
            assert!(error.ends_with("is a directory: the path of a root directory ends with `/`"));
        }
        // A Verilog side needs no build.
        let verilog = text
            .replace("a.si", "a.sv")
            .replace("deps = \"r.deps\"\n", "");
        let verilog = super::pair(root.path(), &verilog).unwrap();
        assert!(!verilog.sides[0].silicon && verilog.sides[1].silicon);
        let built = emitted(&verilog.sides[0], Path::new("silicon"), root.path());
        let built = built.ok().unwrap();
        assert_eq!(built, (root.path().join("a.sv"), "R()".to_owned()));
    }

    #[test]
    fn each_side_builds_into_its_own_directory() {
        let root = tempfile::tempdir().unwrap();
        let dirs = [0, 1].map(|i| build_dir(root.path(), i).unwrap());
        assert_ne!(dirs[0], dirs[1]);
        assert!(
            dirs.iter()
                .all(|d| d.is_dir() && d.parent() == Some(root.path()))
        );
        assert_eq!(build_dir(root.path(), 1).unwrap(), dirs[1]);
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

    /// A tree with the directory `tests/sec/<path>` of a pair for each of
    /// `paths`, and the runs of the tool on it.
    fn tree(paths: &[&str]) -> (tempfile::TempDir, PathBuf) {
        let root = tempfile::tempdir().unwrap();
        let sec = root.path().join("tests/sec");
        let side = "file = \"a.sv\"\ntop = \"m\"\n";
        for path in paths {
            std::fs::create_dir_all(sec.join(path)).unwrap();
            let text = format!("[reference]\n{side}[subject]\n{side}");
            std::fs::write(sec.join(path).join("pair.toml"), text).unwrap();
        }
        (root, sec)
    }

    #[test]
    fn a_later_pair_cannot_change_a_cached_proof() {
        let (root, sec) = tree(&["p"]);
        let work = root.path().join("work");
        let text = "attribute \\keep_hierarchy 1\nmodule \\m\n  wire input 1 \\d\n  \
                    wire output 2 \\q\n  connect \\q \\d\nend\n";
        let top = child::kept(text, "\\m").unwrap();
        let proof = proof::Proof {
            name: "p".to_owned(),
            line: "PASS p: a proof".to_owned(),
            tops: [top.clone(), top.clone()],
            mode: "one step in each cycle".to_owned(),
            pairs: 0,
            pins: Vec::new(),
            reset: None,
            first: None,
            late: Vec::new(),
            unpaired: [0, 0],
            solos: Default::default(),
            proofs: Vec::new(),
        };
        let mut runs = Runs::new(Path::new("silicon"), &work, sec.clone(), None);
        let digest = proof.digest();
        runs.done
            .insert(sec.join("p"), ("PASS p: a proof".to_owned(), Ok(proof)));
        // Another pair writes another top where this pair read its top.
        std::fs::create_dir_all(work.join("p")).unwrap();
        let other = text.replace("connect \\q \\d", "connect \\q 1'0");
        std::fs::write(work.join("p/sec_reference.hier.il"), other).unwrap();
        let found = runs.proof(&sec.join("p")).unwrap();
        assert_eq!(found.tops[0].text(), top.text());
        assert_eq!(found.digest(), digest);
    }

    /// A repository with the external set `tests/sec/x` and the root
    /// directory `lib/`: the file `lib/a.si`, the pair `base`, and the
    /// mutant `mutant` whose edit finds `find` in `a.si`.
    fn set_tree(find: &str) -> (tempfile::TempDir, Repo) {
        let root = tempfile::tempdir().unwrap();
        let write = |path: &str, text: &str| {
            let path = root.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        write("lib/a.si", "let a = 1;\n");
        write("tests/sec/x/reference.toml", "");
        let side = "[reference]\nfile = \"../reference.toml\"\ntop = \"m\"\n\
                    [subject]\nfile = \"../../../../lib/\"\ntop = \"M()\"\n";
        write("tests/sec/x/base/map.txt", "");
        write("tests/sec/x/base/pair.toml", side);
        let edit =
            format!("[[subject.edit]]\nfile = \"a.si\"\nfind = \"{find}\"\nreplace = \"b\"\n");
        write("tests/sec/x/mutant/pair.toml", &format!("{side}{edit}"));
        let files = [
            "lib/a.si",
            "tests/sec/x/base/map.txt",
            "tests/sec/x/base/pair.toml",
            "tests/sec/x/mutant/pair.toml",
            "tests/sec/x/reference.toml",
        ];
        let files = files.map(|path| crate::repo::TrackedFile {
            path: PathBuf::from(path),
            is_symlink: false,
            is_executable: false,
        });
        let repo = Repo::from_parts(root.path().to_owned(), files.to_vec());
        (root, repo)
    }

    #[test]
    fn each_edit_of_a_set_applies_with_no_reference() {
        let set = Path::new("tests/sec/x");
        let (_root, repo) = set_tree("a = 1");
        let (pairs, problems) = set_pairs(&repo, set);
        assert_eq!(problems, [""; 0]);
        let names: Vec<&str> = pairs.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["base", "mutant"]);
        let (_root, repo) = set_tree("a = 2");
        let (pairs, problems) = set_pairs(&repo, set);
        assert_eq!(pairs.len(), 1);
        assert_eq!(
            problems,
            [
                "the pair `mutant` of tests/sec/x: the edit of `a.si`: its `find` occurs 0 times, not once"
            ]
        );
    }

    #[test]
    fn the_record_pins_the_files_of_the_set_and_of_the_proof() {
        let files = [
            "tests/sec/r/map.txt",
            "tests/sec/r/pair.toml",
            "tests/sec/x/a/map.txt",
            "tests/sec/x/a/pair.toml",
            "tests/sec/x/b/pair.toml",
            "tests/sec/x/reference.toml",
            "tests/sec/y/pair.toml",
        ];
        let files = files.map(|path| crate::repo::TrackedFile {
            path: PathBuf::from(path),
            is_symlink: false,
            is_executable: false,
        });
        let repo = Repo::from_parts(PathBuf::from("/"), files.to_vec());
        let set = Path::new("tests/sec/x");
        let named = [
            "tests/sec/x/a/map.txt",
            "tests/sec/s/map.txt",
            "tests/sec/r/map.txt",
        ];
        let named = named.map(PathBuf::from);
        let found = pinned(&repo, set, Some(Path::new("tests/sec/r")), &named);
        let expected = [
            "tests/sec/x/a/map.txt",
            "tests/sec/x/a/pair.toml",
            "tests/sec/x/b/pair.toml",
            "tests/sec/r/map.txt",
            "tests/sec/r/pair.toml",
            "tests/sec/s/map.txt",
            "tests/inventory/sec-x.txt",
        ];
        assert_eq!(found, expected.map(PathBuf::from));
        let mut alone: Vec<PathBuf> = expected[..3].iter().map(PathBuf::from).collect();
        alone.push(PathBuf::from("tests/inventory/sec-x.txt"));
        assert_eq!(pinned(&repo, set, None, &[]), alone);
    }

    #[test]
    fn the_guard_names_each_subject_that_it_cannot_cover() {
        let root = tempfile::tempdir().unwrap();
        let write = |path: &str, text: &str| {
            let path = root.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        let manifest =
            "variable = \"REF\"\njoined = \"{d}\"\n[[file]]\nname = \"a.sv\"\nsha256 = \"{d}\"\n\
                        [chain]\npair = \"absent\"\nproof = \"tests/sec/r\"\n"
                .replace("{d}", &"a".repeat(64));
        let reference = "[reference]\nfile = \"../reference.toml\"\ntop = \"m\"\n";
        let files = [
            ("lib/a.si", "let a = 1;\n".to_owned()),
            ("tests/inventory/sec-x.txt", String::new()),
            (
                "tests/sec/r/pair.toml",
                format!("{reference}[subject]\nfile = \"a.sv\"\ntop = \"m\"\n"),
            ),
            (
                "tests/sec/x/mutant/pair.toml",
                format!(
                    "{reference}[subject]\nfile = \"../../../../lib/\"\ntop = \"M()\"\n\
                     [[subject.edit]]\nfile = \"a.si\"\nfind = \"a = 1\"\nreplace = \"a = 2\"\n"
                ),
            ),
            ("tests/sec/x/reference.toml", manifest.clone()),
            (
                "tests/sec/x/sv/pair.toml",
                format!("{reference}[subject]\nfile = \"a.sv\"\ntop = \"m\"\n"),
            ),
        ];
        for (path, text) in &files {
            write(path, text);
        }
        let files = files.map(|(path, _)| crate::repo::TrackedFile {
            path: PathBuf::from(path),
            is_symlink: false,
            is_executable: false,
        });
        let repo = Repo::from_parts(root.path().to_owned(), files.to_vec());
        let manifest = external::manifest(&manifest).unwrap();
        let set = Path::new("tests/sec/x");
        let work = root.path().join("work");
        let (found, problems) = guard(
            &repo,
            Path::new("silicon"),
            &work,
            set,
            &manifest,
            String::new(),
        )
        .unwrap();
        assert!(found.subjects.is_empty());
        assert_eq!(
            problems,
            [
                "the pair `sv` of tests/sec/x: the subject is no Silicon side, so the guard cannot build it",
                "the chain of tests/sec/x/reference.toml names the pair `absent`, and the set has no such pair with a Silicon subject",
                "the pair `mutant` of tests/sec/x: its edits change a subject that the guard does not build",
            ]
        );
    }

    #[test]
    fn the_proof_of_a_chain_links_its_subject_to_a_built_subject() {
        let (root, repo) = set_tree("a = 1");
        let (pairs, _) = set_pairs(&repo, Path::new("tests/sec/x"));
        let key = subject(&pairs[0].1.sides[1]).unwrap();
        let chain = external::Chain {
            pair: "mutant".to_owned(),
            proof: PathBuf::from("tests/sec/r"),
        };
        let proof = |top: &str| {
            let text = format!(
                "map = \"map.txt\"\n[reference]\nfile = \"../../../lib/\"\ntop = \"M()\"\n\
                 [subject]\nfile = \"../../../lib/\"\ntop = \"{top}\"\n"
            );
            std::fs::create_dir_all(root.path().join("tests/sec/r")).unwrap();
            std::fs::write(root.path().join("tests/sec/r/pair.toml"), text).unwrap();
            std::fs::write(root.path().join("tests/sec/r/map.txt"), "").unwrap();
        };
        let map = root.path().join("tests/sec/x/base/map.txt");
        let built = BTreeMap::from([(key.clone(), String::new())]);
        proof("M()");
        assert_eq!(
            chain_problems(&repo, &chain, (&key, Some(&map)), &built).unwrap(),
            [""; 0]
        );
        proof("N()");
        assert_eq!(
            chain_problems(&repo, &chain, (&key, Some(&map)), &built).unwrap(),
            [
                "the subject of the proof tests/sec/r of the chain is not the subject of the pair `mutant`"
            ]
        );
        assert_eq!(
            chain_problems(&repo, &chain, (&key, Some(&map)), &BTreeMap::new()).unwrap()[1],
            "the reference of the proof tests/sec/r of the chain is no subject that the guard builds"
        );
    }

    #[test]
    fn a_proof_on_a_cycle_of_the_maps_is_no_proof() {
        let (root, sec) = tree(&["a", "b", "x"]);
        let work = root.path().join("work");
        let mut runs = Runs::new(Path::new("silicon"), &work, sec.clone(), None);
        // The pair `dir` names the proof `proof` of its child.
        let names = |dir: &str, proof: &str| {
            let side = "file = \"a.sv\"\ntop = \"m\"\n";
            let text = format!("map = \"map.txt\"\n[reference]\n{side}[subject]\n{side}");
            std::fs::write(sec.join(dir).join("pair.toml"), text).unwrap();
            std::fs::write(
                sec.join(dir).join("map.txt"),
                format!("child u u {proof}\n"),
            )
            .unwrap();
        };
        names("a", "a");
        assert_eq!(
            runs.proof(&sec.join("a")).err().as_deref(),
            Some("the proofs `a`, `a` are a cycle: no proof can rest on itself")
        );
        names("a", "b");
        names("b", "a");
        names("x", "a");
        assert_eq!(
            runs.proof(&sec.join("a")).err().as_deref(),
            Some("the proofs `a`, `b`, `a` are a cycle: no proof can rest on itself")
        );
        assert_eq!(
            runs.proof(&sec.join("b")).err().as_deref(),
            Some("the proofs `b`, `a`, `b` are a cycle: no proof can rest on itself")
        );
        // `x` names a proof on the cycle, and it is on no cycle itself.
        assert_eq!(proof_cycle(&sec.join("x")), None);
        // The check comes before the run: no result of `a` exists.
        assert!(runs.done.is_empty());
    }

    #[test]
    fn a_child_inside_another_stand_in_is_a_fault() {
        let paths = [["p", "p"], ["p.q.g", "p.q.g"], ["pq", "m.pq"]];
        assert_eq!(
            inside_faults(&paths),
            ["reference: the child `p.q.g` is inside the stand-in `p`"]
        );
        assert_eq!(
            inside_faults(&[["u", "m"], ["v", "m.v"]]),
            ["subject: the child `m.v` is inside the stand-in `m`"]
        );
        assert_eq!(inside_faults(&[["m.u", "m.u"], ["m.v", "m.v"]]), [""; 0]);
    }

    #[test]
    fn the_result_of_a_pair_is_the_result_of_its_directory() {
        let (root, sec) = tree(&["p", "q"]);
        let work = root.path().join("work");
        let mut runs = Runs::new(Path::new("silicon"), &work, sec.clone(), None);
        let text = "attribute \\keep_hierarchy 1\nmodule \\m\nend\n";
        let top = child::kept(text, "\\m").unwrap();
        let proof = proof::Proof {
            name: "p".to_owned(),
            line: "PASS p: a proof".to_owned(),
            tops: [top.clone(), top],
            mode: "one step in each cycle".to_owned(),
            pairs: 0,
            pins: Vec::new(),
            reset: None,
            first: None,
            late: Vec::new(),
            unpaired: [0, 0],
            solos: Default::default(),
            proofs: Vec::new(),
        };
        runs.done
            .insert(sec.join("p"), ("PASS p: a proof".to_owned(), Ok(proof)));
        runs.done.insert(
            sec.join("q"),
            ("FAIL q: no engine: why".to_owned(), Err(String::new())),
        );
        // Each parent that names a proof reads the one result of its directory.
        assert_eq!(runs.proof(&sec.join("p")).unwrap().name, "p");
        assert_eq!(runs.proof(&sec.join("p")).unwrap().name, "p");
        assert_eq!(
            runs.proof(&sec.join("q")).err().as_deref(),
            Some("the proof `q` gives `FAIL`, not `PASS`")
        );
        assert_eq!(runs.done.len(), 2);
    }

    #[test]
    fn two_pairs_with_one_name_fail_and_are_no_proof() {
        let (root, sec) = tree(&["a/p", "b/p"]);
        let work = root.path().join("work");
        let mut runs = Runs::new(Path::new("silicon"), &work, sec.clone(), None);
        runs.names = BTreeMap::from([(
            "p".to_owned(),
            vec![PathBuf::from("a/p"), PathBuf::from("b/p")],
        )]);
        let line = "FAIL p: no engine: the pairs `a/p`, `b/p` have one name";
        assert_eq!(runs.result(&sec.join("b/p")).0, line);
        assert_eq!(
            runs.proof(&sec.join("a/p")).err().as_deref(),
            Some("the proof `p` gives `FAIL`, not `PASS`")
        );
        assert_eq!(
            runs.proof(&sec.join("a/q")).err().as_deref(),
            Some("`q` is no pair of the directory of the parent")
        );
    }

    #[test]
    fn a_side_can_have_no_clock_and_then_no_reset() {
        let side = "file = \"a.sv\"\ntop = \"m\"\n";
        let text = format!("[reference]\n{side}[subject]\n{side}");
        let pair = pair(Path::new("p"), &text).unwrap();
        assert!(pair.sides[0].clocks.is_empty() && pair.sides[1].reset.is_none());
        let error = |text: &str| super::pair(Path::new("p"), text).err().unwrap().to_string();
        let reset = text.replace("[subject]", "reset = \"r\"\n[subject]");
        assert_eq!(error(&reset), "`reference` has a `reset` and no `clock`");
        let more = text.replace("[subject]", "clocks = [\"c\"]\n[subject]");
        assert_eq!(error(&more), "`reference` has `clocks` and no `clock`");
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
