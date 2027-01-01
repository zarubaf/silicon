// SPDX-License-Identifier: Apache-2.0
//! `cargo xtask cosim`: a random simulation of the two sides of each pair of
//! `cargo xtask sec`, as a check beside its proofs (#814). It is no proof, so
//! a result says "no mismatch", never "equal".
//!
//! It reads the two texts as Verilator reads them, and it shares with `sec`
//! only the reading of the pair file and the map, and the build of a Silicon
//! side. The guide of the tests (`doc/guide/testing.md`) gives its rules.

mod bench;
mod stimulus;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Context, Result};

use crate::repo::Repo;
use crate::sec::{self, SIDES, map, pins};
use crate::svsim::{self, LIMIT, TIME_LIMIT, limited, output};
use crate::{paths, silicon};
use bench::{Controls, Deposit, Port, Variable};
use stimulus::{Plan, Random, Schedule};

/// The options of Verilator for the reading of a side. A warning is no
/// error, so a text that `sec` refuses can still run. `SYNTHESIS` gives the
/// text that `sec` reads. The testbench writes the start state from a second
/// process (`MULTIDRIVEN`). Without `-fno-dedup`, Verilator merges two
/// registers with one next value, and they then have one start value.
const READ: &str = "--timing -fno-dedup --x-initial unique --x-assign unique -Wno-fatal \
                    -Wno-lint -Wno-style -Wno-MULTIDRIVEN -Wno-TIMESCALEMOD \
                    --timescale 1ns/1ns -DSYNTHESIS";

/// The options of Verilator for a testbench.
fn flags() -> Vec<&'static str> {
    READ.split_whitespace()
        .chain(["--trace", "--prefix", "Vcosim"])
        .collect()
}

/// The options of the command.
#[derive(Debug, clap::Args)]
pub struct Args {
    /// The pair directories to simulate. With none, each pair of `tests/sec/` runs, and the lines must equal `tests/inventory/cosim.txt`.
    pairs: Vec<PathBuf>,
    #[command(flatten)]
    budget: Budget,
}

/// The size of a run.
#[derive(Debug, Clone, Copy, clap::Args)]
pub struct Budget {
    /// The first seed. Seed `k` gives the stimulus and the start state of its run.
    #[arg(long, default_value_t = 1)]
    seed: u64,
    /// The number of seeds of each pair.
    #[arg(long, default_value_t = 8, value_parser = clap::value_parser!(u64).range(1..))]
    seeds: u64,
    /// The cycles of an odd seed. An even seed has five times more. With more clocks, a run has two steps for each cycle.
    #[arg(long, default_value_t = 500)]
    cycles: usize,
    /// The chance in percent of an active reset in a step after cycle 0.
    #[arg(long, default_value_t = 5, value_parser = clap::value_parser!(u64).range(0..=100))]
    reset_percent: u64,
}

impl Budget {
    /// The cycles of the seed `seed`: five times more for an even seed.
    fn cycles(self, seed: u64) -> usize {
        self.cycles * if seed.is_multiple_of(2) { 5 } else { 1 }
    }
}

/// The result of the simulation of one pair: no mismatch, the text of the
/// first mismatch, or the reason why the pair does not run.
enum Outcome {
    NoMismatch,
    Mismatch(String),
    NotRun(String),
}

/// What the simulation of a pair needs from the run.
struct Run<'a> {
    silicon: &'a Path,
    runtime: &'a [PathBuf],
    budget: Budget,
    /// The directory of the waveforms.
    waves: &'a Path,
    /// The directory `tests/sec/`.
    sec: &'a Path,
}

/// One side, built: its directory, its simulation, and the active value of
/// its reset.
struct Built {
    dir: PathBuf,
    sim: PathBuf,
    active: Option<bool>,
}

/// The time limit in seconds of one run of a testbench.
const RUN_LIMIT: u64 = 60;

/// `result` with the reason `reason` in place of its error. The error goes
/// to the output: the messages of the tools have paths, so they are not a
/// part of the result line. A time limit is a part of the reason, and the
/// line of the pair is then an `ERROR` ([`line`]).
fn printed<T>(result: Result<T>, reason: String) -> Result<T, String> {
    result.map_err(|error| {
        if error.to_string() == TIME_LIMIT {
            return format!("{reason}: {TIME_LIMIT}");
        }
        println!("{error:#}");
        reason
    })
}

/// The ports of `file` with the top `top`, and the variables that its flat C++
/// model keeps, from Verilator in `dir`.
fn model(file: &Path, top: &str, dir: &Path) -> Result<(Vec<Port>, Vec<Variable>)> {
    let mut command = limited("verilator", LIMIT);
    command
        .args(["--cc", "--flatten", "--prefix", "Vside"])
        .args(["--top-module", top])
        .args(READ.split_whitespace())
        .arg("--Mdir")
        .arg(dir)
        .arg(file);
    output(&mut command)?;
    let ports = bench::ports(&std::fs::read_to_string(dir.join("Vside.h"))?)?;
    Ok((ports, bench::read_variables(dir)?))
}

/// The targets of each line of `pairs` that is no `child` line, on the side
/// `side`, as the text of the testbench.
fn line_targets(pairs: &[map::Pair], side: usize) -> Vec<Vec<String>> {
    let lines = pairs.iter().filter(|p| p.kind != map::Kind::Child);
    let target = |part: &map::Part| match part.bits {
        None => bench::reference(&part.register),
        Some((high, low)) => format!("{}[{high}:{low}]", bench::reference(&part.register)),
    };
    lines
        .map(|line| line.parts[side].iter().map(target).collect())
        .collect()
}

/// The variables of each `child` line of `pairs` on the two sides. The
/// variables of the two instances of a line pair by their paths below the
/// instances. A variable that Verilator keeps on one side only has no
/// partner, because the other side does not read it. A line that names the
/// proof of its child pairs no state: the two children have two texts, and
/// the proof has its own witness. `Err` names a variable of two shapes.
fn child_variables(
    pairs: &[map::Pair],
    variables: [&[Variable]; 2],
) -> Result<[Vec<Variable>; 2], String> {
    let mut found: [Vec<Variable>; 2] = Default::default();
    let one_text = |p: &&map::Pair| p.kind == map::Kind::Child && p.proof.is_none();
    for line in pairs.iter().filter(one_text) {
        let below = |side: usize, path: &str| -> BTreeMap<String, &Variable> {
            let prefix = format!("{path}.");
            let inside = variables[side].iter();
            inside
                .filter_map(|v| Some((v.path.strip_prefix(&prefix)?.to_owned(), v)))
                .collect()
        };
        let subject = below(1, &line.subject);
        for (rest, ours) in below(0, &line.reference) {
            let Some(theirs) = subject.get(&rest) else {
                continue;
            };
            if (ours.width, &ours.words) != (theirs.width, &theirs.words) {
                let names = (&line.reference, &line.subject);
                return Err(format!(
                    "the child `{}`/`{}` has two shapes of `{rest}`",
                    names.0, names.1
                ));
            }
            found[0].push(ours.clone());
            found[1].push((*theirs).clone());
        }
    }
    Ok(found)
}

/// The start values of a seed for the deposits `deposits` with the widths
/// `widths`: the complements, and then the values ([`bench::testbench`]).
/// The two sides have the same shape of deposits, so they get the same
/// values.
fn starts(deposits: &[Deposit], widths: &[usize], random: &mut Random) -> Vec<String> {
    let mut values = Vec::new();
    for (deposit, width) in deposits.iter().zip(widths) {
        let count = match deposit {
            Deposit::Line(_) => 1,
            Deposit::Variable(variable) => variable.count(),
        };
        values.extend((0..count).map(|_| random.hex(*width)));
    }
    let mut all: Vec<String> = values.iter().map(|v| stimulus::complement(v)).collect();
    all.extend(values);
    all
}

/// The two sides of a pair, built, with their data ports, the shape of
/// their start values, and the claims of the `constant` lines of each side.
type Sides = ([Built; 2], Vec<Port>, Vec<Deposit>, Constants);

/// The claims of the `constant` lines of each side: the port and its value,
/// in the order of the outputs of the testbench after the data outputs.
type Constants = [Vec<(String, pins::Value)>; 2];

/// Takes the ports of one side out of `ports`, the ports of each side after
/// the `port` lines, with the checks of `sec` (the design of the Chipyard
/// equivalence, section 4.16). `controls` names the clocks and the reset of
/// each side, and `lines` are the lines of one side of the map. Returns the
/// ports of one side of each side for the testbench, and the constants. An
/// output of a `drop` line stays open. `Err` gives why the pair does not
/// run: each fault that `sec` gives the lines.
fn solo_ports(
    ports: [&mut Vec<Port>; 2],
    controls: [&Controls; 2],
    lines: &[map::LoneLine],
) -> Result<([Vec<bench::Lone>; 2], Constants), String> {
    let mut found: [Vec<(String, usize, bool)>; 2] = Default::default();
    for side in 0..2 {
        let c = controls[side];
        let mut names: Vec<&str> = c.clocks.iter().map(String::as_str).collect();
        names.extend(c.reset.map(|r| r.0));
        names.extend(pins::clock_inputs(lines, side));
        found[side] = ports[side]
            .iter()
            .map(|p| (p.name.clone(), p.width, p.input))
            .collect();
        pins::take_controls(&mut found[side], &names)
            .map_err(|f| format!("{}: {f}", SIDES[side]))?;
    }
    let clocks = controls.map(|c| c.clocks.iter().map(String::as_str).collect::<Vec<&str>>());
    let [r, s] = &mut found;
    let (bound, faults) = pins::one_side([r, s], lines, [&clocks[0], &clocks[1]]);
    if !faults.is_empty() {
        return Err(faults.join("; "));
    }
    let mut solos: [Vec<bench::Lone>; 2] = Default::default();
    let mut constants: Constants = Default::default();
    for (side, (list, ports)) in bound.into_iter().zip(ports).enumerate() {
        ports.retain(|p| !list.iter().any(|l| l.name == p.name));
        for item in list {
            let bound = match item.bound {
                pins::Bound::Tie(value) => bench::Bound::Tie(value.verilog()),
                pins::Bound::Clock(clock) => {
                    let at = clocks[side].iter().position(|c| *c == clock);
                    bench::Bound::Clock(at.unwrap_or_default())
                }
                pins::Bound::Constant(value) => {
                    constants[side].push((item.name.clone(), value));
                    bench::Bound::Constant
                }
                pins::Bound::Any => bench::Bound::Any,
                pins::Bound::Free => continue,
            };
            solos[side].push(bench::Lone {
                name: item.name,
                width: item.width,
                bound,
            });
        }
    }
    Ok((solos, constants))
}

/// The lines of the maps of the proofs that the `child` lines of `pairs`
/// name, each with the paths of its instances before its registers. The map
/// of the proof of a child pairs the start state of the two children, and
/// the maps of the proofs below it pair the state below it. `home` is the
/// directory of the pair of `pairs`, and the proofs are beside it. The maps
/// with names build into `dir`. `chain` names the proofs above `pairs`, so a
/// cycle of the proofs is an error and the reading ends.
fn proof_lines(
    pairs: &[map::Pair],
    run: &Run,
    dir: &Path,
    home: &Path,
    chain: &[&str],
) -> Result<Vec<map::Pair>, String> {
    let mut inner = Vec::new();
    for (line, name) in pairs.iter().filter_map(|p| Some((p, p.proof.as_ref()?))) {
        if chain.contains(&name.as_str()) {
            return Err(format!("the proof `{name}` is in a cycle of the proofs"));
        }
        let proof = home.with_file_name(name);
        let text = std::fs::read_to_string(proof.join("pair.toml"));
        let found = text.map_err(anyhow::Error::from);
        let found = found.and_then(|t| sec::pair(&proof, &t));
        let found = found.and_then(|p| sec::register_map(&p, run.silicon, &dir.join(name)));
        let found = found.map_err(|e| format!("the proof `{name}`: {e:#}"))?;
        let paths = [&line.reference, &line.subject];
        let mut below = chain.to_vec();
        below.push(name);
        let deeper = proof_lines(&found.pairs, run, dir, &proof, &below)?;
        let lines = found.pairs.into_iter().chain(deeper);
        for proof in lines.filter(|p| p.kind != map::Kind::Child) {
            let parts = [0, 1].map(|i| {
                let parts = proof.parts[i].iter().map(|part| map::Part {
                    register: format!("{}.{}", paths[i], part.register),
                    bits: part.bits,
                });
                parts.collect()
            });
            inner.push(map::Pair { parts, ..proof });
        }
    }
    Ok(inner)
}

/// Builds the two sides of `pair` in `dir`. `Err` gives the reason why the
/// pair does not run.
fn build(pair: &sec::Pair, run: &Run, dir: &Path, home: &Path) -> Result<Sides, String> {
    if pair.sides[0].reset.is_some() != pair.sides[1].reset.is_some() {
        return Err("one side has a reset, and the other has none".to_owned());
    }
    if pair.sides[0].clocks.len() != pair.sides[1].clocks.len() {
        return Err("the two sides have two numbers of clocks".to_owned());
    }
    let map = sec::register_map(pair, run.silicon, &dir.join("names"));
    let map = map.map_err(|e| format!("the map: {e:#}"))?;
    let mut pairs = map.pairs;
    let inner = proof_lines(&pairs, run, dir, home, &[])?;
    pairs.extend(inner);
    let mut models = Vec::new();
    for (index, source) in pair.sides.iter().enumerate() {
        let side = dir.join(SIDES[index]);
        std::fs::create_dir_all(&side).map_err(|e| e.to_string())?;
        let emitted = sec::emitted(source, run.silicon, &side);
        let (file, top) = printed(emitted, format!("the {} does not build", SIDES[index]))?;
        let read = model(&file, &top, &side.join("model"));
        let (mut ports, variables) =
            printed(read, format!("Verilator rejects the {}", SIDES[index]))?;
        // A `port` line names the partner of a port of the reference.
        for port in &mut ports {
            let line = map.ports.iter().find(|line| line[index] == port.name);
            port.name = line.map_or(port.name.clone(), |line| line[0].clone());
        }
        models.push((file, top, ports, variables, side));
    }
    let controls = pair.sides.each_ref().map(|s| Controls {
        clocks: &s.clocks,
        reset: s.reset.as_deref().map(|r| (r, !s.low)),
    });
    let (solos, constants) = match models.as_mut_slice() {
        [r, s] => solo_ports(
            [&mut r.2, &mut s.2],
            [&controls[0], &controls[1]],
            &map.solos,
        )?,
        _ => return Err("a pair has two sides".to_owned()),
    };
    let data = bench::data_ports([&models[0].2, &models[1].2], [&controls[0], &controls[1]])?;
    let outputs = data.iter().filter(|p| !p.input);
    if let Some(name) = pair
        .after_reset
        .iter()
        .find(|n| !outputs.clone().any(|p| &p.name == *n))
    {
        return Err(format!("`{name}` of `after_reset` is no output"));
    }
    let children = child_variables(&pairs, [&models[0].3, &models[1].3])?;
    let mut built = Vec::new();
    let mut deposits = Vec::new();
    for (index, (file, top, _, _, dir)) in models.into_iter().enumerate() {
        let variables = children[index].iter().cloned();
        deposits = variables.map(Deposit::Variable).collect();
        deposits.extend(line_targets(&pairs, index).into_iter().map(Deposit::Line));
        let testbench = dir.join("bench.sv");
        let own = data.iter().map(|port| {
            let mut own = port.clone();
            let line = map.ports.iter().find(|line| line[0] == port.name);
            own.name = line.map_or(own.name.clone(), |line| line[index].clone());
            own
        });
        let own: Vec<Port> = own.collect();
        let text = bench::testbench(&top, &controls[index], &own, &solos[index], &deposits);
        std::fs::write(&testbench, text).map_err(|e| e.to_string())?;
        let sim = svsim::build(
            &[file, testbench],
            &dir.join("obj"),
            run.runtime,
            bench::NAME,
            &flags(),
        );
        let reason = format!("Verilator rejects the testbench of the {}", SIDES[index]);
        let sim = printed(sim, reason)?;
        let active = controls[index].reset.map(|r| r.1);
        built.push(Built { dir, sim, active });
    }
    let built = <[Built; 2]>::try_from(built).map_err(|_| "a pair has two sides".to_owned())?;
    Ok((built, data, deposits, constants))
}

/// The output lines of the simulation `sim` with the stimulus `input` and
/// the seed `seed` of Verilator, each as its values. With `wave`, Verilator
/// writes a waveform there.
fn simulate(sim: &Path, input: &Path, seed: u64, wave: Option<&Path>) -> Result<Vec<Vec<String>>> {
    let mut command = limited(sim, RUN_LIMIT);
    command
        .arg(format!("+stim={}", input.display()))
        .arg(format!("+verilator+seed+{seed}"))
        .arg("+verilator+rand+reset+2");
    command.args(wave.map(|w| format!("+wave={}", w.display())));
    let text = output(&mut command)?;
    let lines = text.lines().filter_map(|l| l.strip_prefix("= "));
    Ok(lines
        .map(|l| l.split(' ').map(str::to_owned).collect())
        .collect())
}

/// The width of each deposit of the two sides `sides`, from the option
/// `+widths` of each testbench. The widths of a line of the map must be
/// equal on the two sides.
fn widths(sides: &[Built; 2]) -> Result<Vec<usize>, String> {
    let mut found = Vec::new();
    for (side, name) in sides.iter().zip(SIDES) {
        let text = output(limited(&side.sim, RUN_LIMIT).arg("+widths"));
        let text = printed(text, format!("the testbench of the {name} stops"))?;
        let words = text
            .lines()
            .filter_map(|l| l.strip_prefix("w ")?.parse().ok());
        found.push(words.collect::<Vec<usize>>());
    }
    match found.as_slice() {
        [reference, subject] if reference == subject => Ok(found.swap_remove(0)),
        _ => Err("a line of the map has two widths".to_owned()),
    }
}

/// The first step and output in which the two sides `shown` differ. The
/// outputs `outputs` of `after_reset` do not compare in cycle 0.
fn first_mismatch(
    shown: &[Vec<Vec<String>>; 2],
    outputs: &[&str],
    after_reset: &[String],
    schedule: &Schedule,
) -> Option<(usize, usize)> {
    for (step, (a, b)) in shown[0].iter().zip(&shown[1]).enumerate() {
        for (index, name) in outputs.iter().enumerate() {
            let skipped = schedule.cycle[step] == 0 && after_reset.iter().any(|n| n == name);
            if !skipped && a.get(index) != b.get(index) {
                return Some((step, index));
            }
        }
    }
    None
}

/// The first step in which an output of a `constant` line of `constants`
/// does not hold its value, and the text of the mismatch. In the lines of
/// each side `shown`, these outputs follow the `count` data outputs.
fn constant_mismatch(
    shown: &[Vec<Vec<String>>; 2],
    count: usize,
    constants: &Constants,
) -> Option<(usize, String)> {
    let mut found: Option<(usize, String)> = None;
    for (side, claims) in constants.iter().enumerate() {
        for (index, (name, value)) in claims.iter().enumerate() {
            let wanted = value.hex();
            let step = shown[side]
                .iter()
                .position(|line| line.get(count + index) != Some(&wanted));
            if let Some(step) = step.filter(|s| found.as_ref().is_none_or(|f| *s < f.0)) {
                let got = shown[side][step]
                    .get(count + index)
                    .cloned()
                    .unwrap_or_default();
                let text = format!(
                    "on the output `{name}` of the {}: 'h{got}, not its constant 'h{wanted}",
                    SIDES[side]
                );
                found = Some((step, text));
            }
        }
    }
    found
}

/// The place of the step `step` in the text of a mismatch.
fn place(step: usize, schedule: &Schedule, clocks: usize) -> String {
    let cycle = schedule.cycle[step];
    match clocks {
        1 => format!("in cycle {cycle} with the clock at {}", step % 2),
        _ => format!("in step {step} (cycle {cycle})"),
    }
}

/// Simulates the pair `pair` with the path `name` below `tests/sec/` in `dir`.
/// A mismatch writes the waveforms of the two sides up to it into a
/// directory of `run`.
fn compare(name: &Path, pair: &sec::Pair, run: &Run, dir: &Path) -> Result<Outcome> {
    let waves = run.waves.join(name);
    let _ = std::fs::remove_dir_all(&waves);
    let home = run.sec.join(name);
    let built = build(pair, run, dir, &home).and_then(|built| Ok((widths(&built.0)?, built)));
    let (widths, (sides, data, deposits, constants)) = match built {
        Ok(built) => built,
        Err(reason) => return Ok(Outcome::NotRun(reason)),
    };
    let inputs: Vec<usize> = data.iter().filter(|p| p.input).map(|p| p.width).collect();
    let outputs = data.iter().filter(|p| !p.input);
    let outputs: Vec<&str> = outputs.map(|p| p.name.as_str()).collect();
    let budget = run.budget;
    let clocks = pair.sides[0].clocks.len();
    let plan = Plan {
        clocks,
        inputs: &inputs,
        steps: 2 * budget.cycles,
        reset_percent: budget.reset_percent,
    };
    for seed in budget.seed..budget.seed + budget.seeds {
        // An even seed has one reset only, in cycle 0, and five times the cycles,
        // so it reaches deep states.
        let deep = seed.is_multiple_of(2);
        let plan = Plan {
            reset_percent: if deep { 0 } else { plan.reset_percent },
            steps: 2 * budget.cycles(seed),
            ..plan
        };
        let mut random = Random::new(seed);
        let values = starts(&deposits, &widths, &mut random);
        let schedule = stimulus::schedule(&plan, &mut random);
        // The two sides differ in the seed of Verilator, so a register with no
        // line has its own start value on each side.
        let side_run = |index: usize, steps: usize, wave: Option<&Path>| {
            let side: &Built = &sides[index];
            let input = side.dir.join("stim.txt");
            std::fs::write(
                &input,
                stimulus::text(&values, &schedule, steps, side.active),
            )?;
            simulate(&side.sim, &input, 2 * seed + 1 + index as u64, wave)
        };
        let mut shown: [Vec<Vec<String>>; 2] = Default::default();
        for (index, lines) in shown.iter_mut().enumerate() {
            let reason = format!("the simulation of the {} stops", SIDES[index]);
            match printed(side_run(index, plan.steps, None), reason.clone()) {
                Ok(found) if found.len() == plan.steps => *lines = found,
                Ok(_) => return Ok(Outcome::NotRun(reason)),
                Err(reason) => return Ok(Outcome::NotRun(reason)),
            }
        }
        let pair_mismatch = first_mismatch(&shown, &outputs, &pair.after_reset, &schedule);
        let constant = constant_mismatch(&shown, outputs.len(), &constants);
        let steps = [pair_mismatch.map(|m| m.0), constant.as_ref().map(|c| c.0)];
        let Some(step) = steps.into_iter().flatten().min() else {
            continue;
        };
        std::fs::create_dir_all(&waves)?;
        for (index, side) in SIDES.iter().enumerate() {
            let _ = side_run(index, step + 2, Some(&waves.join(format!("{side}.vcd"))));
        }
        let what = match (pair_mismatch, constant) {
            (Some((at, output)), _) if at == step => {
                let [a, b] = shown.each_ref().map(|s| &s[step][output]);
                format!(
                    "on the output `{}`, seed {seed}: 'h{a} against 'h{b}",
                    outputs[output]
                )
            }
            (_, Some((_, text))) => format!("{text}, seed {seed}"),
            _ => String::new(),
        };
        let text = format!(
            "a mismatch {} {what}\n  the waveforms: {}",
            place(step, &schedule, clocks),
            waves.display()
        );
        return Ok(Outcome::Mismatch(text));
    }
    Ok(Outcome::NoMismatch)
}

/// The class of the result of each pair in the inventory `text` of `sec`, by
/// the name of the pair.
fn sec_classes(text: &str) -> BTreeMap<String, String> {
    let mut found = BTreeMap::new();
    for line in text.lines() {
        let Some((class, (name, rest))) = line
            .split_once(' ')
            .and_then(|(c, r)| Some((c, r.split_once(": ")?)))
        else {
            continue;
        };
        let class = match class {
            "FAIL" if rest.starts_with("no engine") => "FAIL with no engine",
            "FAIL" if rest.starts_with("a counterexample") => "FAIL by an engine",
            "FAIL" => "FAIL by the cover",
            other => other,
        };
        found.insert(name.to_owned(), class.to_owned());
    }
    found
}

/// The result line of the pair `name` with the class `class` of `sec`, the
/// outcome `outcome`, and the number of clocks `clocks`. The tag tells what
/// the two results mean together. A `PASS` of `sec` needs no mismatch.
fn line(name: &str, class: &str, outcome: &Outcome, clocks: usize, budget: Budget) -> String {
    let result = match outcome {
        Outcome::NoMismatch => {
            let seeds = budget.seed..budget.seed + budget.seeds;
            let cycles: usize = seeds.map(|seed| budget.cycles(seed)).sum();
            let (count, unit) = match clocks {
                1 => (cycles, "cycles"),
                _ => (2 * cycles, "steps"),
            };
            format!("no mismatch in {count} {unit} over {} seeds", budget.seeds)
        }
        Outcome::Mismatch(text) => text.clone(),
        Outcome::NotRun(reason) => format!("no run: {reason}"),
    };
    let tag = match (class, outcome) {
        (_, Outcome::NotRun(reason)) if reason.contains("time limit") => "ERROR",
        ("PASS", Outcome::NoMismatch) => "AGREE",
        ("PASS", _) => "ERROR",
        ("FAIL by an engine", Outcome::Mismatch(_)) => "FOUND",
        ("FAIL by an engine", Outcome::NoMismatch) => "MISSED",
        _ => "INFO",
    };
    format!("{tag} {name}: sec {class}; simulation: {result}")
}

/// Simulates each pair of `args`, or each pair of `tests/sec/` against the
/// inventory `tests/inventory/cosim.txt` for no pair. Prints one line for
/// each pair. Returns the problems: each line of the tag `ERROR`, and with no
/// pair, each difference from the inventory.
pub fn run(repo: &Repo, args: &Args) -> Result<Vec<String>> {
    let budget = args.budget;
    let silicon = silicon::build(&repo.root)?.context("`silicon` does not build")?;
    let work = tempfile::tempdir().context("cannot make a temporary directory")?;
    let start = Instant::now();
    // A first build compiles the runtime of Verilator for each testbench.
    let empty = work.path().join("empty.sv");
    std::fs::write(&empty, format!("module {};\nendmodule\n", bench::NAME))?;
    let objects = work.path().join("runtime");
    svsim::build(&[empty], &objects, &[], bench::NAME, &flags())?;
    let runtime = svsim::runtime(&objects);
    let all = args.pairs.is_empty();
    let dirs: Vec<PathBuf> = if all {
        sec::pair_dirs(repo)
    } else {
        args.pairs.clone()
    };
    let classes = sec_classes(&repo.read(&paths::sec_inventory())?);
    let waves = repo.root.join("target/cosim");
    let sec_dir = repo.root.join(paths::sec_dir());
    let context = Run {
        silicon: &silicon,
        runtime: &runtime,
        budget,
        waves: &waves,
        sec: &sec_dir,
    };
    let lines = svsim::each(&dirs, |index, dir| {
        let name = dir.file_name().unwrap_or_default().to_string_lossy();
        let below = dir.strip_prefix(paths::sec_dir()).unwrap_or(dir);
        let class = classes.get(&*name);
        let class = class.map_or("not in the inventory", String::as_str);
        let place = work.path().join(index.to_string());
        let found = std::fs::read_to_string(repo.root.join(dir).join("pair.toml"))
            .map_err(anyhow::Error::from)
            .and_then(|text| sec::pair(&repo.root.join(dir), &text))
            .and_then(|pair| sec::prepared(pair, None, &place))
            .and_then(|pair| {
                Ok((
                    compare(below, &pair, &context, &place)?,
                    pair.sides[0].clocks.len(),
                ))
            });
        let _ = std::fs::remove_dir_all(&place);
        match found {
            Ok((outcome, clocks)) => line(&name, class, &outcome, clocks, budget),
            Err(error) => format!("ERROR {name}: {error:#}"),
        }
    })?;
    let mut shown = Vec::new();
    for text in &lines {
        println!("{text}");
        shown.extend(text.lines().next().map(str::to_owned));
    }
    let mut counts = String::new();
    for tag in ["AGREE", "FOUND", "MISSED", "INFO", "ERROR"] {
        let tagged = |l: &&String| l.starts_with(&format!("{tag} "));
        let count = shown.iter().filter(tagged).count();
        let _ = write!(counts, ", {count} {tag}");
    }
    println!(
        "cosim: {} pairs, {} seeds of {} cycles (five times more for an even seed) from the seed {}, in {:.1} s{counts}; no mismatch is no proof",
        shown.len(),
        budget.seeds,
        budget.cycles,
        budget.seed,
        start.elapsed().as_secs_f64(),
    );
    if all {
        let inventory = repo.read(&paths::cosim_inventory()).unwrap_or_default();
        let mut problems = sec::audit(&inventory, &shown);
        problems.extend(teeth(repo, &context, &work.path().join("teeth"))?);
        return Ok(problems);
    }
    let errors = shown.iter().filter(|l| l.starts_with("ERROR "));
    Ok(errors
        .map(|l| format!("a pair has the tag ERROR: {l}"))
        .collect())
}

/// The seeded defects of the teeth test: a pair of `tests/sec/` with a
/// `PASS` of `sec`, a text and its replacement at its first place, and
/// whether the simulation must find a mismatch. The text is in the pair file
/// or in the file of the subject. Each defect needs one kind of pair: two
/// clocks, an asynchronous reset, a memory, a child, a slice, and a Silicon
/// side. The two sides of `window_listed` differ in cycle 0 only, and only at
/// its outputs of `after_reset`.
const DEFECTS: [(&str, &str, &str, bool); 8] = [
    ("clocks_self", "b <= a;", "b <= ~a;", true),
    (
        "async_self",
        "if (reset) r <= 2'd0;",
        "if (reset) r <= 2'd1;",
        true,
    ),
    ("memory_reset", "word[1] <= 4'd5;", "word[1] <= 4'd4;", true),
    ("child_self", "if (en) h <= d;", "if (en) h <= ~d;", true),
    ("slice_offset", "{hi, lo} <= in;", "{lo, hi} <= in;", true),
    ("self_names", "cnt +% 1", "cnt +% 2", true),
    ("window_listed", "", "", false),
    (
        "window_listed",
        "after_reset = [\"out\", \"dup\"]",
        "",
        true,
    ),
];

/// Runs each seeded defect of [`DEFECTS`] in `dir`, prints one line for each,
/// and returns the problems: each defect with another result.
fn teeth(repo: &Repo, run: &Run, dir: &Path) -> Result<Vec<String>> {
    let found = svsim::each(&DEFECTS, |index, (name, from, to, expected)| {
        let place = dir.join(index.to_string());
        let pair_dir = repo.root.join(paths::sec_dir()).join(name);
        let mut text = std::fs::read_to_string(pair_dir.join("pair.toml"))?;
        if text.contains(from) {
            text = text.replacen(from, to, 1);
        } else {
            let file = &sec::pair(&pair_dir, &text)?.sides[1].file;
            let source = std::fs::read_to_string(file)?;
            anyhow::ensure!(source.contains(from), "`{from}` is not in `{name}`");
            let extension = file.extension().unwrap_or_default().to_string_lossy();
            let copy = place.join(format!("defect.{extension}"));
            std::fs::create_dir_all(&place)?;
            std::fs::write(&copy, source.replacen(from, to, 1))?;
            let (head, tail) = text.split_once("[subject]").context("no `[subject]`")?;
            let tail = tail.replacen(
                &format!(
                    "file = \"{}",
                    file.strip_prefix(&pair_dir).unwrap_or(file).display()
                ),
                &format!("file = \"{}", copy.display()),
                1,
            );
            text = format!("{head}[subject]{tail}");
        }
        let pair = sec::pair(&pair_dir, &text)?;
        let outcome = compare(Path::new(name), &pair, run, &place)?;
        let mismatch = matches!(outcome, Outcome::Mismatch(_));
        let result = if mismatch {
            "a mismatch"
        } else {
            "no mismatch"
        };
        let line = format!("TEETH {name} with `{to}` for `{from}`: {result}");
        anyhow::Ok((line, mismatch == *expected))
    })?;
    let mut problems = Vec::new();
    for result in found {
        let (line, good) = result?;
        println!("{line}");
        if !good {
            problems.push(format!("the teeth test fails: {line}"));
        }
    }
    Ok(problems)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_class_of_sec_and_the_outcome_give_the_tag() {
        let budget = Budget {
            seed: 1,
            seeds: 4,
            cycles: 100,
            reset_percent: 5,
        };
        let found = Outcome::Mismatch("a mismatch".to_owned());
        let none = Outcome::NoMismatch;
        let not_run = Outcome::NotRun("why".to_owned());
        let stuck = Outcome::NotRun("the run reaches its time limit".to_owned());
        for (class, outcome, tag) in [
            (
                "PASS",
                &none,
                "AGREE a: sec PASS; simulation: no mismatch in 1200 cycles",
            ),
            ("PASS", &found, "ERROR a: sec PASS; simulation: a mismatch"),
            (
                "PASS",
                &not_run,
                "ERROR a: sec PASS; simulation: no run: why",
            ),
            ("FAIL by an engine", &found, "FOUND "),
            ("FAIL by an engine", &none, "MISSED "),
            ("FAIL with no engine", &not_run, "INFO "),
            ("UNKNOWN", &stuck, "ERROR "),
        ] {
            assert!(
                line("a", class, outcome, 1, budget).starts_with(tag),
                "{tag}"
            );
        }
        let steps = line("a", "FAIL by an engine", &none, 2, budget);
        assert!(steps.ends_with("no mismatch in 2400 steps over 4 seeds"));
        let text = "PASS a: a proof\nFAIL b: no engine: why\nFAIL c: a counterexample of x\n\
                    FAIL d: no trace reaches cycle 2\nUNKNOWN e: no proof\n";
        let classes = sec_classes(text);
        let found: Vec<&str> = classes.values().map(String::as_str).collect();
        let expected = [
            "PASS",
            "FAIL with no engine",
            "FAIL by an engine",
            "FAIL by the cover",
            "UNKNOWN",
        ];
        assert_eq!(found, expected);
    }

    #[test]
    fn an_output_after_the_reset_does_not_compare_in_cycle_0() {
        let plan = Plan {
            clocks: 1,
            inputs: &[],
            steps: 3,
            reset_percent: 0,
        };
        let schedule = stimulus::schedule(&plan, &mut Random::new(1));
        let shown = |v: [&str; 3]| v.map(|v| vec![v.to_owned(), "0".to_owned()]).to_vec();
        let first = |sides: &[Vec<Vec<String>>; 2], after: &[String]| {
            first_mismatch(sides, &["p", "q"], after, &schedule)
        };
        let sides = [shown(["1", "2", "3"]), shown(["0", "2", "3"])];
        assert_eq!(first(&sides, &[]), Some((0, 0)));
        let after = ["p".to_owned()];
        assert_eq!(first(&sides, &after), None);
        let late = [shown(["1", "2", "3"]), shown(["1", "5", "3"])];
        assert_eq!(first(&late, &after), Some((1, 0)));
        assert_eq!(place(1, &schedule, 1), "in cycle 1 with the clock at 1");
        assert_eq!(place(2, &schedule, 2), "in step 2 (cycle 1)");
    }

    #[test]
    fn the_variables_of_two_instances_of_a_child_pair_by_their_paths() {
        let variable = |path: &str, width| Variable {
            path: path.to_owned(),
            width,
            words: Vec::new(),
        };
        let pairs = map::parse("child u v\nshared a a\n").unwrap().pairs;
        let reference = [variable("u.h", 4), variable("u.g", 2), variable("a", 1)];
        let subject = [variable("v.g", 2), variable("v.h", 4), variable("a", 1)];
        let paths = |[r, s]: [Vec<Variable>; 2]| {
            let names = r.iter().chain(&s).map(|v| v.path.as_str());
            names.collect::<Vec<_>>().join(" ")
        };
        let found = child_variables(&pairs, [&reference, &subject]).unwrap();
        assert_eq!(paths(found), "u.g u.h v.g v.h");
        let other = [variable("v.g", 2), variable("v.h", 5)];
        let error = child_variables(&pairs, [&reference, &other]).err();
        assert_eq!(error.unwrap(), "the child `u`/`v` has two shapes of `h`");
        let found = child_variables(&pairs, [&reference, &[variable("v.h", 4)]]).unwrap();
        assert_eq!(paths(found), "u.h v.h");
        let targets = line_targets(&map::parse("power-on {a, b[3:2]} m[1]\n").unwrap().pairs, 0);
        assert_eq!(
            targets,
            [vec!["dut.\\a ".to_owned(), "dut.\\b [3:2]".to_owned()]]
        );
    }

    #[test]
    fn the_lines_of_a_proof_and_of_each_proof_below_it_pair_the_start_state() {
        let root = tempfile::tempdir().unwrap();
        let sec = root.path().join("tests/sec");
        let side = "file = \"a.sv\"\ntop = \"m\"\n";
        for (name, map) in [
            ("t", "child p p1 pp\n"),
            ("pp", "child q q qq\nshared c d\n"),
            ("qq", "child u u\nshared h h\n"),
            ("ring", "child r r ring\n"),
        ] {
            let dir = sec.join(name);
            std::fs::create_dir_all(&dir).unwrap();
            let text = format!("map = \"map.txt\"\n[reference]\n{side}[subject]\n{side}");
            std::fs::write(dir.join("pair.toml"), text).unwrap();
            std::fs::write(dir.join("map.txt"), map).unwrap();
        }
        let budget = Budget {
            seed: 1,
            seeds: 1,
            cycles: 10,
            reset_percent: 5,
        };
        let run = Run {
            silicon: Path::new("silicon"),
            runtime: &[],
            budget,
            waves: root.path(),
            sec: &sec,
        };
        let work = root.path().join("work");
        let top = map::parse("child p p1 pp\n").unwrap().pairs;
        let found = proof_lines(&top, &run, &work, &sec.join("t"), &[]).unwrap();
        let shown: Vec<[String; 2]> = found
            .iter()
            .map(|p| p.parts.each_ref().map(|parts| parts[0].register.clone()))
            .collect();
        // The one-text child `u` of the lowest map pairs no state.
        assert_eq!(
            shown,
            [["p.c", "p1.d"], ["p.q.h", "p1.q.h"]].map(|l| l.map(str::to_owned))
        );
        let ring = map::parse("child r r ring\n").unwrap().pairs;
        assert_eq!(
            proof_lines(&ring, &run, &work, &sec.join("t"), &[])
                .err()
                .as_deref(),
            Some("the proof `ring` is in a cycle of the proofs")
        );
    }

    #[test]
    fn a_port_of_one_side_needs_its_line_and_a_constant_must_hold() {
        // Each port: its name, its width, and an `i` for an input.
        let ports = |text: &str| -> Vec<Port> {
            let port = |word: &str| {
                let (name, rest) = word.split_once(':').unwrap();
                let width = rest.trim_end_matches('i').parse().unwrap();
                let input = rest.ends_with('i');
                Port {
                    name: name.to_owned(),
                    width,
                    input,
                }
            };
            text.split_whitespace().map(port).collect()
        };
        let clocks = ["clock".to_owned()];
        let controls = Controls {
            clocks: &clocks,
            reset: None,
        };
        let text = "tie subject t 1\nconstant subject k 0x2\nsame-clock reference g clock\ndrop subject o\n";
        let lines = map::parse(text).unwrap().solos;
        let mut reference = ports("clock:1i g:1i q:2");
        let mut subject = ports("clock:1i t:1i q:2 k:2 o:3");
        let (solos, constants) = solo_ports(
            [&mut reference, &mut subject],
            [&controls, &controls],
            &lines,
        )
        .unwrap();
        assert_eq!(reference.len(), 2);
        assert_eq!(subject.len(), 2);
        let bounds: Vec<&bench::Bound> = solos[1].iter().map(|l| &l.bound).collect();
        assert_eq!(
            bounds,
            [
                &bench::Bound::Tie("1'b1".to_owned()),
                &bench::Bound::Constant
            ]
        );
        assert_eq!(solos[0][0].bound, bench::Bound::Clock(0));
        assert_eq!(constants[1][0].0, "k");
        let line = |v: &[&str]| v.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
        let shown = [
            vec![line(&["1"]), line(&["1"])],
            vec![line(&["1", "2"]), line(&["1", "3"])],
        ];
        let found = constant_mismatch(&shown, 1, &constants);
        assert_eq!(
            found,
            Some((
                1,
                "on the output `k` of the subject: 'h3, not its constant 'h2".to_owned()
            ))
        );
        let (mut untied, mut other) = (ports("clock:1i u:1i q:2"), ports("clock:1i q:2"));
        let error = solo_ports([&mut untied, &mut other], [&controls, &controls], &[]).unwrap_err();
        assert_eq!(
            error,
            "the input `u` of the reference has no partner, and no `tie`, `free`, or `same-clock` line names it"
        );
    }

    #[test]
    fn each_line_that_sec_refuses_stops_cosim_with_the_fault_of_sec() {
        let port = |name: &str, width, input| Port {
            name: name.to_owned(),
            width,
            input,
        };
        let clocks = ["clock".to_owned()];
        let controls = Controls {
            clocks: &clocks,
            reset: Some(("reset", true)),
        };
        let both = || {
            vec![
                port("clock", 1, true),
                port("reset", 1, true),
                port("d", 2, true),
                port("q", 2, false),
            ]
        };
        for (map, fault) in [
            (
                "tie reference reset 0",
                "the `tie` line names `reset`, no data port of the reference",
            ),
            (
                "tie subject clock 0",
                "the `tie` line names `clock`, no data port of the subject",
            ),
            (
                "constant reference q 0",
                "the `constant` line names `q`, a port with a partner of the reference",
            ),
            (
                "tie subject d 0\ntie subject d 1",
                "the `tie` line names `d`, a port with a partner of the subject; `d` of the subject is in two lines of one side",
            ),
            (
                "same-clock reference g clock",
                "reference: `g` is no input of one bit",
            ),
        ] {
            let lines = map::parse(map).unwrap().solos;
            let (mut reference, mut subject) = (both(), both());
            let found = solo_ports(
                [&mut reference, &mut subject],
                [&controls, &controls],
                &lines,
            );
            assert_eq!(found.err().as_deref(), Some(fault), "{map}");
        }
        // An output of one side with no line stays a port with no partner.
        let (mut reference, mut subject) = (both(), both());
        reference.push(port("z", 1, false));
        solo_ports([&mut reference, &mut subject], [&controls, &controls], &[]).unwrap();
        assert_eq!(reference.len(), 5);
        let drop = map::parse("drop reference z").unwrap().solos;
        solo_ports(
            [&mut reference, &mut subject],
            [&controls, &controls],
            &drop,
        )
        .unwrap();
        assert_eq!(reference.len(), 4);
    }
}
