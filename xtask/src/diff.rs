// SPDX-License-Identifier: Apache-2.0
//! The differential tests of spec section 8.2. The designs of the corpus
//! and random designs, with random inputs and random events, drive the Lean
//! interpreter, the Rust interpreter, and `arcilator` on the Lean reference
//! MLIR. Each tool starts from the all-zero state.

mod arcilator;

use std::fmt;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use anyhow::{Context, Result, anyhow};
use core_ir::check::check;
use core_ir::r#gen;
use core_ir::interp::{Event, Inputs};
use core_ir::text::{parse, print};
use core_ir::typed;
use core_ir::vectors::parse_input;
use proptest::collection::vec;
use proptest::strategy::{Strategy, ValueTree};
use proptest::test_runner::{
    Config, RngAlgorithm, RngSeed, TestRng, TestRunner, noop_result_cache,
};

use crate::repo::Repo;
use crate::{corpus, lean_check, paths, silicon, skips};

/// The tag of a corpus design with an extern, which the interpreters reject.
const EXTERN: &str = "E014";

/// The seed of the default run of `cargo xtask diff`.
pub const DEFAULT_SEED: u64 = 1;

/// The check of a corpus design in the inventory.
const CHECK: &str = "run";

/// The clock cycles of each design.
pub(crate) const CYCLES: usize = 8;

/// The `out=` lines, without LF, that one tool prints for one design.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Trace {
    pub(crate) tool: &'static str,
    pub(crate) lines: Vec<String>,
}

/// One design with its input lines.
struct Case {
    /// The origin of the design, for the report.
    name: String,
    /// The command that repeats the case.
    repeat: String,
    text: String,
    top: typed::Module,
    lines: Vec<String>,
    steps: Vec<(Inputs, Event)>,
}

/// What the random designs and their events cover. The event counts are for
/// the steps of the designs whose top has more than one clock: only there can
/// an event be partial.
#[derive(Debug, Default, PartialEq, Eq)]
struct Coverage {
    /// The designs whose top has more than one clock input.
    multi_clock: u64,
    /// The steps with no edge.
    empty: u64,
    /// The steps with an edge on some clocks, not on all.
    partial: u64,
    /// The steps with an edge on each clock.
    full: u64,
}

impl Coverage {
    fn add(&mut self, case: &Case) {
        let clocks = case.top.clocks().len();
        if clocks < 2 {
            return;
        }
        self.multi_clock += 1;
        for (_, event) in &case.steps {
            match event.edges().iter().filter(|&&edge| edge).count() {
                0 => self.empty += 1,
                n if n == clocks => self.full += 1,
                _ => self.partial += 1,
            }
        }
    }
}

impl fmt::Display for Coverage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} with more than one clock, events on them: {} empty, {} partial, {} full",
            self.multi_clock, self.empty, self.partial, self.full
        )
    }
}

/// A tool ran and rejected the design or gave a malformed result. This is a
/// failure of the case, not of the tooling.
#[derive(Debug)]
pub(crate) struct ToolFailure(String);

impl fmt::Display for ToolFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for ToolFailure {}

/// The tools under test. The Rust side is `silicon run`, not the
/// interpreter of `core-ir` in this process. Thus the test also covers the
/// shipped command: its vector parser, its output printer, and its exit code.
struct Tools {
    lean: PathBuf,
    silicon: PathBuf,
}

/// Builds the two interpreters. Then it runs each file of the corpus with
/// the inputs of `seed`, and `count` random designs from the seeds `seed`,
/// `seed + 1`, and so on. Returns whether all cases agree. The run stops at
/// the first failure. A tooling error, for example a missing tool, is an
/// error, not a failure.
pub fn run(repo: &Repo, seed: u64, count: u64) -> Result<bool> {
    let Some(lean) = lean_check::build(repo)? else {
        return Ok(false);
    };
    let Some(silicon) = silicon::build(&repo.root)? else {
        return Ok(false);
    };
    let tools = Tools { lean, silicon };
    let dir = tempfile::tempdir().context("cannot make a temporary directory")?;
    let elaborated = tempfile::tempdir().context("cannot make a temporary directory")?;
    let designs = corpus::designs(repo, &tools.silicon, elaborated.path())?;
    let (corpus, skipped) = corpus(designs, seed)?;
    let ran = inventory_entries(&corpus, &skipped);
    for case in &corpus {
        if !tools.agree(case, dir.path())? {
            return Ok(false);
        }
    }
    let mut coverage = Coverage::default();
    for k in 0..count {
        let case = generate(seed.wrapping_add(k))?;
        if !tools.agree(&case, dir.path())? {
            return Ok(false);
        }
        coverage.add(&case);
    }
    let inventory = paths::diff_inventory();
    let problems = skips::audit(&repo.read(&inventory)?, &ran)?;
    if !skips::report(&inventory.to_string_lossy(), &problems) {
        return Ok(false);
    }
    println!(
        "diff: the corpus and {count} random designs agree (seeds {seed} to {}): {coverage}",
        seed.wrapping_add(count - 1)
    );
    Ok(true)
}

/// The inventory entries of the corpus: a PASS for each case, which has run
/// when the entries are used, and a SKIP for each design in `skipped`.
fn inventory_entries(cases: &[Case], skipped: &[String]) -> Vec<skips::Entry> {
    let entry = |file: &str, verdict| skips::Entry {
        file: file.to_owned(),
        check: CHECK.to_owned(),
        verdict,
    };
    let passes = cases.iter().map(|c| entry(&c.name, skips::Verdict::Pass));
    let skips = skipped
        .iter()
        .map(|name| entry(name, skips::Verdict::Skip(EXTERN.to_owned())));
    passes.chain(skips).collect()
}

/// A test runner with the random numbers of `seed`. Each field of the
/// configuration is explicit, so no `PROPTEST_` variable changes the cases.
pub(crate) fn runner(seed: u64) -> TestRunner {
    let mut bytes = [0; 32];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    let config = Config {
        cases: 1,
        max_local_rejects: 65_536,
        max_global_rejects: 1024,
        max_flat_map_regens: 1_000_000,
        failure_persistence: None,
        source_file: None,
        test_name: None,
        max_shrink_time: 0,
        max_shrink_iters: 0,
        max_default_size_range: 100,
        result_cache: noop_result_cache,
        verbose: 0,
        rng_algorithm: RngAlgorithm::ChaCha,
        rng_seed: RngSeed::Fixed(seed),
        _non_exhaustive: (),
    };
    TestRunner::new_with_rng(config, TestRng::from_seed(RngAlgorithm::ChaCha, &bytes))
}

/// The case of the design `text` with `CYCLES` input lines from
/// `gen::inputs` and `gen::events`, and `runner`.
fn case(
    name: String,
    repeat: String,
    text: String,
    design: &typed::Design,
    runner: &mut TestRunner,
) -> Result<Case> {
    let top = design
        .modules()
        .get(design.top().index())
        .with_context(|| format!("{name} has no top module"))?
        .clone();
    let line = (r#gen::inputs(&top), r#gen::events(&top))
        .prop_map(|(inputs, event)| format!("{inputs} {event}"));
    let lines = vec(line, CYCLES)
        .new_tree(runner)
        .map_err(|e| anyhow!("cannot generate inputs for {name}: {e}"))?
        .current();
    let steps = lines
        .iter()
        .map(|line| parse_input(line, &top).map_err(|e| anyhow!("{name}: {line}: {e}")))
        .collect::<Result<_>>()?;
    Ok(Case {
        name,
        repeat,
        text,
        top,
        lines,
        steps,
    })
}

/// The case of `seed`: a design from `gen::design_with` and its inputs.
fn generate(seed: u64) -> Result<Case> {
    let mut runner = runner(seed);
    let config = r#gen::Config {
        clocks: r#gen::Clocks::Several,
        ..r#gen::Config::default()
    };
    let design = r#gen::design_with(config)
        .new_tree(&mut runner)
        .map_err(|e| anyhow!("cannot generate a design for seed {seed}: {e}"))?
        .current();
    let text = print(&design);
    let typed = check(&design)
        .map_err(|e| anyhow!("the generated design fails the checker: {e}\n{text}"))?;
    let name = format!("seed {seed}");
    let repeat = format!("cargo xtask diff --seed {seed} --count 1");
    case(name, repeat, text, &typed, &mut runner)
}

/// The cases of the corpus `designs`, with the inputs of `seed`. A design
/// with an extern is a visible skip: the interpreters reject it with `E014`
/// (spec section 5.4). The skips are returned as well.
fn corpus(designs: Vec<corpus::Design>, seed: u64) -> Result<(Vec<Case>, Vec<String>)> {
    let mut runner = runner(seed);
    let mut cases = Vec::new();
    let mut skipped = Vec::new();
    for design in designs {
        let name = design.name.display().to_string();
        let text =
            std::fs::read_to_string(&design.sil).with_context(|| format!("cannot read {name}"))?;
        let design = parse(&text)
            .and_then(|ast| check(&ast))
            .map_err(|e| anyhow!("{name}: {e}"))?;
        if !design.externs().is_empty() {
            println!(
                "SKIP {name}: the design has an extern, and the interpreters reject it (E014)"
            );
            skipped.push(name);
            continue;
        }
        let repeat = format!("cargo xtask diff --seed {seed} --count 1");
        cases.push(case(name, repeat, text, &design, &mut runner)?);
    }
    Ok((cases, skipped))
}

impl Tools {
    /// Whether the three tools agree on `case`. A failure prints the case as
    /// a run-suite file. The files go to `dir`.
    fn agree(&self, case: &Case, dir: &Path) -> Result<bool> {
        let failure = match self.traces(case, dir) {
            Ok(traces) => compare(&traces).map(|message| (message, Some(traces))),
            Err(error) if error.downcast_ref::<ToolFailure>().is_some() => {
                Some((format!("{error:#}"), None))
            }
            Err(error) => return Err(error),
        };
        let Some((message, traces)) = failure else {
            return Ok(true);
        };
        println!("FAIL {}: {message}", case.name);
        let expected = traces.as_deref().and_then(<[Trace]>::first);
        print!("{}", reproducer(&case.text, &case.lines, expected));
        println!("Run `{}` to repeat it.", case.repeat);
        Ok(false)
    }

    /// The traces of the three tools for `case`. The files go to `dir`.
    fn traces(&self, case: &Case, dir: &Path) -> Result<Vec<Trace>> {
        let design = dir.join("design.sil");
        std::fs::write(&design, &case.text)
            .with_context(|| format!("cannot write {}", design.display()))?;
        let mut stdin = case.lines.join("\n");
        stdin.push('\n');
        let interpreter = |tool: &'static str, binary: &Path| -> Result<Trace> {
            let stdout = output(Command::new(binary).arg("run").arg(&design), &stdin)?;
            Ok(Trace {
                tool,
                lines: stdout.lines().map(str::to_owned).collect(),
            })
        };
        let lowered = output(Command::new(&self.lean).arg("lower").arg(&design), "")?;
        let models = output(
            Command::new(&self.lean)
                .args(["lower", "--models"])
                .arg(&design),
            "",
        )?;
        let simulation = arcilator::simulation_mlir(&lowered, &models, case.top.name());
        Ok(vec![
            interpreter("lean", &self.lean)?,
            interpreter("silicon", &self.silicon)?,
            Trace {
                tool: "arcilator",
                lines: arcilator::run(dir, &simulation, &case.top, &case.steps)?,
            },
        ])
    }
}

/// The stdout of `command` with `stdin` as its input. A failed exit is a
/// [`ToolFailure`] with the stdout and the stderr of the command. A command
/// that does not start is a tooling error.
pub(crate) fn output(command: &mut Command, stdin: &str) -> Result<String> {
    let name = format!("{command:?}");
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("cannot run {name}"))?;
    let mut pipe = child.stdin.take().context("no stdin pipe")?;
    let input = stdin.to_owned();
    // A separate writer keeps a full stdout pipe from blocking the input.
    let writer = std::thread::spawn(move || pipe.write_all(input.as_bytes()));
    let result = child
        .wait_with_output()
        .with_context(|| format!("cannot wait for {name}"))?;
    let written = writer
        .join()
        .map_err(|_| anyhow!("the stdin writer of {name} panicked"))?;
    let stdout = String::from_utf8_lossy(&result.stdout).into_owned();
    // A tool that fails early closes its input, so its exit status comes
    // before the write error.
    if !result.status.success() {
        return Err(ToolFailure(format!(
            "{name} failed with {}\nstdout:\n{stdout}stderr:\n{}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        ))
        .into());
    }
    written.with_context(|| format!("cannot write the input of {name}"))?;
    Ok(stdout)
}

/// The first disagreement of a trace with the first trace, or `None`.
pub(crate) fn compare(traces: &[Trace]) -> Option<String> {
    difference(traces).map(|(cycle, message)| format!("cycle {cycle}: {message}"))
}

/// The first disagreement of a trace with the first trace: the index of
/// the line and what each tool prints there.
pub(crate) fn difference(traces: &[Trace]) -> Option<(usize, String)> {
    let (reference, others) = traces.split_first()?;
    for other in others {
        let count = reference.lines.len().max(other.lines.len());
        for index in 0..count {
            let line = |trace: &'_ Trace| -> String {
                trace
                    .lines
                    .get(index)
                    .map_or("no line".to_owned(), String::clone)
            };
            if reference.lines.get(index) != other.lines.get(index) {
                let message = format!(
                    "{} prints `{}`, {} prints `{}`",
                    reference.tool,
                    line(reference),
                    other.tool,
                    line(other),
                );
                return Some((index, message));
            }
        }
    }
    None
}

/// The design `text` and its input `lines` as the text of a run-suite
/// file, with the outputs of the trace `expected`.
fn reproducer(text: &str, lines: &[String], expected: Option<&Trace>) -> String {
    let steps = lines.iter().enumerate().map(|(cycle, line)| {
        match expected.and_then(|trace| trace.lines.get(cycle)) {
            Some(out) => format!("; STEP {line} {out}\n"),
            None => format!("; STEP {line}\n"),
        }
    });
    std::iter::once(text.to_owned()).chain(steps).collect()
}

#[cfg(test)]
mod tests {
    use core_ir::interp::Sim;
    use core_ir::vectors::print_output;

    use super::*;

    fn trace(tool: &'static str, lines: &[&str]) -> Trace {
        Trace {
            tool,
            lines: lines.iter().map(|&line| line.to_owned()).collect(),
        }
    }

    #[test]
    fn corpus_cases_and_skips_give_inventory_entries() {
        let case = Case {
            name: "a.sil".to_owned(),
            ..generate(1).unwrap()
        };
        let entries = inventory_entries(&[case], &["b.sil".to_owned()]);
        let shown: Vec<_> = entries
            .iter()
            .map(|e| (e.file.as_str(), e.check.as_str(), e.verdict.clone()))
            .collect();
        assert_eq!(
            shown,
            [
                ("a.sil", "run", skips::Verdict::Pass),
                ("b.sil", "run", skips::Verdict::Skip("E014".to_owned())),
            ]
        );
    }

    #[test]
    fn equal_traces_agree() {
        let traces = [
            trace("lean", &["out=(q 0)", "out=(q 1)"]),
            trace("silicon", &["out=(q 0)", "out=(q 1)"]),
            trace("arcilator", &["out=(q 0)", "out=(q 1)"]),
        ];
        assert_eq!(compare(&traces), None);
    }

    #[test]
    fn a_wrong_value_of_one_tool_is_a_disagreement() {
        let traces = [
            trace("lean", &["out=(q 0)", "out=(q 1)"]),
            trace("silicon", &["out=(q 0)", "out=(q 1)"]),
            trace("arcilator", &["out=(q 0)", "out=(q 2)"]),
        ];
        assert_eq!(
            compare(&traces).as_deref(),
            Some("cycle 1: lean prints `out=(q 1)`, arcilator prints `out=(q 2)`")
        );
    }

    #[test]
    fn a_missing_line_is_a_disagreement() {
        let traces = [
            trace("lean", &["out=(q 0)", "out=(q 1)"]),
            trace("silicon", &["out=(q 0)"]),
        ];
        assert_eq!(
            compare(&traces).as_deref(),
            Some("cycle 1: lean prints `out=(q 1)`, silicon prints `no line`")
        );
    }

    /// The seeds that `cargo xtask diff` runs by default are 1 to 200. Each
    /// kind of step, and the designs with more clocks, stay above the floor.
    #[test]
    fn the_fixed_seeds_cover_more_clocks_and_each_kind_of_event() {
        let mut coverage = Coverage::default();
        for seed in 1..=200 {
            coverage.add(&generate(seed).unwrap());
        }
        let floors = Coverage {
            multi_clock: 60,
            empty: 150,
            partial: 200,
            full: 140,
        };
        assert!(
            coverage.multi_clock >= floors.multi_clock
                && coverage.empty >= floors.empty
                && coverage.partial >= floors.partial
                && coverage.full >= floors.full,
            "{coverage}, below the floors: {floors}"
        );
    }

    #[test]
    fn a_random_step_has_an_event_of_the_top() {
        let case = generate(7).unwrap();
        let clocks = case.top.clocks().len();
        assert!(case.steps.iter().all(|(_, e)| e.edges().len() == clocks));
        assert!(case.lines.iter().all(|line| line.contains(" ev=(")));
    }

    #[test]
    fn the_same_seed_gives_the_same_case() {
        let (a, b) = (generate(7).unwrap(), generate(7).unwrap());
        assert_eq!((a.text, a.lines), (b.text, b.lines));
        assert_eq!(generate(7).unwrap().lines.len(), CYCLES);
    }

    #[test]
    fn the_reproducer_is_a_tests_run_file() {
        let lines = ["in=(a 1)".to_owned(), "in=(a 2)".to_owned()];
        let lean = trace("lean", &["out=(q 1)", "out=(q 2)"]);
        assert_eq!(
            reproducer("(design top)\n", &lines, Some(&lean)),
            "(design top)\n; STEP in=(a 1) out=(q 1)\n; STEP in=(a 2) out=(q 2)\n"
        );
        assert_eq!(
            reproducer("(design top)\n", &lines, None),
            "(design top)\n; STEP in=(a 1)\n; STEP in=(a 2)\n"
        );
    }

    #[test]
    fn a_missing_tool_is_a_tooling_error() {
        let error = output(&mut Command::new("silicon-no-such-tool"), "").unwrap_err();
        assert!(error.downcast_ref::<ToolFailure>().is_none(), "{error:#}");
    }

    #[test]
    fn a_failed_exit_is_a_failure_of_the_case() {
        let error = output(&mut Command::new("false"), "in=()\n").unwrap_err();
        assert!(error.downcast_ref::<ToolFailure>().is_some(), "{error:#}");
    }

    /// The designs of `tests/core/corpus` as the run builds them: the same
    /// list, the same order, and the inputs of the default seed.
    fn core_corpus() -> Vec<Case> {
        let repo = Repo::discover_in(&paths::this_repo().root).unwrap();
        corpus(corpus::core_designs(&repo), DEFAULT_SEED).unwrap().0
    }

    /// The Rust interpreter in this process on the inputs of `case` and the
    /// events of `steps`. It stands for a tool of `diff`.
    fn interpreted(case: &Case, tool: &'static str, steps: &[(Inputs, Event)]) -> Trace {
        let design = check(&parse(&case.text).unwrap()).unwrap();
        let mut sim = Sim::new(&design).unwrap();
        let lines = steps
            .iter()
            .map(|(inputs, event)| {
                let outputs = sim.step(inputs, event);
                print_output(&case.top, &outputs).trim_end().to_owned()
            })
            .collect();
        Trace { tool, lines }
    }

    /// The steps of `case` with the edge bits that `edit` gives for the edge
    /// bits of each step.
    fn edited(case: &Case, edit: impl Fn(&[bool]) -> Vec<bool>) -> Vec<(Inputs, Event)> {
        case.lines
            .iter()
            .zip(&case.steps)
            .map(|(line, (_, event))| {
                let (inputs, _) = line.split_once(" ev=(").unwrap();
                let names: Vec<&str> = case
                    .top
                    .clocks()
                    .iter()
                    .zip(edit(event.edges()))
                    .filter(|(_, edge)| *edge)
                    .map(|(clock, _)| clock.name.as_str())
                    .collect();
                let line = format!("{inputs} ev=({})", names.join(" "));
                parse_input(&line, &case.top).unwrap()
            })
            .collect()
    }

    /// The steps of `case` with each edge of the clock number `clock` removed.
    fn without_edges(case: &Case, clock: usize) -> Vec<(Inputs, Event)> {
        edited(case, |edges| {
            let mut kept = edges.to_vec();
            kept[clock] = false;
            kept
        })
    }

    /// The steps of `case` with the edges of the two clocks swapped.
    fn swapped_edges(case: &Case) -> Vec<(Inputs, Event)> {
        edited(case, |edges| edges.iter().rev().copied().collect())
    }

    /// The number of steps of `case` with an edge on the clock number `clock`
    /// and on no other clock. The last step is out: each `out=` line shows the
    /// state before its update, so no line shows the effect of that step.
    fn single_edges(case: &Case, clock: usize) -> usize {
        case.steps[..case.steps.len() - 1]
            .iter()
            .filter(|(_, event)| {
                event
                    .edges()
                    .iter()
                    .enumerate()
                    .all(|(k, &edge)| edge == (k == clock))
            })
            .count()
    }

    /// The corpus designs with two clocks that the interpreters run. A design
    /// with an extern is not a case: the interpreters reject it (`E014`), and
    /// `diff` skips it.
    fn two_clock_cases() -> Vec<Case> {
        let cases: Vec<Case> = core_corpus()
            .into_iter()
            .filter(|case| case.top.clocks().len() == 2)
            .collect();
        assert!(!cases.is_empty());
        cases
    }

    /// The events of the default seed must reach an output through each
    /// clock: with no edge of the clock, the trace changes. Else the tools
    /// of `diff` could not tell a register on this clock from one on another.
    #[test]
    fn each_clock_of_the_corpus_reaches_an_output_in_the_default_run() {
        for case in two_clock_cases() {
            let real = interpreted(&case, "real", &case.steps);
            for (k, clock) in case.top.clocks().iter().enumerate() {
                let muted = interpreted(&case, "muted", &without_edges(&case, k));
                assert_ne!(
                    real.lines, muted.lines,
                    "{}: no output depends on {}",
                    case.name, clock.name
                );
            }
        }
    }

    /// A step with an edge on one clock only is the step that tells the two
    /// clocks apart. Each clock needs one in the default run, else a tool
    /// that swaps the clocks could pass.
    #[test]
    fn the_default_run_has_a_single_edge_of_each_clock_of_the_corpus() {
        for case in two_clock_cases() {
            for (k, clock) in case.top.clocks().iter().enumerate() {
                assert!(
                    single_edges(&case, k) > 0,
                    "{}: no step has an edge of {} alone",
                    case.name,
                    clock.name
                );
            }
        }
    }

    /// The first disagreement of the right oracle with a wrong one.
    fn caught(case: &Case, wrong: &[(Inputs, Event)]) -> Option<String> {
        let right = interpreted(case, "right", &case.steps);
        let again = interpreted(case, "again", &case.steps);
        assert_eq!(compare(&[right, again]), None, "{}", case.name);
        let right = interpreted(case, "right", &case.steps);
        compare(&[right, interpreted(case, "wrong", wrong)])
    }

    /// The mutation tests of the harness: a wrong oracle must disagree with
    /// the right one on each design with two clocks. The first wrong oracle
    /// is the Rust interpreter that gives each step the full event. The
    /// second swaps the two clocks. No design is symmetric under the swap:
    /// the two clocks drive state with another update rule (an increment by
    /// one, an increment by ten, a stop, or a memory write). The wrong oracles exist only in this test module, so no
    /// release run can reach them.
    #[test]
    fn an_oracle_with_a_wrong_event_is_caught() {
        for case in two_clock_cases() {
            let full = vec![Event::full(&case.top); case.steps.len()];
            let forced: Vec<_> = case
                .steps
                .iter()
                .zip(full)
                .map(|((inputs, _), event)| (inputs.clone(), event))
                .collect();
            for (what, wrong) in [
                ("a full event", forced),
                ("swapped clocks", swapped_edges(&case)),
            ] {
                let message = caught(&case, &wrong);
                assert!(
                    message.as_deref().is_some_and(|m| m.starts_with("cycle ")),
                    "{}: {what} is not caught: {message:?}",
                    case.name
                );
            }
        }
    }

    /// The second counter of the corpus stops at 2, and the default run shows
    /// the stop: a step with an edge of the second clock while `qb` is 2, and
    /// `qb` is 2 in the next line. A counter with no bound would show 3.
    #[test]
    fn the_default_run_shows_the_stop_of_the_second_counter() {
        let case = two_clock_cases()
            .into_iter()
            .find(|case| case.name.ends_with("two_clocks_counters.sil"))
            .unwrap();
        let second = 1;
        let real = interpreted(&case, "real", &case.steps);
        let shown = (0..real.lines.len() - 1).any(|k| {
            real.lines[k].ends_with("qb 2)")
                && case.steps[k].1.edges()[second]
                && real.lines[k + 1].ends_with("qb 2)")
        });
        assert!(shown, "{:?}", real.lines);
    }
}
