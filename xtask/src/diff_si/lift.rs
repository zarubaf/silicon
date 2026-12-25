// SPDX-License-Identifier: Apache-2.0
//! The lift mode. A random core design is lifted to a source program. The
//! core interpreter is the oracle: `silicon run` and `silicon-check run` on
//! the source must print its outputs, and the Lean `validate` must accept
//! the elaboration of the source. One design in four has two or three
//! clocks, from `compose`, and its input lines have events.

use std::path::Path;

use anyhow::{Context, Result, anyhow, bail};
use core_ir::ast;
use core_ir::check::check;
use core_ir::r#gen::{self, Config};
use core_ir::interp::{Event, Inputs, Sim};
use core_ir::text::print;
use core_ir::typed;
use core_ir::vectors::parse_input;
use proptest::collection::vec;
use proptest::prelude::any;
use proptest::strategy::{Just, Strategy};
use srcgen::{Lifted, lift};

use super::{Mode, Tools, compose, repeat, reproducer, run_trace, stdin, validated, verdict_of};
use crate::diff::{CYCLES, Trace, compare};

/// A core design, its `in=` lines, and the shape tape of the lift.
pub(super) type Case = (ast::Design, Vec<String>, Vec<u32>);

/// The designs that agree, and how many of them have a memory, an aggregate
/// port, an aggregate register, an aggregate wire, or more clocks.
#[derive(Default)]
pub(super) struct Tally {
    lifted: u64,
    memories: u64,
    aggregates: u64,
    registers: u64,
    wires: u64,
    clocks: u64,
}

impl Tally {
    /// The success line for the seeds `seed` to `last`.
    pub(super) fn summary(&self, seed: u64, last: u64) -> String {
        format!(
            "diff-si: {} lifted designs agree (seeds {seed} to {last}): {} with memories, {} with aggregate ports, {} with aggregate registers, {} with aggregate wires, {} with more clocks",
            self.lifted, self.memories, self.aggregates, self.registers, self.wires, self.clocks
        )
    }
}

/// The most numbers of a shape tape: a design has at most 6 modules, a
/// module has at most 17 names to group (4 inputs, 4 outputs, 3 registers,
/// and 6 `let` values), and each name takes at most 4 numbers.
const SHAPE_NUMBERS: usize = 6 * 17 * 4;

/// The checked top module of `design`, if the design passes the checker.
fn checked_top(design: &ast::Design) -> Option<typed::Module> {
    let typed = check(design).ok()?;
    typed.modules().get(typed.top().index()).cloned()
}

/// Random designs of the source forms with one clock or none, each with
/// `CYCLES` matching input lines and a shape tape. A design that fails the
/// checker gets no lines, so the case then reports the checker error.
fn part() -> impl Strategy<Value = Case> {
    r#gen::design_with(Config::source()).prop_flat_map(|design| {
        let lines = checked_top(&design).map_or_else(
            || Just(Vec::new()).boxed(),
            |top| r#gen::lines(&top, CYCLES).boxed(),
        );
        (Just(design), lines, vec(any::<u32>(), 0..SHAPE_NUMBERS))
    })
}

/// Of this many cases, one has more clocks.
const CLOCKS_ONE_IN: u8 = 4;

/// The cases of the lift mode. Three cases in four are one part. The other
/// case joins two or three parts below a top with one clock for each part,
/// and each of its lines gets an event of `gen::events`. The first part comes
/// first in the draw, so a case of one part does not depend on the others.
pub(super) fn cases() -> impl Strategy<Value = Case> {
    (part(), 0..CLOCKS_ONE_IN, vec(part(), 1..=2)).prop_flat_map(|(first, draw, more)| {
        if draw != 0 {
            return Just(first).boxed();
        }
        let parts: Vec<Case> = std::iter::once(first).chain(more).collect();
        let designs: Vec<&ast::Design> = parts.iter().map(|(design, _, _)| design).collect();
        let design = compose::design(&designs);
        // A part that fails the checker has no lines, and so has the case.
        let cycles = parts.iter().map(|(_, lines, _)| lines.len()).min();
        let lines: Vec<String> = (0..cycles.unwrap_or(0))
            .map(|i| {
                let row = parts
                    .iter()
                    .filter_map(|(d, lines, _)| Some((d, lines.get(i)?)));
                compose::line(&row.map(|(d, line)| (d, line.as_str())).collect::<Vec<_>>())
            })
            .collect();
        let tape: Vec<u32> = parts.iter().flat_map(|(_, _, tape)| tape.clone()).collect();
        let events = checked_top(&design).map_or_else(
            || Just(Vec::new()).boxed(),
            |top| vec(r#gen::events(&top), lines.len()).boxed(),
        );
        (Just(design), Just(lines), events, Just(tape))
            .prop_map(|(design, lines, events, tape)| {
                let lines = lines.iter().zip(events);
                let lines = lines.map(|(line, event)| format!("{line} {event}"));
                (design, lines.collect(), tape)
            })
            .boxed()
    })
}

/// The `in=` and `out=` lines of the source vectors for `case`, from the
/// core interpreter and the vector map of `lifted`. The inner error is the
/// message of the checker.
fn reference(
    case: &Case,
    lifted: &Lifted,
) -> Result<std::result::Result<Vec<(String, String)>, String>> {
    let (design, lines, _) = case;
    let typed = match check(design) {
        Ok(typed) => typed,
        Err(e) => {
            return Ok(Err(format!("the generated design fails the checker: {e}")));
        }
    };
    let top = typed
        .modules()
        .get(typed.top().index())
        .context("the design has no top module")?;
    let mut sim = Sim::new(&typed).map_err(|e| anyhow!("the core interpreter rejects it: {e}"))?;
    let mut steps = Vec::new();
    for line in lines {
        let (inputs, event) = if lifted.domains > 1 {
            parse_input(line, top).map_err(|e| anyhow!("{line}: {e}"))?
        } else {
            (full_event_inputs(line, top)?, Event::full(top))
        };
        let outputs = sim.step(&inputs, &event);
        let input = lifted.vector_in(&inputs)? + &lifted.event_field(&event);
        steps.push((input, lifted.vector_out(&outputs)?));
    }
    Ok(Ok(steps))
}

/// The inputs of the line `line` of the top module `top` with one clock or
/// none. Its source vector has no event field, so the source run steps with
/// the full event. A line with another event is an error: the reference
/// would run a step that the source run cannot repeat.
fn full_event_inputs(line: &str, top: &typed::Module) -> Result<Inputs> {
    let (inputs, event) = parse_input(line, top).map_err(|e| anyhow!("{line}: {e}"))?;
    if event != Event::full(top) {
        bail!("{line}: the source vector has no event field, so the step needs the full event");
    }
    Ok(inputs)
}

/// The lift of `case`, or the message of the rejection.
fn lifted(case: &Case) -> Result<Lifted> {
    lift(&case.0, &case.2)
        .map_err(|e| anyhow!("the lift rejects the design: {e}\n{}", print(&case.0)))
}

fn top_selection(design: &ast::Design) -> String {
    format!("{}()", design.top.text)
}

/// `None` if the tools agree on `case`, else the message of the
/// disagreement or of a tool failure. A tooling error is an `Err`.
pub(super) fn verdict(
    tools: &Tools,
    dir: &Path,
    case: &Case,
    tally: &mut Tally,
) -> Result<Option<String>> {
    let lifted = lifted(case)?;
    let message = verdict_of(try_verdict(tools, dir, case, &lifted))?;
    if message.is_none() {
        tally.lifted += 1;
        tally.memories += u64::from(lifted.memories > 0);
        tally.aggregates += u64::from(lifted.aggregates > 0);
        tally.registers += u64::from(lifted.aggregate_regs > 0);
        tally.wires += u64::from(lifted.aggregate_wires > 0);
        tally.clocks += u64::from(lifted.domains > 1);
    }
    Ok(message)
}

fn try_verdict(tools: &Tools, dir: &Path, case: &Case, lifted: &Lifted) -> Result<Option<String>> {
    let steps = match reference(case, lifted)? {
        Ok(steps) => steps,
        Err(message) => return Ok(Some(message)),
    };
    let source = &lifted.text;
    let file = dir.join("design.si");
    std::fs::write(&file, source).with_context(|| format!("cannot write {}", file.display()))?;
    let top = top_selection(&case.0);
    let stdin = stdin(steps.iter().map(|(line, _)| line.as_str()));
    let traces = [
        Trace {
            tool: "core",
            lines: steps.iter().map(|(_, out)| out.clone()).collect(),
        },
        run_trace("silicon", &tools.silicon, &file, &top, &stdin)?,
        run_trace("lean", &tools.lean, &file, &top, &stdin)?,
    ];
    if let Some(message) = compare(&traces) {
        return Ok(Some(message));
    }
    validated(tools, &file, &top)
}

/// Prints the failure of seed `seed`: the message, the core design, and the
/// reproducer.
pub(super) fn report(seed: u64, case: &Case, message: &str) {
    println!("FAIL seed {seed} (lift): {message}");
    println!("{}", print(&case.0));
    if let Ok(lifted) = lifted(case)
        && let Ok(Ok(steps)) = reference(case, &lifted)
    {
        print!(
            "{}",
            reproducer(&lifted.text, &top_selection(&case.0), &steps)
        );
    }
    println!("Run `{}` to repeat it.", repeat(Mode::Lift, seed));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diff::runner;
    use proptest::strategy::ValueTree;

    fn case(seed: u64) -> (Case, String) {
        let case = cases().new_tree(&mut runner(seed)).unwrap().current();
        let text = print(&case.0);
        (case, text)
    }

    #[test]
    fn the_summary_counts_memories_and_aggregates() {
        let tally = Tally {
            lifted: 100,
            memories: 41,
            aggregates: 58,
            registers: 30,
            wires: 35,
            clocks: 24,
        };
        assert_eq!(
            tally.summary(1, 100),
            "diff-si: 100 lifted designs agree (seeds 1 to 100): 41 with memories, 58 with aggregate ports, 30 with aggregate registers, 35 with aggregate wires, 24 with more clocks"
        );
    }

    #[test]
    fn a_line_with_a_partial_event_is_an_error() {
        let design = check(
            &core_ir::text::parse(
                "(design top (module top (input ca clock) (input cb clock) \
                 (output q (bits 1)) (assign q (const 1 0))))",
            )
            .unwrap(),
        )
        .unwrap();
        let top = &design.modules()[design.top().index()];
        assert!(full_event_inputs("in=()", top).is_ok());
        assert!(full_event_inputs("in=() ev=(ca cb)", top).is_ok());
        let error = full_event_inputs("in=() ev=(ca)", top).unwrap_err();
        assert_eq!(
            error.to_string(),
            "in=() ev=(ca): the source vector has no event field, so the step needs the full event"
        );
    }

    #[test]
    fn the_same_seed_gives_the_same_case() {
        let ((_, lines_a, tape_a), text_a) = case(7);
        let ((_, lines_b, tape_b), text_b) = case(7);
        assert_eq!((text_a, &lines_a, tape_a), (text_b, &lines_b, tape_b));
        assert_eq!(lines_a.len(), CYCLES);
    }

    /// The CI seeds are 1 to 100. This floor keeps the designs with more
    /// clocks and each kind of event in them.
    #[test]
    fn the_seeds_draw_designs_with_more_clocks_and_each_event() {
        let (mut two, mut three, mut hold, mut full, mut partial) = (0, 0, 0, 0, 0);
        let mut plain = 0;
        for seed in 1..=100 {
            let ((design, lines, tape), _) = case(seed);
            let lifted = lift(&design, &tape).unwrap();
            let Some(top) = checked_top(&design).filter(|_| lifted.domains > 1) else {
                assert!(lifted.domains < 2, "seed {seed} fails the checker");
                continue;
            };
            assert_eq!(top.clocks().len(), lifted.domains, "seed {seed}");
            assert_eq!(lines.len(), CYCLES, "seed {seed}");
            // An instance of a part with no clock has no domain map.
            let joined = lifted.text.split_once("module top()").unwrap().1;
            plain += usize::from(joined.contains("();\n"));
            two += usize::from(lifted.domains == 2);
            three += usize::from(lifted.domains == 3);
            for line in &lines {
                let (_, event) = parse_input(line, &top).unwrap();
                let edges = event.edges().iter().filter(|e| **e).count();
                hold += usize::from(edges == 0);
                full += usize::from(edges == lifted.domains);
                partial += usize::from(edges > 0 && edges < lifted.domains);
                assert!(
                    lifted.event_field(&event).starts_with(" ev=("),
                    "seed {seed}"
                );
            }
        }
        let counts = [two, three, hold, full, partial, plain];
        assert!(two >= 5 && three >= 5 && plain >= 2, "{counts:?}");
        assert!(hold >= 20 && full >= 20 && partial >= 20, "{counts:?}");
    }

    #[test]
    fn cases_use_source_forms() {
        for seed in 1..=20 {
            let ((design, _, tape), _) = case(seed);
            assert!(lift(&design, &tape).is_ok(), "seed {seed}");
        }
    }

    /// The CI seeds are 1 to 100. This floor keeps the registers without a reset value of ADR
    /// 0047 in the lifted programs, alone and as a group.
    #[test]
    fn the_seeds_draw_registers_without_a_reset_value() {
        let (mut alone, mut grouped) = (0, 0);
        for seed in 1..=100 {
            let ((design, _, tape), _) = case(seed);
            let text = lift(&design, &tape).unwrap().text;
            for line in text.lines().filter(|l| l.ends_with("= _;")) {
                if line.contains(": UInt[") {
                    alone += 1;
                } else {
                    grouped += 1;
                }
            }
        }
        assert!(alone >= 20 && grouped >= 5, "{alone} {grouped}");
    }
}
