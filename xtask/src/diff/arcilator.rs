// SPDX-License-Identifier: Apache-2.0
//! Runs a design in `arcilator` through an `arc.sim` testbench, so the
//! differential tests need no C++ harness.
//!
//! Each `in=` line is one clock cycle of spec section 5.2. The testbench sets
//! the inputs with every clock low and evaluates the model. It reads the
//! outputs, and then it raises the clocks of the event in one evaluation
//! (D25), which updates the state. Simultaneous edges thus read the old
//! state. The next cycle lowers the clocks again, and a falling edge updates
//! nothing. A step with an empty event raises no clock and holds the state.
//! The model starts from the all-zero state, with every clock low.
//!
//! This flow does not use `--externalize-registers`, so CIRCT issue #20 does
//! not apply. A register whose next value is itself, and a memory model
//! without a write port, run as they are.

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result};
use num_bigint::BigUint;

use core_ir::interp::{Event, Inputs, Outputs};
use core_ir::vectors::print_output;
use core_ir::{Bits, typed};

use super::{ToolFailure, output};

/// The prefix of a module definition.
const MODULE: &str = "hw.module @";

/// The prefix of an extern declaration.
const EXTERN: &str = "hw.module.extern @";

/// True for the extern declaration of a memory module in the Lean reference
/// MLIR.
fn is_memory_extern(line: &str) -> bool {
    line.strip_prefix(EXTERN)
        .is_some_and(backend_circt::names::is_memory_module)
}

/// The module that `arcilator` simulates: the reference MLIR `lowered` with
/// each memory extern replaced by its Lean memory model from `models`. Each
/// module but `top` becomes private. `arcilator` inlines only private
/// modules. An instance of a public module stays opaque, and its outputs
/// read as 0.
pub fn simulation_mlir(lowered: &str, models: &str, top: &str) -> String {
    let root = format!("{MODULE}{top}(");
    lowered
        .lines()
        .filter(|line| !is_memory_extern(line))
        .chain(models.lines())
        .flat_map(|line| match line.strip_prefix(MODULE) {
            Some(rest) if !line.starts_with(&root) => ["hw.module private @", rest, "\n"],
            _ => [line, "", "\n"],
        })
        .collect()
}

/// The `out=` lines, without LF, of `arcilator` on the module `simulation`
/// for one cycle for each element of `steps`. The files go to `dir`.
pub fn run(
    dir: &Path,
    simulation: &str,
    top: &typed::Module,
    steps: &[Step],
) -> Result<Vec<String>> {
    let mut mlir = simulation.to_owned();
    mlir.push_str(&testbench(top, steps)?);
    let file = dir.join("bench.mlir");
    std::fs::write(&file, &mlir).with_context(|| format!("cannot write {}", file.display()))?;
    let stdout = output(
        Command::new("arcilator")
            .arg("--run")
            .arg(format!(
                "--jit-entry={}",
                backend_circt::names::diff_entry(top.name())
            ))
            .arg(&file),
        "",
    )?;
    trace(&stdout, top, steps.len()).map_err(|e| ToolFailure(format!("arcilator: {e:#}")).into())
}

/// The inputs and the event of one cycle.
pub type Step = (Inputs, Event);

/// The `func.func @main` that simulates the module `top` for one cycle for
/// each element of `steps`. It emits the outputs of each cycle in port order.
fn testbench(top: &typed::Module, steps: &[Step]) -> Result<String> {
    let model = format!("!arc.sim.instance<@{}>", top.name());
    let mut out = format!(
        "func.func @{}() {{\n  arc.sim.instantiate @{} as %m {{\n",
        backend_circt::names::diff_entry(top.name()),
        top.name()
    );
    let clocks = |out: &mut String, cycle: usize, level: u8, edges: &[bool]| -> Result<()> {
        let mut changed = false;
        for (k, (clk, _)) in top
            .clocks()
            .iter()
            .zip(edges)
            .enumerate()
            .filter(|(_, (_, edge))| **edge)
        {
            writeln!(
                out,
                "    %clk_{cycle}_{level}_{k} = hw.constant {level} : i1"
            )?;
            writeln!(
                out,
                "    %clock_{cycle}_{level}_{k} = seq.to_clock %clk_{cycle}_{level}_{k}"
            )?;
            writeln!(
                out,
                "    arc.sim.set_input %m, \"{}\" = %clock_{cycle}_{level}_{k} : !seq.clock, {model}",
                clk.name
            )?;
            changed = true;
        }
        if changed {
            writeln!(out, "    arc.sim.step %m : {model}")?;
        }
        Ok(())
    };
    let all = vec![true; top.clocks().len()];
    for (cycle, (inputs, event)) in steps.iter().enumerate() {
        for (k, (value, port)) in inputs.values().iter().zip(top.inputs()).enumerate() {
            let (name, width, value) = (&port.name, port.width, value.to_biguint());
            writeln!(out, "    %in_{cycle}_{k} = hw.constant {value} : i{width}")?;
            writeln!(
                out,
                "    arc.sim.set_input %m, \"{name}\" = %in_{cycle}_{k} : i{width}, {model}"
            )?;
        }
        clocks(&mut out, cycle, 0, &all)?;
        if top.clocks().is_empty() {
            writeln!(out, "    arc.sim.step %m : {model}")?;
        }
        for (k, port) in top.outputs().iter().enumerate() {
            let (name, width) = (&port.name, port.width);
            writeln!(
                out,
                "    %out_{cycle}_{k} = arc.sim.get_port %m, \"{name}\" : i{width}, {model}"
            )?;
            writeln!(
                out,
                "    arc.sim.emit \"{name}\", %out_{cycle}_{k} : i{width}"
            )?;
        }
        clocks(&mut out, cycle, 1, event.edges())?;
    }
    out.push_str("  }\n  return\n}\n");
    Ok(out)
}

/// The `out=` lines, without LF, of the `arcilator` output `stdout` for
/// `cycles` cycles of the module `top`. Each emitted line is `NAME = HEX`.
fn trace(stdout: &str, top: &typed::Module, cycles: usize) -> Result<Vec<String>> {
    let mut lines = stdout.lines();
    let mut trace = Vec::with_capacity(cycles);
    for cycle in 0..cycles {
        let mut values = Vec::with_capacity(top.outputs().len());
        for port in top.outputs() {
            let line = lines
                .next()
                .with_context(|| format!("no value of `{}` in cycle {cycle}", port.name))?;
            let hex = line
                .strip_prefix(port.name.as_str())
                .and_then(|rest| rest.strip_prefix(" = "))
                .with_context(|| format!("expected `{} = HEX`, got `{line}`", port.name))?;
            let value = BigUint::parse_bytes(hex.as_bytes(), 16)
                .and_then(|value| Bits::new(port.width.get(), value))
                .with_context(|| format!("not a value of width {}: `{line}`", port.width))?;
            values.push(value);
        }
        let line = print_output(top, &Outputs::new(values));
        trace.push(line.trim_end_matches('\n').to_owned());
    }
    if let Some(line) = lines.next() {
        anyhow::bail!("unexpected output after the last cycle: `{line}`");
    }
    Ok(trace)
}

#[cfg(test)]
mod tests {
    use core_ir::check::check;
    use core_ir::text::parse;
    use core_ir::vectors::parse_input;

    use super::super::{Trace, compare};
    use super::*;

    fn top(source: &str) -> typed::Module {
        let design = check(&parse(source).unwrap()).unwrap();
        design.modules()[design.top().index()].clone()
    }

    /// The inputs and the event of one cycle, from an `in=` line.
    fn cycle(line: &str, top: &typed::Module) -> Step {
        parse_input(line, top).unwrap()
    }

    const COUNTER: &str = "(design top (module top (input clk clock) (input en (bits 1)) \
        (output q (bits 4)) (output w (bits 70)) (reg r (bits 4) clk) \
        (next r (mux en (add r (const 4 1)) r)) (assign q r) (assign w (const 70 0))))";

    #[test]
    fn the_memory_externs_give_way_to_private_models() {
        let lowered = "hw.module.extern @mem$$2x8_r1w1(in %clk : !seq.clock)\n\
                       hw.module @child() {\n  hw.output\n}\n\
                       hw.module @top() {\n  hw.output\n}\n";
        let models = "hw.module @mem$$2x8_r1w1(in %clk : !seq.clock) {\n}\n";
        assert_eq!(
            simulation_mlir(lowered, models, "top"),
            "hw.module private @child() {\n  hw.output\n}\n\
             hw.module @top() {\n  hw.output\n}\n\
             hw.module private @mem$$2x8_r1w1(in %clk : !seq.clock) {\n}\n"
        );
    }

    /// A register on each clock. The register `rb` copies `ra`.
    const TWO_CLOCKS: &str = "(design top (module top (input ca clock) (input cb clock) \
        (output qa (bits 4)) (output qb (bits 4)) (reg ra (bits 4) ca) (reg rb (bits 4) cb) \
        (next ra (add ra (const 4 1))) (next rb ra) (assign qa ra) (assign qb rb)))";

    /// The reference MLIR of `TWO_CLOCKS`.
    const TWO_CLOCKS_MLIR: &str = "hw.module @top(in %ca : !seq.clock, in %cb : !seq.clock, \
        out qa : i4, out qb : i4) {\n\
        \x20 %one = hw.constant 1 : i4\n\
        \x20 %next = comb.add %ra, %one : i4\n\
        \x20 %ra = seq.compreg %next, %ca : i4\n\
        \x20 %rb = seq.compreg %ra, %cb : i4\n\
        \x20 hw.output %ra, %rb : i4, i4\n}\n";

    /// The testbench of one cycle of `TWO_CLOCKS` with the event field `ev`.
    fn two_clock_bench(ev: &str) -> String {
        let top = top(TWO_CLOCKS);
        let step = parse_input(&format!("in=() {ev}"), &top).unwrap();
        testbench(&top, &[step]).unwrap()
    }

    /// Whether the testbench raises the clock `name` in cycle 0.
    fn raises(bench: &str, name: &str) -> bool {
        bench.contains(&format!("\"{name}\" = %clock_0_1"))
    }

    #[test]
    fn the_testbench_raises_no_clock_for_an_empty_event() {
        let bench = two_clock_bench("ev=()");
        assert!(!raises(&bench, "ca") && !raises(&bench, "cb"), "{bench}");
    }

    #[test]
    fn the_testbench_raises_only_the_clock_of_a_single_edge() {
        let bench = two_clock_bench("ev=(cb)");
        assert!(raises(&bench, "cb") && !raises(&bench, "ca"), "{bench}");
    }

    #[test]
    fn the_testbench_raises_simultaneous_edges_in_one_evaluation() {
        let bench = two_clock_bench("ev=(ca cb)");
        assert!(raises(&bench, "ca") && raises(&bench, "cb"), "{bench}");
        let first = bench.find("\"ca\" = %clock_0_1").unwrap();
        let second = bench.find("\"cb\" = %clock_0_1").unwrap();
        let after = &bench[first.min(second)..];
        assert_eq!(after.matches("arc.sim.step").count(), 1, "{bench}");
    }

    #[test]
    fn arcilator_gives_each_event_the_semantics_of_the_spec() {
        let top = top(TWO_CLOCKS);
        let steps: Vec<Step> = [
            "in=() ev=(ca cb)",
            "in=() ev=(ca cb)",
            "in=() ev=(ca)",
            "in=() ev=()",
            "in=() ev=(cb)",
            "in=() ev=()",
        ]
        .iter()
        .map(|line| parse_input(line, &top).unwrap())
        .collect();
        let dir = tempfile::tempdir().unwrap();
        let simulation = simulation_mlir(TWO_CLOCKS_MLIR, "", "top");
        assert_eq!(
            run(dir.path(), &simulation, &top, &steps).unwrap(),
            [
                "out=(qa 0 qb 0)",
                "out=(qa 1 qb 0)",
                "out=(qa 2 qb 1)",
                "out=(qa 3 qb 1)",
                "out=(qa 3 qb 1)",
                "out=(qa 3 qb 3)",
            ]
        );
    }

    /// The swapped pair of `TWO_CLOCKS`: the register `ra` copies `rb`, and
    /// `rb` counts. Both orders of the pair read the old state.
    #[test]
    fn arcilator_reads_the_old_state_in_both_orders_of_a_pair() {
        let design = "(design top (module top (input ca clock) (input cb clock) \
            (output qa (bits 4)) (output qb (bits 4)) (reg ra (bits 4) ca) \
            (reg rb (bits 4) cb) (next ra rb) (next rb (add rb (const 4 1))) \
            (assign qa ra) (assign qb rb)))";
        let mlir = "hw.module @top(in %ca : !seq.clock, in %cb : !seq.clock, \
            out qa : i4, out qb : i4) {\n\
            \x20 %one = hw.constant 1 : i4\n\
            \x20 %next = comb.add %rb, %one : i4\n\
            \x20 %ra = seq.compreg %rb, %ca : i4\n\
            \x20 %rb = seq.compreg %next, %cb : i4\n\
            \x20 hw.output %ra, %rb : i4, i4\n}\n";
        let top = top(design);
        let steps: Vec<Step> = [
            "in=() ev=(ca cb)",
            "in=() ev=(ca cb)",
            "in=() ev=(ca)",
            "in=() ev=()",
            "in=() ev=(cb)",
            "in=() ev=()",
        ]
        .iter()
        .map(|line| parse_input(line, &top).unwrap())
        .collect();
        let dir = tempfile::tempdir().unwrap();
        let simulation = simulation_mlir(mlir, "", "top");
        assert_eq!(
            run(dir.path(), &simulation, &top, &steps).unwrap(),
            [
                "out=(qa 0 qb 0)",
                "out=(qa 0 qb 1)",
                "out=(qa 1 qb 2)",
                "out=(qa 2 qb 2)",
                "out=(qa 2 qb 2)",
                "out=(qa 2 qb 3)",
            ]
        );
    }

    #[test]
    fn the_testbench_reads_the_outputs_before_the_rising_edge() {
        let top = top(COUNTER);
        let bench = testbench(&top, &[cycle("in=(en 1)", &top)]).unwrap();
        let set = bench.find("\"en\" = %in_0_0").unwrap();
        let low = bench.find("\"clk\" = %clock_0_0").unwrap();
        let read = bench.find("get_port %m, \"q\"").unwrap();
        let high = bench.find("\"clk\" = %clock_0_1").unwrap();
        assert!(set < low && low < read && read < high, "{bench}");
    }

    #[test]
    fn the_trace_converts_hexadecimal_values_to_out_lines() {
        let stdout = "q = 0\nw = 0000000000000000001\nq = f\nw = 3fffffffffffffffff\n";
        assert_eq!(
            trace(stdout, &top(COUNTER), 2).unwrap(),
            ["out=(q 0 w 1)", "out=(q 15 w 1180591620717411303423)"]
        );
    }

    #[test]
    fn the_trace_rejects_a_missing_or_extra_value() {
        let missing = trace("q = 0\n", &top(COUNTER), 1).unwrap_err();
        assert_eq!(missing.to_string(), "no value of `w` in cycle 0");
        let extra = trace("q = 0\nw = 0\nq = 1\n", &top(COUNTER), 1).unwrap_err();
        assert_eq!(
            extra.to_string(),
            "unexpected output after the last cycle: `q = 1`"
        );
    }

    #[test]
    fn the_trace_rejects_a_value_wider_than_its_port() {
        let error = trace("q = 1f\nw = 0\n", &top(COUNTER), 1).unwrap_err();
        assert_eq!(error.to_string(), "not a value of width 4: `q = 1f`");
    }

    /// A child that adds 1, under a top that passes its input through.
    const HIERARCHY: &str = "(design top (module inc (input a (bits 4)) (output y (bits 4)) \
        (assign y (add a (const 4 1)))) (module top (input a (bits 4)) (output q (bits 4)) \
        (inst u inc (a a)) (assign q u.y)))";

    /// The reference MLIR of `HIERARCHY`, with both modules public.
    const LOWERED: &str = "hw.module @inc(in %a : i4, out y : i4) {\n\
        \x20 %one = hw.constant 1 : i4\n\
        \x20 %y = comb.add %a, %one : i4\n\
        \x20 hw.output %y : i4\n}\n\
        hw.module @top(in %a : i4, out q : i4) {\n\
        \x20 %u.y = hw.instance \"u\" @inc(a: %a: i4) -> (y: i4)\n\
        \x20 hw.output %u.y : i4\n}\n";

    /// The `out=` lines of arcilator on `simulation` for `HIERARCHY`.
    fn simulate(simulation: &str) -> Vec<String> {
        let top = top(HIERARCHY);
        let inputs = [cycle("in=(a 3)", &top), cycle("in=(a 15)", &top)];
        let dir = tempfile::tempdir().unwrap();
        run(dir.path(), simulation, &top, &inputs).unwrap()
    }

    #[test]
    fn arcilator_agrees_on_the_simulation_module() {
        let lines = simulate(&simulation_mlir(LOWERED, "", "top"));
        let traces = [
            Trace {
                tool: "lean",
                lines: vec!["out=(q 4)".to_owned(), "out=(q 0)".to_owned()],
            },
            Trace {
                tool: "arcilator",
                lines,
            },
        ];
        assert_eq!(compare(&traces), None);
    }

    #[test]
    fn a_wrong_arcilator_result_is_a_disagreement() {
        // Without the private rewrite, arcilator reads the child output as 0.
        let traces = [
            Trace {
                tool: "lean",
                lines: vec!["out=(q 4)".to_owned(), "out=(q 0)".to_owned()],
            },
            Trace {
                tool: "arcilator",
                lines: simulate(LOWERED),
            },
        ];
        assert_eq!(
            compare(&traces).as_deref(),
            Some("cycle 0: lean prints `out=(q 4)`, arcilator prints `out=(q 0)`")
        );
    }

    #[test]
    fn a_user_module_named_main_does_not_collide_with_the_entry() {
        let top = top("(design main (module main (output q (bits 1)) (assign q (const 1 1))))");
        let lowered = "hw.module @main(out q : i1) {\n\
            \x20 %one = hw.constant 1 : i1\n\
            \x20 hw.output %one : i1\n}\n";
        let inputs = [cycle("in=()", &top)];
        let dir = tempfile::tempdir().unwrap();
        let simulation = simulation_mlir(lowered, "", "main");
        assert_eq!(
            run(dir.path(), &simulation, &top, &inputs).unwrap(),
            ["out=(q 1)"]
        );
    }
}
