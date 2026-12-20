// SPDX-License-Identifier: Apache-2.0
//! Tests of the interpreter and of the `in=` and `out=` vector format.

use core_ir::Bits;
use core_ir::check::check;
use core_ir::diag::ErrorCode;
use core_ir::interp::{Event, Outputs, Sim};
use core_ir::text::parse;
use core_ir::typed;
use core_ir::vectors::{VectorError, inputs, parse_input, print_output};

fn design(src: &str) -> typed::Design {
    let Ok(ast) = parse(src) else {
        panic!("the source must parse");
    };
    match check(&ast) {
        Ok(design) => design,
        Err(d) => panic!("the design must check: {d}"),
    }
}

fn top(design: &typed::Design) -> &typed::Module {
    &design.modules()[design.top().index()]
}

/// Runs one input line per cycle and returns the printed output lines.
fn run(src: &str, lines: &[&str]) -> Vec<String> {
    let design = design(src);
    let Ok(mut sim) = Sim::new(&design) else {
        panic!("the design must have no extern");
    };
    lines
        .iter()
        .map(|line| {
            let (inputs, event) = match parse_input(line, top(&design)) {
                Ok(parsed) => parsed,
                Err(e) => panic!("{line:?}: {e}"),
            };
            print_output(top(&design), &sim.step(&inputs, &event))
        })
        .collect()
}

const COUNTER: &str = "\
(design counter
  (module counter
    (input clk clock)
    (input rst (bits 1))
    (input en (bits 1))
    (output q (bits 8))
    (reg r (bits 8) clk (reset sync rst (const 8 0)))
    (let inc (bits 8) (add r (const 8 1)))
    (next r (mux en inc r))
    (assign q r)))
";

/// Inputs built from values equal those of the same input line, and the outputs give their
/// values in port order.
#[test]
fn inputs_from_values_equal_a_parsed_line() {
    let design = design(COUNTER);
    let top = top(&design);
    let bits = |w: u32, v: u32| Bits::new(w, v.into()).unwrap();
    let built = inputs(top, vec![bits(1, 0), bits(1, 1)]).unwrap();
    assert_eq!(
        Some(built.clone()),
        parse_input("in=(rst 0 en 1)", top)
            .ok()
            .map(|(inputs, _)| inputs)
    );
    assert!(inputs(top, vec![bits(1, 0)]).is_none());
    assert!(inputs(top, vec![bits(1, 0), bits(2, 1)]).is_none());
    let mut sim = Sim::new(&design).unwrap();
    let full = Event::full(top);
    assert_eq!(sim.step(&built, &full).values(), [bits(8, 0)]);
    assert_eq!(sim.step(&built, &full).values(), [bits(8, 1)]);
}

#[test]
fn the_counter_counts_from_zero() {
    let lines = ["in=(rst 0 en 1)"; 4];
    assert_eq!(
        run(COUNTER, &lines),
        ["out=(q 0)\n", "out=(q 1)\n", "out=(q 2)\n", "out=(q 3)\n"]
    );
}

#[test]
fn a_reset_clears_the_register_for_the_next_cycle() {
    let lines = [
        "in=(rst 0 en 1)",
        "in=(rst 0 en 1)",
        "in=(rst 1 en 1)",
        "in=(rst 0 en 1)",
        "in=(rst 0 en 0)",
    ];
    assert_eq!(
        run(COUNTER, &lines),
        [
            "out=(q 0)\n",
            "out=(q 1)\n",
            "out=(q 2)\n",
            "out=(q 0)\n",
            "out=(q 1)\n"
        ]
    );
}

const MEMORY: &str = "\
(design top
  (module top
    (input clk clock)
    (input wa (bits 4))
    (input wd (bits 8))
    (input we (bits 1))
    (input ra (bits 4))
    (output rd (bits 8))
    (mem m (bits 8) 12 clk)
    (write m 0 wa wd we)
    (assign rd (read m ra))))
";

#[test]
fn memory_out_of_range() {
    let lines = [
        "in=(wa 1 wd 5 we 1 ra 1)",
        "in=(wa 13 wd 7 we 1 ra 1)",
        "in=(wa 0 wd 0 we 0 ra 13)",
        "in=(wa 0 wd 0 we 0 ra 1)",
    ];
    assert_eq!(
        run(MEMORY, &lines),
        [
            "out=(rd 0)\n",
            "out=(rd 5)\n",
            "out=(rd 0)\n",
            "out=(rd 5)\n"
        ]
    );
}

#[test]
fn a_write_with_enable_zero_does_nothing() {
    let lines = [
        "in=(wa 3 wd 9 we 1 ra 3)",
        "in=(wa 3 wd 4 we 0 ra 3)",
        "in=(wa 0 wd 0 we 0 ra 3)",
    ];
    assert_eq!(
        run(MEMORY, &lines),
        ["out=(rd 0)\n", "out=(rd 9)\n", "out=(rd 9)\n"]
    );
}

#[test]
fn the_higher_write_port_wins_at_one_address() {
    let src = "\
(design top
  (module top
    (input clk clock)
    (input a (bits 2))
    (output rd (bits 8))
    (mem m (bits 8) 4 clk)
    (write m 1 a (const 8 9) (const 1 1))
    (write m 0 a (const 8 3) (const 1 1))
    (assign rd (read m a))))
";
    assert_eq!(
        run(src, &["in=(a 2)", "in=(a 2)"]),
        ["out=(rd 0)\n", "out=(rd 9)\n"]
    );
}

#[test]
fn an_instance_output_feeds_its_own_input() {
    // `x` does not depend on `b`, so `u.x` can drive `b`. The register `r`
    // holds `b` for one cycle. The child `k` has no inputs at all.
    let src = "\
(design top
  (module konst
    (output c (bits 8))
    (assign c (const 8 40)))
  (module child
    (input clk clock)
    (input a (bits 8))
    (input b (bits 8))
    (output x (bits 8))
    (output y (bits 8))
    (reg r (bits 8) clk)
    (next r b)
    (assign x (add a (const 8 1)))
    (assign y r))
  (module top
    (input clk clock)
    (input i (bits 8))
    (output o (bits 8))
    (output p (bits 8))
    (inst k konst)
    (inst u child (clk clk) (a (add i k.c)) (b u.x))
    (assign o u.y)
    (assign p u.x)))
";
    assert_eq!(
        run(src, &["in=(i 1)", "in=(i 2)", "in=(i 3)"]),
        ["out=(o 0 p 42)\n", "out=(o 42 p 43)\n", "out=(o 43 p 44)\n"]
    );
}

#[test]
fn nested_instances_keep_their_own_state() {
    let src = "\
(design top
  (module delay
    (input clk clock)
    (input d (bits 4))
    (output q (bits 4))
    (reg r (bits 4) clk)
    (next r d)
    (assign q r))
  (module twice
    (input clk clock)
    (input d (bits 4))
    (output q (bits 4))
    (inst first delay (clk clk) (d d))
    (inst second delay (clk clk) (d first.q))
    (assign q second.q))
  (module top
    (input clk clock)
    (input d (bits 4))
    (output q (bits 4))
    (inst t twice (clk clk) (d d))
    (assign q t.q)))
";
    assert_eq!(
        run(src, &["in=(d 5)", "in=(d 6)", "in=(d 7)", "in=(d 8)"]),
        ["out=(q 0)\n", "out=(q 0)\n", "out=(q 5)\n", "out=(q 6)\n"]
    );
}

#[test]
fn an_extern_gives_e014_at_the_first_extern() {
    let src = "\
(design top
  (module top
    (input a (bits 4))
    (output b (bits 4))
    (inst u late (a a))
    (assign b u.b))
  (extern early
    (input a (bits 4))
    (output b (bits 4))
    (deps b (a)))
  (extern late
    (input a (bits 4))
    (output b (bits 4))
    (deps b (a))))
";
    let design = design(src);
    let Err(d) = Sim::new(&design) else {
        panic!("E014 expected");
    };
    assert_eq!((d.code, d.span.line, d.span.col), (ErrorCode::E014, 7, 3));
    assert_eq!(d.to_string(), "error[E014]: 7:3: no environment for extern");
}

const PORTS: &str = "\
(design top
  (module top
    (input clk clock)
    (input a (bits 1))
    (input x (bits 40))
    (output p (bits 1))
    (output q (bits 40))
    (assign p a)
    (assign q x)))
";

#[test]
fn input_lines_allow_spaces_tabs_and_leading_zeros() {
    let lines = [
        "in=(a 1 x 1099511627775)",
        " \tin=( a\t001   x 1099511627775 )\t ",
    ];
    assert_eq!(run(PORTS, &lines), ["out=(p 1 q 1099511627775)\n"; 2]);
}

#[test]
fn faulty_input_lines_are_usage_errors() {
    let design = design(PORTS);
    let cases = [
        ("", VectorError::Syntax),
        ("in=(a 1 x 0)\r", VectorError::Syntax),
        ("in= (a 1 x 0)", VectorError::Syntax),
        ("in=(a 1 x 0", VectorError::Syntax),
        ("in=(a 1 x 0))", VectorError::Syntax),
        ("in=(a 1 x)", VectorError::Syntax),
        ("in=(a 1 x -1)", VectorError::Syntax),
        ("in=(a 1 x 0) x", VectorError::Syntax),
        ("in=(a 1 x 0x1)", VectorError::Syntax),
        ("in=(a 1)", VectorError::Missing("x".into())),
        ("in=(a 1 x 0 y 0)", VectorError::Extra("y".into())),
        ("in=(a 1 y 0)", VectorError::Unknown("y".into())),
        ("in=(x 0 a 1)", VectorError::OutOfOrder("x".into())),
        ("in=(a 1 a 1)", VectorError::OutOfOrder("a".into())),
        ("in=(a 2 x 0)", VectorError::TooWide("a".into())),
        ("in=(a 0 x 1099511627776)", VectorError::TooWide("x".into())),
    ];
    for (line, error) in cases {
        assert_eq!(parse_input(line, top(&design)), Err(error), "{line:?}");
    }
}

#[test]
fn a_top_without_outputs_prints_an_empty_list() {
    let src = "\
(design top
  (module top
    (input a (bits 1))))
";
    assert_eq!(run(src, &["in=(a 1)", "in=( a 0 )"]), ["out=()\n"; 2]);
}

#[test]
fn a_top_without_inputs_reads_an_empty_list() {
    let src = "\
(design top
  (module top
    (output c (bits 3))
    (assign c (const 3 0))))
";
    assert_eq!(run(src, &["in=()", "in=( )"]), ["out=(c 0)\n"; 2]);
}

/// A chain of `depth` instances above a counter. Module `m{k}` runs `m{k-1}`.
fn deep_chain(depth: usize) -> String {
    use std::fmt::Write;
    let mut src = format!(
        "(design m{depth}\n  (module m0\n    (input clk clock)\n    (input a (bits 8))\n    (output q (bits 8))\n    (reg r (bits 8) clk)\n    (next r (add r a))\n    (assign q r))\n"
    );
    for k in 1..=depth {
        let j = k - 1;
        // Writing to a `String` cannot fail.
        let _ = writeln!(
            src,
            "  (module m{k}\n    (input clk clock)\n    (input a (bits 8))\n    (output q (bits 8))\n    (inst u m{j} (clk clk) (a a))\n    (assign q u.q))"
        );
    }
    src.push_str(")\n");
    src
}

#[test]
fn a_deep_instance_chain_runs_on_a_small_stack() {
    let src = deep_chain(20_000);
    let run_chain = move || run(&src, &["in=(a 1)"; 3]);
    let thread = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(run_chain)
        .expect("the thread starts");
    let lines = thread
        .join()
        .expect("the chain runs without a stack overflow");
    assert_eq!(lines, ["out=(q 0)\n", "out=(q 1)\n", "out=(q 2)\n"]);
}

#[test]
fn a_value_reads_an_output_of_its_module() {
    let src = "\
(design top
  (module top
    (input clk clock)
    (input a (bits 1))
    (input b (bits 1))
    (output q (bits 2))
    (output p (bits 1))
    (reg r (bits 1) clk)
    (next r p)
    (assign q (concat p r))
    (assign p (and a b))))
";
    let lines = ["in=(a 1 b 1)", "in=(a 0 b 1)", "in=(a 1 b 1)"];
    assert_eq!(
        run(src, &lines),
        ["out=(q 2 p 1)\n", "out=(q 1 p 0)\n", "out=(q 2 p 1)\n"]
    );
}

#[test]
fn an_unused_extern_fails_before_a_wide_hierarchy_expands() {
    use std::fmt::Write;
    let mut src = String::from(
        "(design m40\n  (extern ext\n    (input a (bits 1))\n    (output b (bits 1))\n    (deps b (a)))\n  (module m0\n    (input a (bits 1))\n    (output q (bits 1))\n    (assign q a))\n",
    );
    for k in 1..=40 {
        let j = k - 1;
        // Writing to a `String` cannot fail.
        let _ = writeln!(
            src,
            "  (module m{k}\n    (input a (bits 1))\n    (output q (bits 1))\n    (inst u m{j} (a a))\n    (inst v m{j} (a a))\n    (assign q (and u.q v.q)))"
        );
    }
    src.push_str(")\n");
    let design = design(&src);
    let Err(d) = Sim::new(&design) else {
        panic!("E014 expected");
    };
    assert_eq!((d.code, d.span.line, d.span.col), (ErrorCode::E014, 2, 3));
}

#[test]
fn the_vectors_of_another_simulator_go_through_the_same_format() {
    let design = design(
        "(design t (module t (input a (bits 4)) (input b (bits 70)) \
         (output q (bits 4)) (output w (bits 70)) (assign q a) (assign w b)))",
    );
    let Ok((inputs, _)) = parse_input("in=(a 9 b 1180591620717411303423)", top(&design)) else {
        panic!("the line must parse");
    };
    let values: Vec<String> = inputs
        .values()
        .iter()
        .map(|v| v.to_biguint().to_string())
        .collect();
    assert_eq!(values, ["9", "1180591620717411303423"]);
    let outputs = Outputs::new(inputs.values().to_vec());
    assert_eq!(
        print_output(top(&design), &outputs),
        "out=(q 9 w 1180591620717411303423)\n"
    );
}

/// A hold step keeps the count, and its outputs still read the old state (spec section 5.2).
#[test]
fn a_hold_step_keeps_the_count() {
    let lines = [
        "in=(rst 0 en 1)",
        "in=(rst 0 en 1) ev=()",
        "in=(rst 0 en 1) ev=(clk)",
        "in=(rst 0 en 1)",
    ];
    assert_eq!(
        run(COUNTER, &lines),
        ["out=(q 0)\n", "out=(q 1)\n", "out=(q 1)\n", "out=(q 2)\n"]
    );
}

/// A reset acts only at an edge of the clock of its register (D13).
#[test]
fn a_reset_without_an_edge_has_no_effect() {
    let held = [
        "in=(rst 0 en 1)",
        "in=(rst 1 en 0) ev=()",
        "in=(rst 0 en 0)",
    ];
    assert_eq!(
        run(COUNTER, &held),
        ["out=(q 0)\n", "out=(q 1)\n", "out=(q 1)\n"]
    );
    let edge = ["in=(rst 0 en 1)", "in=(rst 1 en 0)", "in=(rst 0 en 0)"];
    assert_eq!(
        run(COUNTER, &edge),
        ["out=(q 0)\n", "out=(q 1)\n", "out=(q 0)\n"]
    );
}

/// An edge of a clock that nothing uses changes nothing.
#[test]
fn a_clock_that_nothing_uses_changes_nothing() {
    let src = "\
(design top
  (module top (input clk clock) (input spare clock) (output q (bits 8))
    (reg r (bits 8) clk) (next r (add r (const 8 1))) (assign q r)))
";
    let lines = [
        "in=() ev=(spare)",
        "in=() ev=(spare)",
        "in=() ev=(clk)",
        "in=() ev=(clk spare)",
        "in=() ev=()",
    ];
    assert_eq!(
        run(src, &lines),
        [
            "out=(q 0)\n",
            "out=(q 0)\n",
            "out=(q 0)\n",
            "out=(q 1)\n",
            "out=(q 2)\n"
        ]
    );
}

/// A memory applies its writes only at an edge of its clock (D20).
#[test]
fn a_memory_writes_only_at_an_edge_of_its_clock() {
    let src = "\
(design memtest
  (module memtest
    (input clk clock) (input other clock) (input a (bits 4)) (input d (bits 8))
    (input en (bits 1)) (output q (bits 8))
    (mem cells (bits 8) 12 other)
    (write cells 0 a d en) (assign q (read cells a))))
";
    let lines = [
        "in=(a 3 d 42 en 1) ev=(clk)",
        "in=(a 3 d 0 en 0)",
        "in=(a 3 d 42 en 1) ev=(other)",
        "in=(a 3 d 0 en 0) ev=()",
    ];
    assert_eq!(
        run(src, &lines),
        ["out=(q 0)\n", "out=(q 0)\n", "out=(q 0)\n", "out=(q 42)\n"]
    );
}

const TWO_CLOCKS: &str = "\
(design top
  (module top (input clk_a clock) (input clk_b clock) (input rst (bits 1))
    (output qa (bits 8)) (output qb (bits 8))
    (reg a (bits 8) clk_a) (reg b (bits 8) clk_b (reset sync rst (const 8 0)))
    (next a (add a (const 8 1))) (next b a) (assign qa a) (assign qb b)))
";

/// Each register takes the edge of its own clock, and its reset acts only there.
#[test]
fn an_edge_of_one_clock_updates_only_its_registers() {
    let lines = [
        "in=(rst 0) ev=(clk_a)",
        "in=(rst 0) ev=(clk_b)",
        "in=(rst 0) ev=(clk_b)",
        "in=(rst 1) ev=(clk_a)",
        "in=(rst 1) ev=(clk_b)",
        "in=(rst 0) ev=()",
    ];
    let want = ["0 0", "1 0", "1 1", "1 1", "2 1", "2 0"];
    let want: Vec<String> = want
        .iter()
        .map(|w| {
            let (a, b) = w.split_once(' ').unwrap_or_default();
            format!("out=(qa {a} qb {b})\n")
        })
        .collect();
    assert_eq!(run(TWO_CLOCKS, &lines), want);
}

/// Simultaneous edges read the same old state: `b` takes the value of `a` before the step.
#[test]
fn simultaneous_edges_read_the_old_state() {
    let lines = [
        "in=(rst 0) ev=(clk_a clk_b)",
        "in=(rst 0)",
        "in=(rst 0)",
        "in=(rst 0) ev=()",
    ];
    let want = [
        "out=(qa 0 qb 0)\n",
        "out=(qa 1 qb 0)\n",
        "out=(qa 2 qb 1)\n",
        "out=(qa 3 qb 2)\n",
    ];
    assert_eq!(run(TWO_CLOCKS, &lines), want);
}

/// A child clock reads the edge of the parent clock that it connects to. Here the connections
/// are swapped, so the child register `a` counts on `clk_b`.
#[test]
fn a_child_reads_the_edge_of_the_parent_clock_it_connects_to() {
    let src = "\
(design top
  (module child (input ca clock) (input cb clock) (output qa (bits 8)) (output qb (bits 8))
    (reg a (bits 8) ca) (reg b (bits 8) cb)
    (next a (add a (const 8 1))) (next b (add b (const 8 10))) (assign qa a) (assign qb b))
  (module top (input clk_a clock) (input clk_b clock) (output qa (bits 8)) (output qb (bits 8))
    (inst u child (ca clk_b) (cb clk_a)) (assign qa u.qa) (assign qb u.qb)))
";
    let lines = [
        "in=() ev=(clk_a)",
        "in=() ev=(clk_b)",
        "in=() ev=()",
        "in=() ev=(clk_a clk_b)",
        "in=()",
    ];
    let want = [
        "out=(qa 0 qb 0)\n",
        "out=(qa 0 qb 10)\n",
        "out=(qa 1 qb 10)\n",
        "out=(qa 1 qb 10)\n",
        "out=(qa 2 qb 20)\n",
    ];
    assert_eq!(run(src, &lines), want);
}

/// Two child clocks on one parent clock have the same edge bit in each step.
#[test]
fn two_child_clocks_on_one_parent_clock_share_the_edge() {
    let src = "\
(design top
  (module child (input ca clock) (input cb clock) (output qa (bits 8)) (output qb (bits 8))
    (reg a (bits 8) ca) (reg b (bits 8) cb)
    (next a (add a (const 8 1))) (next b (add b (const 8 1))) (assign qa a) (assign qb b))
  (module top (input clk clock) (input other clock) (output qa (bits 8)) (output qb (bits 8))
    (inst u child (ca clk) (cb clk)) (assign qa u.qa) (assign qb u.qb)))
";
    let lines = [
        "in=() ev=(clk)",
        "in=() ev=(other)",
        "in=() ev=()",
        "in=() ev=(clk other)",
        "in=() ev=()",
    ];
    let want = [
        "out=(qa 0 qb 0)\n",
        "out=(qa 1 qb 1)\n",
        "out=(qa 1 qb 1)\n",
        "out=(qa 1 qb 1)\n",
        "out=(qa 2 qb 2)\n",
    ];
    assert_eq!(run(src, &lines), want);
}

const EVENT_PORTS: &str = "\
(design top
  (module top (input clk_a clock) (input x (bits 1)) (input clk_b clock) (output q (bits 1))
    (assign q x)))
";

/// Without the field, each clock has an edge (D16). The field lists the clocks with an edge.
#[test]
fn the_event_field_defaults_to_the_full_event() {
    let design = design(EVENT_PORTS);
    let top = top(&design);
    let event = |line| parse_input(line, top).map(|(_, event)| event);
    let full = Ok(Event::full(top));
    assert_eq!(event("in=(x 1)"), full);
    assert_eq!(event("in=(x 1) ev=(clk_a clk_b)"), full);
    assert_eq!(event(" in=(x 1)\tev=( clk_a\t clk_b ) "), full);
    for line in [
        "in=(x 1) ev=()",
        "in=(x 1) ev=(clk_a)",
        "in=(x 1) ev=(clk_b)",
    ] {
        assert_ne!(event(line), full, "{line}");
    }
    assert_ne!(event("in=(x 1) ev=(clk_a)"), event("in=(x 1) ev=(clk_b)"));
    assert_eq!(
        parse_input("in=(x 1) ev=(clk_a)", top).map(|(inputs, _)| inputs),
        parse_input("in=(x 1)", top).map(|(inputs, _)| inputs)
    );
}

/// Each fault of the event field is a usage error (D17).
#[test]
fn faulty_event_fields_are_usage_errors() {
    let design = design(EVENT_PORTS);
    let cases = [
        (
            "in=(x 1) ev=(clk_b clk_a)",
            VectorError::EdgeOutOfOrder("clk_a".into()),
        ),
        (
            "in=(x 1) ev=(clk_a clk_a)",
            VectorError::EdgeTwice("clk_a".into()),
        ),
        (
            "in=(x 1) ev=(clk_a clk_b clk_b)",
            VectorError::EdgeTwice("clk_b".into()),
        ),
        ("in=(x 1) ev=(x)", VectorError::UnknownEdge("x".into())),
        ("in=(x 1) ev=(q)", VectorError::UnknownEdge("q".into())),
        ("in=(x 1) ev=(d)", VectorError::UnknownEdge("d".into())),
        (
            "in=(x 1) ev=(clk_a d)",
            VectorError::UnknownEdge("d".into()),
        ),
        ("in=(x 1)ev=(clk_a)", VectorError::Syntax),
        ("in=(x 1) ev=(clk_a", VectorError::Syntax),
        ("in=(x 1) ev=(clk_a) x", VectorError::Syntax),
        ("in=(x 1) ev(clk_a)", VectorError::Syntax),
        ("in=(x 1) ev=(clk_a)\r", VectorError::Syntax),
        ("ev=(clk_a) in=(x 1)", VectorError::Syntax),
        ("in=(x 2) ev=(clk_a)", VectorError::TooWide("x".into())),
        ("in=(x 2) ev=(d)", VectorError::TooWide("x".into())),
    ];
    for (line, error) in cases {
        assert_eq!(parse_input(line, top(&design)), Err(error), "{line:?}");
    }
}

/// An event of a top module with another number of clocks does not belong to this top module.
#[test]
#[should_panic(expected = "the event has 2 bits, and the top module has 1 clock inputs")]
fn a_step_refuses_an_event_of_another_top() {
    let design = design(COUNTER);
    let other = self::design(EVENT_PORTS);
    let Ok(mut sim) = Sim::new(&design) else {
        panic!("the design must have no extern");
    };
    let Ok((inputs, _)) = parse_input("in=(rst 0 en 1)", top(&design)) else {
        panic!("the line must parse");
    };
    let _ = sim.step(&inputs, &Event::full(top(&other)));
}
