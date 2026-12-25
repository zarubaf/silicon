// SPDX-License-Identifier: Apache-2.0
//! The miter of one unit: the proof obligation of the design of the Chipyard
//! equivalence, section 4.1, as one Verilog module for `sby`.
//!
//! - Each register bit has a free value at power-on, before cycle 0, and the
//!   two sides are independent in it. The module gives no register of a side
//!   a start value.
//! - The two registers of a line of the map have one power-on value: an
//!   assumption on the start state in cycle 0. The lines pair bits one to
//!   one, and no paired bit has a start value, so the assumption only
//!   chooses the witness of the claim ([`super::map`]).
//! - The inputs are equal in each cycle from cycle 0 on. The reset is 1 in
//!   cycle 0 and a free input after it.
//! - With more than one clock, a cycle of the engine is a step, and each
//!   clock is a free input in each step. Cycle 0 is the steps before the
//!   first rising edge of the first clock, and the lines pair the power-on
//!   values in step 0 (the design, section 4.10).
//! - A pair with a register with an asynchronous reset runs in steps too
//!   (the design, section 4.11). The miter reads the reset of such a
//!   register through the wire `reset`. Its line pairs the two registers in
//!   step 0 only where neither reset is active: an active reset hides the
//!   power-on value.
//! - Each output must be equal on the two sides in each cycle from cycle 0
//!   on, and so must each pair of the kind `invariant`.
//! - The readers of the two registers of a pair of the kind `shared` read one
//!   free value `shared` in each cycle, on both sides. The two registers
//!   themselves must be equal in each cycle. In cycle 0 the line makes them
//!   equal, and in a later cycle each holds the next value of the cycle
//!   before. Thus the assertion compares the next values of each cycle.
//! - Each output pin of a child stand-in is one free value in each cycle,
//!   on both sides, and each input pin must be equal on the two sides in
//!   each cycle from cycle 0 on ([`super::child`]).
//! - A cover reaches cycle 2, so the assumptions remove no trace.
//!
//! Each register of a side is cut in the flat netlist: its cell drives the
//! wire `own`, and the miter drives the readers of the register with `view`.
//! The miter reads the register through these wires. `view` is `own`, or
//! the free value of the pair for a register of a `shared` pair.
//!
//! An `x` that a cell makes is a free value in each cycle, as the design says
//! for an `x` (section 4.5). Each cell has its own value, so the two sides
//! are independent in it, and an `x` that reaches an output makes the proof
//! fail. The map [`FREE`] gives the value. An `x` constant has its free value
//! from the reading of the side ([`super::engine::read_side`]).

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::map::{Kind, Pair};
use super::rtlil::{Cut, Port, Side};
use crate::lec::sv::escaped;

/// The name of the miter module.
pub const TOP: &str = "sec_miter";

/// The label of the cover statement.
pub const COVER: &str = "reach";

/// The modules of the two sides in the design of the miter, and the names of
/// their instances.
pub const SIDES: [(&str, &str); 2] = [("sec_reference", "R"), ("sec_subject", "S")];

/// The map of `techmap` for each cell that can make an `x`. Each module
/// keeps the value of the cell where the value has no `x`, and takes a value
/// of `$anyseq` where it has one. The value of a `$shiftx` comes from a
/// `$shift`, which gives 0 in place of the `x`.
///
/// - `$shiftx`: an `x` in each bit with an index outside `A`. The second
///   `$shift` shifts ones, so it gives 1 for each bit with an index inside.
/// - `$div` and `$mod`: an `x` in each bit for a divisor of 0.
/// - `$pmux`: an `x` in each bit when two selects or more are 1. `S & (S -
///   1)` clears the lowest bit at 1 of `S`.
pub const FREE: &str = r#"(* techmap_celltype = "$shiftx" *)
module sec_free_shiftx (A, B, Y);
  parameter A_SIGNED = 0;
  parameter B_SIGNED = 0;
  parameter A_WIDTH = 1;
  parameter B_WIDTH = 1;
  parameter Y_WIDTH = 1;
  input [A_WIDTH-1:0] A;
  input [B_WIDTH-1:0] B;
  output [Y_WIDTH-1:0] Y;
  wire [Y_WIDTH-1:0] value, inside, free;
  \$shift #(.A_SIGNED(0), .B_SIGNED(B_SIGNED), .A_WIDTH(A_WIDTH), .B_WIDTH(B_WIDTH),
    .Y_WIDTH(Y_WIDTH)) shift (.A(A), .B(B), .Y(value));
  \$shift #(.A_SIGNED(0), .B_SIGNED(B_SIGNED), .A_WIDTH(A_WIDTH), .B_WIDTH(B_WIDTH),
    .Y_WIDTH(Y_WIDTH)) mask (.A({A_WIDTH{1'b1}}), .B(B), .Y(inside));
  \$anyseq #(.WIDTH(Y_WIDTH)) any (.Y(free));
  assign Y = value & inside | free & ~inside;
endmodule

(* techmap_celltype = "$div $mod" *)
module sec_free_divide (A, B, Y);
  parameter _TECHMAP_CELLTYPE_ = "";
  parameter A_SIGNED = 0;
  parameter B_SIGNED = 0;
  parameter A_WIDTH = 1;
  parameter B_WIDTH = 1;
  parameter Y_WIDTH = 1;
  input [A_WIDTH-1:0] A;
  input [B_WIDTH-1:0] B;
  output [Y_WIDTH-1:0] Y;
  wire [Y_WIDTH-1:0] value, free;
  generate
    if (_TECHMAP_CELLTYPE_ == "$div")
      (* sec_free *) \$div #(.A_SIGNED(A_SIGNED), .B_SIGNED(B_SIGNED), .A_WIDTH(A_WIDTH), .B_WIDTH(B_WIDTH),
        .Y_WIDTH(Y_WIDTH)) cell (.A(A), .B(B), .Y(value));
    else
      (* sec_free *) \$mod #(.A_SIGNED(A_SIGNED), .B_SIGNED(B_SIGNED), .A_WIDTH(A_WIDTH), .B_WIDTH(B_WIDTH),
        .Y_WIDTH(Y_WIDTH)) cell (.A(A), .B(B), .Y(value));
  endgenerate
  \$anyseq #(.WIDTH(Y_WIDTH)) any (.Y(free));
  assign Y = |B ? value : free;
endmodule

(* techmap_celltype = "$pmux" *)
module sec_free_pmux (A, B, S, Y);
  parameter WIDTH = 1;
  parameter S_WIDTH = 1;
  input [WIDTH-1:0] A;
  input [WIDTH*S_WIDTH-1:0] B;
  input [S_WIDTH-1:0] S;
  output [WIDTH-1:0] Y;
  wire [WIDTH-1:0] value, free;
  (* sec_free *) \$pmux #(.WIDTH(WIDTH), .S_WIDTH(S_WIDTH)) cell (.A(A), .B(B), .S(S), .Y(value));
  \$anyseq #(.WIDTH(WIDTH)) any (.Y(free));
  assign Y = |(S & (S - 1'b1)) ? free : value;
endmodule
"#;

/// The miter of a pair, ready for Yosys.
pub struct Miter {
    /// The Verilog text of the module [`TOP`].
    pub verilog: String,
    /// The cuts of the registers in the flat netlist.
    pub cuts: Vec<Cut>,
    /// What each assertion compares, by its label.
    pub labels: Vec<(String, String)>,
}

/// A port of a side with no partner of its name, width, and direction on
/// the other side. A pair with no output compares nothing, so it is a fault
/// too.
pub fn port_fault(reference: &[Port], subject: &[Port]) -> Option<String> {
    if reference.iter().all(|port| port.2) {
        return Some("the reference has no output".to_owned());
    }
    let sides = [
        (reference, subject, "reference"),
        (subject, reference, "subject"),
    ];
    sides.into_iter().find_map(|(ours, theirs, side)| {
        let (name, _, _) = ours.iter().find(|port| !theirs.contains(port))?;
        Some(format!(
            "the port `{name}` of the {side} has no partner of its name, width, and direction"
        ))
    })
}

/// A child stand-in: the path of its instance on each side, and its pins.
pub type Child<'a> = ([&'a str; 2], &'a [Port]);

/// The free value `pin_<k>_<j>` of each output pin `j` of the stand-in of
/// the line `k` of `children`, in `text`.
fn child_free(text: &mut String, children: &[Child]) {
    for (k, (_, pins)) in children.iter().enumerate() {
        for (j, (_, width, input)) in pins.iter().enumerate() {
            if !input {
                let _ = writeln!(text, "  wire [{}:0] pin_{k}_{j} = $anyseq;", width - 1);
            }
        }
    }
}

/// The assertions in `text` that each input pin of the stand-ins `children`
/// is equal on the two sides, with their labels.
fn child_asserts(text: &mut String, children: &[Child]) -> Vec<(String, String)> {
    let mut labels = Vec::new();
    for (k, (paths, child)) in children.iter().enumerate() {
        for (j, (name, _, _)) in child.iter().enumerate().filter(|(_, p)| p.2) {
            let _ = writeln!(
                text,
                "    child_{k}_{j}: assert (pin_{k}_r_{j} == pin_{k}_s_{j});"
            );
            let what = format!(
                "the input `{name}` of the child `{}`/`{}`",
                paths[0], paths[1]
            );
            labels.push((format!("child_{k}_{j}"), what));
        }
    }
    labels
}

/// The connections of the pins of the stand-ins `children` on the side
/// `side`, which declares the wire of each input pin of a child in `text`.
/// An output pin of a child reads the free value `pin_<k>_<j>` of its line.
fn child_pins(text: &mut String, children: &[Child], side: usize) -> Vec<String> {
    let mut pins = Vec::new();
    for (k, (paths, child)) in children.iter().enumerate() {
        for (j, (name, width, input)) in child.iter().enumerate() {
            let pin = escaped(&format!("{}.{name}", paths[side]));
            if *input {
                let wire = format!("pin_{k}_{}_{j}", ["r", "s"][side]);
                let _ = writeln!(text, "  wire [{}:0] {wire};", width - 1);
                pins.push(format!(".{pin}({wire})"));
            } else {
                pins.push(format!(".{pin}(pin_{k}_{j})"));
            }
        }
    }
    pins
}

/// The clock inputs, the reset input, and whether the reset acts on 0, of
/// one side. The first clock is the clock of the reset.
pub type Controls<'a> = (&'a [&'a str], Option<&'a str>, bool);

/// The input of the miter that drives the clock `index` of each side.
fn clock(index: usize) -> String {
    match index {
        0 => "clock".to_owned(),
        _ => format!("clock_{index}"),
    }
}

/// The head of the module [`TOP`]: an input for each of the `clocks`
/// clocks, the reset, and an input of each width of `widths`. The counter
/// `cycle` counts the rising edges of the first clock up to 2.
fn head(clocks: usize, widths: &[usize]) -> String {
    let mut text = format!("module {TOP}(\n");
    for index in 0..clocks {
        let _ = writeln!(text, "  input {},", clock(index));
    }
    text.push_str("  input reset");
    for (i, width) in widths.iter().enumerate() {
        let _ = write!(text, ",\n  input [{}:0] in_{i}", width - 1);
    }
    text.push_str("\n);\n  reg [1:0] cycle = 2'd0;\n");
    text.push_str("  always @(posedge clock) if (!cycle[1]) cycle <= cycle + 2'd1;\n");
    text
}

/// The wire `<prefix>_<r or s>_<index>` of the side `side`.
fn wire(prefix: &str, side: usize, index: usize) -> String {
    format!("{prefix}_{}_{index}", ["r", "s"][side])
}

/// The condition that the asynchronous reset of the register `index` of the
/// side `side` is active, if it has such a reset (the design, section 4.11).
fn active(found: &Side, side: usize, index: usize) -> Option<String> {
    let level = found.registers[index].asynchronous?;
    let not = if level { "" } else { "!" };
    Some(format!("{not}{}", wire("reset", side, index)))
}

/// The wires of each register of `found`, the side `side`, in `text`, and
/// their cuts. Each reader of a register reads `view`: `own`, or the free
/// value of its line in `shared` for a register of a `shared` pair. A
/// register with an asynchronous reset gets the wire `reset`, which the cut
/// connects to that reset.
fn side_cuts(
    text: &mut String,
    found: &Side,
    side: usize,
    shared: &BTreeMap<usize, usize>,
) -> Vec<Cut> {
    let mut cuts = Vec::new();
    for (i, register) in found.registers.iter().enumerate() {
        let (own, view) = (wire("own", side, i), wire("view", side, i));
        let span = format!("[{}:0]", register.width - 1);
        let _ = writeln!(text, "  (* keep *) wire {span} {own};");
        let source = match shared.get(&i) {
            Some(k) => format!("shared_{k}"),
            None => own.clone(),
        };
        let _ = writeln!(text, "  wire {span} {view} = {source};");
        let reset = register.asynchronous.map(|_| wire("reset", side, i));
        if let Some(reset) = &reset {
            let _ = writeln!(text, "  (* keep *) wire {reset};");
        }
        let instance = SIDES[side].1;
        cuts.push((format!("{instance}.{}", register.name), own, view, reset));
    }
    cuts
}

/// The miter of the two sides with the pairs `pairs` and the stand-ins
/// `children`. `controls` names the clocks and the reset of each side, and
/// whether the reset acts on 0. The two sides have one number of clocks.
/// With `steps`, the engine counts steps (the design, section 4.10).
/// The ports, the pairs, and the stand-ins must have no fault, and the
/// ports of a side hold no pin of a stand-in.
pub fn miter(
    sides: [&Side; 2],
    controls: [Controls; 2],
    pairs: &[Pair],
    children: &[Child],
    steps: bool,
) -> Miter {
    let range = |width: usize| format!("[{}:0]", width - 1);
    let inputs = || sides[0].ports.iter().filter(|p| p.2).enumerate();
    let outputs = || sides[0].ports.iter().filter(|p| !p.2).enumerate();
    let widths: Vec<usize> = inputs().map(|(_, port)| port.1).collect();
    let mut text = head(controls[0].0.len(), &widths);
    let mut cuts = Vec::new();
    let mut registers: [BTreeMap<&str, usize>; 2] = Default::default();
    for (side, found) in registers.iter_mut().enumerate() {
        for (at, register) in sides[side].registers.iter().enumerate() {
            found.entry(register.name.as_str()).or_insert(at);
        }
    }
    let index = |side: usize, name: &str| registers[side].get(name).copied();
    let found = |pair: &Pair| match pair.kind {
        Kind::Child => (None, None),
        _ => (index(0, &pair.reference), index(1, &pair.subject)),
    };
    child_free(&mut text, children);
    // The free value of each `shared` pair, by the register of each side. The
    // name of a value is the index of its line, so two lines never share one.
    let mut shared: [BTreeMap<usize, usize>; 2] = Default::default();
    for (i, pair) in pairs.iter().enumerate() {
        if let (Kind::Shared, (Some(r), Some(s))) = (pair.kind, found(pair)) {
            let width = sides[0].registers[r].width;
            let _ = writeln!(text, "  wire {} shared_{i} = $anyseq;", range(width));
            shared[0].insert(r, i);
            shared[1].insert(s, i);
        }
    }
    for (side, (module, instance)) in SIDES.iter().enumerate() {
        let (clocks, reset, low) = controls[side];
        let level = if low { "~reset" } else { "reset" };
        let mut pins: Vec<String> = clocks
            .iter()
            .enumerate()
            .map(|(i, name)| format!(".{}({})", escaped(name), clock(i)))
            .collect();
        pins.extend(reset.map(|reset| format!(".{}({level})", escaped(reset))));
        pins.extend(inputs().map(|(i, p)| format!(".{}(in_{i})", escaped(&p.0))));
        for (i, (name, width, _)) in outputs() {
            let out = wire("out", side, i);
            let _ = writeln!(text, "  wire {} {out};", range(*width));
            pins.push(format!(".{}({out})", escaped(name)));
        }
        pins.extend(child_pins(&mut text, children, side));
        let _ = writeln!(text, "  {module} {instance} ({});", pins.join(", "));
        cuts.extend(side_cuts(&mut text, sides[side], side, &shared[side]));
    }
    let mut labels = Vec::new();
    text.push_str("  always @* begin\n    if (cycle == 2'd0) begin\n      assume (reset);\n");
    // In steps, `cycle` counts the rising edges of the first clock, so the
    // reset is 1 in each step before its first edge. Another clock can rise
    // in those steps, so the lines pair the power-on values in step 0.
    if steps {
        text.push_str("    end\n    if ($initstate) begin\n");
    }
    for pair in pairs {
        if let (Some(r), Some(s)) = found(pair) {
            let held = [active(sides[0], 0, r), active(sides[1], 1, s)];
            let mut held: Vec<String> = held.into_iter().flatten().collect();
            held.push(format!("own_r_{r} == own_s_{s}"));
            let _ = writeln!(text, "      assume ({});", held.join(" || "));
        }
    }
    text.push_str("    end\n");
    for (i, (name, _, _)) in outputs() {
        let _ = writeln!(text, "    out_{i}: assert (out_r_{i} == out_s_{i});");
        labels.push((format!("out_{i}"), format!("the output `{name}`")));
    }
    for (i, pair) in pairs.iter().enumerate() {
        let (r, s) = (pair.reference.as_str(), pair.subject.as_str());
        match (pair.kind, found(pair)) {
            (Kind::Invariant, (Some(ri), Some(si))) => {
                let _ = writeln!(text, "    inv_{i}: assert (view_r_{ri} == view_s_{si});");
                labels.push((format!("inv_{i}"), format!("the pair `{r}`/`{s}`")));
            }
            // The registers themselves, not their views: in cycle `t + 1` each
            // holds its next value of cycle `t`.
            (Kind::Shared, (Some(ri), Some(si))) => {
                let _ = writeln!(text, "    next_{i}: assert (own_r_{ri} == own_s_{si});");
                labels.push((format!("next_{i}"), format!("the shared pair `{r}`/`{s}`")));
            }
            _ => {}
        }
    }
    labels.extend(child_asserts(&mut text, children));
    let _ = writeln!(
        text,
        "    {COVER}: cover (cycle == 2'd2);\n  end\nendmodule"
    );
    Miter {
        verilog: text,
        cuts,
        labels,
    }
}

#[cfg(test)]
mod tests {
    use super::super::rtlil::Register;
    use super::*;

    fn side(registers: &[(&str, usize)]) -> Side {
        let register = |(name, width): &(&str, usize)| Register {
            name: (*name).to_owned(),
            width: *width,
            asynchronous: None,
        };
        let ports = vec![("d".to_owned(), 2, true), ("q".to_owned(), 2, false)];
        Side {
            ports,
            registers: registers.iter().map(register).collect(),
            clocked: Vec::new(),
        }
    }

    #[test]
    fn the_miter_states_the_obligation() {
        let reference = side(&[("st", 2), ("mix", 2), ("free", 1), ("sh", 2)]);
        let subject = side(&[("u.st", 2), ("mix", 2), ("sh", 2)]);
        let pair = |kind, r: &str, s: &str| Pair {
            kind,
            reference: r.to_owned(),
            subject: s.to_owned(),
        };
        let pairs = [
            pair(Kind::PowerOn, "st", "u.st"),
            pair(Kind::Invariant, "mix", "mix"),
            pair(Kind::Shared, "sh", "sh"),
        ];
        let controls = [
            (&["clk"][..], Some("rst"), false),
            (&["c$0clk"][..], Some("c$0rst"), false),
        ];
        let miter = miter([&reference, &subject], controls, &pairs, &[], false);
        for line in [
            "  sec_subject S (.\\c$0clk (clock), .\\c$0rst (reset), .\\d (in_0), .\\q (out_s_0));",
            "  (* keep *) wire [1:0] own_s_0;",
            "  wire [1:0] view_s_0 = own_s_0;",
            "  wire [0:0] view_r_2 = own_r_2;",
            // The readers of a `shared` pair read one free value on both sides.
            "  wire [1:0] shared_2 = $anyseq;",
            "  wire [1:0] view_r_3 = shared_2;",
            "  wire [1:0] view_s_2 = shared_2;",
            // Each line pairs the power-on values, and only in cycle 0.
            "    if (cycle == 2'd0) begin",
            "      assume (reset);",
            "      assume (own_r_0 == own_s_0);",
            "      assume (own_r_1 == own_s_1);",
            "      assume (own_r_3 == own_s_2);",
            "    end",
            // The comparison starts in cycle 0.
            "    out_0: assert (out_r_0 == out_s_0);",
            "    inv_1: assert (view_r_1 == view_s_1);",
            // The registers of a `shared` pair hold the next values of the cycle before.
            "    next_2: assert (own_r_3 == own_s_2);",
            "    reach: cover (cycle == 2'd2);",
        ] {
            assert!(
                miter.verilog.contains(&format!("{line}\n")),
                "{line}\n{}",
                miter.verilog
            );
        }
        // The assumptions are the reset and the lines, in cycle 0. A register
        // with no line keeps its own power-on value.
        assert_eq!(miter.verilog.matches("assume").count(), 4);
        assert!(!miter.verilog.contains("own_r_2 =="));
        let cut = ("S.u.st", "own_s_0", "view_s_0");
        assert_eq!(
            miter.cuts[4],
            (cut.0.to_owned(), cut.1.to_owned(), cut.2.to_owned(), None)
        );
        let labels = [
            ("out_0", "the output `q`"),
            ("inv_1", "the pair `mix`/`mix`"),
            ("next_2", "the shared pair `sh`/`sh`"),
        ];
        assert_eq!(
            miter.labels,
            labels.map(|(l, w)| (l.to_owned(), w.to_owned()))
        );
    }

    #[test]
    fn a_child_stand_in_has_free_outputs_and_compared_inputs() {
        let side = side(&[]);
        let pins = [("i", 2, true), ("o", 3, false)].map(|(n, w, i)| (n.to_owned(), w, i));
        let children = [(["u", "m.v"], &pins[..])];
        let miter = miter(
            [&side, &side],
            [(&["clock"][..], None, false); 2],
            &[],
            &children,
            false,
        );
        for line in [
            "  wire [2:0] pin_0_1 = $anyseq;",
            "  wire [1:0] pin_0_r_0;",
            "  sec_reference R (.\\clock (clock), .\\d (in_0), .\\q (out_r_0), .\\u.i (pin_0_r_0), .\\u.o (pin_0_1));",
            "  sec_subject S (.\\clock (clock), .\\d (in_0), .\\q (out_s_0), .\\m.v.i (pin_0_s_0), .\\m.v.o (pin_0_1));",
            "    child_0_0: assert (pin_0_r_0 == pin_0_s_0);",
        ] {
            assert!(
                miter.verilog.contains(&format!("{line}\n")),
                "{line}\n{}",
                miter.verilog
            );
        }
        let label = (
            "child_0_0".to_owned(),
            "the input `i` of the child `u`/`m.v`".to_owned(),
        );
        assert_eq!(miter.labels.last(), Some(&label));
    }

    #[test]
    fn a_reset_that_acts_on_0_gets_the_inverted_reset() {
        let side = side(&[]);
        let controls = [
            (&["clock"][..], Some("rst_n"), true),
            (&["clock"][..], Some("rst"), false),
        ];
        let text = miter([&side, &side], controls, &[], &[], false).verilog;
        assert!(text.contains("sec_reference R (.\\clock (clock), .\\rst_n (~reset), "));
        assert!(text.contains("sec_subject S (.\\clock (clock), .\\rst (reset), "));
        // A side with no reset has no reset pin.
        let text = miter(
            [&side, &side],
            [(&["clock"][..], None, false); 2],
            &[],
            &[],
            false,
        )
        .verilog;
        assert!(text.contains("sec_reference R (.\\clock (clock), .\\d (in_0), "));
    }

    #[test]
    fn each_clock_is_an_input_and_the_lines_pair_step_0() {
        let side = side(&[("b", 2)]);
        let pairs = [Pair {
            kind: Kind::Shared,
            reference: "b".to_owned(),
            subject: "b".to_owned(),
        }];
        let controls = [
            (&["clock", "clock_b"][..], Some("reset"), false),
            (&["c$0clk", "b$0clk"][..], Some("reset"), false),
        ];
        let text = miter([&side, &side], controls, &pairs, &[], true).verilog;
        for line in [
            "module sec_miter(\n  input clock,\n  input clock_1,\n  input reset,\n",
            "  sec_reference R (.\\clock (clock), .\\clock_b (clock_1), .\\reset (reset), ",
            "  sec_subject S (.\\c$0clk (clock), .\\b$0clk (clock_1), .\\reset (reset), ",
            // The reset holds until the first edge of `clock`, and the line pairs step 0.
            "    if (cycle == 2'd0) begin\n      assume (reset);\n    end\n    if ($initstate) begin\n      assume (own_r_0 == own_s_0);\n    end\n",
        ] {
            assert!(text.contains(line), "{line}\n{text}");
        }
    }

    #[test]
    fn a_line_pairs_an_asynchronous_register_where_no_reset_is_active() {
        let mut reference = side(&[("a", 2), ("b", 2)]);
        reference.registers[0].asynchronous = Some(true);
        let mut subject = side(&[("a", 2), ("b", 2)]);
        subject.registers[0].asynchronous = Some(false);
        subject.registers[1].asynchronous = Some(true);
        let pair = |r: &str, s: &str| Pair {
            kind: Kind::PowerOn,
            reference: r.to_owned(),
            subject: s.to_owned(),
        };
        let pairs = [pair("a", "a"), pair("b", "b")];
        let controls = [(&["clock"][..], Some("reset"), false); 2];
        let miter = miter([&reference, &subject], controls, &pairs, &[], true);
        for line in [
            "  (* keep *) wire reset_r_0;",
            "  (* keep *) wire reset_s_1;",
            "    if ($initstate) begin",
            "      assume (reset_r_0 || !reset_s_0 || own_r_0 == own_s_0);",
            "      assume (reset_s_1 || own_r_1 == own_s_1);",
        ] {
            assert!(
                miter.verilog.contains(&format!("{line}\n")),
                "{line}\n{}",
                miter.verilog
            );
        }
        assert!(!miter.verilog.contains("reset_r_1"));
        let reset = |c: &Cut| c.3.clone();
        let resets: Vec<Option<String>> = miter.cuts.iter().map(reset).collect();
        let wires = [
            Some("reset_r_0"),
            None,
            Some("reset_s_0"),
            Some("reset_s_1"),
        ];
        assert_eq!(resets, wires.map(|w| w.map(str::to_owned)));
    }

    #[test]
    fn a_port_needs_a_partner_of_the_same_width_and_direction() {
        let (reference, mut subject) = (side(&[]), side(&[]));
        assert_eq!(port_fault(&reference.ports, &subject.ports), None);
        subject.ports[1].1 = 3;
        let fault = port_fault(&reference.ports, &subject.ports).unwrap();
        assert_eq!(
            fault,
            "the port `q` of the reference has no partner of its name, width, and direction"
        );
        let fault = port_fault(&reference.ports[1..], &reference.ports).unwrap();
        assert_eq!(
            fault,
            "the port `d` of the subject has no partner of its name, width, and direction"
        );
        let fault = port_fault(&reference.ports[..1], &subject.ports).unwrap();
        assert_eq!(fault, "the reference has no output");
    }
}
