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
//!   on, and so must each pair of the kind `invariant`. An output of the key
//!   `after_reset` must be equal only after the reset of cycle 0 (the
//!   design, section 4.14).
//! - The readers of the two registers of a pair of the kind `shared` read one
//!   free value `shared` in each cycle, on both sides. The two registers
//!   themselves must be equal in each cycle. In cycle 0 the line makes them
//!   equal, and in a later cycle each holds the next value of the cycle
//!   before. Thus the assertion compares the next values of each cycle.
//! - Each output pin of a child stand-in is one free value in each cycle,
//!   on both sides, and each input pin must be equal on the two sides in
//!   each cycle from cycle 0 on ([`super::child`]). A child with its own
//!   proof can have outputs that its proof compares only after the reset:
//!   in cycle 0, each such pin has its own free value on each side. The
//!   reset pin of such a child must be active in cycle 0 (the design,
//!   section 4.15).
//! - A port of one side has no partner (section 4.16). The miter drives a
//!   tied input with its constant, and an input of a `same-clock` line with
//!   its clock. It does not compare an output of one side, and it asserts the
//!   value of a `constant` line in each step. The pins of one side of a child
//!   with its own proof follow the lines of the proof: the miter asserts a
//!   tied pin equal to its constant, a constant pin reads its constant, and
//!   each other output pin of one side has its own free value on its side.
//! - A `port` line gives a port of the reference a partner of another name.
//! - A cover reaches cycle 2, so the assumptions remove no trace.
//!
//! Each register of a side is cut in the flat netlist: its cell drives the
//! wire `own`, and the miter drives the readers of the register with `view`.
//! The miter reads the register through these wires. Each bit of `view` is
//! the bit of `own`, or the bit of the free value of its line for a bit of
//! a `shared` line. A line can name parts of registers, so one register can
//! have bits of both kinds (the design, section 4.13).
//!
//! An `x` that a cell makes is a free value in each cycle, as the design says
//! for an `x` (section 4.5). Each cell has its own value, so the two sides
//! are independent in it, and an `x` that reaches an output makes the proof
//! fail. The map [`FREE`] gives the value. An `x` constant has its free value
//! from the reading of the side ([`super::engine::read_side`]).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::map::{self, Bits, Kind, Pair};
use super::pins::{Bound, Lone};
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

/// Gives each port of `subject` that a `port` line of `ports` names the name
/// of its partner in `reference`, the ports of the reference. The side keeps
/// the own name of the port for the miter. Each line names a port of each
/// side, and each port is in at most one line. A port of the subject in no
/// line with the name of a port of the reference in a line has no partner.
/// Returns the first fault.
pub fn rename(reference: &[Port], subject: &mut Side, ports: &[[String; 2]]) -> Option<String> {
    let mut seen: [BTreeSet<&str>; 2] = Default::default();
    for line in ports {
        for (side, name) in line.iter().enumerate() {
            let (which, list) = [("reference", reference), ("subject", &subject.ports)][side];
            if !list.iter().any(|port| port.0 == *name) {
                return Some(format!(
                    "the `port` line names `{name}`, no port of the {which}"
                ));
            }
            if !seen[side].insert(name) {
                return Some(format!(
                    "the port `{name}` of the {which} is in two `port` lines"
                ));
            }
        }
    }
    for port in &mut subject.ports {
        if let Some([partner, _]) = ports.iter().find(|line| line[1] == port.0) {
            subject.names.insert(partner.clone(), port.0.clone());
            port.0.clone_from(partner);
        } else if seen[0].contains(port.0.as_str()) {
            return Some(format!(
                "the port `{}` of the subject has no partner of its name, width, and direction",
                port.0
            ));
        }
    }
    None
}

/// A pin of a child stand-in: its name on each side, its width, and whether
/// it is an input pin. `late` marks an output that the proof of the child
/// compares only after the reset, and `reset` the reset pin of such a proof,
/// with whether it acts on 1 (the design, section 4.15). `only` marks a pin
/// of one side of a proof: the side, and the bound of the port in the proof
/// (section 4.16).
pub struct Pin {
    pub names: [String; 2],
    pub width: usize,
    pub input: bool,
    pub late: bool,
    pub reset: Option<bool>,
    pub only: Option<(usize, Bound)>,
}

/// The names of the two sides in a label.
const NAMES: [&str; 2] = ["reference", "subject"];

/// A child stand-in: the path of its instance on each side, and its pins.
pub struct Child<'a> {
    pub paths: [&'a str; 2],
    pub pins: Vec<Pin>,
}

/// The free value `pin_<k>_<j>` of each output pin `j` of the stand-in of
/// the line `k` of `children`, in `text`.
fn child_free(text: &mut String, children: &[Child]) {
    for (k, child) in children.iter().enumerate() {
        for (j, pin) in child.pins.iter().enumerate() {
            // An output pin of one side with no claim has a free value on its side only.
            let free = matches!(pin.only, None | Some((_, Bound::Free)));
            if !pin.input && free {
                let _ = writeln!(text, "  wire [{}:0] pin_{k}_{j} = $anyseq;", pin.width - 1);
            }
            // In cycle 0, the two sides of such a pin are independent.
            if pin.late {
                for side in ["r", "s"] {
                    let wire = format!("early_{k}_{side}_{j}");
                    let _ = writeln!(text, "  wire [{}:0] {wire} = $anyseq;", pin.width - 1);
                }
            }
        }
    }
}

/// The assertions in `text` that each input pin of the stand-ins `children`
/// is equal on the two sides, with their labels.
fn child_asserts(text: &mut String, children: &[Child]) -> Vec<(String, String)> {
    let mut labels = Vec::new();
    for (k, child) in children.iter().enumerate() {
        let paths = child.paths;
        for (j, pin) in child.pins.iter().enumerate().filter(|(_, p)| p.input) {
            match &pin.only {
                // The pin of the other net of a clock has no value in cycles,
                // and the reading checks its net (the design, section 4.16).
                Some((_, Bound::Clock(_))) => continue,
                Some((side, Bound::Tie(value))) => {
                    let wire = format!("pin_{k}_{}_{j}", ["r", "s"][*side]);
                    let _ = writeln!(
                        text,
                        "    tie_{k}_{j}: assert ({wire} == {});",
                        value.verilog()
                    );
                    let what = format!(
                        "the input `{}` of the {} child `{}`",
                        pin.names[*side], NAMES[*side], paths[*side]
                    );
                    labels.push((format!("tie_{k}_{j}"), what));
                    continue;
                }
                _ => {}
            }
            let _ = writeln!(
                text,
                "    child_{k}_{j}: assert (pin_{k}_r_{j} == pin_{k}_s_{j});"
            );
            let what = format!(
                "the input `{}` of the child `{}`/`{}`",
                pin.names[0], paths[0], paths[1]
            );
            labels.push((format!("child_{k}_{j}"), what));
            if let Some(high) = pin.reset {
                let level = u8::from(high);
                let _ = writeln!(
                    text,
                    "    if (cycle == 2'd0) reset_{k}_{j}: assert (pin_{k}_r_{j} == 1'b{level} && pin_{k}_s_{j} == 1'b{level});"
                );
                let what = format!(
                    "the reset pin `{}` of the child `{}`/`{}`",
                    pin.names[0], paths[0], paths[1]
                );
                labels.push((format!("reset_{k}_{j}"), what));
            }
        }
    }
    labels
}

/// The connections of the pins of the stand-ins `children` on the side
/// `side`, which declares the wire of each input pin of a child in `text`.
/// An output pin of a child reads the free value `pin_<k>_<j>` of its line.
fn child_pins(text: &mut String, children: &[Child], side: usize) -> Vec<String> {
    let mut pins = Vec::new();
    for (k, child) in children.iter().enumerate() {
        for (j, pin) in child.pins.iter().enumerate() {
            let only = pin.only.as_ref();
            if only.is_some_and(|(at, _)| *at != side) {
                continue;
            }
            let name = escaped(&format!("{}.{}", child.paths[side], pin.names[side]));
            if let Some((_, Bound::Constant(value))) = only {
                pins.push(format!(".{name}({})", value.verilog()));
            } else if pin.input {
                let wire = format!("pin_{k}_{}_{j}", ["r", "s"][side]);
                let _ = writeln!(text, "  wire [{}:0] {wire};", pin.width - 1);
                pins.push(format!(".{name}({wire})"));
            } else if pin.late {
                let early = format!("early_{k}_{}_{j}", ["r", "s"][side]);
                pins.push(format!(".{name}(cycle == 2'd0 ? {early} : pin_{k}_{j})"));
            } else {
                pins.push(format!(".{name}(pin_{k}_{j})"));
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
/// `cycle` counts the rising edges of the first clock up to 2. A pair with
/// no clock has one step in each cycle, so its counter counts the steps.
fn head(clocks: usize, widths: &[usize]) -> String {
    let mut text = format!("module {TOP}(\n");
    for index in 0..clocks.max(1) {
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

/// The name `name` of a value of `width` bits, or its bits from `high` down
/// to `low` where they are not all of its bits.
fn slice(name: &str, high: usize, low: usize, width: usize) -> String {
    if high + 1 == width && low == 0 {
        name.to_owned()
    } else {
        format!("{name}[{high}:{low}]")
    }
}

/// The concatenation of the values `terms`, the first in the high bits.
fn concatenation(terms: &[String]) -> String {
    match terms {
        [one] => one.clone(),
        _ => format!("{{{}}}", terms.join(", ")),
    }
}

/// The source of a bit of a register of a `shared` line: the index of the
/// line and the bit of its free value `shared_<line>`.
type Source = (usize, usize);

/// The value that the readers of the register `own` of `width` bits read.
/// `sources` gives the source of each bit that a `shared` line names, and
/// `widths` the width of each `shared` line. Each other bit is the bit of
/// `own`. A run of bits from one value is one term.
fn view(
    own: &str,
    width: usize,
    sources: &[Option<Source>],
    widths: &BTreeMap<usize, usize>,
) -> String {
    // Each run: the value, the width of the value, and its bits from high to low.
    let mut runs: Vec<(String, usize, usize, usize)> = Vec::new();
    for bit in (0..width).rev() {
        let (name, full, at) = match sources.get(bit).copied().flatten() {
            Some((line, at)) => (format!("shared_{line}"), widths[&line], at),
            None => (own.to_owned(), width, bit),
        };
        match runs.last_mut() {
            Some(run) if run.0 == name && run.3 == at + 1 => run.3 = at,
            _ => runs.push((name, full, at, at)),
        }
    }
    let terms: Vec<String> = runs
        .iter()
        .map(|(n, full, h, l)| slice(n, *h, *l, *full))
        .collect();
    concatenation(&terms)
}

/// The wires of each register of `found`, the side `side`, in `text`, and
/// their cuts. Each reader of a register reads `view`: `own`, with each bit
/// of a `shared` line from the free value of its line, as `shared` and
/// `widths` give it ([`view`]). A register with an asynchronous reset gets
/// the wire `reset`, which the cut connects to that reset.
fn side_cuts(
    text: &mut String,
    found: &Side,
    side: usize,
    shared: &BTreeMap<usize, Vec<Option<Source>>>,
    widths: &BTreeMap<usize, usize>,
) -> Vec<Cut> {
    let mut cuts = Vec::new();
    for (i, register) in found.registers.iter().enumerate() {
        let (own, view_wire) = (wire("own", side, i), wire("view", side, i));
        let span = format!("[{}:0]", register.width - 1);
        let _ = writeln!(text, "  (* keep *) wire {span} {own};");
        let sources = shared.get(&i).map_or(&[][..], Vec::as_slice);
        let source = view(&own, register.width, sources, widths);
        let _ = writeln!(text, "  wire {span} {view_wire} = {source};");
        let reset = register.asynchronous.map(|_| wire("reset", side, i));
        if let Some(reset) = &reset {
            let _ = writeln!(text, "  (* keep *) wire {reset};");
        }
        let instance = SIDES[side].1;
        cuts.push((
            format!("{instance}.{}", register.name),
            own,
            view_wire,
            reset,
        ));
    }
    cuts
}

/// The segments of the bits `reference` and `subject` of one line, from the
/// high bits: in each segment, a part of one register of each side, and the
/// two parts have one width.
fn segments(reference: &[Bits], subject: &[Bits]) -> Vec<[Bits; 2]> {
    let mut lists = [reference.iter().copied(), subject.iter().copied()];
    let mut heads = [lists[0].next(), lists[1].next()];
    let mut found = Vec::new();
    while let [Some(r), Some(s)] = heads {
        let count = (r.1 - r.2 + 1).min(s.1 - s.2 + 1);
        let [r, s] = [r, s].map(|(at, high, _)| (at, high, high + 1 - count));
        found.push([r, s]);
        for (side, head) in heads.iter_mut().enumerate() {
            let (at, high, low) = head.unwrap_or_default();
            *head = if high + 1 - count == low {
                lists[side].next()
            } else {
                Some((at, high - count, low))
            };
        }
    }
    found
}

/// The source of each bit of the registers of each side.
type Sources = [BTreeMap<usize, Vec<Option<Source>>>; 2];

/// Declares in `text` the free value of each `shared` line of `pairs`, whose
/// bits on the two sides `sides` are `bits`. Returns the source of each bit
/// of a register that such a line names, by the register of each side, and
/// the width of each value. The name of a value is the index of its line, so
/// two lines never share one.
fn shared_values(
    text: &mut String,
    sides: [&Side; 2],
    pairs: &[Pair],
    bits: &[Option<[Vec<Bits>; 2]>],
) -> (Sources, BTreeMap<usize, usize>) {
    let mut shared: Sources = Default::default();
    let mut widths = BTreeMap::new();
    for (i, (pair, bits)) in pairs.iter().zip(bits).enumerate() {
        let (Kind::Shared, Some(bits)) = (pair.kind, bits) else {
            continue;
        };
        let width = map::width(&bits[0]);
        let _ = writeln!(text, "  wire [{}:0] shared_{i} = $anyseq;", width - 1);
        widths.insert(i, width);
        for (side, bits) in bits.iter().enumerate() {
            let mut at = width;
            for &(register, high, low) in bits {
                let size = sides[side].registers[register].width;
                let sources = shared[side]
                    .entry(register)
                    .or_insert_with(|| vec![None; size]);
                for bit in (low..=high).rev() {
                    at -= 1;
                    sources[bit] = Some((i, at));
                }
            }
        }
    }
    (shared, widths)
}

/// The bits `bits` of the wire `<prefix>_<side>_<register>` of the side
/// `side` of `sides`.
fn part(sides: [&Side; 2], prefix: &str, side: usize, (at, high, low): Bits) -> String {
    let width = sides[side].registers[at].width;
    slice(&wire(prefix, side, at), high, low, width)
}

/// The concatenation of the bits `bits` of the wires `<prefix>_<side>_*`.
fn expression(sides: [&Side; 2], prefix: &str, side: usize, bits: &[Bits]) -> String {
    let terms: Vec<String> = bits.iter().map(|b| part(sides, prefix, side, *b)).collect();
    concatenation(&terms)
}

/// The assertions in `text` of each `invariant` and `shared` line of
/// `pairs`, whose bits on the two sides `sides` are `bits`, with their
/// labels.
fn line_asserts(
    text: &mut String,
    sides: [&Side; 2],
    pairs: &[Pair],
    bits: &[Option<[Vec<Bits>; 2]>],
) -> Vec<(String, String)> {
    let mut labels = Vec::new();
    for (i, (pair, bits)) in pairs.iter().zip(bits).enumerate() {
        let (r, s) = (pair.reference.as_str(), pair.subject.as_str());
        let Some([rb, sb]) = bits else {
            continue;
        };
        let compare = |prefix| {
            (
                expression(sides, prefix, 0, rb),
                expression(sides, prefix, 1, sb),
            )
        };
        match pair.kind {
            Kind::Invariant => {
                let (r_view, s_view) = compare("view");
                let _ = writeln!(text, "    inv_{i}: assert ({r_view} == {s_view});");
                labels.push((format!("inv_{i}"), format!("the pair `{r}`/`{s}`")));
            }
            // The registers themselves, not their views: in cycle `t + 1` each
            // holds its next value of cycle `t`.
            Kind::Shared => {
                let (r_own, s_own) = compare("own");
                let _ = writeln!(text, "    next_{i}: assert ({r_own} == {s_own});");
                labels.push((format!("next_{i}"), format!("the shared pair `{r}`/`{s}`")));
            }
            Kind::PowerOn | Kind::Child => {}
        }
    }
    labels
}

/// The connections of the ports of one side `solos` of the side `side` with
/// the clocks `clocks`, and the assertion of each constant in `checks`, with
/// its label (the design, section 4.16). A free output stays open.
fn solo_pins(
    text: &mut String,
    checks: &mut String,
    solos: &[Lone],
    side: usize,
    clocks: &[&str],
) -> (Vec<String>, Vec<(String, String)>) {
    let mut pins = Vec::new();
    let mut labels = Vec::new();
    for (j, solo) in solos.iter().enumerate() {
        let name = escaped(&solo.name);
        match &solo.bound {
            Bound::Tie(value) => pins.push(format!(".{name}({})", value.verilog())),
            Bound::Clock(of) => {
                let index = clocks.iter().position(|c| c == of).unwrap_or_default();
                pins.push(format!(".{name}({})", clock(index)));
            }
            Bound::Free => {}
            Bound::Constant(value) => {
                let wire = wire("solo", side, j);
                let _ = writeln!(text, "  wire [{}:0] {wire};", solo.width - 1);
                pins.push(format!(".{name}({wire})"));
                let label = format!("const_{}_{j}", ["r", "s"][side]);
                let _ = writeln!(
                    checks,
                    "    {label}: assert ({wire} == {});",
                    value.verilog()
                );
                let what = format!("the output `{}` of the {}", solo.name, NAMES[side]);
                labels.push((label, what));
            }
        }
    }
    (pins, labels)
}

/// The miter of the two sides with the pairs `pairs` and the stand-ins
/// `children`. `controls` names the clocks and the reset of each side, and
/// whether the reset acts on 0. The two sides have one number of clocks.
/// `solos` holds the ports of one side of each side, which the ports of the
/// sides do not hold. With `steps`, the engine counts steps (the design,
/// section 4.10). The ports, the pairs, and the stand-ins must have no
/// fault, and the ports of a side hold no pin of a stand-in.
pub fn miter(
    sides: [&Side; 2],
    controls: [Controls; 2],
    solos: [&[Lone]; 2],
    pairs: &[Pair],
    children: &[Child],
    after_reset: &[String],
    steps: bool,
) -> Miter {
    let range = |width: usize| format!("[{}:0]", width - 1);
    let inputs = || sides[0].ports.iter().filter(|p| p.2).enumerate();
    let outputs = || sides[0].ports.iter().filter(|p| !p.2).enumerate();
    let widths: Vec<usize> = inputs().map(|(_, port)| port.1).collect();
    let mut text = head(controls[0].0.len(), &widths);
    let mut cuts = Vec::new();
    let registers = sides.map(map::index);
    // The bits of each line of registers on each side, or `None` for a `child` line.
    let bits: Vec<Option<[Vec<Bits>; 2]>> = pairs
        .iter()
        .map(|pair| {
            let found = [0, 1].map(|i| map::resolve(&pair.parts[i], sides[i], &registers[i], ""));
            match found {
                [Ok(r), Ok(s)] if pair.kind != Kind::Child => Some([r, s]),
                _ => None,
            }
        })
        .collect();
    child_free(&mut text, children);
    let (shared, lengths) = shared_values(&mut text, sides, pairs, &bits);
    let mut checks = String::new();
    let mut solo_labels = Vec::new();
    for (side, (module, instance)) in SIDES.iter().enumerate() {
        let (clocks, reset, low) = controls[side];
        let level = if low { "~reset" } else { "reset" };
        let mut pins: Vec<String> = clocks
            .iter()
            .enumerate()
            .map(|(i, name)| format!(".{}({})", escaped(name), clock(i)))
            .collect();
        pins.extend(reset.map(|reset| format!(".{}({level})", escaped(reset))));
        // The name of a port of the reference on this side.
        let port = |name: &String| escaped(sides[side].names.get(name).unwrap_or(name));
        pins.extend(inputs().map(|(i, p)| format!(".{}(in_{i})", port(&p.0))));
        for (i, (name, width, _)) in outputs() {
            let out = wire("out", side, i);
            let _ = writeln!(text, "  wire {} {out};", range(*width));
            pins.push(format!(".{}({out})", port(name)));
        }
        pins.extend(child_pins(&mut text, children, side));
        let (more, labels) = solo_pins(&mut text, &mut checks, solos[side], side, clocks);
        pins.extend(more);
        solo_labels.extend(labels);
        let _ = writeln!(text, "  {module} {instance} ({});", pins.join(", "));
        cuts.extend(side_cuts(
            &mut text,
            sides[side],
            side,
            &shared[side],
            &lengths,
        ));
    }
    let mut labels = Vec::new();
    text.push_str("  always @* begin\n    if (cycle == 2'd0) begin\n      assume (reset);\n");
    // In steps, `cycle` counts the rising edges of the first clock, so the
    // reset is 1 in each step before its first edge. Another clock can rise
    // in those steps, so the lines pair the power-on values in step 0.
    if steps {
        text.push_str("    end\n    if ($initstate) begin\n");
    }
    // Each segment of a line pairs a part of one register of each side, so
    // an active asynchronous reset of either register releases it.
    for [r, s] in bits.iter().flatten().flat_map(|[r, s]| segments(r, s)) {
        let held = [active(sides[0], 0, r.0), active(sides[1], 1, s.0)];
        let mut held: Vec<String> = held.into_iter().flatten().collect();
        held.push(format!(
            "{} == {}",
            part(sides, "own", 0, r),
            part(sides, "own", 1, s)
        ));
        let _ = writeln!(text, "      assume ({});", held.join(" || "));
    }
    text.push_str("    end\n");
    for (i, (name, _, _)) in outputs() {
        // The window is the steps with the reset at 1 by the assumption above.
        let after = if after_reset.contains(name) {
            "if (cycle != 2'd0) "
        } else {
            ""
        };
        let _ = writeln!(text, "    {after}out_{i}: assert (out_r_{i} == out_s_{i});");
        labels.push((format!("out_{i}"), format!("the output `{name}`")));
    }
    text.push_str(&checks);
    labels.extend(solo_labels);
    labels.extend(line_asserts(&mut text, sides, pairs, &bits));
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
    use super::super::map::parse;
    use super::super::rtlil::Register;
    use super::*;

    fn side(registers: &[(&str, usize)]) -> Side {
        let register = |(name, width): &(&str, usize)| Register {
            name: (*name).to_owned(),
            width: *width,
            offset: Some(0),
            asynchronous: None,
        };
        let ports = vec![("d".to_owned(), 2, true), ("q".to_owned(), 2, false)];
        Side {
            ports,
            registers: registers.iter().map(register).collect(),
            clocked: Vec::new(),
            names: BTreeMap::new(),
        }
    }

    #[test]
    fn the_miter_states_the_obligation() {
        let reference = side(&[("st", 2), ("mix", 2), ("free", 1), ("sh", 2)]);
        let subject = side(&[("u.st", 2), ("mix", 2), ("sh", 2)]);
        let pair = Pair::new;
        let pairs = [
            pair(Kind::PowerOn, "st", "u.st"),
            pair(Kind::Invariant, "mix", "mix"),
            pair(Kind::Shared, "sh", "sh"),
        ];
        let controls = [
            (&["clk"][..], Some("rst"), false),
            (&["c$0clk"][..], Some("c$0rst"), false),
        ];
        let miter = miter(
            [&reference, &subject],
            controls,
            [&[], &[]],
            &pairs,
            &[],
            &[],
            false,
        );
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
        let pin = |name: &str, width, input| Pin {
            names: [name.to_owned(), name.to_owned()],
            width,
            input,
            late: false,
            reset: None,
            only: None,
        };
        let children = [Child {
            paths: ["u", "m.v"],
            pins: vec![pin("i", 2, true), pin("o", 3, false)],
        }];
        let miter = miter(
            [&side, &side],
            [(&["clock"][..], None, false); 2],
            [&[], &[]],
            &[],
            &children,
            &[],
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
    fn a_child_with_a_proof_pairs_its_pins_by_name_and_has_a_window() {
        let side = side(&[]);
        let pin = |names: [&str; 2], input, late, reset| Pin {
            names: names.map(str::to_owned),
            width: 1,
            input,
            late,
            reset,
            only: None,
        };
        let children = [Child {
            paths: ["u", "v"],
            pins: vec![
                pin(["rst", "r$0rst"], true, false, Some(true)),
                pin(["o", "out"], false, true, None),
            ],
        }];
        let mut subject = side.clone();
        subject.ports[0].0 = "e".to_owned();
        let line = ["d".to_owned(), "e".to_owned()];
        assert_eq!(rename(&side.ports, &mut subject, &[line]), None);
        let controls = [(&[][..], None, false); 2];
        let miter = miter(
            [&side, &subject],
            controls,
            [&[], &[]],
            &[],
            &children,
            &[],
            false,
        );
        for line in [
            "module sec_miter(\n  input clock,\n  input reset,\n",
            "  wire [0:0] early_0_s_1 = $anyseq;\n",
            "  sec_reference R (.\\d (in_0), .\\q (out_r_0), .\\u.rst (pin_0_r_0), .\\u.o (cycle == 2'd0 ? early_0_r_1 : pin_0_1));\n",
            "  sec_subject S (.\\e (in_0), .\\q (out_s_0), .\\v.r$0rst (pin_0_s_0), .\\v.out (cycle == 2'd0 ? early_0_s_1 : pin_0_1));\n",
            "    if (cycle == 2'd0) reset_0_0: assert (pin_0_r_0 == 1'b1 && pin_0_s_0 == 1'b1);\n",
        ] {
            assert!(miter.verilog.contains(line), "{line}\n{}", miter.verilog);
        }
        let label = (
            "reset_0_0".to_owned(),
            "the reset pin `rst` of the child `u`/`v`".to_owned(),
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
        let text = miter([&side, &side], controls, [&[], &[]], &[], &[], &[], false).verilog;
        assert!(text.contains("sec_reference R (.\\clock (clock), .\\rst_n (~reset), "));
        assert!(text.contains("sec_subject S (.\\clock (clock), .\\rst (reset), "));
        // A side with no reset has no reset pin.
        let text = miter(
            [&side, &side],
            [(&["clock"][..], None, false); 2],
            [&[], &[]],
            &[],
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
        let pairs = [Pair::new(Kind::Shared, "b", "b")];
        let controls = [
            (&["clock", "clock_b"][..], Some("reset"), false),
            (&["c$0clk", "b$0clk"][..], Some("reset"), false),
        ];
        let text = miter([&side, &side], controls, [&[], &[]], &pairs, &[], &[], true).verilog;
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
        let pair = |r, s| Pair::new(Kind::PowerOn, r, s);
        let pairs = [pair("a", "a"), pair("b", "b")];
        let controls = [(&["clock"][..], Some("reset"), false); 2];
        let miter = miter(
            [&reference, &subject],
            controls,
            [&[], &[]],
            &pairs,
            &[],
            &[],
            true,
        );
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
        // A `port` line pairs `q` with `p`.
        let line = |r: &str, s: &str| [r.to_owned(), s.to_owned()];
        let renamed = |ports: &[(&str, usize, bool)], lines: &[[String; 2]]| {
            let mut subject = side(&[]);
            subject.ports = ports
                .iter()
                .map(|(n, w, i)| ((*n).to_owned(), *w, *i))
                .collect();
            let fault = rename(&reference.ports, &mut subject, lines);
            (fault, subject)
        };
        let (fault, subject) = renamed(&[("d", 2, true), ("p", 2, false)], &[line("q", "p")]);
        assert_eq!(fault, None);
        assert_eq!(port_fault(&reference.ports, &subject.ports), None);
        assert_eq!(
            subject.names,
            BTreeMap::from([("q".to_owned(), "p".to_owned())])
        );
        for (ports, lines, fault) in [
            (
                &[("q", 2, false), ("p", 2, false)][..],
                vec![line("q", "p")],
                "the port `q` of the subject has no partner of its name, width, and direction",
            ),
            (
                &[("p", 2, false)][..],
                vec![line("q", "z")],
                "the `port` line names `z`, no port of the subject",
            ),
            (
                &[("p", 2, false)][..],
                vec![line("q", "p"), line("d", "p")],
                "the port `p` of the subject is in two `port` lines",
            ),
        ] {
            assert_eq!(renamed(ports, &lines).0.as_deref(), Some(fault));
        }
    }

    #[test]
    fn a_line_pairs_parts_of_registers() {
        let mut reference = side(&[("a", 4), ("b", 2)]);
        reference.registers[1].asynchronous = Some(true);
        let subject = side(&[("x", 2), ("y", 4)]);
        let pairs = parse("shared a[3:2] x\ninvariant {a[1:0], b} y\n")
            .unwrap()
            .pairs;
        let controls = [(&["clock"][..], Some("reset"), false); 2];
        let miter = miter(
            [&reference, &subject],
            controls,
            [&[], &[]],
            &pairs,
            &[],
            &[],
            true,
        );
        for line in [
            "  wire [1:0] shared_0 = $anyseq;",
            // The bits that no `shared` line names stay the bits of the register.
            "  wire [3:0] view_r_0 = {shared_0, own_r_0[1:0]};",
            "  wire [1:0] view_r_1 = own_r_1;",
            "  wire [1:0] view_s_0 = shared_0;",
            // One assumption for each part of one register on each side.
            "      assume (own_r_0[3:2] == own_s_0);",
            "      assume (own_r_0[1:0] == own_s_1[3:2]);",
            "      assume (reset_r_1 || own_r_1 == own_s_1[1:0]);",
            "    next_0: assert (own_r_0[3:2] == own_s_0);",
            "    inv_1: assert ({view_r_0[1:0], view_r_1} == view_s_1);",
        ] {
            assert!(
                miter.verilog.contains(&format!("{line}\n")),
                "{line}\n{}",
                miter.verilog
            );
        }
        let labels = [
            ("next_0", "the shared pair `a[3:2]`/`x`"),
            ("inv_1", "the pair `{a[1:0], b}`/`y`"),
        ];
        let labels = labels.map(|(l, w)| (l.to_owned(), w.to_owned()));
        assert_eq!(miter.labels[1..], labels);
    }

    #[test]
    fn a_view_takes_each_bit_from_its_source() {
        let widths = BTreeMap::from([(2, 3), (5, 2)]);
        let sources = [Some((2, 0)), None, Some((5, 1)), Some((5, 0)), Some((2, 2))];
        assert_eq!(
            view("own", 5, &sources, &widths),
            "{shared_2[2:2], shared_5[0:0], shared_5[1:1], own[1:1], shared_2[0:0]}"
        );
        assert_eq!(view("own", 3, &[], &widths), "own");
        let swapped = [Some((5, 1)), Some((5, 0))];
        assert_eq!(
            view("own", 2, &swapped, &widths),
            "{shared_5[0:0], shared_5[1:1]}"
        );
        assert_eq!(
            segments(&[(0, 3, 0)], &[(1, 1, 0), (2, 5, 4)]),
            [[(0, 3, 2), (1, 1, 0)], [(0, 1, 0), (2, 5, 4)]]
        );
    }

    #[test]
    fn an_output_after_the_reset_has_no_assertion_in_cycle_0() {
        let side = side(&[]);
        let controls = [(&["clock"][..], Some("reset"), false); 2];
        let late = ["q".to_owned()];
        let text = miter([&side, &side], controls, [&[], &[]], &[], &[], &late, false).verilog;
        let line = "    if (cycle != 2'd0) out_0: assert (out_r_0 == out_s_0);\n";
        assert!(text.contains(line), "{text}");
        let text = miter([&side, &side], controls, [&[], &[]], &[], &[], &[], false).verilog;
        assert!(
            text.contains("    out_0: assert (out_r_0 == out_s_0);\n"),
            "{text}"
        );
    }

    #[test]
    fn a_port_of_one_side_has_its_tie_its_clock_or_its_constant() {
        use super::super::pins::value;
        let side = side(&[]);
        let solo = |name: &str, width, input, bound| Lone {
            name: name.to_owned(),
            width,
            input,
            bound,
        };
        let subject = [
            solo("a", 2, true, Bound::Tie(value("2", 2).unwrap())),
            solo("g", 1, true, Bound::Clock("c$0clk".to_owned())),
            solo("o", 3, false, Bound::Free),
            solo("k", 1, false, Bound::Constant(value("1", 1).unwrap())),
        ];
        let controls = [
            (&["clock"][..], None, false),
            (&["c$0clk"][..], None, false),
        ];
        let miter = miter(
            [&side, &side],
            controls,
            [&[], &subject],
            &[],
            &[],
            &[],
            false,
        );
        for line in [
            "  wire [0:0] solo_s_3;\n",
            "  sec_subject S (.\\c$0clk (clock), .\\d (in_0), .\\q (out_s_0), .\\a (2'b10), .\\g (clock), .\\k (solo_s_3));\n",
            "    const_s_3: assert (solo_s_3 == 1'b1);\n",
        ] {
            assert!(miter.verilog.contains(line), "{line}\n{}", miter.verilog);
        }
        assert!(!miter.verilog.contains("\\o "), "{}", miter.verilog);
        let label = (
            "const_s_3".to_owned(),
            "the output `k` of the subject".to_owned(),
        );
        assert_eq!(miter.labels[1], label);
    }

    #[test]
    fn a_pin_of_one_side_of_a_proof_has_its_tie_or_its_own_free_value() {
        use super::super::pins::value;
        let side = side(&[]);
        let pin = |name: &str, input, only| Pin {
            names: [name.to_owned(), name.to_owned()],
            width: 1,
            input,
            late: false,
            reset: None,
            only,
        };
        let children = [Child {
            paths: ["u", "v"],
            pins: vec![
                pin("t", true, Some((1, Bound::Tie(value("1", 1).unwrap())))),
                pin("g", true, Some((0, Bound::Clock("clk".to_owned())))),
                pin("f", false, Some((1, Bound::Free))),
                pin(
                    "k",
                    false,
                    Some((1, Bound::Constant(value("0", 1).unwrap()))),
                ),
            ],
        }];
        let controls = [(&["clock"][..], None, false); 2];
        let miter = miter(
            [&side, &side],
            controls,
            [&[], &[]],
            &[],
            &children,
            &[],
            false,
        );
        for line in [
            "  wire [0:0] pin_0_2 = $anyseq;\n",
            "  sec_reference R (.\\clock (clock), .\\d (in_0), .\\q (out_r_0), .\\u.g (pin_0_r_1));\n",
            "  sec_subject S (.\\clock (clock), .\\d (in_0), .\\q (out_s_0), .\\v.t (pin_0_s_0), .\\v.f (pin_0_2), .\\v.k (1'b0));\n",
            "    tie_0_0: assert (pin_0_s_0 == 1'b1);\n",
        ] {
            assert!(miter.verilog.contains(line), "{line}\n{}", miter.verilog);
        }
        assert!(!miter.verilog.contains("child_0_"), "{}", miter.verilog);
        let label = (
            "tie_0_0".to_owned(),
            "the input `t` of the subject child `v`".to_owned(),
        );
        assert_eq!(miter.labels.last(), Some(&label));
    }
}
