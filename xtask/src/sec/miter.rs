// SPDX-License-Identifier: Apache-2.0
//! The miter of one unit: the proof obligation of the design of the Chipyard
//! equivalence, section 4.1, as one Verilog module for `sby`.
//!
//! - The start state of each register is free, and the two sides are
//!   independent in it. The module gives no register of a side a start value.
//! - Cycle 0 is the reset cycle. The only assumption is that the reset is 1
//!   in it.
//! - In cycle 1, each register bit with no reset reads as a fresh value in
//!   place of its update of cycle 0. A pair of the start relation gets one
//!   value for both sides, and each other register gets its own value. A bit
//!   with a reset keeps its real value, which is the reset value. Thus no
//!   value of cycle 0 reaches cycle 1, and the equal inputs of the two sides
//!   in cycle 0 lose no behavior.
//! - From cycle 1 on, the inputs are equal, and the reset is a free input.
//!   Each output must be equal on the two sides, and so must each pair of
//!   the kind `invariant`.
//! - A cover reaches cycle 2, so the assumption removes no trace.
//!
//! The fresh value is not an assumption. An assumption "the two registers
//! are equal in cycle 1" is wrong: for `r <= d` against `r <= ~d` with no
//! reset, no trace has equal values in cycle 1, each trace is removed, and
//! the proof passes. Here both registers read as one value in cycle 1, they
//! hold `d` and `~d` in cycle 2, and the output differs (`tests/sec/vacuous`).
//!
//! Each register of a side is cut in the flat netlist: its cell drives the
//! wire `own`, and the miter drives the readers of the register with `view`.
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

/// The miter of the two sides with the pairs `pairs`. `controls` names the
/// clock and the reset of each side, and whether the reset acts on 0. The
/// ports and the pairs must have no fault.
pub fn miter(
    sides: [&Side; 2],
    controls: [(&str, Option<&str>, bool); 2],
    pairs: &[Pair],
) -> Miter {
    let wire =
        |prefix: &str, side: usize, index: usize| format!("{prefix}_{}_{index}", ["r", "s"][side]);
    let range = |width: usize| format!("[{}:0]", width - 1);
    let inputs = || sides[0].ports.iter().filter(|p| p.2).enumerate();
    let outputs = || sides[0].ports.iter().filter(|p| !p.2).enumerate();
    let mut text = format!("module {TOP}(\n  input clock,\n  input reset");
    for (i, (_, width, _)) in inputs() {
        let _ = write!(text, ",\n  input {} in_{i}", range(*width));
    }
    text.push_str("\n);\n  reg [1:0] cycle = 2'd0;\n");
    text.push_str("  always @(posedge clock) if (!cycle[1]) cycle <= cycle + 2'd1;\n");
    text.push_str("  wire first = cycle == 2'd1;\n");
    let mut cuts = Vec::new();
    // The first start pair of each register, and the first register of each
    // name, on each side.
    let mut starts: [BTreeMap<&str, usize>; 2] = Default::default();
    for (at, pair) in pairs
        .iter()
        .enumerate()
        .filter(|(_, p)| p.kind == Kind::Start)
    {
        for (side, name) in [&pair.reference, &pair.subject].into_iter().enumerate() {
            starts[side].entry(name.as_str()).or_insert(at);
        }
    }
    let mut registers: [BTreeMap<&str, usize>; 2] = Default::default();
    for (side, found) in registers.iter_mut().enumerate() {
        for (at, register) in sides[side].registers.iter().enumerate() {
            found.entry(register.name.as_str()).or_insert(at);
        }
    }
    for (side, (module, instance)) in SIDES.iter().enumerate() {
        let (clock, reset, low) = controls[side];
        let level = if low { "~reset" } else { "reset" };
        let mut pins = vec![format!(".{}(clock)", escaped(clock))];
        pins.extend(reset.map(|reset| format!(".{}({level})", escaped(reset))));
        pins.extend(inputs().map(|(i, p)| format!(".{}(in_{i})", escaped(&p.0))));
        for (i, (name, width, _)) in outputs() {
            let out = wire("out", side, i);
            let _ = writeln!(text, "  wire {} {out};", range(*width));
            pins.push(format!(".{}({out})", escaped(name)));
        }
        let _ = writeln!(text, "  {module} {instance} ({});", pins.join(", "));
        for (i, register) in sides[side].registers.iter().enumerate() {
            let (own, view) = (wire("own", side, i), wire("view", side, i));
            let width = register.reset.len();
            let start = starts[side].get(register.name.as_str()).copied();
            let fresh = start.map_or_else(|| wire("fresh", side, i), |p| format!("start_{p}"));
            let mask = |keep: bool| {
                let bits = register
                    .reset
                    .iter()
                    .rev()
                    .map(|bit| if *bit == keep { '1' } else { '0' });
                format!("{width}'b{}", bits.collect::<String>())
            };
            let (kept, free, span) = (mask(true), mask(false), range(width));
            // The reference side declares the one value of a start pair.
            if register.reset.contains(&false) && (start.is_none() || side == 0) {
                let _ = writeln!(text, "  wire {span} {fresh} = $anyseq;");
            }
            let _ = writeln!(text, "  (* keep *) wire {span} {own};");
            // In cycle 1, a bit with no reset reads as the fresh value.
            let value = if register.reset.contains(&false) {
                format!("first ? ({own} & {kept}) | ({fresh} & {free}) : {own}")
            } else {
                own.clone()
            };
            let _ = writeln!(text, "  wire {span} {view} = {value};");
            cuts.push((format!("{instance}.{}", register.name), own, view));
        }
    }
    let mut labels = Vec::new();
    text.push_str("  always @* begin\n    if (cycle == 2'd0) assume (reset);\n");
    text.push_str("    if (cycle != 2'd0) begin\n");
    for (i, (name, _, _)) in outputs() {
        let _ = writeln!(text, "      out_{i}: assert (out_r_{i} == out_s_{i});");
        labels.push((format!("out_{i}"), format!("the output `{name}`")));
    }
    let index = |side: usize, name: &str| registers[side].get(name).copied();
    for (i, pair) in pairs.iter().enumerate() {
        let found = (index(0, &pair.reference), index(1, &pair.subject));
        if let (Kind::Invariant, (Some(r), Some(s))) = (pair.kind, found) {
            let _ = writeln!(text, "      inv_{i}: assert (view_r_{r} == view_s_{s});");
            let shown = format!("the pair `{}`/`{}`", pair.reference, pair.subject);
            labels.push((format!("inv_{i}"), shown));
        }
    }
    let _ = writeln!(
        text,
        "    end\n    {COVER}: cover (cycle == 2'd2);\n  end\nendmodule"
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

    fn side(registers: &[(&str, &[bool])]) -> Side {
        let register = |(name, reset): &(&str, &[bool])| Register {
            name: (*name).to_owned(),
            reset: reset.to_vec(),
            unset: !reset.contains(&true),
        };
        let ports = vec![("d".to_owned(), 2, true), ("q".to_owned(), 2, false)];
        Side {
            ports,
            registers: registers.iter().map(register).collect(),
        }
    }

    #[test]
    fn the_miter_states_the_obligation() {
        let reference = side(&[("st", &[false, false]), ("mix", &[true, false])]);
        let subject = side(&[("u.st", &[false, false]), ("mix", &[true, false])]);
        let pair = |kind, r: &str, s: &str| Pair {
            kind,
            reference: r.to_owned(),
            subject: s.to_owned(),
        };
        let pairs = [
            pair(Kind::Start, "st", "u.st"),
            pair(Kind::Invariant, "mix", "mix"),
        ];
        let controls = [
            ("clk", Some("rst"), false),
            ("c$0clk", Some("c$0rst"), false),
        ];
        let miter = miter([&reference, &subject], controls, &pairs);
        for line in [
            "  sec_subject S (.\\c$0clk (clock), .\\c$0rst (reset), .\\d (in_0), .\\q (out_s_0));",
            // One fresh value for the two registers of the start pair, in cycle 1 only.
            "  wire [1:0] start_0 = $anyseq;",
            "  wire [1:0] view_r_0 = first ? (own_r_0 & 2'b00) | (start_0 & 2'b11) : own_r_0;",
            "  wire [1:0] view_s_0 = first ? (own_s_0 & 2'b00) | (start_0 & 2'b11) : own_s_0;",
            // A register with no start pair gets its own value, in the bit with no reset.
            "  wire [1:0] view_r_1 = first ? (own_r_1 & 2'b01) | (fresh_r_1 & 2'b10) : own_r_1;",
            "  wire [1:0] view_s_1 = first ? (own_s_1 & 2'b01) | (fresh_s_1 & 2'b10) : own_s_1;",
            "    if (cycle == 2'd0) assume (reset);",
            "      out_0: assert (out_r_0 == out_s_0);",
            "      inv_1: assert (view_r_1 == view_s_1);",
            "    reach: cover (cycle == 2'd2);",
        ] {
            assert!(
                miter.verilog.contains(&format!("{line}\n")),
                "{line}\n{}",
                miter.verilog
            );
        }
        // The only assumption is the reset of cycle 0.
        assert_eq!(miter.verilog.matches("assume").count(), 1);
        assert_eq!(miter.verilog.matches("start_0 = ").count(), 1);
        let cut = ("S.u.st", "own_s_0", "view_s_0");
        assert_eq!(
            miter.cuts[2],
            (cut.0.to_owned(), cut.1.to_owned(), cut.2.to_owned())
        );
        let labels = [
            ("out_0", "the output `q`"),
            ("inv_1", "the pair `mix`/`mix`"),
        ];
        assert_eq!(
            miter.labels,
            labels.map(|(l, w)| (l.to_owned(), w.to_owned()))
        );
    }

    #[test]
    fn a_reset_that_acts_on_0_gets_the_inverted_reset() {
        let side = side(&[]);
        let controls = [
            ("clock", Some("rst_n"), true),
            ("clock", Some("rst"), false),
        ];
        let text = miter([&side, &side], controls, &[]).verilog;
        assert!(text.contains("sec_reference R (.\\clock (clock), .\\rst_n (~reset), "));
        assert!(text.contains("sec_subject S (.\\clock (clock), .\\rst (reset), "));
        // A side with no reset has no reset pin.
        let text = miter([&side, &side], [("clock", None, false); 2], &[]).verilog;
        assert!(text.contains("sec_reference R (.\\clock (clock), .\\d (in_0), "));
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
