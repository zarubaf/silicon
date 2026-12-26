// SPDX-License-Identifier: Apache-2.0
//! The ports of one side of a pair (the design of the Chipyard equivalence,
//! section 4.16). A port whose name the other side does not have, after the
//! `port` lines, is a port of one side. Each such input needs a `tie` line, which gives it a
//! constant, or a `same-clock` line, which puts it on the net of a clock of
//! its side. The miter does not compare such an output. A `constant` line
//! claims a value of it, and the miter asserts that value in each step.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use sha2::{Digest as _, Sha256};

use super::map::{Lone as Kind, LoneLine};
use super::rtlil::{Port, Side};

/// A constant of a port: the text of its map line, and its bits, the high
/// bit first, one for each bit of the port.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Value {
    pub text: String,
    bits: String,
}

impl Value {
    /// The constant as a Verilog literal of the width of its port.
    pub fn verilog(&self) -> String {
        format!("{}'b{}", self.bits.len(), self.bits)
    }

    /// The hexadecimal digits that `%h` of Verilog prints for the constant.
    pub fn hex(&self) -> String {
        let pad = (4 - self.bits.len() % 4) % 4;
        let bits = format!("{}{}", "0".repeat(pad), self.bits);
        let digit = |chunk: &[u8]| {
            let value = chunk.iter().fold(0, |v, b| v * 2 + u32::from(*b == b'1'));
            char::from_digit(value, 16).unwrap_or('0')
        };
        bits.as_bytes().chunks(4).map(digit).collect()
    }
}

/// The constant of the text `text` for a port of `width` bits: a number in
/// decimal, in hexadecimal after `0x`, or in binary after `0b`. A text of
/// another form and a number that does not fit the width are faults.
pub fn value(text: &str, width: usize) -> Result<Value, String> {
    let (digits, radix) = match text.get(..2) {
        Some("0x") => (&text[2..], 16),
        Some("0b") => (&text[2..], 2),
        _ => (text, 10),
    };
    if digits.is_empty() || !digits.chars().all(|c| c.is_digit(radix)) {
        return Err(format!("`{text}` is no constant"));
    }
    // A decimal number has at most 128 bits, and a number of another radix
    // has any width.
    let bits: String = match radix {
        10 => match digits.parse::<u128>() {
            Ok(number) => format!("{number:b}"),
            Err(_) => return Err(format!("`{text}` does not fit 128 bits")),
        },
        _ => digits
            .chars()
            .filter_map(|c| c.to_digit(radix))
            .fold(String::new(), |mut bits, d| {
                let width = if radix == 16 { 4 } else { 1 };
                let _ = write!(bits, "{d:0width$b}");
                bits
            }),
    };
    let bits = bits.trim_start_matches('0');
    if bits.len() > width {
        return Err(format!("`{text}` does not fit {width} bits"));
    }
    Ok(Value {
        text: text.to_owned(),
        bits: format!("{}{bits}", "0".repeat(width - bits.len())),
    })
}

/// What the miter does with a port of one side.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Bound {
    /// An input that the miter drives with a constant.
    Tie(Value),
    /// An input on the net of the clock of this name of its side.
    Clock(String),
    /// An output with no claim. Nothing compares it.
    Free,
    /// An output with the claim of a constant, which the miter asserts.
    Constant(Value),
}

/// A port of one side: its name on its side, its width, whether it is an
/// input, and what the miter does with it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lone {
    pub name: String,
    pub width: usize,
    pub input: bool,
    pub bound: Bound,
}

/// The names of the two sides in a fault.
const SIDES: [&str; 2] = ["reference", "subject"];

/// The name of the kind `kind` in a map line.
fn word(kind: Kind) -> &'static str {
    match kind {
        Kind::Tie => "tie",
        Kind::SameClock => "same-clock",
        Kind::Constant => "constant",
    }
}

/// The inputs that the `same-clock` lines of `lines` name on the side
/// `side`. The reading of the side takes each of them as a clock, so the
/// clock checks of the design (sections 4.10 and 4.12) cover it.
pub fn clock_inputs(lines: &[LoneLine], side: usize) -> Vec<&str> {
    let named = lines
        .iter()
        .filter(|l| l.kind == Kind::SameClock && l.side == side);
    named.map(|l| l.port.as_str()).collect()
}

/// Takes the ports of one side out of the ports of `sides`, after the
/// renames of the `port` lines. Gives each its bound from `lines`. `clocks`
/// names the clocks of each side of the keys `clock` and `clocks`. Returns
/// the ports of one side of each side, and the faults of the lines (the
/// design, section 4.16).
pub fn one_side(
    sides: [&mut Side; 2],
    lines: &[LoneLine],
    clocks: [&[&str]; 2],
) -> ([Vec<Lone>; 2], Vec<String>) {
    let names: [BTreeSet<String>; 2] =
        [0, 1].map(|i| sides[i].ports.iter().map(|p| p.0.clone()).collect());
    let mut solos: [Vec<Lone>; 2] = Default::default();
    for (index, side) in sides.into_iter().enumerate() {
        let (solo, paired): (Vec<Port>, Vec<Port>) = std::mem::take(&mut side.ports)
            .into_iter()
            .partition(|port| !names[1 - index].contains(&port.0));
        side.ports = paired;
        solos[index] = solo
            .into_iter()
            .map(|(name, width, input)| Lone {
                name,
                width,
                input,
                bound: Bound::Free,
            })
            .collect();
    }
    let mut faults = Vec::new();
    let mut seen: [BTreeSet<&str>; 2] = Default::default();
    for line in lines {
        let (side, port, kind) = (line.side, line.port.as_str(), word(line.kind));
        let which = SIDES[side];
        if !seen[side].insert(port) {
            faults.push(format!(
                "`{port}` of the {which} is in two lines of one side"
            ));
            continue;
        }
        if line.kind == Kind::SameClock {
            let clock = line.value.as_str();
            if names[side].contains(port) {
                faults.push(format!(
                    "the `{kind}` line names `{port}`, a data port of the {which}"
                ));
            } else if names[1 - side].contains(port) {
                faults.push(format!(
                    "the `{kind}` line names `{port}`, and the {} has a port of this name",
                    SIDES[1 - side]
                ));
            } else if clocks[side].contains(&port) || !clocks[side].contains(&clock) {
                faults.push(format!(
                    "the `{kind}` line of `{port}` names `{clock}`, no other clock of the {which}"
                ));
            } else {
                solos[side].push(Lone {
                    name: port.to_owned(),
                    width: 1,
                    input: true,
                    bound: Bound::Clock(clock.to_owned()),
                });
            }
            continue;
        }
        let Some(solo) = solos[side].iter_mut().find(|l| l.name == port) else {
            let what = if names[side].contains(port) {
                "a port with a partner"
            } else {
                "no data port"
            };
            faults.push(format!(
                "the `{kind}` line names `{port}`, {what} of the {which}"
            ));
            continue;
        };
        let input = line.kind == Kind::Tie;
        if solo.input != input {
            let direction = if solo.input { "an input" } else { "an output" };
            faults.push(format!(
                "the `{kind}` line names `{port}`, {direction} of the {which}"
            ));
            continue;
        }
        match value(&line.value, solo.width) {
            Ok(value) if input => solo.bound = Bound::Tie(value),
            Ok(value) => solo.bound = Bound::Constant(value),
            Err(fault) => faults.push(format!("the `{kind}` line of `{port}`: {fault}")),
        }
    }
    for (side, solos) in solos.iter().enumerate() {
        for solo in solos.iter().filter(|l| l.input && l.bound == Bound::Free) {
            faults.push(format!(
                "the input `{}` of the {} has no partner, and no `tie` or `same-clock` line names it",
                solo.name, SIDES[side]
            ));
        }
    }
    (solos, faults)
}

/// The text of the ports of one side `solos` in a result line: each tie,
/// each input on the net of a clock, each constant, and the number of the
/// other outputs of one side on each side with a short digest of their
/// names. Empty where no side has a port of one side.
pub fn shown(solos: [&[Lone]; 2]) -> String {
    let mut text = String::new();
    for (head, kind) in [
        ("the ties", 0),
        ("one clock net", 1),
        ("the constant outputs", 2),
    ] {
        let mut found = Vec::new();
        for (side, solos) in solos.iter().enumerate() {
            for solo in *solos {
                let shown = match (&solo.bound, kind) {
                    (Bound::Tie(value), 0) | (Bound::Constant(value), 2) => {
                        format!("= {}", value.text)
                    }
                    (Bound::Clock(clock), 1) => format!("with `{clock}`"),
                    _ => continue,
                };
                found.push(format!("{} `{}` {shown}", SIDES[side], solo.name));
            }
        }
        if !found.is_empty() {
            let _ = write!(text, "; {head}: [{}]", found.join(", "));
        }
    }
    let free = solos.map(|l| l.iter().filter(|l| l.bound == Bound::Free).count());
    if free != [0, 0] {
        let _ = write!(
            text,
            "; the outputs of one side with no claim: {}/{} (`{}`)",
            free[0],
            free[1],
            digest(&record(solos))
        );
    }
    text
}

/// The record of the ports of one side `solos`: one line for each, with its
/// side, its name, its width, and its bound.
pub fn record(solos: [&[Lone]; 2]) -> String {
    let mut text = String::new();
    for (side, solos) in solos.iter().enumerate() {
        for solo in *solos {
            let _ = writeln!(text, "{side} {} {} {:?}", solo.name, solo.width, solo.bound);
        }
    }
    text
}

/// The first 8 hexadecimal digits of the SHA-256 digest of `text`.
pub fn digest(text: &str) -> String {
    let hash = Sha256::digest(text.as_bytes());
    hash[..4].iter().fold(String::new(), |mut text, b| {
        let _ = write!(text, "{b:02x}");
        text
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_value_is_a_number_that_fits_its_port() {
        let bits = |text: &str, width| value(text, width).map(|v| v.verilog());
        assert_eq!(bits("0", 3), Ok("3'b000".to_owned()));
        assert_eq!(bits("5", 3), Ok("3'b101".to_owned()));
        assert_eq!(bits("0x1f", 6), Ok("6'b011111".to_owned()));
        assert_eq!(bits("0b0011", 2), Ok("2'b11".to_owned()));
        assert_eq!(value("0x1f", 7).unwrap().hex(), "1f");
        assert_eq!(value("6", 3).unwrap().hex(), "6");
        assert_eq!(value("0", 9).unwrap().hex(), "000");
        for (text, fault) in [
            ("8", "`8` does not fit 3 bits"),
            ("x", "`x` is no constant"),
            ("0x", "`0x` is no constant"),
            ("0b12", "`0b12` is no constant"),
            ("-1", "`-1` is no constant"),
            ("in_a", "`in_a` is no constant"),
            (
                "340282366920938463463374607431768211456",
                "`340282366920938463463374607431768211456` does not fit 128 bits",
            ),
        ] {
            assert_eq!(value(text, 3), Err(fault.to_owned()), "{text}");
        }
    }

    /// A side with the ports `ports`.
    fn ports(ports: &[(&str, usize, bool)]) -> Side {
        Side {
            ports: ports
                .iter()
                .map(|(n, w, i)| ((*n).to_owned(), *w, *i))
                .collect(),
            registers: Vec::new(),
            clocked: Vec::new(),
            names: std::collections::BTreeMap::new(),
        }
    }

    #[test]
    fn a_port_of_one_side_needs_its_line_and_an_output_is_free() {
        let lines = super::super::map::parse(
            "tie subject a 1\nconstant subject o 0x3\nsame-clock reference g clock\n",
        )
        .unwrap()
        .solos;
        let mut reference = ports(&[("d", 2, true), ("q", 2, false)]);
        let mut subject = ports(&[
            ("d", 2, true),
            ("a", 1, true),
            ("q", 2, false),
            ("o", 2, false),
            ("p", 4, false),
        ]);
        let clocks: [&[&str]; 2] = [&["clock"], &["clock$0clk"]];
        let (solos, faults) = one_side([&mut reference, &mut subject], &lines, clocks);
        assert_eq!(faults, [""; 0]);
        assert_eq!(subject.ports, reference.ports);
        let bounds: Vec<(&str, &Bound)> = solos[1]
            .iter()
            .map(|l| (l.name.as_str(), &l.bound))
            .collect();
        assert_eq!(
            bounds,
            [
                ("a", &Bound::Tie(value("1", 1).unwrap())),
                ("o", &Bound::Constant(value("0x3", 2).unwrap())),
                ("p", &Bound::Free),
            ]
        );
        assert_eq!(solos[0][0].bound, Bound::Clock("clock".to_owned()));
        assert_eq!(
            shown([&solos[0], &solos[1]]),
            format!(
                "; the ties: [subject `a` = 1]; one clock net: [reference `g` with `clock`]; \
                 the constant outputs: [subject `o` = 0x3]; the outputs of one side with no claim: 0/1 (`{}`)",
                digest(&record([&solos[0], &solos[1]]))
            )
        );
        assert_eq!(shown([&[], &[]]), "");
    }

    #[test]
    fn a_wrong_line_of_one_side_is_a_fault() {
        let clocks: [&[&str]; 2] = [&["clock"], &["clock"]];
        let fault = |map: &str| {
            let lines = super::super::map::parse(map).unwrap().solos;
            let mut reference = ports(&[("d", 2, true), ("q", 2, false), ("r", 1, true)]);
            let mut subject = ports(&[("d", 2, true), ("q", 2, false), ("o", 1, false)]);
            one_side([&mut reference, &mut subject], &lines, clocks).1
        };
        let untied = "the input `r` of the reference has no partner, and no `tie` or `same-clock` line names it";
        assert_eq!(fault(""), [untied]);
        // Each case: the lines of the map, with `;` between two lines, and a fault.
        let cases = "tie reference d 0 | the `tie` line names `d`, a port with a partner of the reference
            tie subject r 0 | the `tie` line names `r`, no data port of the subject
            tie subject o 0 | the `tie` line names `o`, an output of the subject
            constant reference r 0 | the `constant` line names `r`, an input of the reference
            tie reference r d | the `tie` line of `r`: `d` is no constant
            tie reference r 2 | the `tie` line of `r`: `2` does not fit 1 bits
            same-clock reference q clock | the `same-clock` line names `q`, a data port of the reference
            same-clock subject r clock | the `same-clock` line names `r`, and the reference has a port of this name
            same-clock reference g c2 | the `same-clock` line of `g` names `c2`, no other clock of the reference
            same-clock reference clock clock | the `same-clock` line of `clock` names `clock`, no other clock of the reference
            tie reference r 0;tie reference r 1 | `r` of the reference is in two lines of one side";
        for case in cases.lines() {
            let (map, wanted) = case.trim().split_once(" | ").unwrap();
            let found = fault(&map.replace(';', "\n"));
            assert!(found.contains(&wanted.to_owned()), "{map}: {found:?}");
        }
        assert_eq!(fault("tie reference r 1\nconstant subject o 1"), [""; 0]);
    }
}
