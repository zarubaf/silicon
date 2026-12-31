// SPDX-License-Identifier: Apache-2.0
//! The pairing of the ports of the two sides of a pair. A `port` line of the
//! map gives a port of the reference a partner of another name in the
//! subject, and each other port has the port of its name as its partner (the
//! design of the Chipyard equivalence, section 4.15).
//!
//! The ports of one side of a pair follow section 4.16. A port whose name the other side does not have, after the
//! `port` lines, is a port of one side. Each such input needs a `tie` line, which gives it a
//! constant, a `free` line, which gives it a free value in each cycle, or a
//! `same-clock` line, which puts it on the net of a clock of its side. A
//! `free` line claims more than a `tie` line: the proof holds for each value
//! of the input. Each such output needs a `drop` line, which leaves it out of
//! the claim, or a `constant` line, which claims its value. The miter asserts
//! that value in each step. An output with no line keeps the fault of a port
//! with no partner.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use sha2::{Digest as _, Sha256};

use super::SIDES;
use super::map::{Lone as Kind, LoneLine};
use super::rtlil::{Port, Side};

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

/// Takes the control inputs `names` out of `ports`: the clocks and the reset
/// of a side. Each must be an input of one bit, or the side has a fault.
pub fn take_controls(ports: &mut Vec<Port>, names: &[&str]) -> Result<(), String> {
    for control in names {
        let wanted = ((*control).to_owned(), 1, true);
        let Some(at) = ports.iter().position(|p| *p == wanted) else {
            return Err(format!("`{control}` is no input of one bit"));
        };
        ports.remove(at);
    }
    Ok(())
}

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
    /// An input that the miter drives with a free value in each cycle.
    Any,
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

/// The name of the kind `kind` in a map line.
fn word(kind: Kind) -> &'static str {
    match kind {
        Kind::Tie => "tie",
        Kind::Free => "free",
        Kind::SameClock => "same-clock",
        Kind::Constant => "constant",
        Kind::Drop => "drop",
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
    ports: [&mut Vec<Port>; 2],
    lines: &[LoneLine],
    clocks: [&[&str]; 2],
) -> ([Vec<Lone>; 2], Vec<String>) {
    let names: [BTreeSet<String>; 2] =
        [0, 1].map(|i| ports[i].iter().map(|p| p.0.clone()).collect());
    let mut solos: [Vec<Lone>; 2] = Default::default();
    let mut dropped: [BTreeSet<&str>; 2] = Default::default();
    let [reference, subject] = ports;
    for (index, side) in [&mut *reference, &mut *subject].into_iter().enumerate() {
        let (solo, paired): (Vec<Port>, Vec<Port>) = std::mem::take(side)
            .into_iter()
            .partition(|port| !names[1 - index].contains(&port.0));
        *side = paired;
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
        let input = matches!(line.kind, Kind::Tie | Kind::Free);
        if solo.input != input {
            let direction = if solo.input { "an input" } else { "an output" };
            faults.push(format!(
                "the `{kind}` line names `{port}`, {direction} of the {which}"
            ));
            continue;
        }
        if line.kind == Kind::Drop {
            dropped[side].insert(port);
            continue;
        }
        match value(&line.value, solo.width) {
            _ if line.kind == Kind::Free => solo.bound = Bound::Any,
            Ok(value) if input => solo.bound = Bound::Tie(value),
            Ok(value) => solo.bound = Bound::Constant(value),
            Err(fault) => faults.push(format!("the `{kind}` line of `{port}`: {fault}")),
        }
    }
    for (side, solos) in solos.iter().enumerate() {
        for solo in solos.iter().filter(|l| l.input && l.bound == Bound::Free) {
            faults.push(format!(
                "the input `{}` of the {} has no partner, and no `tie`, `free`, or `same-clock` line names it",
                solo.name, SIDES[side]
            ));
        }
    }
    for (side, ports) in [reference, subject].into_iter().enumerate() {
        keep_unnamed(&mut solos[side], ports, &dropped[side]);
    }
    (solos, faults)
}

/// Gives each output of `solos` with no line and outside `dropped` back to
/// `ports`, the ports of its side. Such an output stays a port with no
/// partner, so the pair keeps the fault of such a port: a renamed or a lost
/// output never leaves the claim in silence.
fn keep_unnamed(solos: &mut Vec<Lone>, ports: &mut Vec<Port>, dropped: &BTreeSet<&str>) {
    let (kept, unnamed): (Vec<Lone>, Vec<Lone>) = std::mem::take(solos)
        .into_iter()
        .partition(|l| l.input || l.bound != Bound::Free || dropped.contains(l.name.as_str()));
    *solos = kept;
    ports.extend(unnamed.into_iter().map(|l| (l.name, l.width, l.input)));
}

/// The text of the ports of one side `solos` in a result line: each tie,
/// each free input, each input on the net of a clock, each constant, and
/// each output that a `drop` line leaves out, by its side and its name.
/// Empty where no side has a port of one side.
pub fn shown(solos: [&[Lone]; 2]) -> String {
    let mut text = String::new();
    for (head, kind) in [
        ("the ties", 0),
        ("the free inputs", 4),
        ("one clock net", 1),
        ("the constant outputs", 2),
        ("the outputs left out", 3),
    ] {
        let mut found = Vec::new();
        for (side, solos) in solos.iter().enumerate() {
            for solo in *solos {
                let shown = match (&solo.bound, kind) {
                    (Bound::Tie(value), 0) | (Bound::Constant(value), 2) => {
                        format!(" = {}", value.text)
                    }
                    (Bound::Clock(clock), 1) => format!(" with `{clock}`"),
                    (Bound::Free, 3) | (Bound::Any, 4) => String::new(),
                    _ => continue,
                };
                found.push(format!("{} `{}`{shown}", SIDES[side], solo.name));
            }
        }
        if !found.is_empty() {
            let _ = write!(text, "; {head}: [{}]", found.join(", "));
        }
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
    use std::collections::BTreeMap;

    use super::*;

    /// A side with an input `d` and an output `q`, as the tests of the
    /// miter make it, with no register.
    fn side(_registers: &[(&str, usize)]) -> Side {
        ports(&[("d", 2, true), ("q", 2, false)])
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
            names: BTreeMap::new(),
        }
    }

    #[test]
    fn a_port_of_one_side_needs_its_line_and_an_output_is_free() {
        let lines = super::super::map::parse(
            "tie subject a 1\nconstant subject o 0x3\nsame-clock reference g clock\ndrop subject p\n",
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
        let (solos, faults) = one_side([&mut reference.ports, &mut subject.ports], &lines, clocks);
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
            "; the ties: [subject `a` = 1]; one clock net: [reference `g` with `clock`]; \
             the constant outputs: [subject `o` = 0x3]; the outputs left out: [subject `p`]"
        );
        assert_eq!(shown([&[], &[]]), "");
    }

    #[test]
    fn a_free_line_gives_an_input_of_one_side_a_free_value() {
        let clocks: [&[&str]; 2] = [&["clock"], &["clock"]];
        let run = |map: &str| {
            let lines = super::super::map::parse(map).unwrap().solos;
            let mut reference = ports(&[("d", 2, true), ("q", 2, false)]);
            let mut subject = ports(&[("d", 2, true), ("e", 3, true), ("q", 2, false)]);
            one_side([&mut reference.ports, &mut subject.ports], &lines, clocks)
        };
        let (solos, faults) = run("free subject e");
        assert_eq!(faults, [""; 0]);
        assert_eq!(solos[1][0].bound, Bound::Any);
        assert_eq!(
            shown([&solos[0], &solos[1]]),
            "; the free inputs: [subject `e`]"
        );
        let (solos, _) = run("tie subject e 5");
        assert_eq!(
            shown([&solos[0], &solos[1]]),
            "; the ties: [subject `e` = 5]"
        );
        for (map, wanted) in [
            (
                "free subject d",
                "the `free` line names `d`, a port with a partner of the subject",
            ),
            (
                "free reference e",
                "the `free` line names `e`, no data port of the reference",
            ),
            (
                "free subject z",
                "the `free` line names `z`, no data port of the subject",
            ),
            (
                "free subject q",
                "the `free` line names `q`, a port with a partner of the subject",
            ),
            (
                "free subject e\ntie subject e 0",
                "`e` of the subject is in two lines of one side",
            ),
        ] {
            let (_, faults) = run(map);
            assert!(faults.contains(&wanted.to_owned()), "{map}: {faults:?}");
        }
        let lines = super::super::map::parse("free subject o").unwrap().solos;
        let mut reference = ports(&[("q", 2, false)]);
        let mut subject = ports(&[("q", 2, false), ("o", 1, false)]);
        let (_, faults) = one_side([&mut reference.ports, &mut subject.ports], &lines, clocks);
        assert_eq!(
            faults,
            ["the `free` line names `o`, an output of the subject"]
        );
    }

    #[test]
    fn a_wrong_line_of_one_side_is_a_fault() {
        let clocks: [&[&str]; 2] = [&["clock"], &["clock"]];
        let fault = |map: &str| {
            let lines = super::super::map::parse(map).unwrap().solos;
            let mut reference = ports(&[("d", 2, true), ("q", 2, false), ("r", 1, true)]);
            let mut subject = ports(&[("d", 2, true), ("q", 2, false), ("o", 1, false)]);
            one_side([&mut reference.ports, &mut subject.ports], &lines, clocks).1
        };
        let untied = "the input `r` of the reference has no partner, and no `tie`, `free`, or `same-clock` line names it";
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

    #[test]
    fn an_output_of_one_side_needs_a_drop_line_and_the_line_shows_its_name() {
        let clocks: [&[&str]; 2] = [&["clock"], &["clock"]];
        let run = |map: &str| {
            let lines = super::super::map::parse(map).unwrap().solos;
            let mut reference = ports(&[("y", 4, false), ("z", 4, false)]);
            let mut subject = ports(&[("y", 4, false), ("z2", 4, false)]);
            let (solos, faults) =
                one_side([&mut reference.ports, &mut subject.ports], &lines, clocks);
            let fault = port_fault(&reference.ports, &subject.ports);
            (shown([&solos[0], &solos[1]]), faults, fault)
        };
        let (text, faults, fault) = run("");
        assert_eq!((text.as_str(), faults.len()), ("", 0));
        assert_eq!(
            fault.as_deref(),
            Some("the port `z` of the reference has no partner of its name, width, and direction")
        );
        let (text, _, fault) = run("drop reference z");
        assert_eq!(text, "; the outputs left out: [reference `z`]");
        assert_eq!(
            fault.as_deref(),
            Some("the port `z2` of the subject has no partner of its name, width, and direction")
        );
        let (text, faults, fault) = run("drop reference z\ndrop subject z2");
        assert_eq!(
            text,
            "; the outputs left out: [reference `z`, subject `z2`]"
        );
        assert_eq!((faults.len(), fault), (0, None));
        let (_, faults, _) = run("drop reference y\ndrop subject q");
        assert_eq!(
            faults,
            [
                "the `drop` line names `y`, a port with a partner of the reference",
                "the `drop` line names `q`, no data port of the subject"
            ]
        );
    }
}
