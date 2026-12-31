// SPDX-License-Identifier: Apache-2.0
//! The register map of a pair, and its checks that need no engine (the
//! design of the Chipyard equivalence, section 4.2).
//!
//! The map is a text file. Each line has three fields: a kind, a side of the
//! reference, and a side of the subject. A `#` starts a comment.
//!
//! - `power-on`: the bits of the two sides have one free value at power-on,
//!   before cycle 0, bit for bit. Each other register bit has its own free
//!   value. The lines only choose the witness of the claim, so a wrong line
//!   can make a correct pair fail, but it cannot make two different designs
//!   pass.
//! - `invariant`: the engine proves that the two sides are equal in each
//!   cycle. The line implies its `power-on` line.
//! - `shared`: in each cycle, the readers of the bits of the two sides read
//!   one free value, and the engine proves that the next values of the two
//!   sides are equal. The line implies its `power-on` line, which is the base
//!   case of the induction over the cycles ([`super::miter`]).
//!
//! - `child`: the two fields name an instance of each side, by its path
//!   below the top: the two instances get one stand-in ([`super::child`]).
//!   With two fields, the line pairs the power-on state of the two instances
//!   bit for bit. A third field names a pair of the directory of the pair:
//!   the proof of the child (the design, section 4.15).
//! - `port`: the two fields name a port of each side, which are partners.
//!   Each other port has the port of its name as its partner.
//! - `tie`, `same-clock`, and `constant`: a side (`reference` or `subject`),
//!   a port of that side with no partner, and a value or a clock. `drop`: a
//!   side and an output of that side with no partner, which the claim leaves
//!   out. `free`: a side and an input of that side with no partner, which
//!   has a free value in each cycle (the design, section 4.16, and
//!   [`super::pins`]).
//!
//! A side of a line of the first three kinds is a part or a list of parts
//! in braces, for example `{a, b[3:0]}` (the design, section 4.13). A part is
//! a whole register, or its bits from `h` down to `l` with the range `[h:l]`
//! at the end of its name. A word of a memory is the register `m[i]`, so
//! `m[i][7:0]` names some of its bits. The first part of a list holds the
//! high bits, as in a concatenation of Verilog.
//!
//! The lines must pair the bits one to one. On each side, a bit is in at
//! most one line and at most once in it, for each kind of line, and the two
//! sides of a line have the same number of bits. A bit that no line names
//! keeps its own power-on value. No paired bit has a start value: the
//! reading of a side gives each start value a fault ([`super::rtlil::read`]).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use anyhow::{Result, bail};

use super::SIDES;
use super::rtlil::Side;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    PowerOn,
    Invariant,
    Shared,
    Child,
}

/// A part of one side of a line: a register, and its bits from the first
/// number down to the second, or the whole register for `None`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    pub register: String,
    pub bits: Option<(i64, i64)>,
}

impl fmt::Display for Part {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.bits {
            None => write!(f, "{}", self.register),
            Some((high, low)) => write!(f, "{}[{high}:{low}]", self.register),
        }
    }
}

/// One line of the map. `reference` and `subject` are the text of the two
/// sides. `parts` holds the parts of each side, the high bits first. A
/// `child` line has no parts: its sides are paths of instances, and `proof`
/// can name the pair of its proof.
#[derive(Debug, PartialEq, Eq)]
pub struct Pair {
    pub kind: Kind,
    pub reference: String,
    pub subject: String,
    pub parts: [Vec<Part>; 2],
    pub proof: Option<String>,
}

/// The kinds of the lines that name a port of one side (the design, section
/// 4.16).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Lone {
    /// `tie`: an input with a constant.
    Tie,
    /// `free`: an input with a free value in each cycle.
    Free,
    /// `same-clock`: an input on the net of a clock of its side.
    SameClock,
    /// `constant`: the claim that an output holds a constant.
    Constant,
    /// `drop`: an output that the claim leaves out.
    Drop,
}

/// A line that names a port of one side: its kind, the side (0 or 1), the
/// port, and the text of the value or the name of the clock. The checks of
/// [`super::pins`] read the value, so a wrong value is a fault of the pair.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoneLine {
    pub kind: Lone,
    pub side: usize,
    pub port: String,
    pub value: String,
}

/// A map file: its lines of registers and children, its `port` lines, each
/// with the port of the reference and its partner in the subject, and its
/// lines of the ports of one side.
#[derive(Debug, Default)]
pub struct Map {
    pub pairs: Vec<Pair>,
    pub ports: Vec<[String; 2]>,
    pub solos: Vec<LoneLine>,
}

/// Whether `name` is the name of a pair: letters, digits, `_`, and `-`.
fn pair_name(name: &str) -> bool {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-';
    !name.is_empty() && name.chars().all(word)
}

/// The parts of the side `text` of a line: one part, or a list of parts in
/// braces. `None` for a text of another form.
fn parts(text: &str) -> Option<Vec<Part>> {
    let list = match text.strip_prefix('{') {
        Some(rest) => rest.strip_suffix('}')?,
        None => text,
    };
    let mut parts = Vec::new();
    for term in list.split(',').map(str::trim) {
        if term.is_empty() || term.contains(|c: char| c.is_whitespace() || "{},".contains(c)) {
            return None;
        }
        let range = term.strip_suffix(']').and_then(|t| t.rsplit_once('['));
        let range = range.and_then(|(name, bits)| Some((name, bits.split_once(':')?)));
        let part = match range {
            None => Part {
                register: term.to_owned(),
                bits: None,
            },
            Some((name, (high, low))) => {
                let (high, low): (i64, i64) = (high.parse().ok()?, low.parse().ok()?);
                if name.is_empty() || high < low {
                    return None;
                }
                Part {
                    register: name.to_owned(),
                    bits: Some((high, low)),
                }
            }
        };
        parts.push(part);
    }
    Some(parts)
}

/// The text of the parts `parts` of a side.
fn shown(parts: &[Part]) -> String {
    let terms: Vec<String> = parts.iter().map(Part::to_string).collect();
    match terms.as_slice() {
        [one] => one.clone(),
        _ => format!("{{{}}}", terms.join(", ")),
    }
}

/// The fields of the line `code` after its kind: each a list in braces or a
/// word.
fn fields(code: &str) -> Option<Vec<&str>> {
    let mut fields = Vec::new();
    let mut rest = code.trim_start();
    while !rest.is_empty() {
        let end = if rest.starts_with('{') {
            rest.find('}')? + 1
        } else {
            rest.find(char::is_whitespace).unwrap_or(rest.len())
        };
        fields.push(&rest[..end]);
        rest = rest[end..].trim_start();
    }
    Some(fields)
}

/// The lines of the map `text`.
pub fn parse(text: &str) -> Result<Map> {
    let mut map = Map::default();
    let pairs = &mut map.pairs;
    for (index, line) in text.lines().enumerate() {
        let code = line.split_once('#').map_or(line, |(code, _)| code);
        let expected = || {
            format!(
                "line {}: expected `power-on`, `invariant`, `shared`, `child`, or `port` and two names, or `tie`, `same-clock`, or `constant` and three, or `drop` or `free` and two: `{line}`",
                index + 1
            )
        };
        let Some(words) = fields(code) else {
            bail!(expected());
        };
        let plain = |names: &[&&str]| !names.iter().any(|n| n.starts_with('{'));
        let (kind, reference, subject) = match words.as_slice() {
            [] => continue,
            ["power-on", reference, subject] => (Kind::PowerOn, reference, subject),
            ["invariant", reference, subject] => (Kind::Invariant, reference, subject),
            ["shared", reference, subject] => (Kind::Shared, reference, subject),
            ["child", reference, subject] if plain(&[reference, subject]) => {
                (Kind::Child, reference, subject)
            }
            ["child", reference, subject, proof]
                if plain(&[reference, subject]) && pair_name(proof) =>
            {
                let mut pair = Pair::new(Kind::Child, reference, subject);
                pair.proof = Some((*proof).to_owned());
                pairs.push(pair);
                continue;
            }
            ["port", reference, subject] if plain(&[reference, subject]) => {
                map.ports
                    .push([(*reference).to_owned(), (*subject).to_owned()]);
                continue;
            }
            [kind @ ("drop" | "free"), side, port]
            | [kind @ ("tie" | "same-clock" | "constant"), side, port, _]
                if plain(&[port]) && words.get(3).is_none_or(|v| !v.starts_with('{')) =>
            {
                let value = words.get(3).copied().unwrap_or_default();
                let side = match *side {
                    "reference" => 0,
                    "subject" => 1,
                    _ => bail!(
                        "line {}: the side `{side}` is not `reference` or `subject`",
                        index + 1
                    ),
                };
                let kind = match *kind {
                    "tie" => Lone::Tie,
                    "same-clock" => Lone::SameClock,
                    "drop" => Lone::Drop,
                    "free" => Lone::Free,
                    _ => Lone::Constant,
                };
                map.solos.push(LoneLine {
                    kind,
                    side,
                    port: (*port).to_owned(),
                    value: value.to_owned(),
                });
                continue;
            }
            ["start", ..] => bail!(
                "line {}: the kind `start` is gone: a `power-on` line pairs the power-on values",
                index + 1
            ),
            _ => bail!(expected()),
        };
        if kind == Kind::Child {
            pairs.push(Pair::new(kind, reference, subject));
            continue;
        }
        let [Some(r), Some(s)] = [reference, subject].map(|side| parts(side)) else {
            let side = if parts(reference).is_none() {
                reference
            } else {
                subject
            };
            bail!(
                "line {}: `{side}` is no register, no range `[h:l]` of a register, and no list of them in braces",
                index + 1
            );
        };
        pairs.push(Pair {
            kind,
            reference: shown(&r),
            subject: shown(&s),
            parts: [r, s],
            proof: None,
        });
    }
    Ok(map)
}

impl Pair {
    /// A line of the kind `kind` that pairs the whole register `reference`
    /// with the whole register `subject`, or two instances for a `child`
    /// line.
    pub fn new(kind: Kind, reference: &str, subject: &str) -> Pair {
        let whole = |name: &str| match kind {
            Kind::Child => Vec::new(),
            _ => vec![Part {
                register: name.to_owned(),
                bits: None,
            }],
        };
        Pair {
            kind,
            reference: reference.to_owned(),
            subject: subject.to_owned(),
            parts: [whole(reference), whole(subject)],
            proof: None,
        }
    }
}

/// The index of the first register of each name of `side`. The checks and
/// the miter look up the registers of a line by this index only.
pub fn index(side: &Side) -> BTreeMap<&str, usize> {
    let mut found = BTreeMap::new();
    for (at, register) in side.registers.iter().enumerate() {
        found.entry(register.name.as_str()).or_insert(at);
    }
    found
}

/// A part on its side: the index of its register in the side, and its bits
/// from the second number down to the third.
pub type Bits = (usize, usize, usize);

/// The bits of each part of `parts` on `side`, which has the index `index`
/// and the name `name`. A range counts in the declared indices of its
/// register. A part of a register that the side lacks, a range outside the
/// declared bits, and a range of a register with an ascending declared range
/// are faults.
pub fn resolve(
    parts: &[Part],
    side: &Side,
    index: &BTreeMap<&str, usize>,
    name: &str,
) -> Result<Vec<Bits>, String> {
    let bits = |part: &Part| {
        let Some(&at) = index.get(part.register.as_str()) else {
            return Err(format!("`{}` is no register of the {name}", part.register));
        };
        let register = &side.registers[at];
        let width = register.width;
        let Some((high, low)) = part.bits else {
            return Ok((at, width - 1, 0));
        };
        let Some(offset) = register.offset else {
            return Err(format!(
                "`{part}` is a range of a register with an ascending range of the {name}"
            ));
        };
        let top = offset + i64::try_from(width).unwrap_or(i64::MAX) - 1;
        match (
            usize::try_from(high - offset),
            usize::try_from(low - offset),
        ) {
            (Ok(high), Ok(low)) if high < width => Ok((at, high, low)),
            _ => Err(format!(
                "`{part}` is outside the declared bits [{top}:{offset}] of the register of the {name}"
            )),
        }
    };
    parts.iter().map(bits).collect()
}

/// The number of bits of `bits`.
pub fn width(bits: &[Bits]) -> usize {
    bits.iter().map(|(_, high, low)| high - low + 1).sum()
}

/// The faults of `pairs` on the two sides. Each part of a line names bits of
/// a register of its side, and the two sides of a line have the same number
/// of bits. Each line of each kind pairs power-on values, so a bit in a
/// second line is a fault, also with the same partner, and so is a bit that
/// a line names twice: the pairs of bits must be one to one. An instance of
/// a `child` line is in no other `child` line, and the reading of a side
/// gives an instance that it does not find a fault.
pub fn faults(pairs: &[Pair], reference: &Side, subject: &Side) -> Vec<String> {
    let mut faults = Vec::new();
    let sides = [reference, subject];
    let indexes = sides.map(index);
    let mut children: [BTreeSet<&String>; 2] = Default::default();
    // The line that names each bit of each register, by the register.
    let mut owners: [BTreeMap<usize, Vec<Option<usize>>>; 2] = Default::default();
    for (line, pair) in pairs.iter().enumerate() {
        if pair.kind == Kind::Child {
            for (side, path) in [&pair.reference, &pair.subject].into_iter().enumerate() {
                if !children[side].insert(path) {
                    faults.push(format!("`{path}` of the {} is in two lines", SIDES[side]));
                }
            }
            continue;
        }
        let found = [0, 1].map(|i| resolve(&pair.parts[i], sides[i], &indexes[i], SIDES[i]));
        let [Ok(r), Ok(s)] = &found else {
            faults.extend(found.into_iter().find_map(Result::err));
            continue;
        };
        for (side, bits) in [r, s].into_iter().enumerate() {
            let mut twice = BTreeMap::new();
            for &(at, high, low) in bits {
                let width = sides[side].registers[at].width;
                let owner = owners[side].entry(at).or_insert_with(|| vec![None; width]);
                for bit in &mut owner[low..=high] {
                    if let Some(earlier) = bit.replace(line) {
                        twice.entry(at).or_insert(earlier == line);
                    }
                }
            }
            for (at, same) in twice {
                let name = &sides[side].registers[at].name;
                let place = if same {
                    "twice in one line"
                } else {
                    "in two lines"
                };
                faults.push(format!("`{name}` of the {} is {place}", SIDES[side]));
            }
        }
        let widths = (width(r), width(s));
        if widths.0 != widths.1 {
            faults.push(format!(
                "the pair `{}`/`{}` has the widths {} and {}",
                pair.reference, pair.subject, widths.0, widths.1
            ));
        }
    }
    faults
}

/// The number of the register bits of each side of `sides` that no line of
/// `pairs` names. Each such bit keeps its own power-on value, and the result
/// line shows the number. The lines must have no fault.
pub fn unpaired(pairs: &[Pair], sides: [&Side; 2]) -> [usize; 2] {
    let indexes = sides.map(index);
    [0, 1].map(|i| {
        let all: usize = sides[i].registers.iter().map(|r| r.width).sum();
        let lines = pairs.iter().filter(|p| p.kind != Kind::Child);
        let named =
            lines.filter_map(|p| resolve(&p.parts[i], sides[i], &indexes[i], SIDES[i]).ok());
        all - named.map(|bits| width(&bits)).sum::<usize>()
    })
}

#[cfg(test)]
mod tests {
    use super::super::rtlil::Register;
    use super::*;

    fn side(registers: &[(&str, usize)]) -> Side {
        let register = |(name, width): &(&str, usize)| Register {
            name: (*name).to_owned(),
            width: *width,
            offset: Some(0),
            asynchronous: None,
        };
        Side {
            ports: Vec::new(),
            registers: registers.iter().map(register).collect(),
            clocked: Vec::new(),
            names: BTreeMap::new(),
        }
    }

    fn faults_of(map: &str) -> Vec<String> {
        let reference = side(&[("a", 2), ("b", 2), ("c", 1)]);
        let subject = side(&[("x", 2), ("y", 2), ("z", 1)]);
        faults(&parse(map).unwrap().pairs, &reference, &subject)
    }

    #[test]
    fn a_map_that_pairs_bits_one_to_one_has_no_fault() {
        let map = "# kind reference subject\npower-on a x # the storage\n\ninvariant b y\n";
        assert_eq!(faults_of(map), [""; 0]);
        let shared = parse("shared c z\n").unwrap().pairs;
        assert_eq!(shared[0].kind, Kind::Shared);
        assert_eq!(
            faults(&shared, &side(&[("c", 1)]), &side(&[("z", 1)])),
            [""; 0]
        );
        assert_eq!(
            parse(map).unwrap().pairs[0],
            Pair::new(Kind::PowerOn, "a", "x")
        );
        // A `child` line names instances, not registers.
        let child = parse("child a x\npower-on a x\n").unwrap().pairs;
        assert_eq!(child[0].kind, Kind::Child);
        assert_eq!(
            faults(&child, &side(&[("a", 2)]), &side(&[("x", 2)])),
            [""; 0]
        );
        assert!(parse("power-on a\n").is_err());
        assert!(parse("same a x\n").is_err());
    }

    #[test]
    fn a_child_line_can_name_its_proof_and_a_port_line_pairs_two_ports() {
        let map = parse("child u m.v proof_u # a proof\nport io_a a$x\nshared c z\n").unwrap();
        assert_eq!(map.pairs[0].proof.as_deref(), Some("proof_u"));
        assert_eq!(
            (&*map.pairs[0].reference, &*map.pairs[0].subject),
            ("u", "m.v")
        );
        assert_eq!(map.pairs[1].proof, None);
        assert_eq!(map.ports, [["io_a".to_owned(), "a$x".to_owned()]]);
        for line in ["child u v ../p", "child u v p q", "port a", "port {a} b"] {
            assert!(parse(line).is_err(), "{line}");
        }
    }

    #[test]
    fn a_line_can_name_a_port_of_one_side() {
        let map =
            parse("tie subject io_a 0x1f\nsame-clock reference g clock\nconstant subject o 0\n");
        let solos = map.unwrap().solos;
        let line = |kind, side, port: &str, value: &str| LoneLine {
            kind,
            side,
            port: port.to_owned(),
            value: value.to_owned(),
        };
        assert_eq!(
            solos,
            [
                line(Lone::Tie, 1, "io_a", "0x1f"),
                line(Lone::SameClock, 0, "g", "clock"),
                line(Lone::Constant, 1, "o", "0"),
            ]
        );
        let drop = parse("drop reference z\n").unwrap().solos;
        assert_eq!(drop, [line(Lone::Drop, 0, "z", "")]);
        let free = parse("free subject e1 # no constant\n").unwrap().solos;
        assert_eq!(free, [line(Lone::Free, 1, "e1", "")]);
        let error = |map: &str| parse(map).err().unwrap().to_string();
        assert!(error("drop reference z 0").starts_with("line 1: expected"));
        assert!(error("free subject e1 0").starts_with("line 1: expected"));
        assert!(error("free subject {e1}").starts_with("line 1: expected"));
        assert_eq!(
            error("free both e1"),
            "line 1: the side `both` is not `reference` or `subject`"
        );
        assert_eq!(
            error("tie both a 0"),
            "line 1: the side `both` is not `reference` or `subject`"
        );
        for map in [
            "tie subject a",
            "constant subject {a} 0",
            "tie subject a 0 1",
        ] {
            assert!(error(map).starts_with("line 1: expected"), "{map}");
        }
    }

    #[test]
    fn a_start_line_names_the_kind_that_replaces_it() {
        let error = parse("\nstart a x\n").err().unwrap().to_string();
        assert_eq!(
            error,
            "line 2: the kind `start` is gone: a `power-on` line pairs the power-on values"
        );
    }

    #[test]
    fn a_map_that_does_not_pair_bits_one_to_one_is_a_fault() {
        for (map, fault) in [
            (
                "power-on a x\npower-on a y",
                "`a` of the reference is in two lines",
            ),
            (
                "power-on a x\npower-on b x",
                "`x` of the subject is in two lines",
            ),
            // An `invariant` line pairs the power-on values too.
            (
                "invariant a x\ninvariant b x",
                "`x` of the subject is in two lines",
            ),
            (
                "power-on a x\ninvariant a x",
                "`x` of the subject is in two lines",
            ),
            // A `shared` line pairs the power-on values too.
            (
                "shared a x\npower-on b x",
                "`x` of the subject is in two lines",
            ),
            (
                "shared a x\nshared a y",
                "`a` of the reference is in two lines",
            ),
            ("shared a z", "the pair `a`/`z` has the widths 2 and 1"),
            ("power-on a z", "the pair `a`/`z` has the widths 2 and 1"),
            ("invariant a z", "the pair `a`/`z` has the widths 2 and 1"),
            ("invariant q x", "`q` is no register of the reference"),
            ("power-on a q", "`q` is no register of the subject"),
            (
                "child u v\nchild u w",
                "`u` of the reference is in two lines",
            ),
        ] {
            assert_eq!(faults_of(map).last().unwrap(), fault, "{map}");
        }
    }

    #[test]
    fn a_side_is_a_register_a_range_or_a_list() {
        let pairs = parse("shared {a, b[1:0]} m[3][7:0]\npower-on  m[3]   {x}\n")
            .unwrap()
            .pairs;
        let part = |register: &str, bits| Part {
            register: register.to_owned(),
            bits,
        };
        assert_eq!(
            pairs[0].parts,
            [
                vec![part("a", None), part("b", Some((1, 0)))],
                vec![part("m[3]", Some((7, 0)))]
            ]
        );
        assert_eq!(
            (&*pairs[0].reference, &*pairs[0].subject),
            ("{a, b[1:0]}", "m[3][7:0]")
        );
        assert_eq!(
            pairs[1].parts,
            [vec![part("m[3]", None)], vec![part("x", None)]]
        );
        assert_eq!((&*pairs[1].reference, &*pairs[1].subject), ("m[3]", "x"));
        let error = |map: &str| parse(map).err().unwrap().to_string();
        let form = "is no register, no range `[h:l]` of a register, and no list of them in braces";
        for (map, side) in [
            ("shared {a b} x", "{a b}"),
            ("shared a[1:2] x", "a[1:2]"),
            ("shared {a, } x", "{a, }"),
            ("power-on x [1:0]", "[1:0]"),
            ("invariant a[x:0] x", "a[x:0]"),
        ] {
            assert_eq!(error(map), format!("line 1: `{side}` {form}"), "{map}");
        }
        assert!(error("shared {a, b x").starts_with("line 1: expected"));
        assert!(error("child {u} v").starts_with("line 1: expected"));
    }

    #[test]
    fn a_line_pairs_bits_one_to_one() {
        for map in [
            "power-on {a, b} {x, y}",
            "shared a[1:1] z\nshared a[0:0] c",
            "power-on {a[1:1], a[0:0]} x",
            "invariant {b, c} {z, y}",
        ] {
            let reference = side(&[("a", 2), ("b", 2), ("c", 1)]);
            let subject = side(&[("x", 2), ("y", 2), ("z", 1), ("c", 1)]);
            let found = faults(&parse(map).unwrap().pairs, &reference, &subject);
            assert_eq!(found, [""; 0], "{map}");
        }
        for (map, fault) in [
            (
                "power-on a[2:0] x",
                "`a[2:0]` is outside the declared bits [1:0] of the register of the reference",
            ),
            (
                "power-on {a, c} x",
                "the pair `{a, c}`/`x` has the widths 3 and 2",
            ),
            (
                "power-on a[1:1] z\nshared a[1:0] x",
                "`a` of the reference is in two lines",
            ),
            (
                "power-on {a[1:0], a[0:0]} {x, z}",
                "`a` of the reference is twice in one line",
            ),
            (
                "power-on {a, b} {y, x[1:1], x[1:1]}",
                "`x` of the subject is twice in one line",
            ),
            (
                "shared {a, q[0:0]} {x, z}",
                "`q` is no register of the reference",
            ),
        ] {
            assert_eq!(faults_of(map).last().unwrap(), fault, "{map}");
        }
    }

    #[test]
    fn a_bit_with_no_line_keeps_its_own_power_on_value() {
        let reference = side(&[("a", 2), ("b", 2), ("c", 1)]);
        let subject = side(&[("x", 4), ("z", 1)]);
        let count = |map: &str| unpaired(&parse(map).unwrap().pairs, [&reference, &subject]);
        assert_eq!(count(""), [5, 5]);
        assert_eq!(count("shared a[1:1] z"), [4, 4]);
        assert_eq!(count("power-on {a, b} x\nchild u v"), [1, 1]);
    }

    #[test]
    fn a_range_counts_in_the_declared_indices() {
        let mut reference = side(&[("w", 8), ("s", 8), ("u", 4)]);
        reference.registers[0].offset = Some(1);
        reference.registers[1].offset = Some(-4);
        reference.registers[2].offset = None;
        let index = index(&reference);
        let bits = |map: &str| {
            let pairs = parse(map).unwrap().pairs;
            resolve(&pairs[0].parts[0], &reference, &index, "reference")
        };
        assert_eq!(bits("shared w[8:5] x"), Ok(vec![(0, 7, 4)]));
        assert_eq!(
            bits("shared {s[3:0], s[-1:-4]} x"),
            Ok(vec![(1, 7, 4), (1, 3, 0)])
        );
        assert_eq!(bits("shared u x"), Ok(vec![(2, 3, 0)]));
        assert_eq!(
            bits("shared w[8:0] x"),
            Err(
                "`w[8:0]` is outside the declared bits [8:1] of the register of the reference"
                    .to_owned()
            )
        );
        assert_eq!(
            bits("shared u[1:0] x"),
            Err(
                "`u[1:0]` is a range of a register with an ascending range of the reference"
                    .to_owned()
            )
        );
    }
}
