// SPDX-License-Identifier: Apache-2.0
//! The register map of a pair, and its checks that need no engine (the
//! design of the Chipyard equivalence, section 4.2).
//!
//! The map is a text file. Each line has three words: a kind, a register of
//! the reference, and a register of the subject. A `#` starts a comment.
//!
//! - `power-on`: the two registers have one free value at power-on, before
//!   cycle 0. Each other register bit has its own free value. The lines only
//!   choose the witness of the claim, so a wrong line can make a correct pair
//!   fail, but it cannot make two different designs pass.
//! - `invariant`: the engine proves that the two registers are equal in each
//!   cycle. The line implies its `power-on` line.
//! - `shared`: in each cycle, the readers of the two registers on both sides
//!   read one free value, and the engine proves that the next values of the
//!   two registers are equal. The line implies its `power-on` line, which is
//!   the base case of the induction over the cycles ([`super::miter`]).
//!
//! - `child`: the two words name an instance of each side, by its path
//!   below the top: the two instances get one stand-in ([`super::child`]).
//!   The line pairs the power-on state of the two instances bit for bit.
//!
//! The lines of each kind must pair the bits one to one. A register of a
//! line holds whole bits, so a register is in at most one line, and the two
//! registers of a line have the same width. No paired bit has a start value: the reading of
//! a side gives each start value a fault ([`super::rtlil::read`]).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, bail};

use super::rtlil::Side;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    PowerOn,
    Invariant,
    Shared,
    Child,
}

/// One line of the map.
#[derive(Debug, PartialEq, Eq)]
pub struct Pair {
    pub kind: Kind,
    pub reference: String,
    pub subject: String,
}

/// The pairs of the map `text`.
pub fn parse(text: &str) -> Result<Vec<Pair>> {
    let mut pairs = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let code = line.split_once('#').map_or(line, |(code, _)| code);
        let words: Vec<&str> = code.split_whitespace().collect();
        let (kind, reference, subject) = match words.as_slice() {
            [] => continue,
            ["power-on", reference, subject] => (Kind::PowerOn, reference, subject),
            ["invariant", reference, subject] => (Kind::Invariant, reference, subject),
            ["shared", reference, subject] => (Kind::Shared, reference, subject),
            ["child", reference, subject] => (Kind::Child, reference, subject),
            ["start", ..] => bail!(
                "line {}: the kind `start` is gone: a `power-on` line pairs the power-on values",
                index + 1
            ),
            _ => bail!(
                "line {}: expected `power-on`, `invariant`, `shared`, or `child` and two names: `{line}`",
                index + 1
            ),
        };
        pairs.push(Pair::new(kind, reference, subject));
    }
    Ok(pairs)
}

impl Pair {
    /// A line of the kind `kind` that pairs the register `reference` with the
    /// register `subject`, or two instances for a `child` line.
    pub fn new(kind: Kind, reference: &str, subject: &str) -> Pair {
        Pair {
            kind,
            reference: reference.to_owned(),
            subject: subject.to_owned(),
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

/// The faults of `pairs` on the two sides. Each line names a register of
/// each side, and the two registers have the same width. Each line of each
/// kind pairs power-on values, so a register in a second line is a fault,
/// also with the same partner: the pairs of bits must be one to one. An
/// instance of a `child` line is in no other `child` line, and the reading
/// of a side gives an instance that it does not find a fault.
pub fn faults(pairs: &[Pair], reference: &Side, subject: &Side) -> Vec<String> {
    let mut faults = Vec::new();
    let (names_r, names_s) = (index(reference), index(subject));
    let mut earlier: [BTreeSet<(bool, &String)>; 2] = Default::default();
    for pair in pairs {
        let (r, s) = (&pair.reference, &pair.subject);
        let child = pair.kind == Kind::Child;
        if !earlier[0].insert((child, r)) {
            faults.push(format!("`{r}` of the reference is in two lines"));
        }
        if !earlier[1].insert((child, s)) {
            faults.push(format!("`{s}` of the subject is in two lines"));
        }
        if child {
            continue;
        }
        let (Some(&first), Some(&second)) = (names_r.get(r.as_str()), names_s.get(s.as_str()))
        else {
            let (name, side) = if names_r.contains_key(r.as_str()) {
                (s, "subject")
            } else {
                (r, "reference")
            };
            faults.push(format!("`{name}` is no register of the {side}"));
            continue;
        };
        let widths = (
            reference.registers[first].width,
            subject.registers[second].width,
        );
        if widths.0 != widths.1 {
            faults.push(format!(
                "the pair `{r}`/`{s}` has the widths {} and {}",
                widths.0, widths.1
            ));
        }
    }
    faults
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
        Side {
            ports: Vec::new(),
            registers: registers.iter().map(register).collect(),
            clocked: Vec::new(),
        }
    }

    fn faults_of(map: &str) -> Vec<String> {
        let reference = side(&[("a", 2), ("b", 2), ("c", 1)]);
        let subject = side(&[("x", 2), ("y", 2), ("z", 1)]);
        faults(&parse(map).unwrap(), &reference, &subject)
    }

    #[test]
    fn a_map_that_pairs_bits_one_to_one_has_no_fault() {
        let map = "# kind reference subject\npower-on a x # the storage\n\ninvariant b y\n";
        assert_eq!(faults_of(map), [""; 0]);
        let shared = parse("shared c z\n").unwrap();
        assert_eq!(shared[0].kind, Kind::Shared);
        assert_eq!(
            faults(&shared, &side(&[("c", 1)]), &side(&[("z", 1)])),
            [""; 0]
        );
        assert_eq!(parse(map).unwrap()[0], Pair::new(Kind::PowerOn, "a", "x"));
        // A `child` line names instances, not registers.
        let child = parse("child a x\npower-on a x\n").unwrap();
        assert_eq!(child[0].kind, Kind::Child);
        assert_eq!(
            faults(&child, &side(&[("a", 2)]), &side(&[("x", 2)])),
            [""; 0]
        );
        assert!(parse("power-on a\n").is_err());
        assert!(parse("same a x\n").is_err());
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
}
