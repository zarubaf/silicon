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
//!
//! The lines must pair the bits one to one. A register of a line holds whole
//! bits, so a register is in at most one line, and the two registers of a
//! line have the same width. No paired bit has a start value: the reading of
//! a side gives each start value a fault ([`super::rtlil::read`]).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, bail};

use super::rtlil::{Register, Side};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    PowerOn,
    Invariant,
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
            ["start", ..] => bail!(
                "line {}: the kind `start` is gone: a `power-on` line pairs the power-on values",
                index + 1
            ),
            _ => bail!(
                "line {}: expected `power-on` or `invariant` and two registers: `{line}`",
                index + 1
            ),
        };
        let (reference, subject) = ((*reference).to_owned(), (*subject).to_owned());
        pairs.push(Pair {
            kind,
            reference,
            subject,
        });
    }
    Ok(pairs)
}

/// The first register of each name of `side`.
fn by_name(side: &Side) -> BTreeMap<&str, &Register> {
    let mut found = BTreeMap::new();
    for register in &side.registers {
        found.entry(register.name.as_str()).or_insert(register);
    }
    found
}

/// The faults of `pairs` on the two sides. Each line names a register of
/// each side, and the two registers have the same width. Each line of each
/// kind pairs power-on values, so a register in a second line is a fault,
/// also with the same partner: the pairs of bits must be one to one.
pub fn faults(pairs: &[Pair], reference: &Side, subject: &Side) -> Vec<String> {
    let mut faults = Vec::new();
    let (names_r, names_s) = (by_name(reference), by_name(subject));
    let (mut earlier_r, mut earlier_s) = (BTreeSet::new(), BTreeSet::new());
    for pair in pairs {
        let (r, s) = (&pair.reference, &pair.subject);
        if !earlier_r.insert(r) {
            faults.push(format!("`{r}` of the reference is in two lines"));
        }
        if !earlier_s.insert(s) {
            faults.push(format!("`{s}` of the subject is in two lines"));
        }
        let (Some(first), Some(second)) = (names_r.get(r.as_str()), names_s.get(s.as_str())) else {
            let (name, side) = if names_r.contains_key(r.as_str()) {
                (s, "subject")
            } else {
                (r, "reference")
            };
            faults.push(format!("`{name}` is no register of the {side}"));
            continue;
        };
        if first.width != second.width {
            faults.push(format!(
                "the pair `{r}`/`{s}` has the widths {} and {}",
                first.width, second.width
            ));
        }
    }
    faults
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
        Side {
            ports: Vec::new(),
            registers: registers.iter().map(register).collect(),
        }
    }

    fn faults_of(map: &str) -> Vec<String> {
        let reference = side(&[
            ("a", &[false, false]),
            ("b", &[false, false]),
            ("c", &[true]),
        ]);
        let subject = side(&[
            ("x", &[false, false]),
            ("y", &[false, true]),
            ("z", &[false]),
        ]);
        faults(&parse(map).unwrap(), &reference, &subject)
    }

    #[test]
    fn a_map_within_the_rules_has_no_fault() {
        let map = "# kind reference subject\nstart a x # the storage\n\ninvariant a x\n";
        assert_eq!(faults_of(map), [""; 0]);
        // The engine proves an invariant, so a register can be in more than one.
        assert_eq!(
            faults_of("invariant a x\ninvariant b x\ninvariant c z"),
            [""; 0]
        );
        assert!(parse("start a\n").is_err());
        assert!(parse("shared a x\n").is_err());
    }

    #[test]
    fn a_start_pair_needs_a_proof_that_the_reset_does_not_set_it() {
        for (map, fault) in [
            (
                "start a y",
                "rule 4: no proof that the reset does not set `y` of the subject; \
                 remove the line `start a y`",
            ),
            (
                "start c z",
                "rule 4: no proof that the reset does not set `c` of the reference; \
                 remove the line `start c z`",
            ),
        ] {
            assert_eq!(faults_of(map), [fault], "{map}");
        }
    }

    #[test]
    fn each_rule_of_the_start_relation_gives_a_fault() {
        for (map, fault) in [
            (
                "start a x\nstart a z",
                "rule 1: `a` of the reference has two partners",
            ),
            (
                "start a x\nstart b x",
                "rule 2: `x` of the subject is the partner of two registers",
            ),
            (
                "start a z",
                "rule 3: the pair `a`/`z` has the widths 2 and 1",
            ),
            (
                "invariant a z",
                "rule 3: the pair `a`/`z` has the widths 2 and 1",
            ),
            ("invariant q x", "`q` is no register of the reference"),
            ("start a q", "`q` is no register of the subject"),
        ] {
            assert_eq!(faults_of(map).last().unwrap(), fault, "{map}");
        }
    }
}
