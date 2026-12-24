// SPDX-License-Identifier: Apache-2.0
//! The register map of a pair, and its rules that need no engine (the
//! design of the Chipyard equivalence, section 4.2).
//!
//! The map is a text file. Each line has three words: a kind, a register of
//! the reference, and a register of the subject. A `#` starts a comment.
//!
//! - `start`: a pair of the start relation. In cycle 1, both registers take
//!   one fresh shared value. The pair is a part of the claim, so the four
//!   rules guard it.
//! - `invariant`: the engine proves that the two registers are equal from
//!   cycle 1 on. A wrong pair makes the proof fail.

use anyhow::{Result, bail};

use super::rtlil::Side;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Start,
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
            ["start", reference, subject] => (Kind::Start, reference, subject),
            ["invariant", reference, subject] => (Kind::Invariant, reference, subject),
            _ => bail!(
                "line {}: expected `start` or `invariant` and two registers: `{line}`",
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

/// The faults of `pairs` on the two sides. Each pair needs two registers of
/// equal width. The start relation must be a function (rule 1) and injective
/// (rule 2), with equal widths (rule 3) and no reset on either register
/// (rule 4). Rule 4 needs a proof that each bit of both registers is free
/// in cycle 1: it has a value 0 and a value 1 there.
pub fn faults(pairs: &[Pair], reference: &Side, subject: &Side) -> Vec<String> {
    let mut faults = Vec::new();
    for (at, pair) in pairs.iter().enumerate() {
        let (r, s) = (&pair.reference, &pair.subject);
        let earlier = || pairs.iter().take(at).filter(|p| p.kind == Kind::Start);
        let found =
            |side: &Side, name: &str| side.registers.iter().find(|r| r.name == name).cloned();
        let (Some(first), Some(second)) = (found(reference, r), found(subject, s)) else {
            let (name, side) = if found(reference, r).is_none() {
                (r, "reference")
            } else {
                (s, "subject")
            };
            faults.push(format!("`{name}` is no register of the {side}"));
            continue;
        };
        let (wide, narrow) = (first.reset.len(), second.reset.len());
        if wide != narrow {
            faults.push(format!(
                "rule 3: the pair `{r}`/`{s}` has the widths {wide} and {narrow}"
            ));
        }
        if pair.kind != Kind::Start {
            continue;
        }
        if earlier().any(|p| p.reference == *r) {
            faults.push(format!("rule 1: `{r}` of the reference has two partners"));
        }
        if earlier().any(|p| p.subject == *s) {
            faults.push(format!(
                "rule 2: `{s}` of the subject is the partner of two registers"
            ));
        }
        for (register, name, side) in [(first, r, "reference"), (second, s, "subject")] {
            if register.has_reset() {
                faults.push(format!("rule 4: `{name}` of the {side} has a reset"));
            } else if !register.is_free() {
                faults.push(format!(
                    "rule 4: no proof that each bit of `{name}` of the {side} is free in cycle 1"
                ));
            }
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
            free: reset.iter().map(|bit| !bit).collect(),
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
    fn a_start_pair_needs_a_proof_that_each_bit_is_free() {
        let mut unknown = side(&[("a", &[false])]);
        unknown.registers[0].free = vec![false];
        let free = side(&[("a", &[false])]);
        let pairs = parse("start a a").unwrap();
        assert_eq!(faults(&pairs, &free, &free), [""; 0]);
        assert_eq!(
            faults(&pairs, &free, &unknown),
            ["rule 4: no proof that each bit of `a` of the subject is free in cycle 1"]
        );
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
            ("start a y", "rule 4: `y` of the subject has a reset"),
            ("start c z", "rule 4: `c` of the reference has a reset"),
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
