// SPDX-License-Identifier: Apache-2.0
//! A child with its own proof (the design of the Chipyard equivalence,
//! section 4.15). A `child` line with a third field names a pair of the
//! directory of its pair: the proof of the child. Its reference is the
//! module of the reference instance, and its subject the module of the
//! subject instance. The run of the parent runs that pair itself, and it
//! takes the stand-in only with a `PASS` and with the two texts of the
//! proof in the two instances.
//!
//! The proof holds for each value of each free value of its sides, so a
//! text with an `x` is no fault here. The proof assumes its reset in cycle
//! 0, so the parent proves that reset. The proof compares the outputs of
//! its key `after_reset` only after cycle 0, so in cycle 0 each such pin
//! has its own free value on each side ([`super::miter`]).
//!
//! A proof can have ports of one side (section 4.16). In the parent, the
//! miter asserts each tied pin equal to its constant, a pin of a
//! `same-clock` line must share the net of its clock pin, a constant pin
//! reads its constant, and each other output pin of one side has its own
//! free value on its side.
//!
//! The map of a proof can name the proofs of its own children. The claim of
//! a proof has the same form at each depth, so the rule of the parent does
//! not change. The parent reads the paths of each child from the flat text of
//! the instance, with each level below it, not from the proof.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use super::SIDES;
use super::child::Kept;
use super::miter;
use super::pins::{self, Lone};

/// A pin of a child of a proof: its name on each side, its width, and
/// whether it is an input pin.
pub type Pin = ([String; 2], usize, bool);

/// The proof of a child: what a parent needs of a pair with a `PASS`.
#[derive(Clone)]
pub struct Proof {
    /// The name of the pair.
    pub name: String,
    /// The result line of the pair.
    pub line: String,
    /// The top module of each side, as a stand-in reads the module of a
    /// child. The run of the pair reads them once, so a later pair cannot
    /// change them.
    pub tops: [Kept; 2],
    /// The mode of the pair, with its reset clock in steps.
    pub mode: String,
    /// The number of the lines of the map that pair power-on values.
    pub pairs: usize,
    /// The pins: the clocks by their position, the reset, and each other
    /// port with its partner.
    pub pins: Vec<Pin>,
    /// The reset pin of each side, and whether it acts on 0 on each side.
    pub reset: Option<([String; 2], [bool; 2])>,
    /// The first clock of each side, the clock of the reset.
    pub first: Option<[String; 2]>,
    /// The outputs of the key `after_reset`, by their name in the reference.
    pub late: Vec<String>,
    /// The number of the register bits of each side with no line.
    pub unpaired: [usize; 2],
    /// The ports of one side of each side, with their lines (the design,
    /// section 4.16).
    pub solos: [Vec<Lone>; 2],
    /// The names of the proofs of the children of the map of the pair. The
    /// result line gives the record of each one, so the digest covers them.
    pub proofs: Vec<String>,
}

/// The pins `pins` as a set.
fn pin_set(pins: impl Iterator<Item = (String, usize, bool)>) -> BTreeSet<(String, usize, bool)> {
    pins.collect()
}

impl Proof {
    /// The stand-in pins of the child of the proof, whose instances have the
    /// modules `kept`, or the fault that
    /// stops the stand-in. A box is a fault, and so is a text that is not the
    /// text of the proof on its side.
    pub fn pins(&self, kept: [&Kept; 2]) -> Result<Vec<miter::Pin>, String> {
        let name = &self.name;
        for side in 0..2 {
            if let Some(fault) = &kept[side].fault {
                return Err(fault.clone());
            }
            if kept[side].text() != self.tops[side].text() {
                let which = SIDES[side];
                return Err(format!(
                    "the {which} text is not the text of the proof `{name}`"
                ));
            }
            let found = pin_set(kept[side].pins.iter().cloned());
            let solos = self.solos[side].iter();
            let wanted = pin_set(
                self.pins
                    .iter()
                    .map(|(n, w, i)| (n[side].clone(), *w, *i))
                    .chain(solos.map(|l| (l.name.clone(), l.width, l.input))),
            );
            if found != wanted {
                let which = SIDES[side];
                return Err(format!(
                    "the {which} pins are not the pins of the proof `{name}`"
                ));
            }
        }
        let reset = match &self.reset {
            Some((_, [r, s])) if r != s => {
                return Err(format!(
                    "the reset of the proof `{name}` acts on 0 on one side only: not in this version"
                ));
            }
            Some((names, [low, _])) => Some((names[0].as_str(), !low)),
            None => None,
        };
        let pin = |(names, width, input): &Pin| miter::Pin {
            names: names.clone(),
            width: *width,
            input: *input,
            late: !input && self.late.contains(&names[0]),
            reset: reset.filter(|(name, _)| *name == names[0]).map(|r| r.1),
            only: None,
        };
        let mut found: Vec<miter::Pin> = self.pins.iter().map(pin).collect();
        // A pin of one side has no partner. Its name on the other side marks
        // the side, so the check of a cycle never takes it for a pin of the
        // other side.
        for (side, solos) in self.solos.iter().enumerate() {
            for solo in solos {
                let mut names = [
                    format!("{}:{}", SIDES[side], solo.name),
                    format!("{}:{}", SIDES[side], solo.name),
                ];
                names[side].clone_from(&solo.name);
                found.push(miter::Pin {
                    names,
                    width: solo.width,
                    input: solo.input,
                    late: false,
                    reset: None,
                    only: Some((side, solo.bound.clone())),
                });
            }
        }
        Ok(found)
    }

    /// The short digest of the record of the proof: the result line, the
    /// two texts of the tops, the pins, the reset, the first clocks, the outputs of
    /// the key `after_reset`, and the bits with no line. The parent compares
    /// the texts themselves, so the digest only names the record in a result
    /// line.
    pub fn digest(&self) -> String {
        let [r, s] = &self.tops;
        let mut record = format!("{}\n{}\n{}\n", self.line, r.text(), s.text());
        for (names, width, input) in &self.pins {
            let _ = writeln!(record, "{} {} {width} {input}", names[0], names[1]);
        }
        let _ = writeln!(
            record,
            "{:?} {:?} {:?} {:?}",
            self.reset, self.first, self.late, self.unpaired
        );
        record.push_str(&pins::record([&self.solos[0], &self.solos[1]]));
        pins::digest(&record)
    }

    /// The name of the proof in a result line, with the digest of its record
    /// and its claim: the mode, the number of the lines that pair power-on
    /// values, the bits with no line, and the outputs that it compares only
    /// after the reset.
    pub fn shown(&self, paths: [&str; 2]) -> String {
        let [r, s] = self.unpaired;
        let mut text = format!(
            "`{}`/`{}` by `{}` (`{}`, {}, power-on pairs: {}, the bits with no line: {r}/{s}",
            paths[0],
            paths[1],
            self.name,
            self.digest(),
            self.mode,
            self.pairs
        );
        let count = |pick: fn(&Lone) -> bool| {
            let [r, s] = self
                .solos
                .each_ref()
                .map(|l| l.iter().filter(|l| pick(l)).count());
            r + s
        };
        let [ties, any, clocks, constants] = [
            count(|l| matches!(l.bound, pins::Bound::Tie(_))),
            count(|l| l.bound == pins::Bound::Any),
            count(|l| matches!(l.bound, pins::Bound::Clock(_))),
            count(|l| matches!(l.bound, pins::Bound::Constant(_))),
        ];
        let free = self
            .solos
            .each_ref()
            .map(|l| l.iter().filter(|l| l.bound == pins::Bound::Free).count());
        if ties + any + clocks + constants > 0 || free != [0, 0] {
            let any = if any > 0 {
                format!(", {any} free inputs")
            } else {
                String::new()
            };
            let _ = write!(
                text,
                ", the ports of one side: {ties} ties{any}, {clocks} on a clock net, {constants} constant outputs, {}/{} outputs with no claim",
                free[0], free[1]
            );
        }
        if !self.late.is_empty() {
            let late: Vec<String> = self.late.iter().map(|n| format!("`{n}`")).collect();
            let _ = write!(
                text,
                ", compared after the reset only: [{}]",
                late.join(", ")
            );
        }
        // The claim of the proof rests on these proofs (the design, section 4.15).
        if !self.proofs.is_empty() {
            let names: Vec<String> = self.proofs.iter().map(|n| format!("`{n}`")).collect();
            let _ = write!(text, ", on the child proofs: [{}]", names.join(", "));
        }
        text.push(')');
        text
    }
}

#[cfg(test)]
mod tests {
    use super::super::child::kept;
    use super::*;

    /// A child `\leaf` with a clock, a reset, an input, and an output, and
    /// the lines `body`, with the attributes `head` on its module.
    fn leaf(head: &str, body: &str) -> Kept {
        let text = format!(
            "attribute \\keep_hierarchy 1\n{head}module \\leaf\n  wire input 1 \\clk\n  \
             wire input 2 \\rst\n  wire input 3 \\d\n  wire output 4 \\o\n{body}end\n"
        );
        kept(&text, "\\leaf").unwrap()
    }

    /// A proof of `\leaf` with the reset `rst`, which acts on 1, and the
    /// output `o` in the key `after_reset`.
    fn proof() -> Proof {
        let pin = |name: &str, input| ([name.to_owned(), name.to_owned()], 1, input);
        let both = |name: &str| [name.to_owned(), name.to_owned()];
        Proof {
            name: "p".to_owned(),
            line: "PASS p: a proof".to_owned(),
            tops: [
                leaf("", "  connect \\o \\d\n"),
                leaf("", "  connect \\o \\d\n"),
            ],
            mode: "one step in each cycle".to_owned(),
            pairs: 2,
            pins: vec![
                pin("clk", true),
                pin("rst", true),
                pin("d", true),
                pin("o", false),
            ],
            reset: Some((both("rst"), [false, false])),
            first: Some(both("clk")),
            late: vec!["o".to_owned()],
            unpaired: [1, 0],
            solos: Default::default(),
            proofs: Vec::new(),
        }
    }

    #[test]
    fn a_proof_gives_its_pins_with_the_reset_and_the_window() {
        let a = leaf("", "  connect \\o \\d\n");
        let pins = proof().pins([&a, &a]).unwrap();
        let shown: Vec<(&str, bool, bool, Option<bool>)> = pins
            .iter()
            .map(|p| (p.names[0].as_str(), p.input, p.late, p.reset))
            .collect();
        assert_eq!(
            shown,
            [
                ("clk", true, false, None),
                ("rst", true, false, Some(true)),
                ("d", true, false, None),
                ("o", false, true, None),
            ]
        );
    }

    #[test]
    fn another_text_other_pins_a_box_or_two_reset_levels_are_faults() {
        let a = leaf("", "  connect \\o \\d\n");
        let b = leaf("", "  connect \\o \\rst\n");
        let fault = |proof: &Proof, kept: [&Kept; 2]| proof.pins(kept).err();
        assert_eq!(
            fault(&proof(), [&a, &b]).as_deref(),
            Some("the subject text is not the text of the proof `p`")
        );
        let mut fewer = proof();
        fewer.pins.pop();
        assert_eq!(
            fault(&fewer, [&a, &a]).as_deref(),
            Some("the reference pins are not the pins of the proof `p`")
        );
        let boxed = leaf("attribute \\blackbox 1\n", "  connect \\o \\d\n");
        assert_eq!(
            fault(&proof(), [&boxed, &a]).as_deref(),
            Some("the attribute `blackbox`: the module is a box")
        );
        let mut low = proof();
        low.reset = low.reset.map(|(names, _)| (names, [true, false]));
        assert_eq!(
            fault(&low, [&a, &a]).as_deref(),
            Some("the reset of the proof `p` acts on 0 on one side only: not in this version")
        );
        // An `x` is no fault of a child with a proof.
        let free = leaf("", "  connect \\o 1'x\n");
        assert!(free.free.is_some());
        let mut proof = proof();
        proof.tops = [free.clone(), free.clone()];
        assert!(proof.pins([&free, &free]).is_ok());
    }

    #[test]
    fn the_digest_names_the_record_and_the_line_names_the_claim() {
        let digest = proof().digest();
        assert_eq!(digest.len(), 8);
        let mut other = proof();
        other.unpaired = [0, 0];
        assert_ne!(other.digest(), digest);
        assert_eq!(
            proof().shown(["u", "m.v"]),
            format!(
                "`u`/`m.v` by `p` (`{digest}`, one step in each cycle, power-on pairs: 2, \
                 the bits with no line: 1/0, compared after the reset only: [`o`])"
            )
        );
        other.late.clear();
        let shown = other.shown(["u", "u"]);
        assert!(
            shown.ends_with(", power-on pairs: 2, the bits with no line: 0/0)"),
            "{shown}"
        );
    }

    #[test]
    fn the_line_names_the_proofs_below_a_proof() {
        let mut nested = proof();
        nested.proofs = vec!["g".to_owned(), "h".to_owned()];
        let shown = nested.shown(["u", "u"]);
        assert!(
            shown.ends_with(
                ", compared after the reset only: [`o`], on the child proofs: [`g`, `h`])"
            ),
            "{shown}"
        );
        assert!(!proof().shown(["u", "u"]).contains("child proofs"));
    }

    #[test]
    fn a_pin_of_one_side_is_a_pin_of_its_side_only() {
        let tied = pins::value("0", 1).unwrap();
        let solo = |name: &str, input, bound| Lone {
            name: name.to_owned(),
            width: 1,
            input,
            bound,
        };
        let mut proof = proof();
        let digest = proof.digest();
        proof.solos[1] = vec![
            solo("t", true, pins::Bound::Tie(tied)),
            solo("x", false, pins::Bound::Free),
        ];
        assert_ne!(proof.digest(), digest);
        let a = leaf("", "  connect \\o \\d\n");
        assert_eq!(
            proof.pins([&a, &a]).err().as_deref(),
            Some("the subject pins are not the pins of the proof `p`")
        );
        let wide = "attribute \\keep_hierarchy 1\nmodule \\leaf\n  wire input 1 \\clk\n  \
             wire input 2 \\rst\n  wire input 3 \\d\n  wire output 4 \\o\n  wire input 5 \\t\n  \
             wire output 6 \\x\n  connect \\o \\d\n  connect \\x \\t\nend\n";
        let b = kept(wide, "\\leaf").unwrap();
        proof.tops[1] = b.clone();
        let found = proof.pins([&a, &b]).unwrap();
        let names: Vec<[&str; 2]> = found[4..]
            .iter()
            .map(|p| [p.names[0].as_str(), p.names[1].as_str()])
            .collect();
        assert_eq!(names, [["subject:t", "t"], ["subject:x", "x"]]);
        assert!(matches!(found[4].only, Some((1, pins::Bound::Tie(_)))));
        assert!(
            proof.shown(["u", "v"]).contains(
                ", the ports of one side: 1 ties, 0 on a clock net, 0 constant outputs, 0/1 outputs with no claim"
            ),
            "{}",
            proof.shown(["u", "v"])
        );
        let tied = proof.digest();
        proof.solos[1][0].bound = pins::Bound::Any;
        assert_ne!(proof.digest(), tied);
        assert!(
            proof.shown(["u", "v"]).contains(
                ", the ports of one side: 0 ties, 1 free inputs, 0 on a clock net, 0 constant outputs, 0/1 outputs with no claim"
            ),
            "{}",
            proof.shown(["u", "v"])
        );
    }
}
