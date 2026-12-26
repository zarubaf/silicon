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

use std::collections::BTreeSet;
use std::fmt::Write as _;

use sha2::{Digest as _, Sha256};

use super::child::Kept;
use super::miter;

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
}

/// The names of the two sides in a fault.
const SIDES: [&str; 2] = ["reference", "subject"];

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
            let wanted = pin_set(self.pins.iter().map(|(n, w, i)| (n[side].clone(), *w, *i)));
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
        };
        Ok(self.pins.iter().map(pin).collect())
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
        let hash = Sha256::digest(record.as_bytes());
        hash[..4].iter().fold(String::new(), |mut text, b| {
            let _ = write!(text, "{b:02x}");
            text
        })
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
        if !self.late.is_empty() {
            let late: Vec<String> = self.late.iter().map(|n| format!("`{n}`")).collect();
            let _ = write!(
                text,
                ", compared after the reset only: [{}]",
                late.join(", ")
            );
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
}
