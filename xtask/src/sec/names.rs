// SPDX-License-Identifier: Apache-2.0
//! The register map and the controls of a pair from the Verilog name maps
//! (`PREFIX.svnames`) of its two Silicon sides, so that no person writes the
//! emitted names (#699). The pair key `names = true` selects it.
//!
//! A register of the reference pairs with the register of the same path in
//! the subject. A pair with no reset is a `start` pair, and each other pair
//! is an `invariant` pair. A register that `firtool` removed has no pair.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};

use super::map::{Kind, Pair};

/// A register of the flattened top: its width and whether it has a reset.
type Register = (u32, bool);

/// The clock, the reset, and the registers of the top of one name map.
#[derive(Debug, PartialEq, Eq)]
pub struct Side {
    pub clock: String,
    pub reset: String,
    registers: BTreeMap<String, Register>,
}

/// One module of a name map: its clocks, its registers, and its instances
/// with their units.
#[derive(Default)]
struct Module<'a> {
    clocks: Vec<&'a str>,
    resets: Vec<&'a str>,
    registers: Vec<(&'a str, Register)>,
    instances: Vec<(&'a str, &'a str)>,
}

/// The name in Yosys of the Verilog name `name`: without the `\` of an
/// escaped identifier.
fn plain(name: &str) -> &str {
    name.strip_prefix('\\').unwrap_or(name)
}

/// The side of the name map `map`. Its top needs one clock and one reset
/// input for its registers with a reset.
pub fn side(map: &str) -> Result<Side> {
    let mut modules: BTreeMap<&str, Module> = BTreeMap::new();
    let mut top = None;
    let mut current = None;
    for line in map.lines() {
        let words: Vec<&str> = line.split(' ').collect();
        if let [kind @ ("top" | "module"), _, name] = words.as_slice() {
            top = if *kind == "top" { Some(*name) } else { top };
            current = Some(*name);
            modules.entry(*name).or_default();
            continue;
        }
        let module = current.and_then(|c| modules.get_mut(c));
        let module = module.context("a line before a module")?;
        match words.as_slice() {
            ["clock", _, name] => module.clocks.push(*name),
            ["reg", _, "-", ..] => {}
            ["reg", _, name, width, _, reset, _] => {
                let width = width
                    .parse()
                    .with_context(|| format!("a width: `{line}`"))?;
                module.registers.push((*name, (width, *reset != "-")));
                module.resets.extend((*reset != "-").then_some(*reset));
            }
            ["inst", _, name, unit] => module.instances.push((*name, *unit)),
            _ => {}
        }
    }
    let top = top.context("the map has no top")?;
    let main = &modules[top];
    let ([clock], [reset, ..]) = (main.clocks.as_slice(), main.resets.as_slice()) else {
        bail!("the top `{top}` needs one clock and a register with a reset");
    };
    if main.resets.iter().any(|r| r != reset) || *reset == "*" {
        bail!("the registers of the top `{top}` need one reset input");
    }
    let mut registers = BTreeMap::new();
    let mut work = vec![(String::new(), top)];
    while let Some((path, name)) = work.pop() {
        let module = modules.get(name).context("an instance of no module")?;
        for (register, value) in &module.registers {
            registers.insert(format!("{path}{}", plain(register)), *value);
        }
        for (instance, unit) in &module.instances {
            if modules.contains_key(unit) {
                work.push((format!("{path}{}.", plain(instance)), unit));
            }
        }
    }
    Ok(Side {
        clock: plain(clock).to_owned(),
        reset: plain(reset).to_owned(),
        registers,
    })
}

/// The register map of the sides `reference` and `subject`.
pub fn pairs(reference: &Side, subject: &Side) -> Result<Vec<Pair>> {
    let mut pairs = Vec::new();
    for (name, (width, reset)) in &reference.registers {
        let partner = subject.registers.get(name);
        let partner = partner.with_context(|| format!("`{name}` has no partner"))?;
        ensure!(partner.0 == *width, "`{name}` has two widths");
        let kind = if *reset && partner.1 {
            Kind::Invariant
        } else {
            Kind::Start
        };
        pairs.push(Pair {
            kind,
            reference: name.clone(),
            subject: name.clone(),
        });
    }
    Ok(pairs)
}

#[cfg(test)]
mod tests {
    use super::*;

    const MAP: &str = "module Leaf Leaf\nclock c c\ninput r r 1\nreg q reg$$q 2 c - -\n\
        top \\byte \\byte\nclock clock$0clk clock$0clk\ninput clock$0rst clock$0rst 1\n\
        reg cnt reg$$cnt 4 clock$0clk clock$0rst 4'h0\nreg dead - 4 clock$0clk - -\n\
        mem m m 4 8 clock$0clk\ninst begin \\begin Leaf\ninst e e Extern\n";

    #[test]
    fn a_map_gives_the_controls_and_each_register_of_the_flat_top() {
        let side = side(MAP).unwrap();
        assert_eq!((&*side.clock, &*side.reset), ("clock$0clk", "clock$0rst"));
        let found: Vec<(&str, Register)> = side
            .registers
            .iter()
            .map(|(n, r)| (n.as_str(), *r))
            .collect();
        assert_eq!(
            found,
            [("begin.reg$$q", (2, false)), ("reg$$cnt", (4, true))]
        );
        let pairs = pairs(&side, &side).unwrap();
        let kinds: Vec<Kind> = pairs.iter().map(|p| p.kind).collect();
        assert_eq!(kinds, [Kind::Start, Kind::Invariant]);
        assert_eq!(pairs[1].subject, "reg$$cnt");
    }

    #[test]
    fn a_map_without_one_reset_or_a_partner_is_an_error() {
        let error = |map: &str| side(map).err().unwrap().to_string();
        let two = MAP.replace("4'h0\n", "4'h0\nreg x reg$$x 1 clock$0clk other 1'h0\n");
        assert_eq!(
            error(&two),
            "the registers of the top `\\byte` need one reset input"
        );
        let none = MAP.replace("clock$0rst 4'h0", "- -");
        assert_eq!(
            error(&none),
            "the top `\\byte` needs one clock and a register with a reset"
        );
        let other = side(&MAP.replace("reg$$cnt", "reg$$count")).unwrap();
        let error = pairs(&side(MAP).unwrap(), &other).err().unwrap();
        assert_eq!(error.to_string(), "`reg$$cnt` has no partner");
    }
}
