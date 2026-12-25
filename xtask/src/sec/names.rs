// SPDX-License-Identifier: Apache-2.0
//! The register map and the controls of a pair from the Verilog name maps
//! (`PREFIX.svnames`) of its two Silicon sides, so that no person writes the
//! emitted names (#699). The pair key `names = true` selects it.
//!
//! A register of the reference pairs with the register of the same path in
//! the subject, as a `shared` pair: the two registers have one power-on
//! value, their readers read one free value in each cycle, and the engine
//! proves their next values equal. This is the default kind of the design
//! of the Chipyard equivalence, section 4.7. A pair that needs a fact of the
//! reachable states fails as `shared`. A register that `firtool` removed has
//! no pair. A register without a reset value has `-` as its reset, and it
//! pairs as each other register does. A line of the file `map` of the pair
//! replaces each generated pair of its registers: an `invariant` line for a
//! pair that needs a fact of the reachable states, or lines for two
//! registers that swap their meanings.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};

use super::map::{Kind, Pair};

/// The clock, the reset, and the registers of the flattened top of one name
/// map, each register with its width.
#[derive(Debug, PartialEq, Eq)]
pub struct Side {
    pub clock: String,
    pub reset: String,
    registers: BTreeMap<String, u32>,
}

/// One module of a name map: its clocks, its inputs, its registers with
/// their widths and reset inputs, and its instances with their units. A
/// register without a reset value has no reset input.
#[derive(Default)]
struct Module<'a> {
    clocks: Vec<&'a str>,
    inputs: Vec<&'a str>,
    registers: Vec<(&'a str, u32, Option<&'a str>)>,
    instances: Vec<(&'a str, &'a str)>,
}

/// The name in Yosys of the Verilog name `name`: without the `\` of an
/// escaped identifier.
fn plain(name: &str) -> &str {
    name.strip_prefix('\\').unwrap_or(name)
}

/// The modules of the name map `map`, and its top.
fn modules(map: &str) -> Result<(BTreeMap<&str, Module<'_>>, &str)> {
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
            ["input", _, name, _] => module.inputs.push(*name),
            ["reg", _, "-", ..] => {}
            ["reg", _, name, width, _, reset, _] => {
                let width = width
                    .parse()
                    .with_context(|| format!("a width: `{line}`"))?;
                let reset = Some(*reset).filter(|r| *r != "-");
                module.registers.push((*name, width, reset));
            }
            ["inst", _, name, unit] => module.instances.push((*name, *unit)),
            _ => {}
        }
    }
    Ok((modules, top.context("the map has no top")?))
}

/// The side of the name map `map`. The top needs one clock. Each register of
/// the hierarchy with a reset has the same reset input, which is an input of
/// the top. A hierarchy whose registers all have no reset value takes the
/// reset `pair` of the pair file.
pub fn side(map: &str, pair: Option<&str>) -> Result<Side> {
    let (modules, top) = modules(map)?;
    let main = &modules[top];
    let [clock] = main.clocks.as_slice() else {
        bail!("the top `{top}` needs one clock");
    };
    let mut registers = BTreeMap::new();
    let mut resets = Vec::new();
    let mut work = vec![(String::new(), top)];
    while let Some((path, name)) = work.pop() {
        let module = modules.get(name).context("an instance of no module")?;
        for (register, width, reset) in &module.registers {
            registers.insert(format!("{path}{}", plain(register)), *width);
            resets.extend(*reset);
        }
        for (instance, unit) in &module.instances {
            if modules.contains_key(unit) {
                work.push((format!("{path}{}.", plain(instance)), unit));
            }
        }
    }
    ensure!(
        !registers.is_empty(),
        "the hierarchy of `{top}` has no register"
    );
    let Some(reset) = resets.first().copied().or(pair) else {
        bail!("the hierarchy of `{top}` has no reset");
    };
    if resets.iter().any(|r| *r != reset) || !main.inputs.iter().any(|i| plain(i) == plain(reset)) {
        bail!("the registers of `{top}` need one reset input of the top");
    }
    Ok(Side {
        clock: plain(clock).to_owned(),
        reset: plain(reset).to_owned(),
        registers,
    })
}

/// The register map of the sides `reference` and `subject`, with the pairs
/// of `hand` in place of each generated pair of their registers. A register
/// below an instance of a `child` line of `hand` has no pair: the stand-in
/// removes it.
pub fn pairs(reference: &Side, subject: &Side, hand: Vec<Pair>) -> Result<Vec<Pair>> {
    let mut pairs = Vec::new();
    let named = hand
        .iter()
        .flat_map(|h| [h.reference.as_str(), h.subject.as_str()]);
    let named: BTreeSet<&str> = named.collect();
    let children: Vec<String> = hand
        .iter()
        .filter(|h| h.kind == Kind::Child)
        .map(|h| format!("{}.", h.reference))
        .collect();
    for (name, width) in &reference.registers {
        if named.contains(name.as_str()) || children.iter().any(|c| name.starts_with(c)) {
            continue;
        }
        let partner = subject.registers.get(name);
        let partner = partner.with_context(|| format!("`{name}` has no partner"))?;
        ensure!(partner == width, "`{name}` has two widths");
        pairs.push(Pair {
            kind: Kind::Shared,
            reference: name.clone(),
            subject: name.clone(),
        });
    }
    pairs.extend(hand);
    Ok(pairs)
}

#[cfg(test)]
mod tests {
    use super::*;

    const MAP: &str = "module Leaf Leaf\nclock c c\ninput r r 1\n\
        reg q reg$$q 2 c clock$0rst 2'h0\n\
        top \\byte \\byte\nclock clock$0clk clock$0clk\ninput clock$0rst clock$0rst 1\n\
        reg cnt reg$$cnt 4 clock$0clk clock$0rst 4'h0\nreg dead - 4 clock$0clk - -\n\
        mem m m 4 8 clock$0clk\ninst begin \\begin Leaf\ninst e e Extern\n";

    /// A wrapper top with only instances, two levels deep.
    const WRAPPER: &str = "module Leaf Leaf\nclock clock$0clk clock$0clk\n\
        input clock$0rst clock$0rst 1\nreg q reg$$q 2 clock$0clk clock$0rst 2'h0\n\
        module Mid Mid\nclock clock$0clk clock$0clk\ninput clock$0rst clock$0rst 1\n\
        inst a a Leaf\ninst b b Leaf\ntop Top Top\nclock clock$0clk clock$0clk\n\
        input clock$0rst clock$0rst 1\ninst m m Mid\n";

    fn names(side: &Side) -> Vec<&str> {
        side.registers.keys().map(String::as_str).collect()
    }

    #[test]
    fn a_map_gives_the_controls_and_each_register_of_the_flat_top() {
        let side = side(MAP, None).unwrap();
        assert_eq!((&*side.clock, &*side.reset), ("clock$0clk", "clock$0rst"));
        assert_eq!(names(&side), ["begin.reg$$q", "reg$$cnt"]);
        let pairs = pairs(&side, &side, Vec::new()).unwrap();
        assert!(pairs.iter().all(|p| p.kind == Kind::Shared));
        assert_eq!(pairs[1].subject, "reg$$cnt");
        let wrapper = super::side(WRAPPER, None).unwrap();
        assert_eq!(names(&wrapper), ["m.a.reg$$q", "m.b.reg$$q"]);
        assert_eq!(wrapper.reset, "clock$0rst");
    }

    /// A register without a reset value has `-` as its reset (#696). It pairs as each other
    /// register does, and the other registers give the reset. A hierarchy with only such
    /// registers takes the reset of the pair file.
    #[test]
    fn a_register_without_a_reset_value_pairs_too() {
        let none = MAP.replace("clock$0rst 4'h0", "- -");
        let side = side(&none, None).unwrap();
        assert_eq!(names(&side), ["begin.reg$$q", "reg$$cnt"]);
        assert_eq!(side.reset, "clock$0rst");
        let all = none.replace("2 c clock$0rst 2'h0", "2 c - -");
        let side = super::side(&all, Some("clock$0rst")).unwrap();
        assert_eq!(names(&side), ["begin.reg$$q", "reg$$cnt"]);
        assert_eq!(side.reset, "clock$0rst");
        let error = super::side(&all, Some("other")).err().unwrap().to_string();
        assert_eq!(
            error,
            "the registers of `\\byte` need one reset input of the top"
        );
    }

    #[test]
    fn a_line_of_the_hand_replaces_the_pairs_of_its_registers() {
        let side = side(WRAPPER, None).unwrap();
        let swap = |r: &str, s: &str| Pair {
            kind: Kind::Invariant,
            reference: r.to_owned(),
            subject: s.to_owned(),
        };
        let hand = vec![
            swap("m.a.reg$$q", "m.b.reg$$q"),
            swap("m.b.reg$$q", "m.a.reg$$q"),
        ];
        let pairs = pairs(&side, &side, hand).unwrap();
        let found: Vec<(&str, &str)> = pairs
            .iter()
            .map(|p| (p.reference.as_str(), p.subject.as_str()))
            .collect();
        assert_eq!(
            found,
            [("m.a.reg$$q", "m.b.reg$$q"), ("m.b.reg$$q", "m.a.reg$$q")]
        );
        // A `child` line removes the pairs of the registers below its instance.
        let child = vec![Pair {
            kind: Kind::Child,
            reference: "m.a".to_owned(),
            subject: "m.a".to_owned(),
        }];
        let pairs = super::pairs(&side, &side, child).unwrap();
        let names: Vec<&str> = pairs.iter().map(|p| p.reference.as_str()).collect();
        assert_eq!(names, ["m.b.reg$$q", "m.a"]);
    }

    #[test]
    fn a_map_without_one_reset_or_a_partner_is_an_error() {
        let error = |map: &str| side(map, None).err().unwrap().to_string();
        let child = MAP.replace("2 c clock$0rst", "2 c other");
        let one = "the registers of `\\byte` need one reset input of the top";
        assert_eq!(error(&child), one);
        let free = "top Free Free\nclock c c\ninput r r 1\nreg q reg$$q 2 c - -\n";
        assert_eq!(error(free), "the hierarchy of `Free` has no reset");
        let bare = "top Bare Bare\nclock c c\ninput r r 1\n";
        assert_eq!(error(bare), "the hierarchy of `Bare` has no register");
        let other = side(&MAP.replace("reg$$cnt", "reg$$count"), None).unwrap();
        let error = pairs(&side(MAP, None).unwrap(), &other, Vec::new())
            .err()
            .unwrap();
        assert_eq!(error.to_string(), "`reg$$cnt` has no partner");
    }
}
