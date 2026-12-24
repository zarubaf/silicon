// SPDX-License-Identifier: Apache-2.0
//! The reading of Yosys of one side, as the checks with no engine need it:
//! the ports, the registers, and the bits that the reset sets. The input is
//! the RTLIL text that Yosys writes after `proc` and `flatten`, so each
//! register is one cell and the side is one module.
//!
//! A register bit **has a reset** when Yosys proves its value in cycle 1 a
//! constant: with the reset port at its active level, the constant
//! propagation of Yosys gives the `D` input of its register 0 or 1
//! ([`super::engine::reset_probe`]). Only such a bit keeps its real value in
//! cycle 1; the miter gives each other bit a fresh value. The propagation is
//! not complete, so a missed reset gives a fresh value and can make a
//! correct pair fail, but not pass. Rule 4 of the start relation does not
//! use this reading ([`super::engine::reset_sets`]).

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};

/// A port of a side: its name, its width, and whether it is an input.
pub type Port = (String, usize, bool);

/// A register of a side: one wire that one `$dff` cell drives.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Register {
    pub name: String,
    /// Whether each bit has a reset, from bit 0.
    pub reset: Vec<bool>,
    /// Whether a proof shows that the reset does not set the register. Only
    /// a register of a start pair gets the query.
    pub unset: bool,
}

/// The ports without the clock and the reset, and the registers.
#[derive(Debug, PartialEq, Eq)]
pub struct Side {
    pub ports: Vec<Port>,
    pub registers: Vec<Register>,
}

/// The kind of a cell, and its parameters and connections by name.
type Cell = (String, BTreeMap<String, String>);

#[derive(Default)]
struct Module {
    /// The width and the port direction (`input`, `output`, `inout`) of each wire.
    wires: Vec<(String, usize, Option<String>)>,
    cells: Vec<Cell>,
    /// The connections of the module between two whole wires.
    aliases: Vec<(String, String)>,
    /// Whether a wire has a start value.
    init: bool,
    /// The first constant with an `x` or a `z`.
    unknown: Option<String>,
}

fn parse(text: &str) -> Module {
    let mut module = Module::default();
    let mut cell: Option<Cell> = None;
    for line in text.lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        let unknown = |values: &[&str]| {
            let constant = values.iter().find(|w| {
                w.split_once('\'').is_some_and(|(n, bits)| {
                    n.bytes().all(|b| b.is_ascii_digit()) && bits.contains(['x', 'z'])
                })
            });
            constant.map(|w| (*w).to_owned())
        };
        match (words.as_slice(), cell.as_mut()) {
            (["attribute", "\\init", ..], _) => module.init = true,
            (["wire", attributes @ .., name], None) => {
                let width = attributes.iter().position(|w| *w == "width");
                let width = width.and_then(|at| attributes.get(at + 1)?.parse().ok());
                let mut port = ["input", "output", "inout"].into_iter();
                let port = port.find(|d| attributes.contains(d)).map(str::to_owned);
                let wire = ((*name).to_owned(), width.unwrap_or(1), port);
                module.wires.push(wire);
            }
            (["cell", kind, _], None) => cell = Some(((*kind).to_owned(), BTreeMap::new())),
            (["end"], Some(_)) => module.cells.extend(cell.take()),
            ([key @ ("parameter" | "connect"), name, value @ ..], Some((_, fields))) => {
                if *key == "connect" {
                    module.unknown = module.unknown.take().or_else(|| unknown(value));
                }
                fields.insert((*name).to_owned(), value.join(" "));
            }
            (["connect", rest @ ..], None) => {
                module.unknown = module.unknown.take().or_else(|| unknown(rest));
                if let [a, b] = rest {
                    module.aliases.push(((*a).to_owned(), (*b).to_owned()));
                }
            }
            _ => {}
        }
    }
    module
}

impl Module {
    /// The whole wires that the connections of the module make equal to `name`.
    fn group(&self, name: &str) -> Vec<String> {
        let mut group = vec![name.to_owned()];
        let mut next = 0;
        while let Some(member) = group.get(next).cloned() {
            for (a, b) in &self.aliases {
                for (from, to) in [(a, b), (b, a)] {
                    if *from == member && !group.contains(to) {
                        group.push(to.clone());
                    }
                }
            }
            next += 1;
        }
        group
    }

    fn width(&self, name: &str) -> Option<usize> {
        self.wires.iter().find(|w| w.0 == name).map(|w| w.1)
    }
}

/// Whether the parameter `key` of `cell` is the bit 1. Yosys writes `1` or `1'1`.
fn is_one(cell: &Cell, key: &str) -> bool {
    matches!(cell.1.get(key).map(String::as_str), Some("1" | "1'1"))
}

/// The cells that are a function of two states: each output bit is 0 or 1
/// when each input bit is 0 or 1. `$shift` gives 0 for an index outside
/// its input. `$bmux` and `$demux` have one slice for each value of their
/// select. `$scopeinfo` has no function.
const PLAIN: [&str; 38] = [
    "$not",
    "$pos",
    "$neg",
    "$reduce_and",
    "$reduce_or",
    "$reduce_xor",
    "$reduce_xnor",
    "$reduce_bool",
    "$logic_not",
    "$logic_and",
    "$logic_or",
    "$and",
    "$or",
    "$xor",
    "$xnor",
    "$shl",
    "$shr",
    "$shift",
    "$sshl",
    "$sshr",
    "$lt",
    "$le",
    "$eq",
    "$ne",
    "$eqx",
    "$nex",
    "$ge",
    "$gt",
    "$add",
    "$sub",
    "$mul",
    "$mux",
    "$bmux",
    "$demux",
    "$concat",
    "$slice",
    "$buf",
    "$scopeinfo",
];

/// The cells that can make an `x`. The miter gives each `x` of them a
/// free value ([`super::miter::FREE`]).
pub const FREE: [&str; 4] = ["$shiftx", "$div", "$mod", "$pmux"];

/// Why a cell other than a `$dff` is a fault, or `None` for a cell of
/// [`PLAIN`] or [`FREE`]. Each other cell is a fault: state that is no plain
/// register, a memory, a free value, a property, a child, and a cell with
/// no class here, for example `$tribuf`.
fn cell_fault(kind: &str) -> Option<&'static str> {
    match kind {
        kind if PLAIN.contains(&kind) || FREE.contains(&kind) => None,
        "$pow" => Some("`yosys-smtbmc` has no model of it, and a negative exponent gives an `x`"),
        _ => Some("not in this version"),
    }
}

/// Whether each bit of the RTLIL signal `signal` is a constant 0 or 1, from
/// bit 0. A signal is a wire, a part of a wire, a constant such as `4'01x0`
/// or `-1`, or a list of them in braces with the highest part first.
fn constant_bits(signal: &str, module: &Module) -> Result<Vec<bool>> {
    let mut found = Vec::new();
    let words = signal.split_whitespace();
    let mut words = words.filter(|w| !matches!(*w, "{" | "}")).peekable();
    while let Some(word) = words.next() {
        let constant = word.starts_with(|c: char| c.is_ascii_digit() || c == '-');
        match (constant, word.split_once('\'')) {
            (true, Some((_, bits))) => {
                found.extend(bits.chars().map(|bit| matches!(bit, '0' | '1')));
                continue;
            }
            // RTLIL writes a constant of 32 bits as a decimal integer.
            (true, None) => {
                found.extend([true; 32]);
                continue;
            }
            (false, _) => {}
        }
        let width = module.width(word).context("a signal names no wire")?;
        let range = words.next_if(|w| w.starts_with('['));
        let count = match range.map(|r| r.trim_matches(['[', ']'])) {
            None => width,
            Some(range) => {
                let (high, low) = range.split_once(':').unwrap_or((range, range));
                high.parse::<usize>()? + 1 - low.parse::<usize>()?
            }
        };
        found.extend(std::iter::repeat_n(false, count));
    }
    found.reverse();
    Ok(found)
}
/// The public name of an RTLIL name, without its `\\`.
fn public(name: &str) -> Option<&str> {
    name.strip_prefix('\\')
}

/// Reads one side: `plain` is its RTLIL after `proc` and `flatten`. `clock`
/// and `reset` name the control ports of the unit. Returns the side with no bit
/// that has a reset or is free, or the fault that stops the comparison
/// before an engine runs.
pub fn read(plain: &str, clock: &str, reset: Option<&str>) -> Result<Result<Side, String>> {
    let module = parse(plain);
    let mut ports = Vec::new();
    for (name, width, direction) in &module.wires {
        match (public(name), direction.as_deref()) {
            (Some(name), Some("inout")) => return Ok(Err(format!("`{name}` is an `inout`"))),
            (Some(name), Some(direction)) => {
                ports.push((name.to_owned(), *width, direction == "input"));
            }
            _ => {}
        }
    }
    for control in [Some(clock), reset].into_iter().flatten() {
        let wanted = (control.to_owned(), 1, true);
        let Some(at) = ports.iter().position(|p| *p == wanted) else {
            return Ok(Err(format!("`{control}` is no input of one bit")));
        };
        ports.remove(at);
    }
    if module.init {
        return Ok(Err("a register has a start value".to_owned()));
    }
    if let Some(constant) = &module.unknown {
        return Ok(Err(format!("the constant `{constant}` has an `x`")));
    }
    let clocks = module.group(&format!("\\{clock}"));
    let mut registers = Vec::new();
    for cell in &module.cells {
        let (kind, fields) = cell;
        if kind != "$dff" {
            match cell_fault(kind) {
                Some(why) => return Ok(Err(format!("a cell `{kind}`: {why}"))),
                None => continue,
            }
        }
        let q = fields.get("\\Q").context("a register has no `Q`")?;
        let clk = fields.get("\\CLK").context("a register has no `CLK`")?;
        let width = module
            .width(q)
            .filter(|w| Some(&w.to_string()) == fields.get("\\WIDTH"));
        let (Some(name), Some(width)) = (public(q), width) else {
            return Ok(Err(format!("the register `{q}` is not one whole wire")));
        };
        if !clocks.contains(clk) || !is_one(cell, "\\CLK_POLARITY") {
            let text = format!("the register `{name}` is not on the rising edge of `{clock}`");
            return Ok(Err(text));
        }
        registers.push(Register {
            name: name.to_owned(),
            reset: vec![false; width],
            unset: false,
        });
    }
    Ok(Ok(Side { ports, registers }))
}

/// Marks each register bit of `side` that the reset sets. `probe` is the
/// RTLIL of [`super::engine::reset_probe`]: the side with its reset at the
/// active level, after the propagation of the constants.
pub fn resets(probe: &str, side: &mut Side) -> Result<()> {
    let module = parse(probe);
    for (kind, fields) in &module.cells {
        let (Some(q), Some(d)) = (fields.get("\\Q"), fields.get("\\D")) else {
            continue;
        };
        let register = side
            .registers
            .iter_mut()
            .find(|r| public(q) == Some(&*r.name));
        if let (true, Some(register)) = (kind == "$dff", register) {
            let constant = constant_bits(d, &module)?;
            ensure!(
                constant.len() == register.reset.len(),
                "the register `{}` changes its width",
                register.name
            );
            register.reset = constant;
        }
    }
    Ok(())
}

/// One cut of a register of the flat miter: the wire of the register, the
/// wire `own` that takes the output of its cell, and the wire `view` that
/// each reader of the register gets.
pub type Cut = (String, String, String);

/// The RTLIL `miter` of one flat module with each cut of `cuts` applied.
/// A register that is not the output of exactly one cell is an error.
pub fn cut(miter: &str, cuts: &[Cut]) -> Result<String> {
    let mut lines: Vec<String> = miter.lines().map(str::to_owned).collect();
    for (register, own, view) in cuts {
        let old = format!("    connect \\Q \\{register}");
        let mut cells = lines.iter_mut().filter(|l| **l == old);
        match (cells.next(), cells.next()) {
            (Some(line), None) => *line = format!("    connect \\Q \\{own}"),
            _ => bail!("the register `{register}` is not the output of exactly one cell"),
        }
        let close = lines.iter().rposition(|l| l == "end");
        let close = close.context("the RTLIL has no module")?;
        lines.insert(close, format!("  connect \\{register} \\{view}"));
    }
    Ok(lines.join("\n") + "\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The register `a` of two bits, with its clock through a wire of a child.
    const PLAIN: &str = "module \\m\n  wire input 1 \\clock\n  wire input 2 \\rst\n  \
        wire width 2 input 3 \\d\n  wire width 2 output 4 \\q\n  wire width 2 \\a\n  \
        wire \\u.clock\n  wire $n\n  wire $y\n  cell $dff $procdff$1\n    parameter \\WIDTH 2\n    \
        parameter \\CLK_POLARITY 1'1\n    connect \\D \\d\n    connect \\Q \\a\n    \
        connect \\CLK \\u.clock\n  end\n  connect \\u.clock \\clock\n  connect \\q \\a\n  \
        connect $n \\rst\nend\n";

    /// The side of `plain`.
    fn side(plain: &str) -> Result<Side, String> {
        read(plain, "clock", Some("rst")).unwrap()
    }

    #[test]
    fn a_side_has_its_ports() {
        let found = side(PLAIN).unwrap();
        let ports = [("d", 2, true), ("q", 2, false)].map(|(n, w, i)| (n.to_owned(), w, i));
        assert_eq!(found.ports, ports);
        assert!(!found.registers[0].reset.contains(&true));
    }

    #[test]
    fn a_bit_with_a_constant_in_the_reset_has_a_reset() {
        let mut found = side(PLAIN).unwrap();
        for (d, reset) in [
            ("{ \\d [1] 1'0 }", [true, false]),
            ("2'1x", [false, true]),
            ("{ 1'1 $n }", [false, true]),
            ("\\d", [false, false]),
        ] {
            let probe = PLAIN.replace("connect \\D \\d", &format!("connect \\D {d}"));
            resets(&probe, &mut found).unwrap();
            assert_eq!(found.registers[0].reset, reset, "{d}");
        }
        let wide = PLAIN.replace("connect \\D \\d", "connect \\D 3'000");
        assert!(resets(&wide, &mut found).is_err());
        // A constant of 32 bits is a decimal integer.
        let word = PLAIN
            .replace("width 2 \\a", "width 32 \\a")
            .replace("WIDTH 2", "WIDTH 32");
        let mut wide = side(&word).unwrap();
        resets(&word.replace("connect \\D \\d", "connect \\D 0"), &mut wide).unwrap();
        assert!(wide.registers[0].reset.iter().all(|bit| *bit));
    }

    #[test]
    fn the_map_gives_a_free_value_to_each_cell_that_can_make_an_x() {
        let map = super::super::miter::FREE.lines();
        let kinds = map.filter_map(|l| l.strip_prefix("(* techmap_celltype = \""));
        let kinds: Vec<&str> = kinds.flat_map(|l| l.split(['"', ' '])).collect();
        for kind in FREE {
            assert!(kinds.contains(&kind), "{kind}");
        }
    }

    #[test]
    fn a_side_outside_the_method_is_a_fault() {
        for (from, to, fault) in [
            (
                "\\CLK \\u.clock",
                "\\CLK \\rst",
                "the register `a` is not on the rising edge of `clock`",
            ),
            (
                "\\CLK_POLARITY 1'1",
                "\\CLK_POLARITY 1'0",
                "the register `a` is not on the rising edge of `clock`",
            ),
            (
                "cell $dff",
                "cell $adff",
                "a cell `$adff`: not in this version",
            ),
            (
                "cell $dff",
                "cell $pow",
                "a cell `$pow`: `yosys-smtbmc` has no model of it, and a negative exponent gives an `x`",
            ),
            (
                "\\Q \\a",
                "\\Q \\a [1:0]",
                "the register `\\a [1:0]` is not one whole wire",
            ),
            (
                "  wire width 2 \\a",
                "  attribute \\init 2'00\n  wire width 2 \\a",
                "a register has a start value",
            ),
            (
                "connect \\D \\d",
                "connect \\D 2'x",
                "the constant `2'x` has an `x`",
            ),
            (
                "wire input 2 \\rst",
                "wire width 2 input 2 \\rst",
                "`rst` is no input of one bit",
            ),
        ] {
            assert!(PLAIN.contains(from), "{from}");
            assert_eq!(side(&PLAIN.replace(from, to)).err().unwrap(), fault);
        }
    }

    #[test]
    fn a_cut_moves_the_cell_to_its_own_wire_and_drives_the_register() {
        let cuts =
            [("a", "own", "view")].map(|(r, o, v)| (r.to_owned(), o.to_owned(), v.to_owned()));
        let text = cut(PLAIN, &cuts).unwrap();
        assert!(text.contains("    connect \\Q \\own\n") && !text.contains("connect \\Q \\a\n"));
        assert!(
            text.ends_with("  connect $n \\rst\n  connect \\a \\view\nend\n"),
            "{text}"
        );
        let twice = PLAIN.replace("  connect \\q \\a\n", "    connect \\Q \\a\n");
        assert!(cut(&twice, &cuts).is_err());
        assert!(cut(&PLAIN.replace("\\Q \\a", "\\Q \\b"), &cuts).is_err());
    }
}
