// SPDX-License-Identifier: Apache-2.0
//! The reading of Yosys of one side, as the checks with no engine need it:
//! the ports, the registers, and the bits that the reset sets. The input is
//! the RTLIL text that Yosys writes after `proc` and `flatten`, so each
//! register is one cell and the side is one module.
//!
//! A register bit **has a reset** when, after `opt_dff`, a cell `$sdff` or
//! `$sdffe` drives it, the cell acts on a reset of 1, and its `SRST` input is
//! the reset port of the unit. An OR with the reset port as an input counts
//! as the reset port too: it is 1 when the reset is 1. In both cells the
//! reset wins over the enable. `opt_dff` makes such a cell from a
//! multiplexer with a constant input before the register. Thus `if (reset)
//! r <= 0; else ...` in an `always` block and `r <= reset ? 0 : d` give the
//! same cell. For a register with a second condition for the same constant,
//! `opt_dff` makes a `$reduce_or` of the two conditions. A cell `$sdffce` is
//! no reset here, because its reset needs the enable. A reset in other logic
//! before a register, for example `d & ~reset`, is invisible to this
//! reading: the bit counts as a bit with no reset.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail};

/// A port of a side: its name, its width, and whether it is an input.
pub type Port = (String, usize, bool);

/// A register of a side: one wire that one `$dff` cell drives.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Register {
    pub name: String,
    /// Whether each bit has a reset, from bit 0.
    pub reset: Vec<bool>,
}

impl Register {
    pub fn has_reset(&self) -> bool {
        self.reset.contains(&true)
    }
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
/// when each input bit is 0 or 1. `$scopeinfo` has no function.
const PLAIN: [&str; 35] = [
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
    "$concat",
    "$slice",
    "$buf",
    "$scopeinfo",
];

/// Why a cell other than a `$dff` is a fault, or `None` for a cell of
/// [`PLAIN`]. A cell that can make an `x` is a fault, because the engines
/// give an `x` different values: `yosys-smtbmc` reads 0, and `abc pdr` reads
/// a free value. Each other cell is a fault too: state that is no plain
/// register, a memory, a free value, a property, a child, and a cell with no
/// class here, for example `$pow`, `$bmux`, `$demux`, and `$tribuf`.
fn cell_fault(cell: &Cell) -> Option<&'static str> {
    let (kind, fields) = cell;
    let number = |key| fields.get(key).and_then(|v| v.parse::<u32>().ok());
    let b = fields.get("\\B").map_or("", String::as_str);
    match kind.as_str() {
        kind if PLAIN.contains(&kind) => None,
        "$shift" | "$shiftx" => {
            // A signed index with a constant 0 as its first bit is never negative.
            let padded = b.starts_with("{ 1'0 ");
            let inside = || {
                let index = number("\\B_WIDTH")?.checked_sub(u32::from(padded))?;
                let last = 1_u32
                    .checked_shl(index)?
                    .checked_add(number("\\Y_WIDTH")?)?
                    - 1;
                let unsigned = padded || !is_one(cell, "\\B_SIGNED");
                Some(unsigned && last <= number("\\A_WIDTH")?)
            };
            (inside() != Some(true)).then_some("an index past the width gives an `x`")
        }
        "$div" | "$mod" | "$divfloor" | "$modfloor" => {
            let constant = b.split_once('\'').map_or(b, |(_, bits)| bits);
            let nonzero =
                constant.contains(|c| c != '0') && constant.bytes().all(|c| c.is_ascii_digit());
            (!nonzero).then_some("a divisor of 0 gives an `x`")
        }
        "$pmux" => Some("two selects at 1 give an `x`"),
        _ => Some("not in this version"),
    }
}

/// The bits `(wire, index)` of a signal of RTLIL: a wire, a part of a wire,
/// or a list of them in braces.
fn bits(signal: &str, module: &Module) -> Result<Vec<(String, usize)>> {
    let mut found = Vec::new();
    let words = signal.split_whitespace();
    let mut words = words.filter(|w| !matches!(*w, "{" | "}")).peekable();
    while let Some(name) = words.next() {
        let width = module.width(name).context("a signal names no wire")?;
        let range = words.next_if(|w| w.starts_with('['));
        let (high, low) = match range.map(|r| r.trim_matches(['[', ']'])) {
            None => (width - 1, 0),
            Some(range) => {
                let (high, low) = range.split_once(':').unwrap_or((range, range));
                (high.parse()?, low.parse()?)
            }
        };
        found.extend((low..=high).map(|bit| (name.to_owned(), bit)));
    }
    Ok(found)
}

/// The public name of an RTLIL name, without its `\\`.
fn public(name: &str) -> Option<&str> {
    name.strip_prefix('\\')
}

/// Reads one side: `plain` is its RTLIL after `proc` and `flatten`, and
/// `classes` is the same design after `opt_dff`. `clock` and `reset` name
/// the two ports of the unit. Returns the side, or the fault that stops the
/// comparison before an engine runs.
pub fn read(plain: &str, classes: &str, clock: &str, reset: &str) -> Result<Result<Side, String>> {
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
    for control in [clock, reset] {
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
            match cell_fault(cell) {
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
        });
    }
    let classes = parse(classes);
    let mut resets = classes.group(&format!("\\{reset}"));
    let mut grown = true;
    while std::mem::take(&mut grown) {
        for cell in &classes.cells {
            let (kind, fields) = cell;
            let bit = kind == "$or" && is_one(cell, "\\A_WIDTH") && is_one(cell, "\\B_WIDTH");
            let or = bit || matches!(kind.as_str(), "$reduce_or" | "$logic_or");
            let reads = |key| {
                let words = fields.get(key).map(|s| s.split(' '));
                words.is_some_and(|mut words| words.any(|w| resets.iter().any(|r| r == w)))
            };
            // Each name of `resets` is a wire of one bit, so a word is the whole signal.
            let y = fields.get("\\Y").filter(|y| classes.width(y) == Some(1));
            let y = y.filter(|y| !resets.contains(y));
            if let (true, Some(y)) = (or && (reads("\\A") || reads("\\B")), y) {
                resets.extend(classes.group(y));
                grown = true;
            }
        }
    }
    for cell in &classes.cells {
        let (kind, fields) = cell;
        let srst = fields.get("\\SRST").is_some_and(|s| resets.contains(s));
        if matches!(kind.as_str(), "$sdff" | "$sdffe") && srst && is_one(cell, "\\SRST_POLARITY") {
            let q = fields.get("\\Q").context("a register has no `Q`")?;
            for (wire, bit) in bits(q, &classes)? {
                let mut named = registers
                    .iter_mut()
                    .filter(|r| public(&wire) == Some(&*r.name));
                if let Some(flag) = named.next().and_then(|r| r.reset.get_mut(bit)) {
                    *flag = true;
                }
            }
        }
    }
    Ok(Ok(Side { ports, registers }))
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

    /// The cells of `opt_dff` for [`PLAIN`]: bit 0 of `a` has a reset, which
    /// is an OR of `d [0]` and an alias of the reset port.
    const CELLS: &str = "  cell $reduce_or $auto$0\n    connect \\A { \\d [0] $n }\n    \
        connect \\Y $y\n  end\n  cell $sdff $auto$1\n    \
        parameter \\SRST_POLARITY 1\n    connect \\SRST $y\n    connect \\Q \\a [0]\n  end\n  \
        cell $dff $auto$2\n    connect \\Q \\a [1]\n  end\n";

    /// The side of `plain`, with `cells` as its cells after `opt_dff`.
    fn side(plain: &str, cells: &str) -> Result<Side, String> {
        let (before, rest) = PLAIN.split_once("  cell").unwrap();
        let (_, after) = rest.split_once("  end\n").unwrap();
        read(plain, &format!("{before}{cells}{after}"), "clock", "rst").unwrap()
    }

    #[test]
    fn a_side_has_its_ports_and_the_reset_of_each_register_bit() {
        let found = side(PLAIN, CELLS).unwrap();
        let ports = [("d", 2, true), ("q", 2, false)].map(|(n, w, i)| (n.to_owned(), w, i));
        assert_eq!(found.ports, ports);
        let a = Register {
            name: "a".to_owned(),
            reset: vec![true, false],
        };
        assert_eq!(found.registers, [a]);
        for (from, to) in [
            ("$sdff", "$sdffce"),
            ("$reduce_or", "$reduce_and"),
            ("{ \\d [0] $n }", "{ \\d [0] \\d [1] }"),
            ("\\SRST_POLARITY 1", "\\SRST_POLARITY 0"),
        ] {
            let found = side(PLAIN, &CELLS.replace(from, to)).unwrap();
            assert!(!found.registers[0].has_reset(), "{to}");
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
            assert_eq!(side(&PLAIN.replace(from, to), CELLS).err().unwrap(), fault);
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
