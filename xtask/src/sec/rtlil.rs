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

use std::collections::{BTreeMap, BTreeSet};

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
    /// The width of each wire by its name, from the first wire of the name.
    widths: BTreeMap<String, usize>,
    cells: Vec<Cell>,
    /// The connections of the module between two whole wires.
    aliases: Vec<(String, String)>,
    /// Each signal that a connection of the module or the output `Y` of a
    /// cell drives, with a signal that it reads.
    links: Vec<(String, String)>,
    /// Whether a wire has a start value.
    init: bool,
    /// The first constant with an `x` or a `z`. The reading gives each `x`
    /// a free value, so such a constant is a fault of the reading.
    unknown: Option<String>,
}

fn parse(text: &str) -> Module {
    let mut module = Module::default();
    let mut cell: Option<Cell> = None;
    // The signals of the connections of the cell `cell`.
    let mut pins: Vec<String> = Vec::new();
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
                module.widths.entry(wire.0.clone()).or_insert(wire.1);
                module.wires.push(wire);
            }
            (["cell", kind, _], None) => cell = Some(((*kind).to_owned(), BTreeMap::new())),
            (["end"], Some((kind, fields))) => {
                if kind != "$dff" {
                    let output = fields.get("\\Y").cloned().unwrap_or_default();
                    let pins = pins.drain(..).filter(|pin| *pin != output);
                    module.links.extend(pins.map(|pin| (output.clone(), pin)));
                }
                pins.clear();
                module.cells.extend(cell.take());
            }
            ([key @ ("parameter" | "connect"), name, value @ ..], Some((_, fields))) => {
                if *key == "connect" {
                    module.unknown = module.unknown.take().or_else(|| unknown(value));
                    pins.push(value.join(" "));
                }
                fields.insert((*name).to_owned(), value.join(" "));
            }
            (["connect", rest @ ..], None) => {
                module.unknown = module.unknown.take().or_else(|| unknown(rest));
                if let [a, b] = rest {
                    module.aliases.push(((*a).to_owned(), (*b).to_owned()));
                }
                if let Some(at) = signal_end(rest) {
                    let (driven, read) = rest.split_at(at);
                    module.links.push((driven.join(" "), read.join(" ")));
                }
            }
            _ => {}
        }
    }
    module
}

/// The count of the words of the first signal of the words `words`: a
/// wire with its range, a constant, or a list in braces.
fn signal_end(words: &[&str]) -> Option<usize> {
    if words.first() != Some(&"{") {
        let range = words.get(1).is_some_and(|w| w.starts_with('['));
        return (!words.is_empty()).then_some(if range { 2 } else { 1 });
    }
    let mut depth = 0_usize;
    for (at, word) in words.iter().enumerate() {
        match *word {
            "{" => depth += 1,
            "}" => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Some(at + 1);
        }
    }
    None
}

/// The names of the wires of the RTLIL signal `signal`.
fn wires(signal: &str) -> impl Iterator<Item = &str> {
    signal
        .split_whitespace()
        .filter(|w| w.starts_with(['\\', '$']))
}

impl Module {
    /// The whole wires that the connections of the module make equal to `name`.
    fn group(&self, name: &str) -> BTreeSet<String> {
        let mut equal: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (a, b) in &self.aliases {
            equal.entry(a).or_default().push(b);
            equal.entry(b).or_default().push(a);
        }
        let mut group = BTreeSet::from([name.to_owned()]);
        let mut work = vec![name];
        while let Some(member) = work.pop() {
            for other in equal.get(member).into_iter().flatten() {
                if group.insert((*other).to_owned()) {
                    work.push(other);
                }
            }
        }
        group
    }

    fn width(&self, name: &str) -> Option<usize> {
        self.widths.get(name).copied()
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

/// The cell of a free value in each cycle. The reading of a side gives one
/// to each `x` constant ([`super::engine::read_side`]).
const ANY: &str = "$anyseq";

/// Why a cell other than a `$dff` is a fault, or `None` for a cell of
/// [`PLAIN`] or [`FREE`], or [`ANY`]. Each other cell is a fault: state that
/// is no plain register, a memory that the reading did not map, a free value
/// of another kind, a property, a child, and a cell with no class here, for
/// example `$tribuf`.
fn cell_fault(kind: &str) -> Option<&'static str> {
    match kind {
        kind if PLAIN.contains(&kind) || FREE.contains(&kind) || kind == ANY => None,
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
    let mut by_name = BTreeMap::new();
    for (at, register) in side.registers.iter().enumerate() {
        by_name.entry(register.name.clone()).or_insert(at);
    }
    for (kind, fields) in &module.cells {
        let (Some(q), Some(d)) = (fields.get("\\Q"), fields.get("\\D")) else {
            continue;
        };
        let at = public(q).and_then(|name| by_name.get(name));
        let register = at.and_then(|at| side.registers.get_mut(*at));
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

/// The registers of the side `plain` whose cone holds the input `input`.
/// The cone of a register is the set of wires that the inputs `D` and `CLK`
/// of its cell read through cells and connections, up to the outputs of
/// registers. It is a set of whole wires, so it holds each wire on which the
/// next value depends, and more. Thus an input outside the cone does not
/// change the next value of the register, for any state and any other input.
/// The search runs once, forward from the input. Each cell other than a
/// register must be a cell of [`PLAIN`], [`FREE`], or [`ANY`], whose one
/// output is `Y`.
pub fn read_by(plain: &str, input: &str) -> Result<BTreeSet<String>> {
    let module = parse(plain);
    let mut kinds = module.cells.iter().map(|c| c.0.as_str());
    if let Some(kind) = kinds.find(|k| *k != "$dff" && cell_fault(k).is_some()) {
        bail!("the cone of a register has a cell `{kind}`");
    }
    let mut readers: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (driven, read) in &module.links {
        for wire in wires(read) {
            readers.entry(wire).or_default().extend(wires(driven));
        }
    }
    let start = format!("\\{input}");
    let mut found = vec![start.as_str()];
    let mut seen: BTreeSet<&str> = found.iter().copied().collect();
    while let Some(wire) = found.pop() {
        for reader in readers.get(wire).into_iter().flatten() {
            if seen.insert(reader) {
                found.push(reader);
            }
        }
    }
    let mut registers = BTreeSet::new();
    for (_, fields) in module.cells.iter().filter(|c| c.0 == "$dff") {
        let pins = ["\\D", "\\CLK"].iter().filter_map(|pin| fields.get(*pin));
        let mut cone = pins.flat_map(|signal| wires(signal));
        let q = fields.get("\\Q").and_then(|q| public(q));
        if let (true, Some(q)) = (cone.any(|wire| seen.contains(wire)), q) {
            registers.insert(q.to_owned());
        }
    }
    Ok(registers)
}

/// One cut of a register of the flat miter: the wire of the register, the
/// wire `own` that takes the output of its cell, and the wire `view` that
/// each reader of the register gets.
pub type Cut = (String, String, String);

/// The RTLIL `miter` of one flat module with each cut of `cuts` applied.
/// A register that is not the output of exactly one cell is an error. One
/// pass over the lines finds the cell of each register, so the cost grows
/// with the text and the cuts, not with their product.
pub fn cut(miter: &str, cuts: &[Cut]) -> Result<String> {
    const OUTPUT: &str = "    connect \\Q \\";
    let mut lines: Vec<&str> = miter.lines().collect();
    let mut cells: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (at, line) in lines.iter().enumerate() {
        if let Some(register) = line.strip_prefix(OUTPUT) {
            cells.entry(register).or_default().push(at);
        }
    }
    let close = lines.iter().rposition(|l| *l == "end");
    let mut outputs = Vec::new();
    let mut views = Vec::new();
    for (register, own, view) in cuts {
        // A second cut of one register finds no cell, as its line has changed.
        let found = cells.remove(register.as_str());
        let Some([line]) = found.as_deref() else {
            bail!("the register `{register}` is not the output of exactly one cell");
        };
        close.context("the RTLIL has no module")?;
        outputs.push((*line, format!("{OUTPUT}{own}")));
        views.push(format!("  connect \\{register} \\{view}"));
    }
    for (line, text) in &outputs {
        lines[*line] = text.as_str();
    }
    if let Some(close) = close {
        lines.splice(close..close, views.iter().map(String::as_str));
    }
    let mut text = lines.join("\n");
    text.push('\n');
    Ok(text)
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
    fn a_free_value_is_no_fault() {
        let free = PLAIN.replace(
            "  connect $n \\rst\n",
            "  cell $anyseq $f\n    parameter \\WIDTH 1\n    connect \\Y $n\n  end\n",
        );
        assert!(free.contains("$anyseq"));
        assert!(side(&free).is_ok());
        assert!(read_by(&free, "rst").unwrap().is_empty());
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
    fn the_cone_of_a_register_holds_each_wire_that_its_next_value_reads() {
        // `D` reads `\d`, and only `$n` reads the reset.
        assert!(read_by(PLAIN, "rst").unwrap().is_empty());
        assert_eq!(
            read_by(PLAIN, "d").unwrap(),
            BTreeSet::from(["a".to_owned()])
        );
        let mux = "  cell $mux $m\n    parameter \\WIDTH 2\n    connect \\A \\d\n    \
            connect \\B 2'00\n    connect \\S $y\n    connect \\Y $w\n  end\n";
        let through = |link: &str| {
            let text = PLAIN
                .replace("connect \\D \\d", "connect \\D $w")
                .replace("  wire $y\n", "  wire $y\n  wire width 2 $w\n")
                .replace(
                    "  connect $n \\rst\n",
                    &format!("  connect $n \\rst\n{link}{mux}"),
                );
            !read_by(&text, "rst").unwrap().is_empty()
        };
        // Through a connection and the select of a cell, also in a part of a list.
        assert!(through("  connect $y $n\n"));
        assert!(through("  connect { $y \\u.clock } { $n \\clock }\n"));
        assert!(through("  connect $y [0] \\rst\n"));
        // A register stops the cone: the reset reaches `$y` only through `a` itself.
        assert!(!through("  connect $y \\a [0]\n"));
        // The cone does not run backwards through a connection or a cell.
        assert!(!through("  connect $n $y\n"));
        let other = PLAIN.replace("cell $dff", "cell $adff");
        assert!(read_by(&other, "rst").is_err());
    }

    #[test]
    fn a_signal_ends_after_its_range_or_its_list() {
        let words = |text: &'static str| -> Vec<&'static str> { text.split(' ').collect() };
        assert_eq!(signal_end(&words("\\a [1:0] \\b")), Some(2));
        assert_eq!(signal_end(&words("\\a \\b")), Some(1));
        assert_eq!(signal_end(&words("{ \\a { 1'0 \\b } } \\c")), Some(7));
        assert_eq!(signal_end(&words("{ \\a")), None);
        assert_eq!(signal_end(&[]), None);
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
