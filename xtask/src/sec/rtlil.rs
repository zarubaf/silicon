// SPDX-License-Identifier: Apache-2.0
//! The reading of Yosys of one side, as the checks with no engine need it:
//! the ports and the registers. The input is the RTLIL text that Yosys
//! writes after `proc` and `flatten`, so each register is one cell and the
//! side is one module. A register can have an asynchronous reset (the design
//! of the Chipyard equivalence, section 4.11).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail};

/// A port of a side: its name, its width, and whether it is an input.
pub type Port = (String, usize, bool);

/// A register of a side: one wire that one cell of [`REGISTERS`] drives.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Register {
    pub name: String,
    pub width: usize,
    /// Whether the asynchronous reset of the register acts on 1, or `None`
    /// for a register with no asynchronous reset.
    pub asynchronous: Option<bool>,
}

/// The cells of a register. `$adff` and `$adffe` have an asynchronous reset
/// with a constant value.
pub const REGISTERS: [&str; 3] = ["$dff", "$adff", "$adffe"];

/// The ports without the clock and the reset, and the registers.
#[derive(Debug, PartialEq, Eq)]
pub struct Side {
    pub ports: Vec<Port>,
    pub registers: Vec<Register>,
}

/// A cell: its kind, its name, and its parameters and its connections by
/// name.
#[derive(Default)]
pub struct Cell {
    pub kind: String,
    pub name: String,
    pub params: BTreeMap<String, String>,
    pub connects: BTreeMap<String, String>,
}

impl Cell {
    /// Whether the parameter `key` is the bit 1. Yosys writes `1` or `1'1`.
    pub fn is_one(&self, key: &str) -> bool {
        matches!(self.params.get(key).map(String::as_str), Some("1" | "1'1"))
    }

    /// Whether the cell is a register with an asynchronous reset.
    pub fn is_asynchronous(&self) -> bool {
        REGISTERS[1..].contains(&self.kind.as_str())
    }
}

/// One module of an RTLIL text.
#[derive(Default)]
pub struct Module {
    /// The width and the port direction (`input`, `output`, `inout`) of each wire.
    pub wires: Vec<(String, usize, Option<String>)>,
    /// The width of each wire by its name, from the first wire of the name.
    widths: BTreeMap<String, usize>,
    pub cells: Vec<Cell>,
    /// The connections of the module, each as its words: a signal, and then
    /// the signal that drives it.
    pub links: Vec<Vec<String>>,
    /// Whether a wire has a start value.
    init: bool,
    /// The first constant with an `x` or a `z`. The reading gives each `x`
    /// a free value, so such a constant is a fault of the reading.
    unknown: Option<String>,
}

/// Whether the word `word` is a constant with an `x` or a `z`.
pub fn is_unknown(word: &str) -> bool {
    word.split_once('\'')
        .is_some_and(|(n, bits)| n.bytes().all(|b| b.is_ascii_digit()) && bits.contains(['x', 'z']))
}

/// The module of the RTLIL text `text`, which holds one module.
pub fn parse(text: &str) -> Module {
    let mut module = Module::default();
    let mut cell: Option<Cell> = None;
    for line in text.lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        let unknown = |values: &[&str]| {
            let constant = values.iter().find(|w| is_unknown(w));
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
            (["cell", kind, name], None) => {
                cell = Some(Cell {
                    kind: (*kind).to_owned(),
                    name: (*name).to_owned(),
                    ..Cell::default()
                });
            }
            (["end"], Some(_)) => module.cells.extend(cell.take()),
            (["parameter", name, value @ ..], Some(cell)) => {
                cell.params.insert((*name).to_owned(), value.join(" "));
            }
            (["connect", name, value @ ..], Some(cell)) => {
                module.unknown = module.unknown.take().or_else(|| unknown(value));
                cell.connects.insert((*name).to_owned(), value.join(" "));
            }
            (["connect", rest @ ..], None) => {
                module.unknown = module.unknown.take().or_else(|| unknown(rest));
                module
                    .links
                    .push(rest.iter().map(|w| (*w).to_owned()).collect());
            }
            _ => {}
        }
    }
    module
}

impl Module {
    /// The whole wires that the connections of the module make equal to `name`.
    pub fn group(&self, name: &str) -> BTreeSet<String> {
        let mut equal: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for link in &self.links {
            if let [a, b] = link.as_slice() {
                equal.entry(a).or_default().push(b);
                equal.entry(b).or_default().push(a);
            }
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

    /// The wires that the connections of the module make equal to one of
    /// the ports `clocks`.
    pub fn clock_wires(&self, clocks: &[&str]) -> BTreeSet<String> {
        let groups = clocks.iter().map(|c| self.group(&format!("\\{c}")));
        groups.flatten().collect()
    }

    fn width(&self, name: &str) -> Option<usize> {
        self.widths.get(name).copied()
    }
}

/// The number of words of the first signal of `words`, a connection.
pub fn first(words: &[String]) -> usize {
    if words.first().is_some_and(|w| w == "{") {
        let mut depth = 0;
        for (at, word) in words.iter().enumerate() {
            depth += usize::from(word == "{");
            depth -= usize::from(word == "}");
            if depth == 0 {
                return at + 1;
            }
        }
    }
    1 + usize::from(words.get(1).is_some_and(|w| w.starts_with('[')))
}

/// The wires of the words `words` of a signal.
pub fn wires<'a>(words: impl IntoIterator<Item = &'a str>) -> impl Iterator<Item = &'a str> {
    words.into_iter().filter(|w| w.starts_with(['\\', '$']))
}

/// The wires that each wire of `module` reads with no register between.
/// The output of a cell reads each input of the cell. A register and a
/// memory port with a clock end each path, and a memory read with no clock
/// reads its address. A register shows its asynchronous reset in the same
/// step, so its output reads that reset (the design, section 4.11).
pub fn graph(module: &Module) -> BTreeMap<&str, Vec<&str>> {
    let mut graph: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for cell in &module.cells {
        let kind = cell.kind.as_str();
        if let (true, Some(q), Some(reset)) = (
            cell.is_asynchronous(),
            cell.connects.get("\\Q"),
            cell.connects.get("\\ARST"),
        ) {
            let read: Vec<&str> = wires(reset.split_whitespace()).collect();
            for wire in wires(q.split_whitespace()) {
                graph.entry(wire).or_default().extend(&read);
            }
        }
        let state =
            REGISTERS.contains(&kind) || kind.starts_with("$memwr") || cell.is_one("\\CLK_ENABLE");
        if state || kind == "$scopeinfo" {
            continue;
        }
        let output = |port: &String| port == "\\Y" || port == "\\DATA";
        let read: Vec<&str> = cell
            .connects
            .iter()
            .filter(|(port, _)| !output(port))
            .flat_map(|(_, value)| wires(value.split_whitespace()))
            .collect();
        for (_, value) in cell.connects.iter().filter(|(port, _)| output(port)) {
            for wire in wires(value.split_whitespace()) {
                graph.entry(wire).or_default().extend(&read);
            }
        }
    }
    for link in &module.links {
        let (to, from) = link.split_at(first(link).min(link.len()));
        let from: Vec<&str> = wires(from.iter().map(String::as_str)).collect();
        for wire in wires(to.iter().map(String::as_str)) {
            graph.entry(wire).or_default().extend(&from);
        }
    }
    graph
}

/// The wires that `start` reads through `graph`.
pub fn cone<'a>(graph: &BTreeMap<&'a str, Vec<&'a str>>, start: &str) -> BTreeSet<&'a str> {
    let mut seen = BTreeSet::new();
    let mut work: Vec<&str> = graph.get(start).cloned().unwrap_or_default();
    while let Some(wire) = work.pop() {
        if seen.insert(wire) {
            work.extend(graph.get(wire).into_iter().flatten());
        }
    }
    seen
}

/// Whether the port `port` of `cell` is an output of the cell, for each cell
/// that a side or a stand-in can hold.
pub fn drives(cell: &Cell, port: &str) -> bool {
    port == "\\Y" || port == "\\Q" || (port == "\\DATA" && cell.kind.starts_with("$memrd"))
}

/// The wires that a cell outside [`PLAIN`] drives: a register, a memory
/// read, and a free value.
pub fn held(module: &Module) -> BTreeSet<&str> {
    let mut found = BTreeSet::new();
    for cell in &module.cells {
        if !PLAIN.contains(&cell.kind.as_str()) {
            let outputs = cell.connects.iter().filter(|(port, _)| drives(cell, port));
            found.extend(outputs.flat_map(|(_, value)| wires(value.split_whitespace())));
        }
    }
    found
}

/// Why the asynchronous reset of the register `cell`, which `who` names, is
/// outside the design (section 4.11), or `None`. Its reset value is a
/// constant with no `x`. Its reset reads no wire of `held` through `graph`,
/// so it is a function of the inputs of its module.
pub fn reset_fault(
    cell: &Cell,
    graph: &BTreeMap<&str, Vec<&str>>,
    held: &BTreeSet<&str>,
    who: &str,
) -> Option<String> {
    let reset = cell.connects.get("\\ARST")?;
    let value = cell.params.get("\\ARST_VALUE");
    if value.is_some_and(|v| is_unknown(v)) {
        return Some(format!("the reset value of {who} has an `x`"));
    }
    for wire in wires(reset.split_whitespace()) {
        let mut read = cone(graph, wire);
        read.insert(wire);
        if let Some(source) = read.into_iter().find(|w| held.contains(w)) {
            let source = public(source).unwrap_or(source);
            return Some(format!(
                "the asynchronous reset of {who} reads `{source}`, a register or a free value"
            ));
        }
    }
    None
}

/// The cells that are a function of two states: each output bit is 0 or 1
/// when each input bit is 0 or 1. `$shift` gives 0 for an index outside
/// its input. `$bmux` and `$demux` have one slice for each value of their
/// select. `$scopeinfo` has no function.
pub const PLAIN: [&str; 38] = [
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

/// Why a cell other than a register is a fault, or `None` for a cell of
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

/// The public name of an RTLIL name, without its `\\`.
fn public(name: &str) -> Option<&str> {
    name.strip_prefix('\\')
}

/// Reads one side: `plain` is its RTLIL after `proc` and `flatten`. `clocks`
/// and `reset` name the control ports of the unit. Returns the side, or the
/// fault that stops the comparison before an engine runs. A start value of
/// a register is a fault: a `power-on` line would force the value of its
/// partner, and a value on one side would then remove behaviors of the
/// other side. An asynchronous reset is a fault where [`reset_fault`] gives
/// one.
pub fn read(plain: &str, clocks: &[&str], reset: Option<&str>) -> Result<Result<Side, String>> {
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
    for control in clocks.iter().copied().chain(reset) {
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
    let clock_wires = module.clock_wires(clocks);
    let (graph, held) = if module.cells.iter().any(Cell::is_asynchronous) {
        (graph(&module), held(&module))
    } else {
        Default::default()
    };
    let mut registers = Vec::new();
    for cell in &module.cells {
        let (kind, fields) = (&cell.kind, &cell.connects);
        if !REGISTERS.contains(&kind.as_str()) {
            match cell_fault(kind) {
                Some(why) => return Ok(Err(format!("a cell `{kind}`: {why}"))),
                None => continue,
            }
        }
        let q = fields.get("\\Q").context("a register has no `Q`")?;
        let clk = fields.get("\\CLK").context("a register has no `CLK`")?;
        let width = module
            .width(q)
            .filter(|w| Some(&w.to_string()) == cell.params.get("\\WIDTH"));
        let (Some(name), Some(width)) = (public(q), width) else {
            return Ok(Err(format!("the register `{q}` is not one whole wire")));
        };
        if !clock_wires.contains(clk) || !cell.is_one("\\CLK_POLARITY") {
            let clocks = clocks.join("` or `");
            let text = format!("the register `{name}` is not on the rising edge of `{clocks}`");
            return Ok(Err(text));
        }
        let who = format!("the register `{name}`");
        if let Some(fault) = reset_fault(cell, &graph, &held, &who) {
            return Ok(Err(fault));
        }
        let asynchronous = cell.is_asynchronous();
        registers.push(Register {
            name: name.to_owned(),
            width,
            asynchronous: asynchronous.then(|| cell.is_one("\\ARST_POLARITY")),
        });
    }
    if let Some(clock) = clocks.iter().find(|c| read_as_data(&module, c)) {
        return Ok(Err(format!("the clock `{clock}` is read as data")));
    }
    Ok(Ok(Side { ports, registers }))
}

/// Whether a signal other than the clock pin of a register reads the clock
/// `clock` of `module`. In steps, a register reads its inputs in the step
/// before the edge of its clock (`clk2fflogic`). A register that reads its
/// own clock then reads 0, and a simulator reads 1 (the design, section
/// 4.10). In cycles, the engines do not give the clock a free value either
/// (`clock_data_one`). Thus a clock can drive only clock pins and outputs of
/// the side, with no cell between.
fn read_as_data(module: &Module, clock: &str) -> bool {
    let group = module.group(&format!("\\{clock}"));
    let read = |value: &str| value.split_whitespace().any(|w| group.contains(w));
    let cells = module.cells.iter().flat_map(|cell| {
        let clock = REGISTERS.contains(&cell.kind.as_str());
        let data = move |(port, _): &(&String, &String)| !clock || *port != "\\CLK";
        cell.connects.iter().filter(data)
    });
    let links = module.links.iter().filter(|link| link.len() != 2);
    cells.map(|(_, value)| value.as_str()).any(read)
        || links.flatten().any(|word| group.contains(word))
}

/// One cut of a register of the flat miter: the wire of the register, the
/// wire `own` that takes the output of its cell, and the wire `view` that
/// each reader of the register gets. For a register with an asynchronous
/// reset, the last wire takes the reset of its cell.
pub type Cut = (String, String, String, Option<String>);

/// The RTLIL `miter` of one flat module with each cut of `cuts` applied.
/// A register that is not the output of exactly one cell is an error. One
/// pass over the lines finds the cell of each register and its asynchronous
/// reset, so the cost grows with the text and the cuts, not with their
/// product.
pub fn cut(miter: &str, cuts: &[Cut]) -> Result<String> {
    const OUTPUT: &str = "    connect \\Q \\";
    let mut lines: Vec<&str> = miter.lines().collect();
    let mut found: Vec<(&str, usize, Option<&str>)> = Vec::new();
    // The reset of the current cell, and its registers by their index in `found`.
    let (mut reset, mut cell): (Option<&str>, Vec<usize>) = (None, Vec::new());
    for (at, line) in lines.iter().enumerate() {
        if line.starts_with("  cell ") {
            (reset, cell) = (None, Vec::new());
        } else if let Some(signal) = line.strip_prefix("    connect \\ARST ") {
            reset = Some(signal);
            for i in &cell {
                found[*i].2 = reset;
            }
        } else if let Some(register) = line.strip_prefix(OUTPUT) {
            cell.push(found.len());
            found.push((register, at, reset));
        }
    }
    let mut cells: BTreeMap<&str, Vec<(usize, Option<&str>)>> = BTreeMap::new();
    for (register, at, reset) in found {
        cells.entry(register).or_default().push((at, reset));
    }
    let close = lines.iter().rposition(|l| *l == "end");
    let mut outputs = Vec::new();
    let mut views = Vec::new();
    for (register, own, view, wire) in cuts {
        // A second cut of one register finds no cell, as its line has changed.
        let found = cells.remove(register.as_str());
        let Some([(line, reset)]) = found.as_deref() else {
            bail!("the register `{register}` is not the output of exactly one cell");
        };
        close.context("the RTLIL has no module")?;
        outputs.push((*line, format!("{OUTPUT}{own}")));
        views.push(format!("  connect \\{register} \\{view}"));
        if let Some(wire) = wire {
            let reset = reset.with_context(|| format!("the register `{register}` has no reset"))?;
            views.push(format!("  connect \\{wire} {reset}"));
        }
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
        read(plain, &["clock"], Some("rst")).unwrap()
    }

    #[test]
    fn a_side_has_its_ports() {
        let found = side(PLAIN).unwrap();
        let ports = [("d", 2, true), ("q", 2, false)].map(|(n, w, i)| (n.to_owned(), w, i));
        assert_eq!(found.ports, ports);
        let register = Register {
            name: "a".to_owned(),
            width: 2,
            asynchronous: None,
        };
        assert_eq!(found.registers, [register]);
    }

    /// `PLAIN` with an asynchronous reset of `a` from `reset`, which acts on
    /// the level `level`.
    fn asynchronous(reset: &str, level: char) -> String {
        let cell = format!(
            "cell $adff $procdff$1\n    parameter \\ARST_POLARITY 1'{level}\n    \
             parameter \\ARST_VALUE 2'01\n    connect \\ARST {reset}\n"
        );
        PLAIN.replace("cell $dff $procdff$1\n", &cell)
    }

    #[test]
    fn an_asynchronous_reset_is_a_function_of_the_inputs() {
        let found = side(&asynchronous("\\rst", '0')).unwrap();
        assert_eq!(found.registers[0].asynchronous, Some(false));
        // The reading of Verilog gives no `$adffe`, but a cell of RTLIL can.
        let enable = asynchronous("\\rst", '1').replace("cell $adff ", "cell $adffe ");
        assert_eq!(side(&enable).unwrap().registers[0].asynchronous, Some(true));
        // Two inputs through a connection and a cell of `PLAIN`.
        let or = "  connect $n \\rst\n  cell $or $o\n    connect \\A $n\n    \
                  connect \\B \\d [0]\n    connect \\Y $y\n  end\n";
        let mixed = asynchronous("$y", '1').replace("  connect $n \\rst\n", or);
        assert_eq!(side(&mixed).unwrap().registers[0].asynchronous, Some(true));
        let fault = |source: &str| {
            format!(
                "the asynchronous reset of the register `a` reads `{source}`, a register or a free value"
            )
        };
        assert_eq!(side(&asynchronous("\\a [0]", '1')).err(), Some(fault("a")));
        let any = "  cell $anyseq $f\n    parameter \\WIDTH 1\n    connect \\Y $n\n  end\n";
        let free = asynchronous("$n", '1').replace("  connect $n \\rst\n", any);
        assert_eq!(side(&free).err(), Some(fault("$n")));
        let unknown = asynchronous("\\rst", '1').replace("2'01", "2'x1");
        let fault = "the reset value of the register `a` has an `x`";
        assert_eq!(side(&unknown).err().as_deref(), Some(fault));
        // A reset from the clock reads the clock as data.
        let data = side(&asynchronous("\\clock", '1')).err();
        assert_eq!(data.as_deref(), Some("the clock `clock` is read as data"));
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
                "cell $aldff",
                "a cell `$aldff`: not in this version",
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
    fn a_register_can_be_on_each_clock_and_a_clock_is_no_data() {
        let two = PLAIN.replace(
            "wire input 2 \\rst",
            "wire input 2 \\rst\n  wire input 5 \\clock_b",
        );
        let on_b = two.replace("\\CLK \\u.clock", "\\CLK \\clock_b");
        let read = |plain: &str| read(plain, &["clock", "clock_b"], Some("rst")).unwrap();
        assert_eq!(read(&on_b).unwrap().registers.len(), 1);
        let fault = "the register `a` is not on the rising edge of `clock` or `clock_b`";
        let other = on_b.replace("\\CLK \\clock_b", "\\CLK \\rst");
        assert_eq!(read(&other).err().unwrap(), fault);
        // A clock may reach an output with no cell between.
        let output = two.replace("wire width 2 output 4 \\q", "wire output 4 \\q");
        let shown = output.replace("connect \\q \\a", "connect \\q \\clock_b");
        assert!(read(&shown).is_ok());
        for (from, to) in [
            ("connect \\D \\d", "connect \\D { \\clock_b \\clock_b }"),
            ("connect $n \\rst", "connect $n { \\clock_b }"),
        ] {
            let data = two.replace(from, to);
            let fault = "the clock `clock_b` is read as data";
            assert_eq!(read(&data).err().unwrap(), fault);
            // One clock is no free value of the engines either.
            let one = super::read(&on_b.replace(from, to), &["clock_b"], Some("rst")).unwrap();
            assert_eq!(one.err().unwrap(), fault, "{to}");
        }
    }

    #[test]
    fn a_cut_moves_the_cell_to_its_own_wire_and_drives_the_register() {
        let cuts = [("a", "own", "view")]
            .map(|(r, o, v)| (r.to_owned(), o.to_owned(), v.to_owned(), None));
        let text = cut(PLAIN, &cuts).unwrap();
        assert!(text.contains("    connect \\Q \\own\n") && !text.contains("connect \\Q \\a\n"));
        assert!(
            text.ends_with("  connect $n \\rst\n  connect \\a \\view\nend\n"),
            "{text}"
        );
        let twice = PLAIN.replace("  connect \\q \\a\n", "    connect \\Q \\a\n");
        assert!(cut(&twice, &cuts).is_err());
        assert!(cut(&PLAIN.replace("\\Q \\a", "\\Q \\b"), &cuts).is_err());
        // The cut of a register with an asynchronous reset connects the reset.
        let mut reset = cuts.clone();
        reset[0].3 = Some("reset".to_owned());
        let text = cut(&asynchronous("\\rst", '1'), &reset).unwrap();
        assert!(text.contains("  connect \\a \\view\n  connect \\reset \\rst\n"));
        let error = cut(PLAIN, &reset).err().unwrap().to_string();
        assert_eq!(error, "the register `a` has no reset");
    }
}
