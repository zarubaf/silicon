// SPDX-License-Identifier: Apache-2.0
//! The child stand-ins of a pair (the design of the Chipyard equivalence,
//! section 4.8). A line `child u v` of the map names an instance of each
//! side. The reading keeps the module of each such instance, and it removes
//! the instance before `flatten` and `memory_map` ([`super::engine`]). Each
//! input pin of the instance becomes an output of the side, and each output
//! pin becomes an input. The miter gives each output pin of the child one
//! free value in each cycle, on both sides, and it asserts that each input
//! pin is equal on the two sides in each cycle ([`super::miter`]).
//!
//! The stand-in is sound only for two instances of one function. This
//! version permits a child only when its two modules have the same text,
//! and only when the text has no source of a free value ([`Kept`]). A box
//! is a fault too, as the text of a box is not its body. The
//! union of the combinational paths through the stand-ins of the two sides
//! must have no cycle ([`cycle`]).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result};

use super::rtlil::{
    Cell, FREE, Module, PLAIN, Port, REGISTERS, cone, drives, first, graph, held, is_unknown,
    parse, reset_fault, wires,
};

/// The state cells that a child can hold: a register, and the ports of a
/// memory. Each other cell kind outside [`PLAIN`] is a fault of a child.
const STATE: [&str; 7] = [
    "$dff",
    "$adff",
    "$adffe",
    "$memrd",
    "$memrd_v2",
    "$memwr",
    "$memwr_v2",
];

/// A pin of a stand-in: the index of its `child` line and its name.
pub type Pin = (usize, String);

/// The text of each module of the RTLIL text `text`, by its name. The text
/// of a module starts with its line `module`.
fn blocks(text: &str) -> BTreeMap<&str, String> {
    let mut found = BTreeMap::new();
    let mut current: Option<(&str, String)> = None;
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("module ") {
            current = Some((name, String::new()));
        }
        if let Some((_, block)) = current.as_mut() {
            block.push_str(line);
            block.push('\n');
        }
        if line == "end" {
            found.extend(current.take());
        }
    }
    found
}

/// The hierarchy `hier` with the attribute `keep_hierarchy` on the module of
/// each instance of `paths`, and the name of each such module. `top` is the
/// top module. A path names an instance below the top, with a `.` between
/// the levels. Returns the fault of a path that names no instance.
pub fn keep(hier: &str, top: &str, paths: &[&str]) -> Result<(String, Vec<String>), String> {
    let blocks = blocks(hier);
    let mut kinds = Vec::new();
    for path in paths {
        let plain = |part: &str| {
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '$';
            !part.is_empty() && part.chars().all(word)
        };
        if !path.split('.').all(plain) {
            return Err(format!("`{path}` is no path of an instance"));
        }
        let mut kind = format!("\\{top}");
        for part in path.split('.') {
            let cells = blocks.get(kind.as_str()).map(|b| parse(b).cells);
            let found = cells
                .into_iter()
                .flatten()
                .find(|c| c.name == format!("\\{part}"));
            let found = found.filter(|c| blocks.contains_key(c.kind.as_str()));
            let Some(cell) = found else {
                return Err(format!("`{path}` is no instance of a module"));
            };
            kind = cell.kind;
        }
        kinds.push(kind);
    }
    Ok((mark(hier, &kinds), kinds))
}

/// The hierarchy `hier` with the attribute `keep_hierarchy` on each module
/// of `kinds`. `flatten` then puts each level below such a module into it,
/// and it does not put the module into its parent.
pub fn mark(hier: &str, kinds: &[String]) -> String {
    let mut text = String::new();
    for line in hier.lines() {
        if line
            .strip_prefix("module ")
            .is_some_and(|n| kinds.iter().any(|k| k == n))
        {
            text.push_str("attribute \\keep_hierarchy 1\n");
        }
        text.push_str(line);
        text.push('\n');
    }
    text
}

/// The module of a stand-in, as the side keeps it after `proc` and after
/// `flatten` below it.
#[derive(Clone)]
pub struct Kept {
    /// The pins, each an input or an output of the child.
    pub pins: Vec<Port>,
    /// The pins that clock a register or a memory port of the child.
    pub clocks: BTreeSet<String>,
    /// The text without source positions, with each private name of Yosys
    /// replaced by its number of first use. Two equal texts are one netlist.
    text: String,
    /// The input pins that each output pin reads with no register between.
    deps: BTreeMap<String, BTreeSet<String>>,
    /// Why the module cannot be a stand-in: a box, a cell of no known kind,
    /// or a register that is not on the rising edge of a pin.
    pub fault: Option<String>,
    /// The first source of a free value in the module: an `x`, a cell of
    /// [`FREE`], a memory read that can be outside the range, or an output
    /// bit with no driver. Two copies of such a text are not one function.
    pub free: Option<String>,
    /// Whether a register of the module has an asynchronous reset. The pair
    /// then runs in steps (the design, section 4.11).
    pub asynchronous: bool,
}

/// The module `kind` of the RTLIL text `text`, which [`keep`] kept.
pub fn kept(text: &str, kind: &str) -> Result<Kept> {
    let blocks = blocks(text);
    let block = blocks.get(kind).context("no kept module")?;
    let module = parse(block);
    let mut pins = Vec::new();
    for (name, width, direction) in &module.wires {
        if let (Some(name), Some(direction)) = (name.strip_prefix('\\'), direction) {
            pins.push((name.to_owned(), *width, direction == "input"));
        }
    }
    let inputs: BTreeSet<String> = pins
        .iter()
        .filter(|p| p.2)
        .map(|p| format!("\\{}", p.0))
        .collect();
    let graph = graph(&module);
    let (clocks, fault, free) = if let Some(key) = boxed(text, kind) {
        let fault = format!("the attribute `{key}`: the module is a box");
        (BTreeSet::new(), Some(fault), None)
    } else {
        let (clocks, fault, free) = check(&module, block, &inputs, &graph);
        (clocks, fault, free.or_else(|| undriven(&module)))
    };
    let mut deps = BTreeMap::new();
    for (name, _, _) in pins.iter().filter(|p| !p.2) {
        let cone = cone(&graph, &format!("\\{name}"));
        let read = inputs.iter().filter(|i| cone.contains(i.as_str()));
        deps.insert(name.clone(), read.map(|i| i[1..].to_owned()).collect());
    }
    Ok(Kept {
        pins,
        clocks,
        text: normal(block),
        deps,
        fault,
        free,
        asynchronous: module.cells.iter().any(Cell::is_asynchronous),
    })
}

impl Kept {
    /// The text of the module in the normal form of [`normal`]. Two equal
    /// texts are one netlist.
    pub fn text(&self) -> &str {
        &self.text
    }
}

/// The attribute `blackbox` or `whitebox` of the module `kind` of the RTLIL
/// text `text`. Yosys drops the body of a black box, and `flatten` does not
/// go into a box. Thus two boxes with two bodies can have one text.
fn boxed<'a>(text: &'a str, kind: &str) -> Option<&'a str> {
    let mut found = None;
    for line in text.lines() {
        match line.split_whitespace().collect::<Vec<_>>().as_slice() {
            ["attribute", key @ ("\\blackbox" | "\\whitebox"), value] if *value != "0" => {
                found = Some(&key[1..]);
            }
            ["attribute", ..] => {}
            ["module", name] if *name == kind => return found,
            _ => found = None,
        }
    }
    None
}

/// A bit of a signal: a wire and an index, or `None` for a constant bit.
type Bit<'a> = Option<(&'a str, usize)>;

/// The bits of the words `words` of a signal, the lowest bit first, with the
/// width of each wire from `widths`. `None` for a signal that this reading
/// does not know.
fn bits<'a>(widths: &BTreeMap<&str, usize>, words: &[&'a str]) -> Option<Vec<Bit<'a>>> {
    // The parts of a signal and of a concatenation start with the highest.
    let mut parts: Vec<Vec<Bit<'a>>> = Vec::new();
    let mut at = 0;
    while let Some(&word) = words.get(at) {
        at += 1;
        if word == "{" || word == "}" {
            continue;
        }
        if !word.starts_with(['\\', '$']) {
            // Yosys writes a constant of 32 bits as a decimal number.
            let width = word.split_once('\'').map_or(32, |(_, b)| b.len());
            parts.push(vec![None; width]);
            continue;
        }
        let (low, high) = match words.get(at).and_then(|r| r.strip_prefix('[')) {
            Some(range) => {
                at += 1;
                let range = range.strip_suffix(']')?;
                let (high, low) = range.split_once(':').unwrap_or((range, range));
                (low.parse().ok()?, high.parse().ok()?)
            }
            None => (0, widths.get(word)?.checked_sub(1)?),
        };
        parts.push((low..=high).map(|i| Some((word, i))).collect());
    }
    Some(parts.into_iter().rev().flatten().collect())
}

/// The first bit of an output pin of `module` that nothing drives: no cell,
/// no input pin, and no constant. Such a bit is a free value of each side
/// after the reading (section 4.5 of the design), so two copies are not one
/// function. A connection that [`bits`] cannot read drives nothing.
fn undriven(module: &Module) -> Option<String> {
    let widths: BTreeMap<&str, usize> = module
        .wires
        .iter()
        .map(|(name, width, _)| (name.as_str(), *width))
        .collect();
    let mut sources = Vec::new();
    for (name, width, direction) in &module.wires {
        if direction.as_deref() == Some("input") {
            sources.extend((0..*width).map(|i| (name.as_str(), i)));
        }
    }
    for cell in &module.cells {
        for (port, value) in &cell.connects {
            let words: Vec<&str> = value.split_whitespace().collect();
            if let (true, Some(found)) = (drives(cell, port), bits(&widths, &words)) {
                sources.extend(found.into_iter().flatten());
            }
        }
    }
    // Each bit points to a bit of its net, and the root of a net to nothing.
    let mut up = BTreeMap::new();
    for link in &module.links {
        let words: Vec<&str> = link.iter().map(String::as_str).collect();
        let (to, from) = words.split_at(first(link).min(link.len()));
        let (Some(to), Some(from)) = (bits(&widths, to), bits(&widths, from)) else {
            continue;
        };
        for pair in to.into_iter().zip(from) {
            match pair {
                (Some(a), Some(b)) => {
                    let (a, b) = (root(&up, a), root(&up, b));
                    if a != b {
                        up.insert(a, b);
                    }
                }
                (Some(bit), None) | (None, Some(bit)) => sources.push(bit),
                (None, None) => {}
            }
        }
    }
    let driven: BTreeSet<(&str, usize)> = sources.into_iter().map(|b| root(&up, b)).collect();
    for (name, width, direction) in &module.wires {
        if direction.as_deref() != Some("output") {
            continue;
        }
        if let Some(bit) = (0..*width).find(|i| !driven.contains(&root(&up, (name.as_str(), *i)))) {
            let name = name.strip_prefix('\\').unwrap_or(name);
            return Some(format!(
                "the bit {bit} of the output pin `{name}` has no driver"
            ));
        }
    }
    None
}

/// The root of the net of `bit` in `up`, where each bit points to a bit of
/// its net.
fn root<'a>(
    up: &BTreeMap<(&'a str, usize), (&'a str, usize)>,
    mut bit: (&'a str, usize),
) -> (&'a str, usize) {
    while let Some(next) = up.get(&bit) {
        bit = *next;
    }
    bit
}

/// The text `block` of a module without its name, without each source
/// position, and with each private name `$...` replaced by its number of
/// first use. The kind of a cell stays. A string that holds a private name,
/// such as the parameter `MEMID` of a memory port, gets the same number in
/// its quotes, so the port and the line `memory` keep one name. The
/// attribute `module` names the module of an instance that `flatten` put
/// into the text, and it has no function. A package names its modules with
/// its prefix, so a module of a package as a top and the same module in a
/// parent differ only there (the design, section 4.17).
fn normal(block: &str) -> String {
    let mut names: BTreeMap<String, String> = BTreeMap::new();
    let mut number = |name: String| {
        let next = format!("${}", names.len());
        names.entry(name).or_insert(next).clone()
    };
    let mut out = String::new();
    for line in block.lines().skip(1) {
        let words: Vec<&str> = line.split_whitespace().collect();
        if let ["attribute", key, ..] = words.as_slice()
            && (key.ends_with("src") || *key == "\\module")
        {
            continue;
        }
        for (at, word) in words.iter().enumerate() {
            let kind = at == 1 && words[0] == "cell";
            let quoted = word.strip_prefix("\"$").and_then(|w| w.strip_suffix('"'));
            if let Some(rest) = quoted {
                // RTLIL writes a `\` of a string as `\\`.
                let name = format!("${}", rest.replace("\\\\", "\\"));
                out.push('"');
                out.push_str(&number(name));
                out.push('"');
            } else if word.starts_with('$') && !kind {
                out.push_str(&number((*word).to_owned()));
            } else {
                out.push_str(word);
            }
            out.push(' ');
        }
        out.push('\n');
    }
    out
}

/// The clock pins of `module`, the first reason why it cannot be a stand-in,
/// and its first source of a free value. Two copies of one text are one
/// function of their power-on state and their inputs only with no free value
/// inside: each `x` of the text is a free value of its side (the design,
/// section 4.5). The asynchronous reset of a register is a function of the
/// input pins, as [`reset_fault`] checks with `graph`, the paths of the module.
fn check(
    module: &Module,
    block: &str,
    inputs: &BTreeSet<String>,
    graph: &BTreeMap<&str, Vec<&str>>,
) -> (BTreeSet<String>, Option<String>, Option<String>) {
    let mut clocks = BTreeSet::new();
    let (mut fault, mut free) = (None, None);
    let mut sizes = BTreeMap::new();
    for line in block.lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        // Yosys writes `offset` only when it is not 0, after `size`.
        if let ["memory", .., "size", size, name] = words.as_slice() {
            sizes.insert(format!("\"\\{name}\""), size.parse::<u64>().unwrap_or(0));
        }
    }
    let gated = gated(module);
    let held = held(module);
    let x = || "an `x` constant, which is a free value of each side".to_owned();
    for (index, cell) in module.cells.iter().enumerate() {
        let kind = cell.kind.as_str();
        if FREE.contains(&kind) {
            free.get_or_insert_with(|| format!("a cell `{kind}`, which can make an `x`"));
            continue;
        }
        if !PLAIN.contains(&kind) && !STATE.contains(&kind) {
            fault.get_or_insert_with(|| format!("a cell `{kind}`: not in this version"));
            continue;
        }
        let register = REGISTERS.contains(&kind);
        let clocked = register || (kind != "$scopeinfo" && cell.is_one("\\CLK_ENABLE"));
        if let Some(found) = reset_fault(cell, graph, &held, "a register") {
            fault.get_or_insert(found);
        }
        for (port, value) in &cell.connects {
            let unclocked =
                kind.starts_with("$memrd") && !clocked && (port == "\\CLK" || port == "\\EN");
            let unknown = value.split_whitespace().any(is_unknown);
            if unknown && !unclocked && !gated.contains(&(index, port.clone())) {
                free.get_or_insert_with(x);
            }
        }
        if kind.starts_with("$memrd") {
            let bits = cell
                .params
                .get("\\ABITS")
                .and_then(|a| a.parse::<u32>().ok());
            let size = cell.params.get("\\MEMID").and_then(|m| sizes.get(m));
            let whole = bits
                .and_then(|b| 1u64.checked_shl(b))
                .zip(size)
                .is_some_and(|(n, s)| n <= *s);
            if !whole {
                free.get_or_insert_with(|| {
                    "a memory read that can be outside the range".to_owned()
                });
            }
        }
        if clocked {
            let clock = cell.connects.get("\\CLK").map(|c| module.group(c));
            let pin = clock.and_then(|g| g.into_iter().find(|w| inputs.contains(w)));
            match pin {
                Some(pin) if cell.is_one("\\CLK_POLARITY") => {
                    clocks.insert(pin[1..].to_owned());
                }
                _ => {
                    let edge = "a register that is not on the rising edge of a pin";
                    fault.get_or_insert_with(|| edge.to_owned());
                }
            }
        }
    }
    if module.links.iter().flatten().any(|w| is_unknown(w)) {
        free.get_or_insert_with(x);
    }
    (clocks, fault, free)
}

/// Each `x` constant of `module` that only a memory write with its enable
/// at 0 reads, by its cell and its port. `proc` gives the address and the
/// data of a write such a constant where the condition of the write is 0,
/// and the enable 0 there. The two multiplexers have one select. A write
/// with its enable at 0 writes no bit, so the constant reaches nothing, if
/// nothing else reads the multiplexer.
fn gated(module: &Module) -> BTreeSet<(usize, String)> {
    let mut same: BTreeMap<String, String> = BTreeMap::new();
    for link in &module.links {
        if let [a, _] = link.as_slice()
            && !same.contains_key(a)
        {
            let group = module.group(a);
            let first = group.first().cloned().unwrap_or_default();
            same.extend(group.into_iter().map(|member| (member, first.clone())));
        }
    }
    let canon = |wire: &str| same.get(wire).cloned().unwrap_or_else(|| wire.to_owned());
    // Each read of a wire, by its group: an input of a cell, a connection
    // that is not one wire to one wire, and an output of the module.
    let mut readers: BTreeMap<String, usize> = BTreeMap::new();
    let mut muxes = BTreeMap::new();
    for (index, cell) in module.cells.iter().enumerate() {
        for (port, value) in &cell.connects {
            if port == "\\Y" && cell.kind == "$mux" {
                muxes.insert(canon(value), index);
            }
            if !drives(cell, port) {
                for wire in wires(value.split_whitespace()) {
                    *readers.entry(canon(wire)).or_default() += 1;
                }
            }
        }
    }
    for link in module.links.iter().filter(|l| l.len() > 2) {
        for wire in wires(
            link[first(link).min(link.len())..]
                .iter()
                .map(String::as_str),
        ) {
            *readers.entry(canon(wire)).or_default() += 1;
        }
    }
    for (name, _, direction) in &module.wires {
        if direction.as_deref() == Some("output") {
            *readers.entry(canon(name)).or_default() += 1;
        }
    }
    let mut found = BTreeSet::new();
    let mut work = Vec::new();
    for cell in module.cells.iter().filter(|c| c.kind.starts_with("$memwr")) {
        let port = |p: &str| cell.connects.get(p).cloned().unwrap_or_default();
        work.push((port("\\ADDR"), port("\\EN")));
        work.push((port("\\DATA"), port("\\EN")));
    }
    while let Some((data, enable)) = work.pop() {
        let data = canon(&data);
        let mux = |wire: &str| muxes.get(&canon(wire)).map(|i| (*i, &module.cells[*i]));
        let (Some((index, d)), Some((_, e))) = (mux(&data), mux(&enable)) else {
            continue;
        };
        let select = |cell: &Cell| cell.connects.get("\\S").map(|s| canon(s));
        if readers.get(&data) != Some(&1) || select(d) != select(e) {
            continue;
        }
        for port in ["\\A", "\\B"] {
            let (dv, ev) = (d.connects[port].clone(), e.connects[port].clone());
            // Yosys writes a constant of 32 bits as a decimal number.
            let zero = ev == "0"
                || ev
                    .split_once('\'')
                    .is_some_and(|(_, bits)| bits.chars().all(|b| b == '0'));
            let x = dv
                .split_once('\'')
                .is_some_and(|(_, bits)| bits.chars().all(|b| b == 'x'));
            if x && zero {
                found.insert((index, port.to_owned()));
            } else {
                work.push((dv, ev));
            }
        }
    }
    found
}

/// The faults of the pins of the stand-ins of one side, and the edges of
/// its combinational paths from an output pin of a child to an input pin
/// of a child. `plain` is the RTLIL of the side, and `clocks` its clocks.
/// `children` gives the path of each instance of the side and its module.
pub fn parent(
    plain: &str,
    clocks: &[&str],
    children: &[(&str, &Kept)],
) -> (Vec<String>, Vec<(Pin, Pin)>) {
    let module = parse(plain);
    let ports: BTreeSet<(String, usize, bool)> = module
        .wires
        .iter()
        .filter_map(|(n, w, d)| {
            Some((
                n.strip_prefix('\\')?.to_owned(),
                *w,
                d.as_deref()? == "input",
            ))
        })
        .collect();
    let wires = module.clock_wires(clocks);
    let clocks = clocks.join("` or `");
    let mut faults = Vec::new();
    let mut outputs = BTreeMap::new();
    for (line, (path, kept)) in children.iter().enumerate() {
        for (pin, width, input) in &kept.pins {
            let name = format!("{path}.{pin}");
            if !ports.contains(&(name.clone(), *width, !input)) {
                faults.push(format!(
                    "the pin `{pin}` of the child `{path}` has no connection"
                ));
            }
            if !input {
                outputs.insert(format!("\\{name}"), (line, pin.clone()));
            }
        }
        for pin in &kept.clocks {
            if !wires.contains(&format!("\\{path}.{pin}")) {
                faults.push(format!(
                    "the pin `{pin}` of the child `{path}` is not the clock `{clocks}`"
                ));
            }
        }
    }
    let graph = graph(&module);
    let mut edges = Vec::new();
    for (line, (path, kept)) in children.iter().enumerate() {
        for (pin, _, _) in kept.pins.iter().filter(|p| p.2) {
            let start = format!("\\{path}.{pin}");
            for wire in cone(&graph, &start) {
                if let Some(from) = outputs.get(wire) {
                    edges.push((from.clone(), (line, pin.clone())));
                }
            }
        }
    }
    (faults, edges)
}

/// The faults of the two modules `kept` of one `child` line with no proof:
/// two texts, or a module that cannot be a stand-in of one text.
pub fn same(kept: [&Kept; 2]) -> Option<String> {
    if kept[0].text != kept[1].text {
        return Some("two texts, and the line names no proof of the child".to_owned());
    }
    kept[0].fault.clone().or_else(|| kept[0].free.clone())
}

/// The edges of the combinational paths inside the stand-in `kept` of the
/// line `line`, from an input pin to an output pin.
pub fn inside(line: usize, kept: &Kept) -> Vec<(Pin, Pin)> {
    let mut edges = Vec::new();
    for (output, inputs) in &kept.deps {
        for input in inputs {
            edges.push(((line, input.clone()), (line, output.clone())));
        }
    }
    edges
}

/// A pin on a cycle of the graph `edges`, the union of the combinational
/// paths through the stand-ins of the two sides. With such a cycle, two
/// stand-ins can each assume the output of the other (the design, section
/// 6.1, condition 4).
pub fn cycle(edges: &[(Pin, Pin)]) -> Option<Pin> {
    let mut next: BTreeMap<&Pin, Vec<&Pin>> = BTreeMap::new();
    for (from, to) in edges {
        next.entry(from).or_default().push(to);
    }
    // 1: on the path of the search, 2: done.
    let mut state: BTreeMap<&Pin, u8> = BTreeMap::new();
    for start in next.keys() {
        let mut stack = vec![(*start, 0)];
        while let Some((pin, at)) = stack.pop() {
            if at == 0 {
                match state.get(pin) {
                    Some(1) => return Some(pin.clone()),
                    Some(_) => continue,
                    None => state.insert(pin, 1),
                };
            }
            let targets = next.get(pin).map_or(&[][..], Vec::as_slice);
            if let Some(target) = targets.get(at) {
                stack.push((pin, at + 1));
                if state.get(target) == Some(&1) {
                    return Some((*target).clone());
                }
                stack.push((target, 0));
            } else {
                state.insert(pin, 2);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A child `\leaf` with a register on `clk`, a path from `d` to `c`,
    /// and a write of the memory `\m` in the form of `proc`, below a top.
    const KEPT: &str = "attribute \\keep_hierarchy 1\nmodule \\leaf\n  \
        attribute \\src \"a.sv:1.1-2.2\"\n  wire input 1 \\clk\n  wire width 2 input 2 \\d\n  \
        wire width 2 output 3 \\q\n  wire width 2 output 4 \\c\n  wire width 2 \\r\n  \
        wire width 2 $add$a.sv:5$2_Y\n  wire $data\n  wire $en\n  memory width 1 size 4 \\m\n  \
        cell $add $add$a.sv:5$2\n    connect \\A \\d\n    connect \\B 2'01\n    \
        connect \\Y $add$a.sv:5$2_Y\n  end\n  cell $dff $procdff$4\n    parameter \\WIDTH 2\n    \
        parameter \\CLK_POLARITY 1'1\n    connect \\D \\d\n    connect \\Q \\r\n    \
        connect \\CLK \\clk\n  end\n  cell $mux $procmux$1\n    connect \\A 1'x\n    \
        connect \\B \\d [0]\n    connect \\S \\d [1]\n    connect \\Y $data\n  end\n  \
        cell $mux $procmux$2\n    connect \\A 1'0\n    connect \\B 1'1\n    \
        connect \\S \\d [1]\n    connect \\Y $en\n  end\n  cell $memwr_v2 $w\n    \
        parameter \\MEMID \"\\\\m\"\n    parameter \\CLK_ENABLE 1'1\n    \
        parameter \\CLK_POLARITY 1'1\n    connect \\ADDR 2'00\n    connect \\DATA $data\n    \
        connect \\EN $en\n    connect \\CLK \\clk\n  end\n  connect \\q \\r\n  \
        connect \\c $add$a.sv:5$2_Y\nend\nmodule \\top\n  cell \\leaf \\u\n  end\nend\n";

    fn kept_of(text: &str) -> Kept {
        kept(text, "\\leaf").unwrap()
    }

    /// Why the module of `text` cannot be a stand-in of one text.
    fn why(text: &str) -> Option<String> {
        let kept = kept_of(text);
        kept.fault.or(kept.free)
    }

    #[test]
    fn keep_marks_the_module_of_a_path_and_names_a_missing_instance() {
        let hier = "module \\leaf\nend\nmodule \\mid\n  cell \\leaf \\u\n  end\nend\n\
            module \\top\n  cell \\mid \\m\n  end\n  cell $and $a\n  end\nend\n";
        let (text, kinds) = keep(hier, "top", &["m.u"]).unwrap();
        assert_eq!(kinds, ["\\leaf"]);
        assert!(text.starts_with("attribute \\keep_hierarchy 1\nmodule \\leaf\n"));
        assert_eq!(text.matches("keep_hierarchy").count(), 1);
        let fault = |path| keep(hier, "top", &[path]).err().unwrap();
        assert_eq!(fault("m.v"), "`m.v` is no instance of a module");
        assert_eq!(fault("a"), "`a` is no instance of a module");
        assert_eq!(fault("m..u"), "`m..u` is no path of an instance");
        assert_eq!(fault("m/u"), "`m/u` is no path of an instance");
    }

    #[test]
    fn a_kept_module_gives_its_pins_clocks_and_paths() {
        let kept = kept_of(KEPT);
        let pins = [
            ("clk", 1, true),
            ("d", 2, true),
            ("q", 2, false),
            ("c", 2, false),
        ];
        assert_eq!(kept.pins, pins.map(|(n, w, i)| (n.to_owned(), w, i)));
        assert_eq!(kept.fault, None);
        assert_eq!(kept.clocks, BTreeSet::from(["clk".to_owned()]));
        // `q` reads a register, and `c` reads `d` through a cell.
        assert_eq!(kept.deps["q"], BTreeSet::new());
        assert_eq!(kept.deps["c"], BTreeSet::from(["d".to_owned()]));
        assert_eq!(
            inside(3, &kept),
            [((3, "d".to_owned()), (3, "c".to_owned()))]
        );
    }

    #[test]
    fn two_texts_differ_in_a_cell_and_not_in_a_private_name_or_a_source() {
        let renamed = KEPT
            .replace("$add$a.sv:5$2", "$add$b.sv:9$7")
            .replace("a.sv:1.1-2.2", "b.sv");
        assert_eq!(same([&kept_of(KEPT), &kept_of(&renamed)]), None);
        let other = KEPT.replace("cell $add", "cell $sub");
        let fault = same([&kept_of(KEPT), &kept_of(&other)]).unwrap();
        assert_eq!(fault, "two texts, and the line names no proof of the child");
        let wider = KEPT.replace("memory width 1 size 4", "memory width 1 size 8");
        assert!(same([&kept_of(KEPT), &kept_of(&wider)]).is_some());
    }

    #[test]
    fn the_module_of_a_flattened_instance_is_no_part_of_the_text() {
        let scope = |name: &str| {
            KEPT.replace(
                "  cell $add $add$a.sv:5$2\n",
                &format!(
                    "  attribute \\module \"{name}\"\n  cell $scopeinfo $flatten\\e\n    \
                     parameter \\TYPE \"module\"\n  end\n  cell $add $add$a.sv:5$2\n"
                ),
            )
        };
        let package = kept_of(&scope("rocket$0_1_0r$0h00$RVCExpander"));
        assert_eq!(same([&package, &kept_of(&scope("RVCExpander"))]), None);
        assert!(same([&package, &kept_of(KEPT)]).is_some());
    }

    #[test]
    fn a_private_memory_name_gets_one_number_in_its_line_and_its_ports() {
        // Two memories of two sizes with private names, as an unnamed block
        // gives them, and a port that writes the first one.
        let text = |first: &str, second: &str| {
            let memid = first.replace('\\', "\\\\");
            format!(
                "attribute \\keep_hierarchy 1\nmodule \\leaf\n  wire input 1 \\clk\n  \
                 memory width 1 size 4 {first}\n  memory width 1 size 8 {second}\n  \
                 cell $memwr_v2 $w\n    parameter \\MEMID \"{memid}\"\n    \
                 parameter \\CLK_ENABLE 1'1\n    parameter \\CLK_POLARITY 1'1\n    \
                 connect \\ADDR 2'00\n    connect \\DATA 1'0\n    connect \\EN 1'1\n    \
                 connect \\CLK \\clk\n  end\nend\n"
            )
        };
        let one = kept_of(&text("$b$1.m", "$b$2.m"));
        let renamed = kept_of(&text("$flatten\\u.$b$7.m", "$b$3.m"));
        assert_eq!(same([&one, &renamed]), None);
        // The port of the other side writes the memory of 8 words.
        let swapped = text("$b$1.m", "$b$2.m")
            .replace("size 4 $b$1.m", "size 4 $b$2.m")
            .replace("size 8 $b$2.m", "size 8 $b$1.m");
        assert!(same([&one, &kept_of(&swapped)]).is_some());
    }

    #[test]
    fn a_free_value_or_another_clock_in_the_child_is_a_fault() {
        for (from, to, fault) in [
            // The `x` of the write reaches the data where the enable is 1.
            (
                "connect \\A 1'0\n",
                "connect \\A 1'1\n",
                "an `x` constant, which is a free value of each side",
            ),
            // Another reader of the multiplexer of the write data.
            (
                "connect \\c $add$a.sv:5$2_Y",
                "connect \\c $data",
                "an `x` constant, which is a free value of each side",
            ),
            (
                "connect \\B 2'01",
                "connect \\B 2'0x",
                "an `x` constant, which is a free value of each side",
            ),
            (
                "cell $add",
                "cell $pmux",
                "a cell `$pmux`, which can make an `x`",
            ),
            (
                "cell $add",
                "cell $aldff",
                "a cell `$aldff`: not in this version",
            ),
            (
                "cell $add",
                "cell \\other",
                "a cell `\\other`: not in this version",
            ),
            (
                "connect \\CLK \\clk\n  end\n  cell $mux",
                "connect \\CLK \\d [0]\n  end\n  cell $mux",
                "a register that is not on the rising edge of a pin",
            ),
            (
                "\\CLK_POLARITY 1'1\n    connect \\D",
                "\\CLK_POLARITY 1'0\n    connect \\D",
                "a register that is not on the rising edge of a pin",
            ),
        ] {
            assert!(KEPT.contains(from), "{from}");
            assert_eq!(why(&KEPT.replace(from, to)).as_deref(), Some(fault), "{to}");
        }
        // Yosys writes a zero of 32 bits as a number.
        let number = KEPT.replace("connect \\A 1'0\n", "connect \\A 0\n");
        assert_eq!(why(&number), None);
        // A read of a memory of 3 words with an address of 2 bits.
        let read = "  cell $memrd $r\n    parameter \\MEMID \"\\\\m\"\n    parameter \\ABITS 2\n    \
            parameter \\CLK_ENABLE 0\n    connect \\CLK 1'x\n    connect \\EN 1'x\n    \
            connect \\ADDR \\d\n    connect \\DATA $data2\n  end\n  connect \\q \\r";
        let whole = KEPT.replace("  connect \\q \\r", read);
        assert_eq!(why(&whole), None);
        let short = whole.replace("size 4", "size 3");
        let fault = Some("a memory read that can be outside the range");
        assert_eq!(why(&short).as_deref(), fault);
    }

    #[test]
    fn the_asynchronous_reset_of_a_child_is_a_path_from_its_pin() {
        let from = "cell $dff $procdff$4\n";
        let to = |reset: &str| {
            format!(
                "cell $adff $procdff$4\n    parameter \\ARST_POLARITY 1'1\n    \
                 parameter \\ARST_VALUE 2'00\n    connect \\ARST {reset}\n"
            )
        };
        let kept = kept_of(&KEPT.replace(from, &to("\\d [0]")));
        assert_eq!((kept.fault, kept.asynchronous), (None, true));
        // `q` shows the register, which shows its reset in the same step.
        assert_eq!(kept.deps["q"], BTreeSet::from(["d".to_owned()]));
        let own = kept_of(&KEPT.replace(from, &to("\\r [1]")));
        let fault = "the asynchronous reset of a register reads `r`, a register or a free value";
        assert_eq!(own.fault.as_deref(), Some(fault));
        assert!(!kept_of(KEPT).asynchronous);
    }

    #[test]
    fn a_box_or_an_output_bit_with_no_driver_is_a_fault() {
        let head = "attribute \\keep_hierarchy 1\n";
        for key in ["blackbox", "whitebox"] {
            let boxed = KEPT.replace(head, &format!("{head}attribute \\{key} 1\n"));
            let fault = format!("the attribute `{key}`: the module is a box");
            assert_eq!(kept_of(&boxed).fault, Some(fault));
        }
        // The attribute of another module, and the value 0.
        let top = KEPT.replace("module \\top", "attribute \\blackbox 1\nmodule \\top");
        assert_eq!(kept_of(&top).fault, None);
        let zero = KEPT.replace(head, &format!("{head}attribute \\blackbox 0\n"));
        assert_eq!(kept_of(&zero).fault, None);
        let free = KEPT.replace("  wire $en\n", "  wire $en\n  wire $free\n");
        let to = "connect \\c $add$a.sv:5$2_Y";
        for (from, fault) in [
            ("connect \\c [0] $add$a.sv:5$2_Y [1]", Some(1)),
            ("connect \\c { \\d [0] 1'1 }", None),
            ("connect \\c { $free \\d [1] }", Some(1)),
            ("connect \\c { 1'0 $free }\n  connect $free \\r [0]", None),
            ("connect $free \\q [1]", Some(0)),
            ("connect \\c \\d", None),
            ("connect \\c \\nowire", Some(0)),
        ] {
            let fault =
                fault.map(|bit| format!("the bit {bit} of the output pin `c` has no driver"));
            assert_eq!(why(&free.replace(to, from)), fault, "{from}");
        }
    }

    #[test]
    fn a_signal_gives_its_bits_with_the_lowest_first() {
        let widths = BTreeMap::from([("\\w", 4)]);
        let found = bits(&widths, &["{", "\\w", "[2:1]", "2'01", "\\w", "[3]", "}"]);
        let w = |i| Some(("\\w", i));
        assert_eq!(found, Some(vec![w(3), None, None, w(1), w(2)]));
        assert_eq!(bits(&widths, &["0"]).map(|b| b.len()), Some(32));
        assert_eq!(bits(&widths, &["\\w"]).map(|b| b.len()), Some(4));
        assert_eq!(bits(&widths, &["\\v"]), None);
        assert_eq!(bits(&widths, &["\\w", "[x]"]), None);
    }

    #[test]
    fn the_parent_gives_the_faults_of_the_pins_and_its_paths() {
        let kept = kept_of(KEPT);
        let side = "module \\s\n  wire input 1 \\clock\n  wire output 2 \\u.clk\n  \
            wire width 2 output 3 \\u.d\n  wire width 2 input 4 \\u.q\n  \
            wire width 2 input 5 \\u.c\n  connect \\u.clk \\clock\n  connect \\u.d \\u.c\nend\n";
        let (faults, edges) = parent(side, &["clock"], &[("u", &kept)]);
        assert_eq!(faults, [""; 0]);
        assert_eq!(edges, [((0, "c".to_owned()), (0, "d".to_owned()))]);
        let mut all = edges;
        all.extend(inside(0, &kept));
        assert_eq!(cycle(&all), Some((0, "c".to_owned())));
        let other = side.replace("connect \\u.clk \\clock", "connect \\u.clk \\u.q [0]");
        let other = other.replace("wire width 2 output 3 \\u.d", "wire output 3 \\u.d");
        let (faults, _) = parent(&other, &["clock"], &[("u", &kept)]);
        assert_eq!(
            faults,
            [
                "the pin `d` of the child `u` has no connection",
                "the pin `clk` of the child `u` is not the clock `clock`"
            ]
        );
    }

    #[test]
    fn a_cycle_is_found_only_where_the_edges_close_one() {
        let pin = |line: usize, name: &str| (line, name.to_owned());
        let chain = [
            (pin(0, "a"), pin(0, "b")),
            (pin(0, "b"), pin(1, "c")),
            (pin(0, "a"), pin(1, "c")),
        ];
        assert_eq!(cycle(&chain), None);
        let mut closed = chain.to_vec();
        closed.push((pin(1, "c"), pin(0, "a")));
        assert!(cycle(&closed).is_some());
        assert_eq!(cycle(&[(pin(2, "x"), pin(2, "x"))]), Some(pin(2, "x")));
    }
}
