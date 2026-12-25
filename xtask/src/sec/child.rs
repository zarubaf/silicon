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
//! and only when the text has no source of a free value ([`Kept`]). The
//! union of the combinational paths through the stand-ins of the two sides
//! must have no cycle ([`cycle`]).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result};

use super::rtlil::{Cell, FREE, Module, PLAIN, Port, is_unknown, parse};

/// The state cells that a child can hold: a register, and the ports of a
/// memory. Each other cell kind outside [`PLAIN`] is a fault of a child.
const STATE: [&str; 5] = ["$dff", "$memrd", "$memrd_v2", "$memwr", "$memwr_v2"];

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
    Ok((text, kinds))
}

/// The module of a stand-in, as the side keeps it after `proc` and after
/// `flatten` below it.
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
    /// Why the module cannot be a stand-in.
    pub fault: Option<String>,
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
    let (clocks, fault) = match check(&module, block, &inputs) {
        Ok(clocks) => (clocks, None),
        Err(fault) => (BTreeSet::new(), Some(fault)),
    };
    let graph = graph(&module);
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
    })
}

/// The text `block` of a module without its name, without each source
/// position, and with each private name `$...` replaced by its number of
/// first use. The kind of a cell stays.
fn normal(block: &str) -> String {
    let mut names: BTreeMap<&str, String> = BTreeMap::new();
    let mut out = String::new();
    for line in block.lines().skip(1) {
        let words: Vec<&str> = line.split_whitespace().collect();
        if let ["attribute", key, ..] = words.as_slice()
            && key.ends_with("src")
        {
            continue;
        }
        for (at, word) in words.iter().enumerate() {
            let kind = at == 1 && words[0] == "cell";
            if word.starts_with('$') && !kind {
                let next = format!("${}", names.len());
                out.push_str(names.entry(word).or_insert(next));
            } else {
                out.push_str(word);
            }
            out.push(' ');
        }
        out.push('\n');
    }
    out
}

/// The clock pins of `module`, or the first reason why it cannot be a
/// stand-in. Two copies of one text are one function of their power-on
/// state and their inputs only with no free value inside: each `x` of the
/// text is a free value of its side (the design, section 4.5).
fn check(
    module: &Module,
    block: &str,
    inputs: &BTreeSet<String>,
) -> Result<BTreeSet<String>, String> {
    let mut clocks = BTreeSet::new();
    let mut sizes = BTreeMap::new();
    for line in block.lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        // Yosys writes `offset` only when it is not 0, after `size`.
        if let ["memory", .., "size", size, name] = words.as_slice() {
            sizes.insert(format!("\"\\{name}\""), size.parse::<u64>().unwrap_or(0));
        }
    }
    let gated = gated(module);
    for (index, cell) in module.cells.iter().enumerate() {
        let kind = cell.kind.as_str();
        if FREE.contains(&kind) {
            return Err(format!("a cell `{kind}`, which can make an `x`"));
        }
        if !PLAIN.contains(&kind) && !STATE.contains(&kind) {
            return Err(format!("a cell `{kind}`: not in this version"));
        }
        let clocked = kind == "$dff" || (kind != "$scopeinfo" && cell.is_one("\\CLK_ENABLE"));
        for (port, value) in &cell.connects {
            let free =
                kind.starts_with("$memrd") && !clocked && (port == "\\CLK" || port == "\\EN");
            let x = value.split_whitespace().any(is_unknown);
            if x && !free && !gated.contains(&(index, port.clone())) {
                return Err("an `x` constant, which is a free value of each side".to_owned());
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
                return Err("a memory read that can be outside the range".to_owned());
            }
        }
        if clocked {
            let clock = cell.connects.get("\\CLK").map(|c| module.group(c));
            let pin = clock.and_then(|g| g.into_iter().find(|w| inputs.contains(w)));
            match pin {
                Some(pin) if cell.is_one("\\CLK_POLARITY") => clocks.insert(pin[1..].to_owned()),
                _ => return Err("a register that is not on the rising edge of a pin".to_owned()),
            };
        }
    }
    if module.links.iter().flatten().any(|w| is_unknown(w)) {
        return Err("an `x` constant, which is a free value of each side".to_owned());
    }
    Ok(clocks)
}

/// The number of words of the first signal of `words`, a connection.
fn first(words: &[String]) -> usize {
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
fn wires<'a>(words: impl IntoIterator<Item = &'a str>) -> impl Iterator<Item = &'a str> {
    words.into_iter().filter(|w| w.starts_with(['\\', '$']))
}

/// The wires that each wire of `module` reads with no register between.
/// The output of a cell reads each input of the cell. A register and a
/// memory port with a clock end each path, and a memory read with no clock
/// reads its address.
fn graph(module: &Module) -> BTreeMap<&str, Vec<&str>> {
    let mut graph: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for cell in &module.cells {
        let kind = cell.kind.as_str();
        let state = kind == "$dff" || kind.starts_with("$memwr") || cell.is_one("\\CLK_ENABLE");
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
fn cone<'a>(graph: &BTreeMap<&'a str, Vec<&'a str>>, start: &str) -> BTreeSet<&'a str> {
    let mut seen = BTreeSet::new();
    let mut work: Vec<&str> = graph.get(start).cloned().unwrap_or_default();
    while let Some(wire) = work.pop() {
        if seen.insert(wire) {
            work.extend(graph.get(wire).into_iter().flatten());
        }
    }
    seen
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
            let output = port == "\\Y"
                || port == "\\Q"
                || (port == "\\DATA" && cell.kind.starts_with("$memrd"));
            if port == "\\Y" && cell.kind == "$mux" {
                muxes.insert(canon(value), index);
            }
            if !output {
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
/// of a child. `plain` is the RTLIL of the side, and `clock` its clock.
/// `children` gives the path of each instance of the side and its module.
pub fn parent(
    plain: &str,
    clock: &str,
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
    let clocks = module.group(&format!("\\{clock}"));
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
            if !clocks.contains(&format!("\\{path}.{pin}")) {
                faults.push(format!(
                    "the pin `{pin}` of the child `{path}` is not the clock `{clock}`"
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

/// The faults of the two modules `kept` of one `child` line: two texts, or
/// a module that cannot be a stand-in.
pub fn same(kept: [&Kept; 2]) -> Option<String> {
    if kept[0].text != kept[1].text {
        return Some("two texts: a child with its own proof is not in this version".to_owned());
    }
    kept[0].fault.clone()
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
