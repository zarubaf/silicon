// SPDX-License-Identifier: Apache-2.0
//! `cargo xtask svnames`: the check of the Verilog name map (core IR spec,
//! section 7.3). For each design of the suites `corpus`, `run`, `book`, and
//! `lib`, `silicon build` writes `PREFIX.sv` and `PREFIX.svnames`. The check
//! compares the two files in both directions. Each module, port, register,
//! memory, and instance of the map is a declaration of the Verilog with that
//! name, and each such declaration of the Verilog is in the map.
//!
//! The scan of the Verilog is not a parser. It reads the form that `firtool`
//! 1.160 writes: a module starts at `module <name>(`, the header has one port
//! on each line, a register is a line `reg [w:0] <name>;`, and an instance
//! is a line `  <unit> <name> (`. A text of another form gives a difference,
//! never a pass.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, anyhow, ensure};
use regex::Regex;
use testkit::Marker;

use crate::repo::Repo;
use crate::{corpus, silicon, svsim};

/// The suites with designs. A file with a `TOP` line and no expected error
/// is a design.
const SUITES: [&str; 4] = [
    "tests/source/corpus",
    "tests/source/run",
    "tests/source/book",
    "tests/source/lib",
];

/// An identifier of the Verilog: an escaped identifier without the space
/// that ends it, or a simple identifier.
const IDENT: &str = r"(\\\S+|[A-Za-z_][A-Za-z0-9_$]*)";

/// The words that start a statement of a module, and never an instance.
const STATEMENTS: [&str; 8] = [
    "always",
    "always_comb",
    "always_ff",
    "assign",
    "else",
    "if",
    "initial",
    "wire",
];

/// The declarations of one module.
#[derive(Debug, Default, PartialEq, Eq)]
struct Declared {
    /// The ports in order, with their widths.
    ports: Vec<(String, u32)>,
    /// The registers with their widths.
    registers: BTreeSet<(String, u32)>,
    /// The instances: the unit and the name. A memory has no unit in the map.
    instances: BTreeSet<(Option<String>, String)>,
}

/// The width of a range `[h:0]`, or 1 for no range.
fn width(range: Option<&str>) -> Result<u32> {
    let Some(range) = range else { return Ok(1) };
    let high = range
        .trim_start_matches('[')
        .split(':')
        .next()
        .unwrap_or_default();
    Ok(high.parse::<u32>().context("a range")? + 1)
}

/// The modules of the Verilog `text` of `firtool`, with their declarations.
fn scan(text: &str) -> Result<Vec<(String, Declared)>> {
    let module_line = Regex::new(&format!(r"^module {IDENT}\s*\("))?;
    let port_line = Regex::new(&format!(
        r"^\s*(?:(input|output)\s+)?(\[\d+:0\]\s*)?{IDENT}\s*,?$"
    ))?;
    let reg_line = Regex::new(&format!(r"^\s*reg\s+(\[\d+:0\]\s*)?{IDENT}\s*;$"))?;
    let inst_line = Regex::new(&format!(r"^  {IDENT}\s+{IDENT}\s*\("))?;
    let mut modules: Vec<(String, Declared)> = Vec::new();
    let mut header = false;
    let mut last = 1;
    for line in text.lines() {
        if let Some(found) = module_line.captures(line) {
            modules.push((found[1].to_owned(), Declared::default()));
            header = !line.ends_with(");");
            continue;
        }
        let Some((_, module)) = modules.last_mut() else {
            continue;
        };
        if header {
            if line.trim() == ");" {
                header = false;
            } else {
                let port = port_line
                    .captures(line)
                    .with_context(|| format!("a port `{line}`"))?;
                if port.get(1).is_some() {
                    last = width(port.get(2).map(|m| m.as_str().trim()))?;
                }
                module.ports.push((port[3].to_owned(), last));
            }
        } else if let Some(reg) = reg_line.captures(line) {
            let width = width(reg.get(1).map(|m| m.as_str().trim()))?;
            module.registers.insert((reg[2].to_owned(), width));
        } else if let Some(inst) = inst_line
            .captures(line)
            .filter(|i| !STATEMENTS.contains(&&i[1]))
        {
            module
                .instances
                .insert((Some(inst[1].to_owned()), inst[2].to_owned()));
        }
    }
    Ok(modules)
}

/// The modules of the name map `map`, with their declarations, and the
/// number of registers that `firtool` removed.
fn read_map(map: &str) -> Result<(Vec<(String, Declared)>, usize)> {
    let mut modules: Vec<(String, Declared)> = Vec::new();
    let mut removed = 0;
    for line in map.lines() {
        let words: Vec<&str> = line.split(' ').collect();
        let number = |w: &str| {
            w.parse::<u32>()
                .with_context(|| format!("a width `{line}`"))
        };
        if let ["top" | "module", _, name] = words.as_slice() {
            modules.push(((*name).to_owned(), Declared::default()));
            continue;
        }
        let (_, module) = modules.last_mut().context("a line before a module")?;
        match words.as_slice() {
            ["clock", _, name] => module.ports.push(((*name).to_owned(), 1)),
            ["input" | "output", _, name, w] => module.ports.push(((*name).to_owned(), number(w)?)),
            ["reg", _, "-", ..] => removed += 1,
            ["reg", _, name, w, _, _, _] => {
                module.registers.insert(((*name).to_owned(), number(w)?));
            }
            ["mem", _, name, _, _, _] => {
                module.instances.insert((None, (*name).to_owned()));
            }
            ["inst", _, name, unit] => {
                let unit = Some((*unit).to_owned());
                module.instances.insert((unit, (*name).to_owned()));
            }
            _ => anyhow::bail!("a line of no kind: `{line}`"),
        }
    }
    Ok((modules, removed))
}

/// The differences between the map `map` and the Verilog `sv`, in both
/// directions, and the counts of the map.
fn compare(map: &str, sv: &str) -> Result<(Vec<String>, [usize; 4])> {
    let (mut mapped, removed) = read_map(map)?;
    let mut emitted = scan(sv)?;
    let mut problems = Vec::new();
    mapped.sort_by(|a, b| a.0.cmp(&b.0));
    emitted.sort_by(|a, b| a.0.cmp(&b.0));
    let names = |list: &[(String, Declared)]| list.iter().map(|m| m.0.clone()).collect::<Vec<_>>();
    if names(&mapped) != names(&emitted) {
        problems.push(format!(
            "the modules of the map {:?} differ from the modules of the Verilog {:?}",
            names(&mapped),
            names(&emitted)
        ));
    }
    let mut counts = [0, 0, removed, 0];
    for ((name, map), (_, sv)) in mapped.iter_mut().zip(&mut emitted) {
        // A memory instance has the unit of its configuration, which the map does not name.
        let memories: Vec<String> = map
            .instances
            .iter()
            .filter(|i| i.0.is_none())
            .map(|i| i.1.clone())
            .collect();
        sv.instances = std::mem::take(&mut sv.instances)
            .into_iter()
            .map(|(unit, inst)| (unit.filter(|_| !memories.contains(&inst)), inst))
            .collect();
        for (what, same) in [
            ("ports", map.ports == sv.ports),
            ("registers", map.registers == sv.registers),
            ("instances and memories", map.instances == sv.instances),
        ] {
            if !same {
                problems.push(format!(
                    "module `{name}`: the {what} differ:\nmap:     {map:?}\nVerilog: {sv:?}"
                ));
            }
        }
        counts[0] += map.ports.len();
        counts[1] += map.registers.len();
        counts[3] += map.instances.len();
    }
    Ok((problems, counts))
}

/// The designs of [`SUITES`].
fn designs(repo: &Repo) -> Result<Vec<(PathBuf, String)>> {
    let mut designs = Vec::new();
    for suite in SUITES {
        for name in corpus::tracked(repo, Path::new(suite), "si") {
            let source = repo.read(&name)?;
            let error = testkit::expected_error(&source, Marker::Si).map_err(|e| anyhow!(e))?;
            if let (Ok(top), None) = (testkit::top(&source), error) {
                designs.push((name, top));
            }
        }
    }
    Ok(designs)
}

/// Builds the design `name` with the top `top` in `dir` and compares its map
/// with its Verilog.
fn check(
    silicon: &Path,
    root: &Path,
    (name, top): &(PathBuf, String),
    dir: &Path,
) -> Result<(Vec<String>, [usize; 4])> {
    let file = root.join(name);
    let source = std::fs::read_to_string(&file)?;
    let deps = testkit::source::deps_flags(&file, &source).map_err(|e| anyhow!(e))?;
    let prefix = dir.join("design");
    let out = Command::new(silicon)
        .arg("build")
        .arg(&file)
        .args(["--top", top, "--no-validate", "--out"])
        .arg(&prefix)
        .args(&deps)
        .output()?;
    ensure!(
        out.status.success(),
        "`silicon build` fails:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let map = std::fs::read_to_string(prefix.with_extension("svnames"))?;
    let sv = std::fs::read_to_string(prefix.with_extension("sv"))?;
    compare(&map, &sv)
}

/// Checks the map of each design and prints each difference and the
/// summary. Returns whether no design has a difference.
pub fn run(repo: &Repo) -> Result<bool> {
    let Some(silicon) = silicon::build(&repo.root)? else {
        return Ok(false);
    };
    let designs = designs(repo)?;
    ensure!(!designs.is_empty(), "no design in the suites");
    let work = tempfile::tempdir().context("cannot make a temporary directory")?;
    let results = svsim::each(&designs, |index, design| {
        check(
            &silicon,
            &repo.root,
            design,
            &work.path().join(index.to_string()),
        )
    })?;
    let mut failed = 0;
    let mut totals = [0; 4];
    for ((name, _), result) in designs.iter().zip(results) {
        match result {
            Ok((problems, counts)) if problems.is_empty() => {
                totals.iter_mut().zip(counts).for_each(|(t, c)| *t += c);
            }
            Ok((problems, _)) => {
                failed += 1;
                println!("FAIL {}\n{}", name.display(), problems.join("\n"));
            }
            Err(e) => {
                failed += 1;
                println!("FAIL {}\n{e:#}", name.display());
            }
        }
    }
    let [ports, registers, removed, instances] = totals;
    println!(
        "svnames: {} of {} designs match their Verilog in both directions: {ports} ports, {registers} registers ({removed} more that `firtool` removed), {instances} instances and memories",
        designs.len() - failed,
        designs.len()
    );
    Ok(failed == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SV: &str = "// Generated by CIRCT\nmodule leaf(\n  input        clk,\n               rst,\n  \
        input  [1:0] a,\n  output [1:0] \\logic \n);\n\n  reg [1:0] reg$$r;\n  reg reg$$s;\n  \
        always_ff @(posedge clk)\n    reg$$r <= a;\nendmodule\n\nmodule \\top (\n  input clk\n);\n\n  \
        leaf \\begin  (\n    .clk (clk)\n  );\n  mem$$3x2_r1w1 m (\n  );\nendmodule\n";

    const MAP: &str = "module leaf leaf\nclock clk clk\ninput rst rst 1\ninput a a 2\n\
        output logic \\logic 2\nreg dead - 2 clk - -\nreg r reg$$r 2 clk rst 2'h0\n\
        reg s reg$$s 1 clk * *\ntop top \\top\nclock clk clk\nmem m m 3 2 clk\n\
        inst begin \\begin leaf\n";

    #[test]
    fn the_scan_reads_the_declarations_of_firtool() {
        let modules = scan(SV).unwrap();
        let leaf = &modules[0].1;
        assert_eq!(
            (modules[0].0.as_str(), modules[1].0.as_str()),
            ("leaf", "\\top")
        );
        let ports = [("clk", 1), ("rst", 1), ("a", 2), ("\\logic", 2)];
        assert_eq!(leaf.ports, ports.map(|(n, w)| (n.to_owned(), w)));
        let registers = [("reg$$r", 2), ("reg$$s", 1)].map(|(n, w)| (n.to_owned(), w));
        assert_eq!(leaf.registers, registers.into_iter().collect());
        let instances = &modules[1].1.instances;
        assert!(instances.contains(&(Some("leaf".to_owned()), "\\begin".to_owned())));
        assert!(instances.contains(&(Some("mem$$3x2_r1w1".to_owned()), "m".to_owned())));
    }

    #[test]
    fn a_map_that_matches_has_no_difference() {
        let (problems, counts) = compare(MAP, SV).unwrap();
        assert_eq!(problems, [""; 0]);
        assert_eq!(counts, [5, 2, 1, 2]);
    }

    /// Each kind of difference shows, in each direction.
    #[test]
    fn each_difference_shows_in_both_directions() {
        for (from, to, what) in [
            ("reg r reg$$r", "reg r -", "registers"),
            ("reg dead -", "reg dead reg$$dead", "registers"),
            ("reg s reg$$s 1", "reg s reg$$s 2", "registers"),
            ("output logic \\logic 2", "output logic logic 2", "ports"),
            (
                "input rst rst 1\ninput a a 2",
                "input a a 2\ninput rst rst 1",
                "ports",
            ),
            (
                "inst begin \\begin leaf",
                "inst begin \\begin other",
                "instances",
            ),
            ("mem m m", "mem n n", "instances"),
        ] {
            let map = MAP.replace(from, to);
            assert_ne!(map, MAP);
            let (problems, _) = compare(&map, SV).unwrap();
            assert!(
                problems.iter().any(|p| p.contains(what)),
                "{to}: {problems:?}"
            );
        }
        let (problems, _) = compare(&MAP.replace("top top \\top", "top top top"), SV).unwrap();
        assert!(problems[0].contains("the modules"), "{problems:?}");
        assert!(
            compare(MAP, &SV.replace("reg reg$$s;", "reg reg$$s = 0;"))
                .is_ok_and(|(p, _)| !p.is_empty())
        );
    }
}
