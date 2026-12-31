// SPDX-License-Identifier: Apache-2.0
//! The Verilog name map of a design (core IR spec, section 7.3): for each
//! module of the Verilog, the name of each port, register, memory, and
//! instance in the text, with the core name that it comes from.
//!
//! Each name is a function of the core name (`names`), so the map needs no
//! reading of the Verilog, with one exception. The pass `prune` of `core-ir`
//! and `firtool` remove a register that no live value reads. The map reads
//! the register declarations of the text of each module to find the
//! registers that stay.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use core_ir::typed::{Callee, Design, Expr, Module};

use crate::names::{self, verilog};

/// The word of a field that does not apply: the reset of a register with no
/// reset, or the name of a register that the pass `prune` or `firtool` removed.
const NONE: &str = "-";

/// The word of a reset signal or a reset value that is not an input or a
/// constant.
const OTHER: &str = "*";

/// The Verilog name map of `design`, whose Verilog `design_verilog` gives as
/// `text`. Each line is a kind and its words, with one space between two
/// words. The core IR spec, section 7.3, gives the format.
#[must_use]
pub fn verilog_names(design: &Design, text: &str) -> String {
    let present = modules(text);
    let mut map = String::new();
    for (index, module) in design.modules().iter().enumerate() {
        let name = verilog(module.name());
        let kind = if index == design.top().index() {
            "top"
        } else {
            "module"
        };
        let empty = BTreeSet::new();
        let words = present.get(name.as_ref()).unwrap_or(&empty);
        // A write to a `String` cannot fail.
        let _ = writeln!(map, "{kind} {} {name}", module.name());
        write_module(&mut map, design, module, words);
    }
    map
}

/// The lines of the ports, registers, memories, and instances of `module`.
/// `words` holds the registers that its text declares.
fn write_module(map: &mut String, design: &Design, module: &Module, words: &BTreeSet<&str>) {
    let mut ports: Vec<(usize, String)> = Vec::new();
    for clock in module.clocks() {
        let line = format!("clock {} {}", clock.name, verilog(&clock.name));
        ports.push((clock.position, line));
    }
    for (kind, list) in [("input", module.inputs()), ("output", module.outputs())] {
        for port in list {
            let line = format!(
                "{kind} {} {} {}",
                port.name,
                verilog(&port.name),
                port.width
            );
            ports.push((port.position, line));
        }
    }
    ports.sort_by_key(|(position, _)| *position);
    for (_, line) in ports {
        let _ = writeln!(map, "{line}");
    }
    let clock = |index: usize| verilog(&module.clocks()[index].name);
    for reg in module.regs() {
        let emitted = names::register(&reg.name);
        let emitted = if words.contains(emitted.as_str()) {
            emitted.as_str()
        } else {
            NONE
        };
        let (signal, value) = match &reg.reset {
            None => (NONE.to_owned(), NONE.to_owned()),
            Some((signal, value)) => (reset_signal(module, signal), constant(value)),
        };
        let _ = writeln!(
            map,
            "reg {} {emitted} {} {} {signal} {value}",
            reg.name,
            reg.width,
            clock(reg.clock.index())
        );
    }
    for mem in module.mems() {
        let _ = writeln!(
            map,
            "mem {} {} {} {} {}",
            mem.name,
            verilog(&mem.name),
            mem.depth,
            mem.width,
            clock(mem.clock.index())
        );
    }
    for inst in module.insts() {
        let unit = match inst.callee {
            Callee::Module(m) => design.modules()[m.index()].name(),
            Callee::Extern(e) => design.externs()[e.index()].name(),
        };
        let _ = writeln!(
            map,
            "inst {} {} {}",
            inst.name,
            verilog(&inst.name),
            verilog(unit)
        );
    }
}

/// The Verilog name of the reset signal `signal` of a register of `module`:
/// the name of an input, or [`OTHER`] for other logic.
fn reset_signal(module: &Module, signal: &Expr) -> String {
    match signal {
        Expr::Input(i) => verilog(&module.inputs()[i.index()].name).into_owned(),
        _ => OTHER.to_owned(),
    }
}

/// The Verilog literal of the constant `value`, or [`OTHER`].
fn constant(value: &Expr) -> String {
    match value {
        Expr::Const(bits) => format!("{}'h{:x}", bits.width(), bits.value()),
        _ => OTHER.to_owned(),
    }
}

/// The name of the register that the line `line` declares, in the form
/// `reg [w:0] <name>;` of `firtool`. A comment or a use of the name declares
/// nothing.
fn register(line: &str) -> Option<&str> {
    let declared = line.trim().strip_prefix("reg ")?.strip_suffix(';')?;
    declared.rsplit(' ').next()
}

/// The registers that the text of each module of the Verilog `text` declares, by the
/// name of the module as the text writes it. A module starts at a line
/// `module <name>(` and ends at the line `endmodule`, as `firtool` writes it.
fn modules(text: &str) -> BTreeMap<&str, BTreeSet<&str>> {
    let mut modules: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut current = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("module ") {
            let name = rest.split('(').next().unwrap_or_default().trim_end();
            current = Some(name);
            modules.entry(name).or_default();
        } else if line == "endmodule" {
            current = None;
        } else if let Some(words) = current.and_then(|name| modules.get_mut(name)) {
            words.extend(register(line));
        }
    }
    modules
}

#[cfg(test)]
mod tests {
    use std::error::Error;

    use core_ir::check::check;
    use core_ir::text::parse;

    use super::*;

    fn design(src: &str) -> Result<Design, Box<dyn Error>> {
        Ok(check(&parse(src).map_err(|d| d.to_string())?).map_err(|d| d.to_string())?)
    }

    /// The map gives each name of each kind, the escaped keyword, the reset
    /// of each form, and a register that nothing reads.
    #[test]
    fn the_map_gives_each_name_as_the_verilog_writes_it() -> Result<(), Box<dyn Error>> {
        let src = "(design top
  (extern byte (input clk clock) (input a (bits 2)) (output b (bits 2)) (deps b (a)))
  (module leaf (input clk clock) (input a (bits 2)) (output b (bits 2)) (assign b a))
  (module top
    (input clk clock) (input rst (bits 1)) (input logic (bits 2)) (output q (bits 2))
    (reg dead (bits 2) clk)
    (reg r (bits 2) clk (reset sync rst (const 2 1)))
    (reg s (bits 2) clk (reset sync (not rst) logic))
    (reg t (bits 2) clk)
    (mem m (bits 2) 3 clk)
    (inst begin leaf (clk clk) (a logic))
    (inst e byte (clk clk) (a r))
    (write m 0 t s rst)
    (next r logic) (next s r) (next t (xor s (read m t))) (next dead logic)
    (assign q (xor (xor t begin.b) e.b))))";
        let design = design(src)?;
        let text = crate::design_verilog(&design)?;
        let expected = "\
module leaf leaf
clock clk clk
input a a 2
output b b 2
top top top
clock clk clk
input rst rst 1
input logic \\logic 2
output q q 2
reg dead - 2 clk - -
reg r reg$$r 2 clk rst 2'h1
reg s reg$$s 2 clk * *
reg t reg$$t 2 clk - -
mem m m 3 2 clk
inst begin \\begin leaf
inst e e \\byte
";
        assert_eq!(verilog_names(&design, &text), expected, "{text}");
        Ok(())
    }

    /// Only a declaration keeps a register: a comment or a use of its name
    /// does not.
    #[test]
    fn only_a_declaration_keeps_a_register() {
        assert_eq!(register("  reg [3:0] reg$$x;"), Some("reg$$x"));
        assert_eq!(register("  reg reg$$y;"), Some("reg$$y"));
        for line in [
            "  // reg$$x",
            "  wire _reg$$x_q = \\reg$$x.y ;",
            "  reg$$x <= a;",
        ] {
            assert_eq!(register(line), None, "{line}");
        }
    }

    #[test]
    fn the_registers_of_a_module_stop_at_its_end() {
        let text = "// a\nmodule \\byte (\n  input a\n);\n  reg reg$$x;\nendmodule\n\n\
                    module m(\n);\n  wire _reg$$y_q;\nendmodule\n";
        let found = modules(text);
        let words = |name: &str| found[name].iter().copied().collect::<Vec<_>>();
        assert_eq!(words("\\byte"), ["reg$$x"]);
        assert_eq!(words("m"), [""; 0]);
    }
}
