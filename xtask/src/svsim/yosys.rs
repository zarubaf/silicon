// SPDX-License-Identifier: Apache-2.0
//! The reading of Yosys of the emitted files of one design (#697). The
//! equivalence method of the Chipyard port reads the emitted Verilog
//! with the Verilog reader of Yosys. Thus Yosys must accept each emitted
//! file, and its reading must mean what the reading of Verilator means.
//!
//! Yosys reads the files, checks the hierarchy below the top, and turns each
//! process into cells. `check -assert` then fails for a wire with no driver,
//! a wire with two drivers, and a combinational loop. Then Yosys writes its
//! reading as plain Verilog. That text must give no register a start value,
//! so the start state of its simulation is the one of the testbench run. `cargo
//! xtask svsim` simulates that text under the testbench of the design, so a
//! wrong reading shows as a wrong output of a step.
//!
//! The text of Yosys is not the emitted text, and its style gives warnings
//! in Verilator: Yosys leaves out a pin with no connection, and it applies
//! `!` to a value of more bits. A configuration file of Verilator thus turns
//! the warnings off for this one file. The testbench keeps each warning, so
//! a port of the top that Yosys drops or resizes is still an error.

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};

use crate::lec::sv::reject_initial_values;

/// The file of the directory of a design that holds the reading of Yosys.
const NETLIST: &str = "yosys.v";

/// The configuration file of Verilator for [`NETLIST`].
const WAIVER: &str = "yosys.vlt";

/// Reads the files `sources` of the directory `dir` with Yosys, with the
/// module `top` as the top. Returns the sources of its reading for
/// Verilator: the configuration file, then the text. Each warning of Yosys
/// is an error.
///
/// # Errors
///
/// Yosys is absent, it rejects a file or gives a warning, or its text gives
/// a register a start value.
pub fn netlist(sources: &[PathBuf], top: &str, dir: &Path) -> Result<Vec<PathBuf>> {
    let mut read = "read_verilog -sv".to_owned();
    for source in sources {
        let name = source.strip_prefix(dir).unwrap_or(source);
        read.push(' ');
        read.push_str(&name.to_string_lossy());
    }
    // A name with `\` is a public name of Yosys, exactly as the text has it.
    let hierarchy = format!("hierarchy -check -top \\{top}");
    let write = format!("write_verilog -noattr {NETLIST}");
    let out = Command::new("yosys")
        .args(["-q", "-e", ".", "-p", &read, "-p", &hierarchy])
        .args(["-p", "proc", "-p", "check -assert", "-p", &write])
        .current_dir(dir)
        .output()
        .context("cannot run `yosys`")?;
    if !out.status.success() {
        bail!(
            "Yosys rejects the emitted files ({}):\n{}{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let text = std::fs::read_to_string(dir.join(NETLIST))?;
    reject_initial_values(&text).context("the text that Yosys writes")?;
    let waiver = format!("`verilator_config\nlint_off -file \"*/{NETLIST}\"\n");
    std::fs::write(dir.join(WAIVER), waiver)?;
    Ok(vec![dir.join(WAIVER), dir.join(NETLIST)])
}

/// These tests need Yosys from the development shell.
#[cfg(test)]
mod tests {
    use super::*;

    /// The result of the reading of the text `sv` with the top `top`.
    fn read(sv: &str, top: &str) -> Result<String> {
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("design.sv");
        std::fs::write(&source, sv)?;
        netlist(&[source], top, dir.path())?;
        Ok(std::fs::read_to_string(dir.path().join(NETLIST))?)
    }

    #[test]
    fn the_reading_keeps_a_core_name_and_a_keyword_name() {
        let sv = "module \\byte (input clock$0clk, input [7:0] \\case , output [7:0] q$0e);\n  \
                  reg [7:0] reg$$r;\n  always_ff @(posedge clock$0clk)\n    reg$$r <= \\case ;\n  \
                  assign q$0e = reg$$r;\nendmodule\n";
        let netlist = read(sv, "byte").unwrap();
        for name in [
            "module \\byte ",
            "\\clock$0clk ",
            "\\case ",
            "\\q$0e ",
            "\\reg$$r ",
        ] {
            assert!(netlist.contains(name), "{name}\n{netlist}");
        }
    }

    #[test]
    fn a_module_without_a_definition_is_an_error() {
        let sv = "module top(input a, output b);\n  kid k (.a(a), .b(b));\nendmodule\n";
        let error = format!("{:#}", read(sv, "top").err().unwrap());
        assert!(
            error.starts_with("Yosys rejects the emitted files") && error.contains("kid"),
            "{error}"
        );
    }

    #[test]
    fn a_wire_with_two_drivers_is_an_error() {
        let sv = "module top(input a, input b, output q);\n  wire w;\n  assign w = a;\n  \
                  assign w = b;\n  assign q = w;\nendmodule\n";
        let error = format!("{:#}", read(sv, "top").err().unwrap());
        assert!(
            error.starts_with("Yosys rejects the emitted files"),
            "{error}"
        );
    }

    #[test]
    fn a_start_value_of_a_register_is_an_error() {
        let sv = "module top(input c, input a, output q);\n  reg r = 1'b1;\n  \
                  always @(posedge c) r <= a;\n  assign q = r;\nendmodule\n";
        let error = format!("{:#}", read(sv, "top").err().unwrap());
        assert!(
            error.starts_with("the text that Yosys writes: the Verilog"),
            "{error}"
        );
    }

    #[test]
    fn a_variable_of_a_process_is_an_error() {
        let sv = "module top(input c, input [3:0] a, output [3:0] q);\n  reg [3:0] r;\n  \
                  always_ff @(posedge c) begin\n    automatic logic [3:0] t = a + 4'h1;\n    \
                  r <= t;\n  end\n  assign q = r;\nendmodule\n";
        let error = format!("{:#}", read(sv, "top").err().unwrap());
        assert!(
            error.contains("Invalid nesting of always blocks"),
            "{error}"
        );
    }
}
