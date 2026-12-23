// SPDX-License-Identifier: Apache-2.0
//! Tests of the names of the Verilog of a design: each module, extern, port,
//! instance, and memory keeps its core name (spec section 7.3), and
//! `circt-verilog` reads that name.

mod common;

use std::error::Error;

use backend_circt::{MemConfig, design_verilog, lower, memory_configs, models_verilog};
use core_ir::check::check;
use core_ir::text::parse;
use core_ir::typed::Design;

type Test = Result<(), Box<dyn Error>>;

/// Each name is a keyword of the Verilog standard, except these. `VCS` is a
/// reserved word of `firtool` only. `logic_0` is the name that `firtool`
/// gives a renamed `logic`. `global` and `soft` are keywords that `firtool`
/// does not reserve.
const KEYWORDS: &str = "\
(design byte
  (module byte
    (input clk clock)
    (input edge (bits 8))
    (input p$byte (bits 8))
    (input logic (bits 8))
    (input logic_0 (bits 8))
    (input global (bits 8))
    (input VCS (bits 8))
    (output wire (bits 8))
    (output soft (bits 8))
    (reg bit (bits 8) clk)
    (next bit (add edge logic))
    (let always (bits 8) (xor bit p$byte))
    (mem static (bits 8) 2 clk)
    (write static 0 (extract edge 0 1) logic (const 1 1))
    (inst begin end (clk clk) (case always))
    (inst do string (for global))
    (assign wire (add begin.default (read static (extract logic_0 0 1))))
    (assign soft (add do.while VCS)))
  (module end
    (input clk clock)
    (input case (bits 8))
    (output default (bits 8))
    (reg r (bits 8) clk)
    (next r (not case))
    (assign default r))
  (extern string
    (input for (bits 8))
    (output while (bits 8))
    (deps while (for))))
";

fn design(src: &str) -> Result<Design, Box<dyn Error>> {
    let ast = parse(src).map_err(|d| d.to_string())?;
    Ok(check(&ast).map_err(|d| d.to_string())?)
}

/// The MLIR that `circt-verilog` gives for the Verilog `sv`.
fn imported(sv: &str) -> Result<String, Box<dyn Error>> {
    let out = common::run("circt-verilog", &["--format=sv", "--ir-hw", "-"], sv)?;
    assert!(
        out.status.success(),
        "{}\n{sv}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?)
}

#[test]
fn a_keyword_is_an_escaped_identifier_in_each_place() -> Test {
    let sv = design_verilog(&design(KEYWORDS)?)?;
    for text in [
        "module \\byte (\n",
        " \\edge ,\n",
        " p$byte,\n",
        " \\logic ,\n",
        " logic_0,\n",
        " \\global ,\n",
        " VCS,\n",
        " \\wire ,\n",
        " \\soft \n);",
        "  \\end  \\begin  (\n",
        "  \\string  \\do  (\n",
        "  mem$$2x8_r1w1 \\static  (\n",
        "module \\end (\n",
        " reg$$bit;\n",
    ] {
        assert!(sv.contains(text), "no `{text}` in\n{sv}");
    }
    for text in ["_0_0", "byte_0", "edge_0", " kw$$", "(kw$$", ".kw$$"] {
        assert!(!sv.contains(text), "`{text}` in\n{sv}");
    }
    Ok(())
}

/// The memory model and a stand-in of the extern let the import resolve
/// each instance.
#[test]
fn the_import_of_the_verilog_gives_the_core_names() -> Test {
    let design = design(KEYWORDS)?;
    let stand_in = "module \\string (input [7:0] \\for , output [7:0] \\while );\n  \
                    assign \\while = \\for ;\nendmodule\n";
    let sv = design_verilog(&design)? + &models_verilog(&memory_configs(&design))? + stand_in;
    let mlir = imported(&sv)?;
    for text in [
        "hw.module @byte(",
        "in %edge : i8",
        "in %p$byte : i8",
        "in %logic : i8",
        "in %logic_0 : i8",
        "in %global : i8",
        "in %VCS : i8",
        "out wire : i8",
        "out soft : i8",
        "hw.instance \"begin\" @end(clk: ",
        "case: ",
        "-> (default: i8)",
        "hw.instance \"do\" @string(for: ",
        "hw.instance \"static\" @mem$$2x8_r1w1(",
    ] {
        assert!(mlir.contains(text), "no `{text}` in\n{mlir}");
    }
    Ok(())
}

/// `firtool` names the wire of the output `q` of the instance `b` as
/// `_b_q`. It gave this name to the wire first, and the instance `_b_q` got
/// another name.
#[test]
fn an_instance_keeps_its_name_next_to_a_wire_of_firtool() -> Test {
    let src = "\
(design top
  (module top
    (input clk clock)
    (input x (bits 8))
    (output y (bits 8))
    (inst _b_q kid (clk clk) (d x))
    (inst b kid (clk clk) (d x))
    (assign y (mul b.q (add b.q _b_q.q))))
  (module kid
    (input clk clock)
    (input d (bits 8))
    (output q (bits 8))
    (reg r (bits 8) clk)
    (next r d)
    (assign q r)))
";
    let sv = design_verilog(&design(src)?)?;
    assert!(sv.contains("  kid _b_q (\n"), "{sv}");
    assert!(sv.contains("  kid b (\n"), "{sv}");
    Ok(())
}

#[test]
fn the_mlir_of_the_spec_has_no_placeholder() -> Test {
    let mlir = lower(&design(KEYWORDS)?);
    assert!(mlir.contains("hw.module @byte(in %clk : !seq.clock, in %edge : i8, "));
    assert!(mlir.contains(" = hw.instance \"begin\" @end(clk: %clk: !seq.clock, case: "));
    assert!(
        !mlir.contains("kw$$") && !mlir.contains("hw.verilogName"),
        "{mlir}"
    );
    Ok(())
}

/// The Verilog reader of Yosys rejects a variable that a process declares
/// (#697). Without the lowering option, the model keeps its next state in
/// such a variable.
#[test]
fn no_process_of_a_memory_model_declares_a_variable() -> Test {
    let config = MemConfig {
        depth: 4,
        width: 8,
        reads: 1,
        writes: 1,
    };
    let sv = models_verilog(&[config])?;
    assert!(
        sv.contains("  reg [3:0][7:0] _GEN;\n  always_comb begin\n"),
        "{sv}"
    );
    assert!(!sv.contains("automatic"), "{sv}");
    Ok(())
}
