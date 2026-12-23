// SPDX-License-Identifier: Apache-2.0
//! The CIRCT tools of the LEC flow, run as processes.

use std::collections::BTreeSet;
use std::ffi::OsStr;
use std::io::Write as _;
use std::process::{Command, Stdio};

use anyhow::{Context, Result, bail, ensure};

use super::{gate, mlir};

/// The tools that the flow runs. The development shell has each of them.
pub const REQUIRED: [&str; 3] = ["circt-opt", "circt-verilog", "circt-lec"];

/// The environment variable with the path of the Z3 library for `circt-lec`.
pub const Z3: &str = "SILICON_Z3_LIB";

/// Fails with a message that names the first tool that does not start.
pub fn require() -> Result<()> {
    for tool in REQUIRED {
        Command::new(tool)
            .arg("--version")
            .output()
            .with_context(|| format!("cannot run `{tool}`: run `cargo xtask lec` in the development shell (`nix develop`)"))?;
    }
    std::env::var(Z3).with_context(|| {
        format!("`{Z3}` is not set: run `cargo xtask lec` in the development shell (`nix develop`)")
    })?;
    Ok(())
}

/// Runs `program` with `args` and `stdin`, and returns its stdout. A start
/// failure or an exit code other than 0 is an error that names the program.
pub fn run(program: impl AsRef<OsStr>, args: &[&OsStr], stdin: &str) -> Result<String> {
    let program = program.as_ref();
    let shown = program.to_string_lossy();
    let mut child = Command::new(program)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("cannot run `{shown}`"))?;
    let pipe = child.stdin.take();
    // A thread writes stdin, so a tool that fills its stdout pipe first
    // does not block.
    let (written, out) = std::thread::scope(|s| {
        let writer = s.spawn(move || pipe.map_or(Ok(()), |mut p| p.write_all(stdin.as_bytes())));
        let out = child.wait_with_output();
        (writer.join(), out)
    });
    let out = out.with_context(|| format!("`{shown}` did not finish"))?;
    if !out.status.success() {
        bail!(
            "`{shown}` failed ({}):\n{}{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    match written {
        Ok(Ok(())) => {}
        Ok(Err(e)) => {
            return Err(e).with_context(|| format!("cannot write the input of `{shown}`"));
        }
        Err(_) => bail!("the input writer of `{shown}` panicked"),
    }
    String::from_utf8(out.stdout).with_context(|| format!("the output of `{shown}` is not UTF-8"))
}

fn args<'a>(items: &'a [&'a str]) -> Vec<&'a OsStr> {
    items.iter().map(OsStr::new).collect()
}

/// The MLIR of the module `top` of the Verilog `sv` and of the modules
/// below it (spec section 8.1 step 3). The flag keeps the array registers of
/// the memory models as registers. The other modules stay out, because
/// `--prepare-for-bmc` converts the clocks of `top` only. The import drops
/// the initial value of a register, so a Verilog with one is an error.
pub fn import(sv: &str, top: &str) -> Result<String> {
    super::sv::reject_initial_values(sv)?;
    let top = format!("--top={top}");
    run(
        "circt-verilog",
        &args(&[
            "--format=sv",
            "--ir-hw",
            "--detect-memories=false",
            &top,
            "-",
        ]),
        sv,
    )
}

/// The passes of spec section 8.1 steps 4 to 6 on `mlir` with the top module
/// `top`. The Lean modules are public, so the flattening inlines public
/// modules too. The Verilog import gives each clock as an `i1` that
/// `seq.to_clock` converts. `--prepare-for-bmc` makes it a clock port again.
/// The first `--canonicalize` removes a register that nothing reads, as
/// firtool does on the Rust side. The edge gate then gives the top the single
/// clock port that `--externalize-registers` accepts, and only the top stays.
/// The second result names the top ports that clock a register.
pub fn externalized(mlir: &str, top: &str) -> Result<(String, BTreeSet<String>)> {
    let prepare = format!("--prepare-for-bmc=top-module={top}");
    let prepared = run(
        "circt-opt",
        &args(&[
            "--hw-flatten-modules=hw-inline-public",
            "--canonicalize",
            &prepare,
            "--canonicalize",
        ]),
        mlir,
    )?;
    let gated = gate::gate(&mlir::top_only(&prepared, top)?, top)?;
    let mlir = run(
        "circt-opt",
        &args(&["--externalize-registers", "--canonicalize"]),
        &gated.mlir,
    )?;
    Ok((mlir, gated.clocks))
}

/// The names of `ports` for a message, or `none`.
fn listed(ports: &BTreeSet<String>) -> String {
    if ports.is_empty() {
        return "none".to_owned();
    }
    let names: Vec<String> = ports.iter().map(|p| format!("`{p}`")).collect();
    names.join(", ")
}

/// The result of one equivalence check.
#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Equal,
    /// The circuits differ. The text is the output of `circt-lec`.
    Differ(String),
}

/// Proves the module `top` of `lean` equal to the module `top` of `rust`
/// (spec section 8.1 steps 4 to 8). Both are MLIR with a definition for
/// each module.
pub fn compare(lean: &str, rust: &str, top: &str) -> Result<Verdict> {
    let (lean, lean_clocks) = externalized(lean, top).context("the Lean side")?;
    let (rust, rust_clocks) = externalized(rust, top).context("the Rust side")?;
    // The gate makes each clock an `i1`, so a port that clocks a register on
    // one side and is data on the other would match by name and type.
    ensure!(
        lean_clocks == rust_clocks,
        "the clock ports of the registers differ: {} on the Lean side, {} on the Rust side",
        listed(&lean_clocks),
        listed(&rust_clocks)
    );
    let lean_ports = mlir::ports(&lean, top).context("the Lean side")?;
    let rust_ports = mlir::ports(&rust, top).context("the Rust side")?;
    let dir = tempfile::tempdir().context("cannot make a temporary directory")?;
    let mut files = Vec::new();
    for (side, ports, other, name) in [
        (&lean, &lean_ports, &rust_ports, "lean.mlir"),
        (&rust, &rust_ports, &lean_ports, "rust.mlir"),
    ] {
        let text = mlir::with_wrapper(side, &mlir::wrapper(top, ports, other)?)?;
        let path = dir.path().join(name);
        std::fs::write(&path, text).with_context(|| format!("cannot write {}", path.display()))?;
        files.push(path);
    }
    let z3 = std::env::var(Z3).with_context(|| format!("`{Z3}` is not set"))?;
    let wrapper = backend_circt::names::lec_wrapper(top);
    let c1 = format!("--c1={wrapper}");
    let c2 = format!("--c2={wrapper}");
    let libs = format!("--shared-libs={z3}");
    let stdout = run(
        "circt-lec",
        &[
            files[0].as_os_str(),
            files[1].as_os_str(),
            OsStr::new(&c1),
            OsStr::new(&c2),
            OsStr::new("--run"),
            OsStr::new(&libs),
        ],
        "",
    )?;
    match stdout.trim() {
        "c1 == c2" => Ok(Verdict::Equal),
        "c1 != c2" => Ok(Verdict::Differ(stdout)),
        other => bail!("`circt-lec` gave no verdict: {other}"),
    }
}

/// The Verilog of the MLIR `mlir`, with the flags of `silicon verilog`. Only
/// the tests call it. They export a text that `silicon` gives for no design,
/// for example an MLIR with a deliberate defect. The names of these texts are
/// no reserved words of `firtool`, so it renames none.
#[cfg(test)]
pub fn verilog(mlir: &str) -> Result<String> {
    let flags = [
        "--format=mlir",
        "--disable-all-randomization",
        "--lowering-options=locationInfoStyle=none,disallowLocalVariables",
        "-",
    ];
    run("firtool", &args(&flags), mlir)
}

/// These tests need the CIRCT tools of the development shell.
#[cfg(test)]
mod tests {
    use backend_circt::{MemConfig, lower, memory_configs, memory_model};
    use core_ir::check::check;
    use core_ir::text::parse;

    use super::*;

    use crate::paths::corpus_file;

    fn lowered(src: &str) -> String {
        lower(&check(&parse(src).unwrap()).unwrap())
    }

    fn differs(verdict: &Verdict) -> bool {
        matches!(verdict, Verdict::Differ(_))
    }

    /// Whether the LEC fails because a port clocks a register on one side
    /// only.
    fn clock_ports_differ(result: Result<Verdict>) -> bool {
        result.is_err_and(|e| format!("{e:#}").contains("clock ports of the registers differ"))
    }

    /// The mutation of spec section 9: one side gives the register `r` the
    /// input `r_state` as its next value.
    #[test]
    fn the_spec_mutation_fails_the_lec() {
        let mlir = lowered(&corpus_file("reg_state.sil"));
        let rust = import(&verilog(&mlir).unwrap(), "top").unwrap();
        assert_eq!(compare(&mlir, &rust, "top").unwrap(), Verdict::Equal);
        let mutated = mlir.replace("seq.compreg %sum,", "seq.compreg %r_state,");
        assert_ne!(mutated, mlir);
        assert!(differs(&compare(&mutated, &rust, "top").unwrap()));
    }

    /// The two mutations of spec section 9 for one clock: the Verilog side
    /// gets an asynchronous reset or an inverted clock. The edge gate refuses
    /// both, and the correct design passes.
    #[test]
    fn an_asynchronous_reset_and_an_inverted_clock_fail_the_edge_gate() {
        let mlir = lowered(&corpus_file("counter.sil"));
        let sv = verilog(&mlir).unwrap();
        let rust = import(&sv, "counter").unwrap();
        assert_eq!(compare(&mlir, &rust, "counter").unwrap(), Verdict::Equal);
        for (to, why) in [
            ("posedge clk or posedge rst)", "an asynchronous reset"),
            ("negedge clk)", "comes from `seq.clock_inv`"),
        ] {
            let mutated = sv.replace("posedge clk)", to);
            assert_ne!(mutated, sv, "{to}");
            let rust = import(&mutated, "counter").unwrap();
            let error = compare(&mlir, &rust, "counter").unwrap_err();
            assert!(format!("{error:#}").contains(why), "{error:#}");
        }
    }

    /// Two clocks, a register on each, and a reset on the second clock.
    const TWO_CLOCKS: &str = "\
(design top
  (module top
    (input clk_a clock)
    (input clk_b clock)
    (input en (bits 1))
    (output q (bits 8))
    (reg a (bits 8) clk_a)
    (reg b (bits 8) clk_b (reset sync en (const 8 0)))
    (next a (add a (const 8 1)))
    (next b a)
    (assign q b)))
";

    /// The mutations of spec section 9 for two clocks. A register on the
    /// wrong clock fails, on the MLIR side and on the Verilog side. The edge
    /// gate refuses an asynchronous reset and an inverted clock. The correct
    /// design passes.
    #[test]
    fn a_register_on_the_wrong_clock_fails_the_lec() {
        let mlir = lowered(TWO_CLOCKS);
        let sv = verilog(&mlir).unwrap();
        let rust = import(&sv, "top").unwrap();
        assert_eq!(compare(&mlir, &rust, "top").unwrap(), Verdict::Equal);
        let moved = mlir.replace("seq.compreg %reg$$a, %clk_b", "seq.compreg %reg$$a, %clk_a");
        assert_ne!(moved, mlir);
        assert!(clock_ports_differ(compare(&moved, &rust, "top")));
        // Both registers swap their clocks: each clock still clocks a
        // register, so only the next functions tell the two sides apart.
        let swapped = mlir
            .replace(", %clk_a", ", %clk_x")
            .replace(", %clk_b", ", %clk_a")
            .replace(", %clk_x", ", %clk_b");
        assert_ne!(swapped, mlir);
        assert!(differs(&compare(&swapped, &rust, "top").unwrap()));
        let moved = sv.replace("posedge clk_b)", "posedge clk_a)");
        assert_ne!(moved, sv);
        let moved = import(&moved, "top").unwrap();
        assert!(clock_ports_differ(compare(&mlir, &moved, "top")));
        for (to, why) in [
            ("posedge clk_b or posedge en)", "an asynchronous reset"),
            ("negedge clk_b)", "comes from `seq.clock_inv`"),
        ] {
            let mutated = sv.replace("posedge clk_b)", to);
            assert_ne!(mutated, sv, "{to}");
            let rust = import(&mutated, "top").unwrap();
            let error = compare(&mlir, &rust, "top").unwrap_err();
            assert!(format!("{error:#}").contains(why), "{error:#}");
        }
    }

    /// The register `r` on `clk` with the next value `mux(d, h, r)`. The
    /// Verilog side swaps the roles of `clk` and `d`: both gate to the same
    /// next function, so only the clock ports of the registers tell them
    /// apart.
    #[test]
    fn a_clock_and_a_data_pin_with_swapped_roles_fail_the_lec() {
        let mlir = lowered(
            "(design top
  (module top
    (input clk clock)
    (input d (bits 1))
    (input h (bits 4))
    (output q (bits 4))
    (reg r (bits 4) clk)
    (next r (mux d h r))
    (assign q r)))",
        );
        let sv = |clock: &str, select: &str| {
            format!(
                "module top(input {}, input {}, input [3:0] h, output [3:0] q);\n  \
                 reg [3:0] reg$$r;\n  \
                 always_ff @(posedge {clock}) reg$$r <= {select} ? h : reg$$r;\n  \
                 assign q = reg$$r;\nendmodule\n",
                "clk", "d"
            )
        };
        let rust = import(&sv("clk", "d"), "top").unwrap();
        assert_eq!(compare(&mlir, &rust, "top").unwrap(), Verdict::Equal);
        let rust = import(&sv("d", "clk"), "top").unwrap();
        let error = compare(&mlir, &rust, "top").unwrap_err();
        assert!(
            format!("{error:#}").contains("clock ports of the registers differ"),
            "{error:#}"
        );
        // A port that is a clock and data on one side fails the gate. The
        // read is outside the process: the import folds a read of `clk`
        // inside its own `posedge clk` process.
        let both = sv("clk", "d").replace("assign q = reg$$r;", "assign q = reg$$r ^ {3'b0, clk};");
        assert_ne!(both, sv("clk", "d"));
        let rust = import(&both, "top").unwrap();
        let error = compare(&mlir, &rust, "top").unwrap_err();
        assert!(
            format!("{error:#}").contains("the edge gate cannot take"),
            "{error:#}"
        );
    }

    /// A child clock takes the edge bit of the parent clock that it connects
    /// to. One more connection to `clk_a` moves the register `a` of the child
    /// to the wrong clock.
    #[test]
    fn a_child_on_the_wrong_clock_fails_the_lec() {
        let mlir = lowered(&corpus_file("child_swapped_clocks.sil"));
        let rust = import(&verilog(&mlir).unwrap(), "top").unwrap();
        assert_eq!(compare(&mlir, &rust, "top").unwrap(), Verdict::Equal);
        let moved = mlir.replace("ca: %clk_b", "ca: %clk_a");
        assert_ne!(moved, mlir);
        assert!(clock_ports_differ(compare(&moved, &rust, "top")));
    }

    /// Swaps the two clocks of the Verilog of the designs with two clocks,
    /// in each sensitivity list and in each connection.
    fn swapped_clocks(sv: &str) -> String {
        let swapped = sv
            .replace("posedge clk_a", "posedge clk_x")
            .replace("posedge clk_b", "posedge clk_a")
            .replace("posedge clk_x", "posedge clk_b")
            .replace("(clk_a)", "(clk_x)")
            .replace("(clk_b)", "(clk_a)")
            .replace("(clk_x)", "(clk_b)");
        assert_ne!(swapped, sv);
        swapped
    }

    /// The child clocks of the corpus design move on the Verilog side. A move
    /// of both connections to one clock leaves a clock with no register. A swap
    /// of the connections gives each clock a register and another next
    /// function.
    #[test]
    fn a_child_clock_moved_on_the_verilog_side_fails_the_lec() {
        let mlir = lowered(&corpus_file("child_swapped_clocks.sil"));
        let sv = verilog(&mlir).unwrap();
        let rust = import(&sv, "top").unwrap();
        assert_eq!(compare(&mlir, &rust, "top").unwrap(), Verdict::Equal);
        let moved = sv.replace("(clk_a)", "(clk_b)");
        assert_ne!(moved, sv);
        let moved = import(&moved, "top").unwrap();
        assert!(clock_ports_differ(compare(&mlir, &moved, "top")));
        let swapped = import(&swapped_clocks(&sv), "top").unwrap();
        assert!(differs(&compare(&mlir, &swapped, "top").unwrap()));
    }

    /// The main LEC of the corpus memory on the second clock. The Rust memory
    /// model stands in for the memory on the Lean side as MLIR and on the
    /// Verilog side as Verilog. The real run compares the Lean model of each
    /// configuration with the Rust model in the model LEC. A move of the
    /// memory clock on the Verilog side fails.
    #[test]
    fn a_memory_on_the_second_clock_passes_and_its_move_fails_the_lec() {
        let design = check(&parse(&corpus_file("mem_second_clock.sil")).unwrap()).unwrap();
        let mlir = lower(&design);
        let configs = memory_configs(&design);
        let models: String = configs.iter().map(memory_model).collect();
        let lean = mlir::defined(&mlir, &mlir::modules(&models).unwrap()).unwrap();
        let sv = verilog(&mlir).unwrap() + &verilog(&models).unwrap();
        let rust = import(&sv, "top").unwrap();
        assert_eq!(compare(&lean, &rust, "top").unwrap(), Verdict::Equal);
        let moved = sv.replace("(clk_b)", "(clk_a)");
        assert_ne!(moved, sv);
        let moved = import(&moved, "top").unwrap();
        assert!(clock_ports_differ(compare(&lean, &moved, "top")));
        let swapped = import(&swapped_clocks(&sv), "top").unwrap();
        assert!(differs(&compare(&lean, &swapped, "top").unwrap()));
    }

    /// Spec D23: the stand-in of a black box with two clocks compares each
    /// clock connection, so two swapped clock connections fail.
    #[test]
    fn swapped_clocks_of_a_black_box_fail_the_lec() {
        let src = "\
(design top
  (extern blk
    (input ca clock)
    (input cb clock)
    (input a (bits 4))
    (output y (bits 4))
    (deps y (a)))
  (module top
    (input clk_a clock)
    (input clk_b clock)
    (input a (bits 4))
    (output q (bits 4))
    (inst u blk (ca clk_b) (cb clk_a) (a a))
    (assign q u.y)))
";
        let mlir = lowered(src);
        let lean = mlir::defined(&mlir, &std::collections::BTreeMap::new()).unwrap();
        let stand_ins = mlir::verilog_stand_ins(&mlir).unwrap();
        let sv = verilog(&mlir).unwrap();
        let rust = import(&format!("{sv}{stand_ins}"), "top").unwrap();
        assert_eq!(compare(&lean, &rust, "top").unwrap(), Verdict::Equal);
        let swapped = sv
            .replace("(clk_a)", "(clk_x)")
            .replace("(clk_b)", "(clk_a)")
            .replace("(clk_x)", "(clk_b)");
        assert_ne!(swapped, sv);
        let rust = import(&format!("{swapped}{stand_ins}"), "top").unwrap();
        // Both clocks still clock a register, so the next functions differ.
        assert!(differs(&compare(&lean, &rust, "top").unwrap()));
        // Only the further clock moves: the data registers keep `clk_b`.
        let moved = sv.replace("(clk_a)", "(clk_b)");
        assert_ne!(moved, sv);
        let rust = import(&format!("{moved}{stand_ins}"), "top").unwrap();
        assert!(clock_ports_differ(compare(&lean, &rust, "top")));
    }

    /// The clock of a top without a register is an `i1` after the import and
    /// a `!seq.clock` on the Lean side. The edge gate gives both sides an
    /// `i1` (#296).
    #[test]
    fn a_top_without_a_register_passes_the_lec() {
        let mlir = lowered(
            "(design top
  (module top
    (input clk clock)
    (input a (bits 4))
    (output q (bits 4))
    (assign q a)))",
        );
        let rust = import(&verilog(&mlir).unwrap(), "top").unwrap();
        assert_eq!(compare(&mlir, &rust, "top").unwrap(), Verdict::Equal);
    }

    /// firtool deletes a register that nothing reads, and the Lean side keeps
    /// it, so the comparison needs the canonicalize pass on both sides (#323).
    #[test]
    fn an_unread_register_does_not_fail_the_lec() {
        let mlir = lowered(
            "(design top
  (module top
    (input clk clock)
    (input a (bits 4))
    (output q (bits 4))
    (reg live (bits 4) clk)
    (reg dead (bits 4) clk)
    (next live (add live a))
    (next dead a)
    (assign q live)))",
        );
        let rust = import(&verilog(&mlir).unwrap(), "top").unwrap();
        assert_eq!(compare(&mlir, &rust, "top").unwrap(), Verdict::Equal);
    }

    #[test]
    fn swapped_address_bits_fail_the_model_lec() {
        let config = MemConfig {
            depth: 12,
            width: 8,
            reads: 1,
            writes: 1,
        };
        let (name, model) = (config.module_name(), memory_model(&config));
        let sv = verilog(&model).unwrap();
        let rust = import(&sv, &name).unwrap();
        assert_eq!(compare(&model, &rust, &name).unwrap(), Verdict::Equal);
        let swapped = sv.replace("reg$$mem[r0_addr]", "reg$$mem[{r0_addr[0], r0_addr[3:1]}]");
        assert_ne!(swapped, sv);
        let rust = import(&swapped, &name).unwrap();
        assert!(differs(&compare(&model, &rust, &name).unwrap()));
    }

    /// The stand-in of a black box makes each output a free input and each
    /// input an output of the comparison.
    #[test]
    fn a_black_box_connection_counts() {
        let mlir = lowered(&corpus_file("hierarchy_extern.sil"));
        let lean = mlir::defined(&mlir, &std::collections::BTreeMap::new()).unwrap();
        let sv = verilog(&mlir).unwrap() + &mlir::verilog_stand_ins(&mlir).unwrap();
        let rust = import(&sv, "top").unwrap();
        assert_eq!(compare(&lean, &rust, "top").unwrap(), Verdict::Equal);
        for (from, to) in [("assign z = _u_y;", "assign z = x;"), (".a (x)", ".a (~x)")] {
            let mutated = sv.replace(from, to);
            assert_ne!(mutated, sv, "{from}");
            let rust = import(&mutated, "top").unwrap();
            assert!(differs(&compare(&lean, &rust, "top").unwrap()), "{from}");
        }
    }

    /// Two black boxes with the same ports differ: the names of the stand-in
    /// registers hold the name of the black box.
    #[test]
    fn swapped_black_boxes_fail_the_lec() {
        let src = "\
(design top
  (extern blk_a (input c clock) (input a (bits 2)) (output y (bits 2)) (deps y (a)))
  (extern blk_b (input c clock) (input a (bits 2)) (output y (bits 2)) (deps y (a)))
  (module top
    (input clk clock)
    (input x (bits 2))
    (output p (bits 2))
    (output q (bits 2))
    (inst u blk_a (c clk) (a x))
    (inst v blk_b (c clk) (a x))
    (assign p u.y)
    (assign q v.y)))
";
        let mlir = lowered(src);
        let lean = mlir::defined(&mlir, &std::collections::BTreeMap::new()).unwrap();
        let stand_ins = mlir::verilog_stand_ins(&mlir).unwrap();
        let sv = verilog(&mlir).unwrap();
        let rust = import(&format!("{sv}{stand_ins}"), "top").unwrap();
        assert_eq!(compare(&lean, &rust, "top").unwrap(), Verdict::Equal);
        let swapped = sv
            .replace("blk_a u (", "blk_x u (")
            .replace("blk_b v (", "blk_a v (")
            .replace("blk_x u (", "blk_b u (");
        assert_ne!(swapped, sv);
        let rust = import(&format!("{swapped}{stand_ins}"), "top").unwrap();
        // The swapped stand-in registers have other names, so the wrapper
        // rejects the ports, which is a failure of the check.
        let error = compare(&lean, &rust, "top").unwrap_err();
        assert!(format!("{error:#}").contains("has no match"), "{error:#}");
    }

    /// The import would drop an initial value, so it rejects one.
    #[test]
    fn an_initial_value_fails_the_import() {
        let sv = verilog(&lowered(&corpus_file("reg_state.sil"))).unwrap();
        import(&sv, "top").unwrap();
        let mutated = sv.replace("reg  [7:0] reg$$r;", "reg  [7:0] reg$$r = 8'h0;");
        assert_ne!(mutated, sv);
        let error = import(&mutated, "top").unwrap_err().to_string();
        assert!(error.contains("initial value"), "{error}");
    }

    #[test]
    fn a_tool_failure_names_the_tool() {
        let error = run("circt-opt", &args(&["--no-such-flag"]), "").unwrap_err();
        assert!(
            error.to_string().starts_with("`circt-opt` failed"),
            "{error}"
        );
        let error = run("silicon-no-such-tool", &[], "").unwrap_err();
        assert_eq!(error.to_string(), "cannot run `silicon-no-such-tool`");
    }
}
