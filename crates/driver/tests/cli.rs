// SPDX-License-Identifier: Apache-2.0
//! Tests of the `silicon` binary: output bytes and exit codes.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use testkit::bins::{self, CHECK_VARIABLE};
use testkit::source;
use testkit::spawn::spawn;

/// A `silicon` command that validates with the real checker.
fn silicon_command() -> Command {
    bins::silicon(Path::new(env!("CARGO_BIN_EXE_silicon")))
}

const COUNTER: &str = "\
(design counter
  (module counter
    (input clk clock)
    (input rst (bits 1))
    (input en (bits 1))
    (output q (bits 8))
    (reg r (bits 8) clk (reset sync rst (const 8 0)))
    (let inc (bits 8) (add r (const 8 1)))
    (next r (mux en inc r))
    (assign q r)))
";

const REORDERED: &str = "\
(design counter
  (module counter
    (input clk clock)
    (input rst (bits 1))
    (input en (bits 1))
    (output q (bits 8))
    (assign q r)
    (next r (mux en inc r))
    (let inc (bits 8) (add r (const 8 1)))
    (reg r (bits 8) clk (reset sync rst (const 8 0)))))
";

const E004: &str = "\
(design d
  (module d
    (input a (bits 1))
    (input b (bits 2))
    (output q (bits 1))
    (assign q (add a b))))
";

const EXTERN: &str = "\
(design d
  (extern blk
    (input a (bits 1))
    (output y (bits 1))
    (deps y (a)))
  (module d
    (input a (bits 1))
    (output q (bits 1))
    (assign q a)))
";

/// Depth 12 needs guards. The two memories have the configurations
/// `12x8_r2w1` and `12x8_r1w0`.
const MEMORY: &str = "\
(design top
  (module top
    (input clk clock)
    (input x (bits 4))
    (input y (bits 4))
    (input d (bits 8))
    (input we (bits 1))
    (output p (bits 8))
    (output q (bits 8))
    (mem m (bits 8) 12 clk)
    (mem n (bits 8) 12 clk)
    (write m 0 x d we)
    (assign p (read m x))
    (assign q (xor (read m y) (read n y)))))
";

type Test = Result<(), Box<dyn std::error::Error>>;

fn file(name: &str, bytes: &[u8]) -> std::io::Result<PathBuf> {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, bytes)?;
    Ok(path)
}

fn silicon(args: &[&str], path: &PathBuf, stdin: &str) -> std::io::Result<Output> {
    let mut command = silicon_command();
    command.args(args).arg(path);
    spawn(&mut command, stdin)
}

fn text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// `const X: T = ((...1...));` with `n` pairs of parentheses.
fn nested(n: usize) -> String {
    format!("const X: T = {}1{};\n", "(".repeat(n), ")".repeat(n))
}

/// A file with 1,000,000 open brackets in a constant of type `ty`.
fn open_brackets(ty: &str) -> String {
    format!("const X: {ty} = {}", "(".repeat(1_000_000))
}

/// A file with a chain of 1,000,000 prefix minus signs.
fn minus_chain() -> String {
    format!("const X: T = {}1;\n", "-".repeat(1_000_000))
}

/// A chain of 1,000,000 links of `else if` (ADR 0053): a height error at its first `if`.
fn else_if_chain() -> String {
    format!(
        "const X: T = if (a) {{ 1 }}{} else {{ 1 }};\n",
        " else if (a) { 1 }".repeat(1_000_000)
    )
}

/// A module whose `match` has one arm with a list of `n` patterns on a `UInt[20]` (ADR 0054).
fn pattern_list(n: usize) -> String {
    let list: Vec<String> = (0..n).map(|k| k.to_string()).collect();
    format!(
        "module M() domains() {{\n    input s: UInt[20];\n    output y: UInt[4];\n    \
         y := match (s) {{ {} => 1, _ => 2 }};\n}}\n",
        list.join(" | ")
    )
}

/// Runs `silicon` and `silicon-check` as `COMMAND FILE ARGS...` as `testkit::source::agreed`
/// says. Returns the output of `silicon`.
fn agree(command: &str, flags: &[&str], path: &Path) -> Result<Output, Box<dyn std::error::Error>> {
    let binary = PathBuf::from(env!("CARGO_BIN_EXE_silicon"));
    Ok(source::agreed(&binary, command, path, flags)?)
}

#[test]
fn check_accepts_the_counter() -> Test {
    let out = silicon(&["check"], &file("ok.sil", COUNTER.as_bytes())?, "")?;
    assert_eq!((text(&out).as_str(), out.status.code()), ("ok\n", Some(0)));
    Ok(())
}

#[test]
fn check_reports_a_design_error() -> Test {
    let out = silicon(&["check"], &file("e004.sil", E004.as_bytes())?, "")?;
    assert!(text(&out).starts_with("error[E004]: 6:"), "{}", text(&out));
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

#[test]
fn a_file_that_is_not_utf8_is_a_usage_error() -> Test {
    let out = silicon(&["check"], &file("bad.sil", &[0xff, 0xfe])?, "")?;
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(text(&out), "");
    Ok(())
}

#[test]
fn a_missing_file_is_a_usage_error() -> Test {
    let missing = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("missing.sil");
    let out = silicon(&["check"], &missing, "")?;
    assert_eq!(out.status.code(), Some(2));
    Ok(())
}

#[test]
fn fmt_prints_the_canonical_text() -> Test {
    let out = silicon(&["fmt"], &file("re.sil", REORDERED.as_bytes())?, "")?;
    assert_eq!(text(&out), COUNTER);
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

#[test]
fn fmt_reports_a_checker_error() -> Test {
    let out = silicon(&["fmt"], &file("fe.sil", E004.as_bytes())?, "")?;
    assert!(text(&out).starts_with("error[E004]: 6:"), "{}", text(&out));
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

#[test]
fn run_prints_one_line_per_input_line() -> Test {
    let input = "in=(rst 1 en 0)\nin=(rst 0 en 1)\nin=(rst 0 en 1)\nin=(rst 0 en 0)\n";
    let out = silicon(&["run"], &file("run.sil", COUNTER.as_bytes())?, input)?;
    assert_eq!(text(&out), "out=(q 0)\nout=(q 0)\nout=(q 1)\nout=(q 2)\n");
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

#[test]
fn run_stops_at_a_bad_line() -> Test {
    let input = "in=(rst 1 en 0)\nin=(rst 0 en 1)\nin=(rst 0)\nin=(rst 0 en 1)\n";
    let out = silicon(&["run"], &file("bad_run.sil", COUNTER.as_bytes())?, input)?;
    assert_eq!(text(&out), "out=(q 0)\nout=(q 0)\n");
    assert_eq!(out.status.code(), Some(2));
    Ok(())
}

/// The field `ev=` lists the clocks with an edge (spec section 6.4.3). A hold step keeps the
/// state, and a reset without an edge has no effect.
#[test]
fn run_reads_the_event_field() -> Test {
    let input = "in=(rst 0 en 1)\nin=(rst 0 en 1) ev=()\nin=(rst 1 en 1) ev=()\n\
                 in=(rst 0 en 1) ev=(clk)\nin=(rst 0 en 0)\n";
    let out = silicon(&["run"], &file("event.sil", COUNTER.as_bytes())?, input)?;
    assert_eq!(
        text(&out),
        "out=(q 0)\nout=(q 1)\nout=(q 1)\nout=(q 1)\nout=(q 2)\n"
    );
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

#[test]
fn run_stops_at_a_faulty_event_field() -> Test {
    for fault in ["ev=(rst)", "ev=(clk clk)", "ev=(en", "ev(clk)"] {
        let input = format!("in=(rst 1 en 0)\nin=(rst 0 en 1) {fault}\nin=(rst 0 en 1)\n");
        let out = silicon(
            &["run"],
            &file("bad_event.sil", COUNTER.as_bytes())?,
            &input,
        )?;
        assert_eq!(text(&out), "out=(q 0)\n", "{fault}");
        assert_eq!(out.status.code(), Some(2), "{fault}");
    }
    Ok(())
}

/// Two registers, each on its own clock.
const TWO_CLOCKS: &str = "\
(design top
  (module top
    (input clk_a clock)
    (input clk_b clock)
    (input rst (bits 1))
    (output qa (bits 8))
    (output qb (bits 8))
    (reg a (bits 8) clk_a)
    (reg b (bits 8) clk_b (reset sync rst (const 8 0)))
    (next a (add a (const 8 1)))
    (next b a)
    (assign qa a)
    (assign qb b)))
";

/// A fault in the event field is a usage error in `silicon` and in `silicon-check` (spec
/// section 6.4.3). Both stop at the faulty line, and the lines before it stay on stdout.
#[test]
fn both_tools_stop_at_a_faulty_event_field() -> Test {
    let path = file("bad_event_both.sil", TWO_CLOCKS.as_bytes())?;
    for fault in [
        "ev=(clk_b clk_a)",
        "ev=(clk)",
        "ev=(rst)",
        "ev=(clk_a clk_a)",
        "ev=(clk_a",
        "ev(clk_a)",
    ] {
        let input = format!("in=(rst 0) ev=(clk_a)\nin=(rst 0) {fault}\nin=(rst 0)\n");
        for (name, mut tool) in [
            ("silicon", silicon_command()),
            ("silicon-check", Command::new(bins::silicon_check())),
        ] {
            let out = spawn(tool.arg("run").arg(&path), &input)?;
            assert_eq!(
                (text(&out).as_str(), out.status.code()),
                ("out=(qa 0 qb 0)\n", Some(2)),
                "{name}: {fault}"
            );
        }
    }
    Ok(())
}

/// A source design with two domains (front-end spec, section 11.2).
const TWO_DOMAINS: &str = "\
module Two() domains(a, b) {
    input x: Bool in a;
    output p: Bool in a;
    reg r: Bool in a = false;
    r := x;
    p := r;
}
";

/// A fault in the event field of a source vector is a usage error with exit code 2 in both
/// tools, after the output lines of the lines before it (front-end spec, section 11.2).
#[test]
fn both_tools_stop_at_a_faulty_source_event_field() -> Test {
    let path = file("bad_event_two.si", TWO_DOMAINS.as_bytes())?;
    let line = "in=(a$0rst false b$0rst false x true)";
    for fault in [
        "ev=(b$0clk a$0clk)",
        "ev=(c$0clk)",
        "ev=(a$0clk a$0clk)",
        "ev=(a$0clk",
    ] {
        let input = format!("{line} ev=(a$0clk)\n{line} {fault}\n{line}\n");
        for (name, mut tool) in [
            ("silicon", silicon_command()),
            ("silicon-check", Command::new(bins::silicon_check())),
        ] {
            let out = spawn(tool.arg("run").arg(&path).arg("--top").arg("Two()"), &input)?;
            assert_eq!(
                (text(&out).as_str(), out.status.code()),
                ("out=(p false)\n", Some(2)),
                "{name}: {fault}"
            );
        }
    }
    Ok(())
}

/// LF alone ends a line (spec section 6.4.3): a CR is bad syntax.
#[test]
fn run_rejects_a_crlf_input_line() -> Test {
    let input = "in=(rst 1 en 0)\nin=(rst 0 en 1)\r\nin=(rst 0 en 1)\n";
    let out = silicon(&["run"], &file("crlf.sil", COUNTER.as_bytes())?, input)?;
    assert_eq!(text(&out), "out=(q 0)\n");
    assert_eq!(out.status.code(), Some(2));
    Ok(())
}

#[test]
fn run_accepts_a_last_line_without_lf() -> Test {
    let input = "in=(rst 1 en 0)\nin=(rst 0 en 1)";
    let out = silicon(&["run"], &file("no_lf.sil", COUNTER.as_bytes())?, input)?;
    assert_eq!(text(&out), "out=(q 0)\nout=(q 0)\n");
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

#[test]
fn run_rejects_an_extern() -> Test {
    let out = silicon(&["run"], &file("ext.sil", EXTERN.as_bytes())?, "in=(a 1)\n")?;
    assert!(
        text(&out).starts_with("error[E014]: 2:3:"),
        "{}",
        text(&out)
    );
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

#[test]
fn run_reports_a_checker_error_before_an_extern() -> Test {
    let src = EXTERN.replace("(assign q a)", "(assign q b)");
    let out = silicon(
        &["run"],
        &file("ext_err.sil", src.as_bytes())?,
        "in=(a 1)\n",
    )?;
    assert!(text(&out).starts_with("error[E003]: "), "{}", text(&out));
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

#[test]
fn run_rejects_a_blank_input_line() -> Test {
    for (name, input, printed) in [
        ("blank.sil", "in=(rst 1 en 0)\n\n", "out=(q 0)\n"),
        ("bare.sil", "in=\n", ""),
    ] {
        let out = silicon(&["run"], &file(name, COUNTER.as_bytes())?, input)?;
        assert_eq!(text(&out), printed, "{input:?}");
        assert_eq!(out.status.code(), Some(2), "{input:?}");
    }
    Ok(())
}

#[test]
fn an_unknown_subcommand_is_a_usage_error() -> Test {
    let out = silicon(
        &["frobnicate"],
        &file("unknown.sil", COUNTER.as_bytes())?,
        "",
    )?;
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(text(&out), "");
    Ok(())
}

#[test]
fn lower_prints_the_mlir() -> Test {
    let out = silicon(&["lower"], &file("lower.sil", COUNTER.as_bytes())?, "")?;
    assert!(
        text(&out).starts_with("hw.module @counter(in %clk : !seq.clock, "),
        "{}",
        text(&out)
    );
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

#[test]
fn lower_reports_a_checker_error() -> Test {
    let out = silicon(&["lower"], &file("lower_e004.sil", E004.as_bytes())?, "")?;
    assert!(text(&out).starts_with("error[E004]: 6:"), "{}", text(&out));
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

#[test]
fn lower_accepts_an_extern() -> Test {
    let out = silicon(&["lower"], &file("lower_ext.sil", EXTERN.as_bytes())?, "")?;
    assert!(
        text(&out).contains("hw.module.extern @blk("),
        "{}",
        text(&out)
    );
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

#[test]
fn verilog_prints_the_counter() -> Test {
    let out = silicon(
        &["verilog"],
        &file("v_counter.sil", COUNTER.as_bytes())?,
        "",
    )?;
    assert!(text(&out).contains("module counter("), "{}", text(&out));
    assert!(text(&out).contains("reg$$r"), "{}", text(&out));
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

#[test]
fn verilog_instantiates_each_memory_without_a_body() -> Test {
    let out = silicon(&["verilog"], &file("v_mem.sil", MEMORY.as_bytes())?, "")?;
    let sv = text(&out);
    assert!(sv.contains("mem$$12x8_r2w1 m ("), "{sv}");
    assert!(sv.contains("mem$$12x8_r1w0 n ("), "{sv}");
    assert!(!sv.contains("module mem$$"), "{sv}");
    assert!(!sv.contains("reg$$mem"), "{sv}");
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

#[test]
fn verilog_models_prints_one_model_per_configuration() -> Test {
    let out = silicon(
        &["verilog", "--models"],
        &file("models.sil", MEMORY.as_bytes())?,
        "",
    )?;
    let sv = text(&out);
    let modules: Vec<&str> = sv.lines().filter(|l| l.starts_with("module ")).collect();
    assert_eq!(
        modules,
        ["module mem$$12x8_r1w0(", "module mem$$12x8_r2w1("],
        "{sv}"
    );
    assert_eq!(sv.matches("reg [15:0][7:0] reg$$mem;").count(), 2, "{sv}");
    assert_eq!(out.status.code(), Some(0));
    let out = silicon(
        &["verilog", "--models"],
        &file("no_models.sil", COUNTER.as_bytes())?,
        "",
    )?;
    assert!(!text(&out).contains("module "), "{}", text(&out));
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

/// Step 3 of the LEC flow of spec section 8.1 reads both outputs together.
#[test]
fn circt_verilog_reads_the_design_and_the_models() -> Test {
    let src = file("flow.sil", MEMORY.as_bytes())?;
    let design = silicon(&["verilog"], &src, "")?;
    let models = silicon(&["verilog", "--models"], &src, "")?;
    let out_sv = file("flow_out.sv", &design.stdout)?;
    let models_sv = file("flow_models.sv", &models.stdout)?;
    let out = circt_verilog(&[&out_sv, &models_sv])?;
    let stdout = text(&out);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains("hw.module @top("), "{stdout}");
    assert!(stdout.contains("reg$$mem"), "{stdout}");
    Ok(())
}

/// Runs `circt-verilog --ir-hw --detect-memories=false` on the Verilog `files` together. The
/// tool elaborates them, so a module that they instantiate and do not define fails.
fn circt_verilog(files: &[&Path]) -> std::io::Result<Output> {
    spawn(
        Command::new("circt-verilog")
            .args(["--ir-hw", "--detect-memories=false"])
            .args(files),
        "",
    )
}

#[test]
fn a_missing_circt_tool_is_a_usage_error() -> Test {
    let src = file("no_tool.sil", COUNTER.as_bytes())?;
    for args in [&["verilog"][..], &["verilog", "--models"]] {
        let mut command = silicon_command();
        command.args(args).arg(&src).env("PATH", "");
        let out = spawn(&mut command, "")?;
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert_eq!(text(&out), "");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("firtool"), "{stderr}");
    }
    Ok(())
}

fn with_checker(checker: &str, args: &[&str], name: &str) -> std::io::Result<Output> {
    let src = file(name, COUNTER.as_bytes())?;
    let mut command = Command::new(env!("CARGO_BIN_EXE_silicon"));
    command.args(args).arg(&src).env(CHECK_VARIABLE, checker);
    spawn(&mut command, "")
}

#[test]
fn a_failing_checker_fails_lower_and_verilog() -> Test {
    for command in ["lower", "verilog"] {
        let out = with_checker("false", &[command], "reject.sil")?;
        assert_eq!(out.status.code(), Some(2), "{command}");
        assert_eq!(text(&out), "", "{command}");
    }
    Ok(())
}

#[test]
fn a_missing_checker_is_a_usage_error_that_names_the_flag() -> Test {
    for command in ["lower", "verilog"] {
        let out = with_checker("/no/such/silicon-check", &[command], "missing_checker.sil")?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{command}");
        assert_eq!(text(&out), "", "{command}");
        assert!(stderr.contains("/no/such/silicon-check"), "{stderr}");
        assert!(stderr.contains("--no-validate"), "{stderr}");
    }
    Ok(())
}

#[test]
fn no_validate_skips_the_checker_and_says_so() -> Test {
    for command in ["lower", "verilog"] {
        let args = [command, "--no-validate"];
        let out = with_checker("/no/such/silicon-check", &args, "skipped.sil")?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{command}: {stderr}");
        assert_eq!(stderr.matches("not validated").count(), 1, "{stderr}");
        assert!(!text(&out).is_empty(), "{command}");
    }
    Ok(())
}

#[test]
fn a_validated_run_does_not_say_not_validated() -> Test {
    let out = silicon(&["lower"], &file("validated.sil", COUNTER.as_bytes())?, "")?;
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    let src = file("validated_models.sil", MEMORY.as_bytes())?;
    let out = silicon(&["verilog", "--models"], &src, "")?;
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    Ok(())
}

#[test]
fn a_missing_file_is_a_usage_error_before_the_checker_runs() -> Test {
    let missing = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("none.sil");
    let out = silicon(&["lower"], &missing, "")?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2));
    assert!(!stderr.contains("--no-validate"), "{stderr}");
    Ok(())
}

const SOURCE: &str = "\
const W: Nat = 8;
module M(comptime n: Nat) domains(clk) {
    input a: UInt[8];
    let x = a + 1;
}
";

#[test]
fn parse_prints_the_ast_dump() -> Test {
    let out = silicon(&["parse"], &file("ok.si", SOURCE.as_bytes())?, "")?;
    assert_eq!(
        text(&out),
        "(const \"W\" (name \"Nat\") (num 8))\n\
         (module \"M\" ((param comptime \"n\" (name \"Nat\"))) (some (\"clk\")) none \
         ((input \"a\" none (index (name \"UInt\") ((num 8))) none) \
         (local false \"x\" none (binary add (name \"a\") (num 1)))))\n"
    );
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

#[test]
fn parse_prints_nothing_for_an_empty_file() -> Test {
    let out = silicon(&["parse"], &file("empty.si", b"")?, "")?;
    assert_eq!((text(&out).as_str(), out.status.code()), ("", Some(0)));
    Ok(())
}

#[test]
fn parse_reports_the_first_syntax_error() -> Test {
    let out = silicon(&["parse"], &file("s001.si", b"const X: T = ;\n")?, "")?;
    assert!(
        text(&out).starts_with("error[S001]: 1:14: "),
        "{}",
        text(&out)
    );
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

#[test]
fn parse_reports_a_later_slice_with_s004() -> Test {
    let out = silicon(&["parse"], &file("s004.si", b"import a::b as c;\n")?, "")?;
    assert!(
        text(&out).starts_with("error[S004]: 1:9: "),
        "{}",
        text(&out)
    );
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

#[test]
fn parse_takes_the_syntax_depth() -> Test {
    // Brackets: the third pair of parentheses is the first bracket above the depth 2.
    let path = file("deep.si", b"const X: T = (((1)));\n")?;
    let out = silicon(&["parse", "--syntax-depth", "3"], &path, "")?;
    assert_eq!(out.status.code(), Some(0));
    let out = silicon(&["parse", "--syntax-depth", "2"], &path, "")?;
    assert!(
        text(&out).starts_with("error[S001]: 1:16: "),
        "{}",
        text(&out)
    );
    assert_eq!(out.status.code(), Some(1));
    // Height: the first token of the expression.
    let path = file("high.si", b"const X: T = a + b + c + d;\n")?;
    let out = silicon(&["parse", "--syntax-depth", "3"], &path, "")?;
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out).starts_with("error[S001]: 1:14: "));
    Ok(())
}

#[test]
fn parse_does_not_overflow_the_stack_at_the_default_depth() -> Test {
    let out = agree("parse", &[], &file("d4096.si", nested(4096).as_bytes())?)?;
    assert_eq!(out.status.code(), Some(0));
    assert!(text(&out).ends_with("(num 1))\n"));
    let out = agree("parse", &[], &file("d4097.si", nested(4097).as_bytes())?)?;
    assert!(text(&out).starts_with("error[S001]: 1:4110: "));
    assert_eq!(out.status.code(), Some(1));
    let open = open_brackets("T");
    let out = agree("parse", &[], &file("open.si", open.as_bytes())?)?;
    assert!(text(&out).starts_with("error[S001]: 1:4110: "));
    assert_eq!(out.status.code(), Some(1));
    let chain = minus_chain();
    let out = agree("parse", &[], &file("chain.si", chain.as_bytes())?)?;
    assert!(text(&out).starts_with("error[S001]: 1:14: "));
    assert_eq!(out.status.code(), Some(1));
    let chain = else_if_chain();
    let out = agree("parse", &[], &file("else-if.si", chain.as_bytes())?)?;
    assert!(text(&out).starts_with("error[S001]: 1:14: "));
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

/// ADR 0054: each parser reads a list of 1,000,000 patterns in a loop. Each front end elaborates
/// a list of 100,000 patterns: the `or` chain of the select binds a temporary at the height 64.
#[test]
fn a_long_list_of_patterns_does_not_overflow_the_stack() -> Test {
    let path = file("list.si", pattern_list(1_000_000).as_bytes())?;
    let out = agree("parse", &[], &path)?;
    assert_eq!(out.status.code(), Some(0));
    assert!(text(&out).contains("(int false 999999))"));
    let path = file("list-elab.si", pattern_list(100_000).as_bytes())?;
    let out = agree("elab", &["--top", "M"], &path)?;
    assert_eq!(out.status.code(), Some(0));
    assert!(text(&out).contains("(icmp eq s (const 20 99999))"));
    Ok(())
}

/// A module with a comprehension of `n` passes (ADR 0055) whose last value an output reads, and
/// with the bound `hi` of a second comprehension that no output reads.
fn comprehension(n: usize, hi: usize) -> String {
    format!(
        "module M() domains() {{\n    input x: [UInt[8]; 4];\n    output y: UInt[8];\n    \
         let a = [comptime for i in 0..{n} {{ x[i % 4] +% x[(i + 1) % 4] }}];\n    \
         let b = [comptime for i in 0..{hi} {{ i }}];\n    y := a[{}];\n}}\n",
        n - 1
    )
}

/// ADR 0055: the passes of a comprehension run in a loop, so 100,000 passes elaborate in both
/// front ends. A comprehension of 10^9 passes charges each pass, so the fuel stops it with `S015`
/// in its passes.
#[test]
fn a_long_comprehension_is_bounded_by_the_fuel() -> Test {
    let path = file("compr-long.si", comprehension(100_000, 1).as_bytes())?;
    let out = agree("elab", &["--top", "M"], &path)?;
    assert_eq!(out.status.code(), Some(0));
    let core = text(&out);
    assert!(core.contains("(let a$99999e (bits 8) (add x$3e x$0e))\n"));
    assert!(core.ends_with("(assign y a$99999e)))\n"));
    let path = file("compr-fuel.si", comprehension(1, 1_000_000_000).as_bytes())?;
    let out = agree("elab", &["--top", "M", "--fuel", "1000000"], &path)?;
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out).starts_with("error[S015]: 5:"), "{}", text(&out));
    Ok(())
}

/// ADR 0055: each fuel below the cost of a comprehension stops it at the same charge in both
/// front ends, so the charges of a pass come in the order of Lean. The fuel 16 stops at the
/// element charge of the second pass, at the `[`, before its body evaluates.
#[test]
fn each_fuel_stops_a_comprehension_at_the_charge_of_lean() -> Test {
    let path = file("compr-sweep.si", b"\n")?;
    let expr = "[comptime for i in 0..3 { i + 7 }]";
    for fuel in 1..72 {
        let out = agree("eval", &[expr, "--fuel", &fuel.to_string()], &path)?;
        assert_eq!(out.status.code(), Some(1), "fuel {fuel}");
    }
    let out = agree("eval", &[expr, "--fuel", "16"], &path)?;
    assert!(
        text(&out).starts_with("error[S015]: 1:1: the fuel cannot pay 1 unit(s); 0 remain"),
        "{}",
        text(&out)
    );
    let out = agree("eval", &[expr, "--fuel", "72"], &path)?;
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

/// ADR 0055, section 3: a comprehension is the array literal of the values of its passes. Each
/// pair has a comprehension and the literal of the same values. Both front ends give one core
/// text for both, and `build` writes the same core file and Verilog file for both.
#[test]
#[allow(clippy::too_many_lines)] // The four pairs of designs.
fn a_comprehension_gives_the_core_and_the_verilog_of_its_literal() -> Test {
    let pairs = [
        (
            "projection",
            "struct Req { data: UInt[4], valid: Bool, }\nmodule M() domains() {\n    \
             input r: [Req; 3];\n    output d: [UInt[4]; 3];\n    output v: [Bool; 3];\n    \
             d := D;\n    v := V;\n}\n",
            [
                (
                    "D",
                    "[comptime for i in 0..3 { r[i].data }]",
                    "[r[0].data, r[1].data, r[2].data]",
                ),
                (
                    "V",
                    "[comptime for i in 0..3 { r[i].valid }]",
                    "[r[0].valid, r[1].valid, r[2].valid]",
                ),
            ],
        ),
        (
            "flags",
            "struct S { valid: Bool, waddr: UInt[2], }\nmodule M() domains() {\n    \
             input s: [S; 3];\n    input a: UInt[2];\n    output h: [Bool; 3];\n    \
             output o: [UInt[4]; 3];\n    h := D;\n    o := V;\n}\n",
            [
                (
                    "D",
                    "[comptime for i in 0..3 { s[i].valid && s[i].waddr == a }]",
                    "[s[0].valid && s[0].waddr == a, s[1].valid && s[1].waddr == a, \
                     s[2].valid && s[2].waddr == a]",
                ),
                (
                    "V",
                    "[comptime for i in 2..5 { if (s[i - 2].valid) { i } else { 7 } }]",
                    "[if (s[0].valid) { 2 } else { 7 }, if (s[1].valid) { 3 } else { 7 }, \
                     if (s[2].valid) { 4 } else { 7 }]",
                ),
            ],
        ),
        (
            "nested",
            "module M() domains() {\n    input x: [UInt[2]; 3];\n    output e: [[Bool; 3]; 2];\n    \
             output s: [UInt[2]; 2];\n    e := D;\n    s := V;\n}\n",
            [
                (
                    "D",
                    "[comptime for j in 0..2 { [comptime for i in 0..3 { x[i] == x[j] }] }]",
                    "[[x[0] == x[0], x[1] == x[0], x[2] == x[0]], \
                     [x[0] == x[1], x[1] == x[1], x[2] == x[1]]]",
                ),
                (
                    "V",
                    "[comptime for j in 0..2 { x[2 - j] ^ x[j] }]",
                    "[x[2] ^ x[0], x[1] ^ x[1]]",
                ),
            ],
        ),
        (
            "no_pass",
            "module M() domains() {\n    input x: [UInt[4]; 2];\n    output e: [UInt[4]; 0];\n    \
             output z: [Bool; 0];\n    e := D;\n    z := V;\n}\n",
            [
                ("D", "[comptime for i in 0..0 { x[i] }]", "[]"),
                ("V", "[comptime for i in 3..1 { x[i] == x[0] }]", "[]"),
            ],
        ),
    ];
    for (name, design, parts) in pairs {
        let write = |literal: bool| {
            let src = parts
                .iter()
                .fold(design.to_owned(), |src, (key, compr, lit)| {
                    src.replace(
                        &format!(" {key};"),
                        &format!(" {};", if literal { lit } else { compr }),
                    )
                });
            build_folder(&format!("compr-{name}-{literal}"), &src)
        };
        let (compr_dir, compr) = write(false)?;
        let (literal_dir, literal) = write(true)?;
        let compr_core = agree("elab", &["--top", "M"], &compr)?;
        let literal_core = agree("elab", &["--top", "M"], &literal)?;
        assert_eq!(
            compr_core.status.code(),
            Some(0),
            "{name}: {}",
            text(&compr_core)
        );
        assert_eq!(text(&compr_core), text(&literal_core), "{name}");
        for dir in [&compr_dir, &literal_dir] {
            let path = dir.join("x.si");
            let out = build(&path, "M", &[], None)?;
            assert_eq!(out.status.code(), Some(0), "{name}: {}", text(&out));
        }
        for artifact in ["x.sil", "x.sv"] {
            assert_eq!(
                std::fs::read_to_string(compr_dir.join(artifact))?,
                std::fs::read_to_string(literal_dir.join(artifact))?,
                "{name}: {artifact}"
            );
        }
    }
    Ok(())
}

#[test]
fn parse_does_not_overflow_the_stack_at_the_maximum_depth() -> Test {
    let flags = ["--syntax-depth", "65536"];
    let out = agree(
        "parse",
        &flags,
        &file("d65536.si", nested(65536).as_bytes())?,
    )?;
    assert_eq!(out.status.code(), Some(0));
    let out = agree(
        "parse",
        &flags,
        &file("d65537.si", nested(65537).as_bytes())?,
    )?;
    assert!(text(&out).starts_with("error[S001]: 1:65550: "));
    let open = open_brackets("T");
    let out = agree("parse", &flags, &file("open-max.si", open.as_bytes())?)?;
    assert!(text(&out).starts_with("error[S001]: 1:65550: "));
    assert_eq!(out.status.code(), Some(1));
    let chain = minus_chain();
    let out = agree("parse", &flags, &file("chain-max.si", chain.as_bytes())?)?;
    assert!(text(&out).starts_with("error[S001]: 1:14: "));
    assert_eq!(out.status.code(), Some(1));
    let chain = else_if_chain();
    let out = agree("parse", &flags, &file("else-if-max.si", chain.as_bytes())?)?;
    assert!(text(&out).starts_with("error[S001]: 1:14: "));
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

#[test]
fn parse_rejects_a_syntax_depth_above_the_cap() -> Test {
    let path = file("cap.si", b"const X: T = 1;\n")?;
    let out = silicon(&["parse", "--syntax-depth", "65537"], &path, "")?;
    assert_eq!((text(&out).as_str(), out.status.code()), ("", Some(2)));
    let out = silicon(&["parse", "--syntax-depth", "65536"], &path, "")?;
    assert_eq!(out.status.code(), Some(0));
    Ok(())
}

#[test]
fn parse_rejects_a_syntax_depth_of_zero() -> Test {
    let path = file("zero.si", b"")?;
    let out = silicon(&["parse", "--syntax-depth", "0"], &path, "")?;
    assert_eq!((text(&out).as_str(), out.status.code()), ("", Some(2)));
    Ok(())
}

#[test]
fn parse_of_a_missing_file_is_a_usage_error() -> Test {
    let missing = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("missing.si");
    let out = silicon(&["parse"], &missing, "")?;
    assert_eq!(out.status.code(), Some(2));
    Ok(())
}

/// Runs `silicon eval FILE EXPR` with the flags `flags` after the expression. Each call has
/// its own file, because the tests run in parallel, also in other processes.
fn eval(src: &str, expr: &str, flags: &[&str]) -> std::io::Result<(String, Option<i32>)> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let path = file(
        &format!("eval-{}-{n}.si", std::process::id()),
        src.as_bytes(),
    )?;
    let mut command = silicon_command();
    command.arg("eval").arg(path).arg(expr).args(flags);
    let out = spawn(&mut command, "")?;
    Ok((text(&out), out.status.code()))
}

const FACT: &str = "\
comptime fn fact(n: Nat) -> Nat {
    comptime if (n == 0) { return 1; }
    return n * fact(n - 1);
}
";

#[test]
fn eval_prints_the_serialization_of_the_value() -> Test {
    assert_eq!(
        eval(FACT, "fact(20)", &[])?,
        ("(int 2432902008176640000)\n".to_owned(), Some(0))
    );
    assert_eq!(eval("", "-5", &[])?, ("(int -5)\n".to_owned(), Some(0)));
    assert_eq!(
        eval("", "\"a\\\"b\"", &[])?,
        ("(string \"a\\\"b\")\n".to_owned(), Some(0))
    );
    Ok(())
}

/// The driver prints the result after the evaluator ends, so the serialization of a deep
/// value needs no deep stack.
#[test]
fn eval_prints_a_result_of_depth_10000() -> Test {
    let depth = 10_000;
    let expr = format!("{}0{}", "(".repeat(depth), ",)".repeat(depth));
    let flags = [
        "--syntax-depth",
        "10010",
        "--depth",
        "10010",
        "--fuel",
        "200000000",
    ];
    let (out, code) = eval("", &expr, &flags)?;
    assert_eq!(code, Some(0), "{}", &out[..out.len().min(200)]);
    let expected = format!(
        "{}(int 0){}\n",
        "(tuple (".repeat(depth),
        "))".repeat(depth)
    );
    assert!(out == expected, "{}", &out[..out.len().min(200)]);
    Ok(())
}

#[test]
fn eval_reports_the_first_error_of_the_file_then_of_the_expression() -> Test {
    let first = |r: (String, Option<i32>)| (r.0.split(": ").next().map(str::to_owned), r.1);
    let at = |s: &str| (Some(s.to_owned()), Some(1));
    assert_eq!(
        first(eval("const A: Nat = ;", "x", &[])?),
        at("error[S001]")
    );
    assert_eq!(first(eval("", "1 +", &[])?), at("error[S001]"));
    assert_eq!(first(eval("", "x", &[])?), at("error[S003]"));
    assert_eq!(first(eval("", "UInt[8, 9]", &[])?), at("error[S007]"));
    assert_eq!(first(eval(FACT, "fact(-1)", &[])?), at("error[S012]"));
    let (out, code) = eval(FACT, "fact(3)", &["--depth", "2"])?;
    assert!(out.starts_with("error[S015]: 3:16: "), "{out}");
    assert_eq!(code, Some(1));
    Ok(())
}

/// `reset` under `eval` is `S011` "Reset in the static mode", with the eval command as `{z}`, also
/// for `reset()`: the mode check comes before the default domain (design section 6.2).
#[test]
fn eval_rejects_reset_in_the_static_mode() -> Test {
    let path = file("eval-reset.si", b"")?;
    let out = text(&agree("eval", &["reset()"], &path)?);
    assert!(
        out.starts_with("error[S011]: ")
            && out.ends_with(
                ": the eval command makes no hardware, so it cannot call `reset`; call `reset` in \
                 a `fn` or a module body\n"
            ),
        "{out}"
    );
    Ok(())
}

/// Pass 2 ranks before pass 3 in an expression, as in a file: a repeated binder of a pattern
/// wins over an unresolved name, also when the name comes first.
#[test]
fn eval_reports_a_repeated_pattern_binder_before_an_unresolved_name() -> Test {
    let src = "enum E: UInt[1] { V(UInt[8], UInt[8]) = 0 }\n";
    for expr in [
        "match (E::V(3, 9)) { E::V(x, x) => x, _ => 0 }",
        "match (E::V(3, 9)) { E::V(x, x) => y, _ => 0 }",
    ] {
        assert_eq!(
            eval(src, expr, &[])?,
            (
                "error[S002]: 1:30: `x` is already declared in this scope\n".to_owned(),
                Some(1)
            )
        );
    }
    assert_eq!(
        eval(src, "match (y) { E::V(x, x) => 1, _ => 0 }", &[])?,
        (
            "error[S002]: 1:21: `x` is already declared in this scope\n".to_owned(),
            Some(1)
        )
    );
    Ok(())
}

/// Lean counts the joins of the two element types in full, and Rust stops its walk when the
/// fuel cannot pay it, so the message names no count of units (issue #250). The same program
/// and fuel give the same text in `Source/Test/Elab.lean`.
#[test]
fn elab_names_no_count_when_the_fuel_cannot_pay_the_type_joins() -> Test {
    let src = "module M() domains() {\n    let t = [(1, (2, 3)), (4, (5, 6))];\n}\n";
    for (fuel, left) in [("61", "0"), ("62", "1")] {
        let (out, code) = source("elab", src, &["--fuel", fuel], "M()", "")?;
        assert_eq!(
            out,
            format!(
                "error[S015]: 2:13: the fuel cannot pay the joins of the types; {left} remain; \
                 raise --fuel\n"
            )
        );
        assert_eq!(code, Some(1));
    }
    Ok(())
}

/// The mark of a shared condition keeps the position of its operand, so a lowering that runs out
/// of fuel at the temporary reports there, as Lean does (`Source/Test/Elab.lean`).
#[test]
fn elab_reports_a_shared_temporary_at_the_position_of_its_operand() -> Test {
    let src = "module M() domains() {\n    input u: UInt[4];\n    input v: UInt[4];\n    \
        input a: (UInt[4], UInt[4], Bool);\n    input b: (UInt[4], UInt[4], Bool);\n    \
        output y: (UInt[4], UInt[4], Bool);\n    y := if (u == v) { a } else { b };\n}\n";
    let (out, code) = source("elab", src, &["--fuel", "228"], "M()", "")?;
    assert!(out.starts_with("error[S015]: 7:14: "), "{out}");
    assert_eq!(code, Some(1));
    Ok(())
}

/// Rust does not count the scalars of a string that the fuel cannot pay, so the message names no
/// count (issue #250). The same program and fuel give the same text in `Source/Test/Elab.lean`.
#[test]
fn elab_names_no_count_when_the_fuel_cannot_pay_a_string_scan() -> Test {
    let src = "module M() domains() {\n    \
        let s = \"abcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyz\";\n    \
        let c = s[3];\n}\n";
    for (fuel, left) in [("87", "0"), ("90", "3")] {
        let (out, code) = source("elab", src, &["--fuel", fuel], "M()", "")?;
        assert_eq!(
            out,
            format!(
                "error[S015]: 3:13: the fuel cannot pay the scan of the string; {left} remain; \
                 raise --fuel\n"
            )
        );
        assert_eq!(code, Some(1));
    }
    Ok(())
}

const MAX_FUEL: &str = "18446744073709551615";
const INT_LIMIT: &str = "the result can have more than 2^32 bits, the limit of a static Int; \
    use smaller operands";
const ZERO_LIMIT: &str = "the value of the type has a size above 2^32, the limit of a value from \
    a type; use a smaller type or keep it a reference";
const RECORD_LIMIT: &str = "the recorded value has a size above 2^32, the limit of a record; \
    record a smaller part";

/// The size limit of design section 5.4 stops a static value before its charge, also at the
/// largest fuel (issue #255). Each run ends at once, and `Source/Test/Eval.lean` has the same text.
#[test]
fn eval_stops_a_value_above_the_size_limit_at_the_largest_fuel() -> Test {
    for (expr, at, text) in [
        ("1 << 4294967296", "1:1", INT_LIMIT),
        ("-1 << 4294967296", "1:1", INT_LIMIT),
        ("3 << 4294967295", "1:1", INT_LIMIT),
        (
            "1 << 340282366920938463463374607431768211455",
            "1:1",
            INT_LIMIT,
        ),
        ("[Bool; 1 << 4294967296]", "1:8", INT_LIMIT),
        ("[Bool; 2305843009213693952]()", "1:1", ZERO_LIMIT),
        ("[[Bool; 65536]; 65536]()", "1:1", ZERO_LIMIT),
    ] {
        assert_eq!(
            eval("", expr, &["--fuel", MAX_FUEL])?,
            (format!("error[S015]: {at}: {text}\n"), Some(1)),
            "{expr}"
        );
    }
    assert_eq!(
        eval("", "0 << 18446744073709551616", &["--fuel", MAX_FUEL])?,
        ("(int 0)\n".to_owned(), Some(0))
    );
    assert_eq!(
        eval("", "[Bool; 18446744073709551616]", &["--fuel", MAX_FUEL])?,
        (
            "(type (array bool 18446744073709551616))\n".to_owned(),
            Some(0)
        )
    );
    Ok(())
}

/// A reference of a type with a huge empty part stays valid. A binding of it walks only its
/// hardware leaves, and a value that the type makes fails before its charge (issue #255).
#[test]
fn elab_stops_a_value_from_a_huge_type_and_binds_a_reference_to_it() -> Test {
    let module = |ty: &str, body: &str| format!("module M() {{\n  input x: {ty};\n{body}}}\n");
    let huge = "([(); 2305843009213693952], Bool)";
    let run =
        |ty: &str, body: &str| source("elab", &module(ty, body), &["--fuel", MAX_FUEL], "M()", "");
    let (out, code) = run(huge, "  let mut y = x;\n")?;
    assert_eq!(code, Some(0), "{out}");
    assert!(out.ends_with("(let y$1e (bits 1) x$1e)))\n"), "{out}");
    for (ty, body, at, text) in [
        (huge, "  let mut y = x;\n  y.1 = true;\n", "4:3", ZERO_LIMIT),
        (
            huge,
            "  let mut y = x;\n  let w = y.0;\n",
            "4:11",
            ZERO_LIMIT,
        ),
        (
            "[(); 2305843009213693952]",
            "  let y = x;\n",
            "3:11",
            ZERO_LIMIT,
        ),
        (
            huge,
            "  let mut y = x;\n  diagnostic(\"d\", y);\n",
            "4:3",
            RECORD_LIMIT,
        ),
    ] {
        assert_eq!(
            run(ty, body)?,
            (format!("error[S015]: {at}: {text}\n"), Some(1)),
            "{body}"
        );
    }
    Ok(())
}

#[test]
fn eval_takes_the_budgets() -> Test {
    // The evaluation uses 7 units, and the result `(int 3)` pays its 7 bytes.
    assert_eq!(eval("", "1 + 2", &["--fuel", "14"])?.1, Some(0));
    assert!(
        eval("", "1 + 2", &["--fuel", "13"])?
            .0
            .starts_with("error[S015]: 1:1: ")
    );
    assert!(
        eval("", "1 + 2", &["--fuel", "6"])?
            .0
            .starts_with("error[S015]: 1:1: ")
    );
    assert_eq!(eval("", "1 + 2", &["--fuel", "1_000"])?.1, Some(0));
    assert_eq!(
        eval("", "1 + 2", &["--fuel", "99999999999999999999999"])?.1,
        Some(0)
    );
    for bad in ["_1", "1__0", "1_", "-1", ""] {
        assert_eq!(
            eval("", "1", &["--fuel", bad])?,
            (String::new(), Some(2)),
            "{bad}"
        );
    }
    assert_eq!(eval("", "(((1)))", &["--syntax-depth", "2"])?.1, Some(1));
    assert_eq!(
        eval("", "1", &["--syntax-depth", "0"])?,
        (String::new(), Some(2))
    );
    Ok(())
}

/// An empty array costs one unit but prints its element type. 1,000 references to an empty
/// array of a tuple type of 1,000 `Bool` print about 5 MB, so the result pays its length in
/// bytes before the text exists: the message names the length that the driver measured.
#[test]
fn eval_pays_the_length_of_its_result() -> Test {
    let wide = format!("({})", vec!["Bool"; 1000].join(", "));
    let src = format!(
        "fn f() -> [[{wide}; 0]; 1000] {{ let e: [{wide}; 0] = []; return [{}]; }}\n",
        vec!["e"; 1000].join(", ")
    );
    let path = file("eval-result.si", src.as_bytes())?;
    let full = agree("eval", &["f()"], &path)?;
    let len = text(&full).len() - 1;
    assert!(len > 5_000_000, "{len}");
    let short = text(&agree("eval", &["f()", "--fuel", "100000"], &path)?);
    let paid = format!("error[S015]: 1:1: the fuel cannot pay {len} unit(s) of the result; ");
    let left: u64 = short
        .strip_prefix(&paid)
        .and_then(|rest| rest.split(' ').next())
        .and_then(|n| n.parse().ok())
        .ok_or(short.clone())?;
    let used = 100_000 - left;
    let exact = (used + len as u64).to_string();
    assert!(
        short
            .trim_end()
            .ends_with(&format!("raise --fuel to at least {exact}"))
    );
    let out = agree("eval", &["f()", "--fuel", &exact], &path)?;
    assert_eq!(out.status.code(), Some(0));
    let less = (used + len as u64 - 1).to_string();
    let out = agree("eval", &["f()", "--fuel", &less], &path)?;
    assert!(text(&out).starts_with("error[S015]: 1:1: "));
    Ok(())
}

#[test]
fn eval_of_a_missing_file_is_a_usage_error() -> Test {
    let missing = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("missing-eval.si");
    let mut command = silicon_command();
    command.arg("eval").arg(missing).arg("1");
    assert_eq!(spawn(&mut command, "")?.status.code(), Some(2));
    Ok(())
}

#[test]
fn eval_does_not_overflow_the_stack() -> Test {
    // A deep recursion with a large nesting depth, and an expression at the syntax depth.
    let deep = "comptime fn d(n: Nat) -> Nat {\n\
        \x20   comptime if (n == 0) { return 0; }\n\
        \x20   return d(n - 1);\n\
        }\n";
    assert_eq!(
        eval(deep, "d(100000)", &["--depth", "1000000"])?,
        ("(int 0)\n".to_owned(), Some(0))
    );
    let expr = format!("{}1{}", "(".repeat(4096), ")".repeat(4096));
    assert_eq!(eval("", &expr, &[])?, ("(int 1)\n".to_owned(), Some(0)));
    let expr = format!("{}1", "-".repeat(4095));
    assert_eq!(eval("", &expr, &[])?, ("(int -1)\n".to_owned(), Some(0)));
    // An argument has at most 128 KiB, so the file holds the million open brackets.
    let expr = "(".repeat(100_000);
    assert!(eval("", &expr, &[])?.0.starts_with("error[S001]: 1:4097: "));
    let open = open_brackets("Nat");
    assert!(
        eval(&open, "1", &[])?
            .0
            .starts_with("error[S001]: 1:4112: ")
    );
    let out = agree("eval", &["1"], &file("open-eval.si", open.as_bytes())?)?;
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

#[test]
fn eval_of_a_function_cycle_through_its_signature_does_not_overflow_the_stack() -> Test {
    // The signature of `f` names `f` beneath a unary chain, so each link nests one evaluation.
    let src = format!(
        "fn f(x: UInt[{}f]) -> Bool {{ return true; }}\n",
        "!".repeat(30)
    );
    let out = agree("eval", &["f"], &file("fn-cycle-eval.si", src.as_bytes())?)?;
    assert!(text(&out).starts_with("error[S015]: "), "{}", text(&out));
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

/// The text "Hardware in `eval`" of `S011` (section 6.2): the expression of the command reaches
/// a declaration in the function `{h}`, directly or through another helper.
#[test]
fn eval_of_hardware_in_a_helper_is_s011_with_the_function_that_declares() -> Test {
    let src = "\
fn mk() -> Nat {
    reg r: UInt[8] = 0;
    return 1;
}
fn outer() -> Nat {
    return mk();
}
";
    let text_of = |hw: &str, line: usize| {
        format!(
            "error[S011]: {line}:5: the `eval` command makes no hardware, but its expression \
             reaches this {hw} in `mk`; evaluate an expression that makes no hardware, or \
             elaborate a module that calls `mk`\n"
        )
    };
    for expr in ["mk()", "outer()"] {
        assert_eq!(
            eval(src, expr, &[])?,
            (text_of("register", 2), Some(1)),
            "{expr}"
        );
        let out = agree("eval", &[expr], &file("eval-hardware.si", src.as_bytes())?)?;
        assert_eq!(text(&out), text_of("register", 2), "{expr}");
    }
    Ok(())
}

/// The text "Hardware in `eval`" of `S011` for a port of a helper, with and without an `as` key.
/// No corpus design can pin it, because a corpus file runs as a module.
#[test]
fn eval_of_a_port_in_a_helper_is_s011_with_the_function_that_declares() -> Test {
    for (decl, hw) in [
        ("input p: UInt[8];", "input"),
        ("output p: UInt[8];", "output"),
        ("input p: UInt[8] as \"x\";", "input"),
        ("output p: UInt[8] as \"x\";", "output"),
    ] {
        let src = format!("fn mk() -> Nat {{\n    {decl}\n    return 1;\n}}\n");
        let expected = format!(
            "error[S011]: 2:5: the `eval` command makes no hardware, but its expression \
             reaches this {hw} in `mk`; evaluate an expression that makes no hardware, or \
             elaborate a module that calls `mk`\n"
        );
        assert_eq!(
            eval(&src, "mk()", &[])?,
            (expected.clone(), Some(1)),
            "{decl}"
        );
        let out = agree("eval", &["mk()"], &file("eval-port.si", src.as_bytes())?)?;
        assert_eq!(text(&out), expected, "{decl}");
    }
    Ok(())
}

/// A field of a generated record type, read in a top expression. The top expression has no
/// symbols for its fields, so the look-up goes by the name.
#[test]
fn eval_reads_a_field_of_a_generated_record_type() -> Test {
    let src = "type G = @Struct([FieldInfo(\"a\", UInt[8]), FieldInfo(\"b\", Bool)]);\n\
               const X: G = G(3, true);\n";
    let cases = [
        ("X.a", "(uint 8 3)\n"),
        ("X.b", "(bool true)\n"),
        ("G(4, false).a", "(uint 8 4)\n"),
        ("@TypeOf(X.a) == UInt[8]", "(bool true)\n"),
        (
            "@Struct([FieldInfo(\"zz\", Bool)])(true).zz",
            "(bool true)\n",
        ),
    ];
    for (expr, expected) in cases {
        let path = file("eval-generated-field.si", src.as_bytes())?;
        let out = agree("eval", &[expr], &path)?;
        assert_eq!(text(&out), expected, "{expr}");
    }
    Ok(())
}

/// Runs `silicon cost FILE --top TOP` with the flags `flags`. Each call has its own file.
fn cost(src: &str, top: &str, flags: &[&str]) -> std::io::Result<(String, Option<i32>)> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let path = file(
        &format!("cost-{}-{n}.si", std::process::id()),
        src.as_bytes(),
    )?;
    let mut command = silicon_command();
    command
        .arg("cost")
        .arg(path)
        .arg("--top")
        .arg(top)
        .args(flags);
    let out = spawn(&mut command, "")?;
    Ok((text(&out), out.status.code()))
}

const TOPS: &str = "module Counter(comptime W: Nat, comptime E: Bool) {\n}\n\
    module Top() {\n    instance a = Counter(8, true);\n    instance b = Counter(8, true);\n}\n";

#[test]
fn cost_prints_the_total_and_the_units_of_each_instantiation() -> Test {
    assert_eq!(
        cost(TOPS, "Counter(8, true)", &[])?,
        ("total 114\nCounter$8$1b 32\n".to_owned(), Some(0))
    );
    assert_eq!(
        cost(TOPS, "Top", &[])?,
        ("total 327\nCounter$8$1b 32\nTop 261\n".to_owned(), Some(0))
    );
    Ok(())
}

#[test]
fn cost_reports_the_first_error_and_takes_the_budgets() -> Test {
    let first = |r: (String, Option<i32>)| (r.0.split(": ").next().map(str::to_owned), r.1);
    let at = |s: &str| (Some(s.to_owned()), Some(1));
    assert_eq!(first(cost("module M( {}", "M", &[])?), at("error[S001]"));
    assert_eq!(first(cost(TOPS, "Counter(8)", &[])?), at("error[S007]"));
    assert_eq!(
        first(cost(TOPS, "Counter(8, true)", &["--fuel", "113"])?),
        at("error[S015]")
    );
    assert_eq!(
        cost(TOPS, "Counter(8, true)", &["--fuel", "114"])?.1,
        Some(0)
    );
    assert_eq!(
        first(cost(TOPS, "Counter(8, true)", &["--depth", "0"])?),
        at("error[S015]")
    );
    let wire = "module M() {\n  wire w: Bool;\n}\n";
    let (out, code) = cost(wire, "M", &[])?;
    assert!(out.starts_with("error[S018]: 2:3: "), "{out}");
    assert_eq!(code, Some(1));
    Ok(())
}

#[test]
fn cost_of_a_bad_top_selection_is_a_usage_error() -> Test {
    for top in ["Counter(8 + 1, true)", "Nope", "1"] {
        assert_eq!(cost(TOPS, top, &[])?, (String::new(), Some(2)), "{top}");
    }
    let path = file("cost-no-top.si", TOPS.as_bytes())?;
    let mut command = silicon_command();
    command.arg("cost").arg(path);
    assert_eq!(spawn(&mut command, "")?.status.code(), Some(2));
    Ok(())
}

/// The hardware design of the depth tests of a read: an enum port `e`, and the `body` in `M`.
fn enum_port_design(body: &str) -> String {
    format!(
        "enum Op: UInt[2] {{ Add = 0, Load(UInt[8]) = 1, Pair(Bool, UInt[4]) = 2 }}\n\
         module M() {{\n  input x: UInt[8];\n  input c: Bool;\n  input y: UInt[4];\n  \
         input e: Op;\n  output o: Bool;\n{body}  o := true;\n}}\n"
    )
}

/// The design with a struct port, a wire, and an output of the struct `S`.
fn struct_port_design(body: &str) -> String {
    format!(
        "struct S {{ a: UInt[8] }}\nmodule M() {{\n  input c: Bool;\n  input s: S;\n  \
         input t: S;\n  wire w: S;\n  output o: S;\n{body}}}\n"
    )
}

/// The first line of `silicon cost` and `silicon-check cost` on `src` at the nesting `depth`,
/// when the two front ends agree.
fn cost_at_depth(src: &str, depth: u32) -> Result<String, Box<dyn std::error::Error>> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let path = file(
        &format!("depth-read-{}-{n}.si", std::process::id()),
        src.as_bytes(),
    )?;
    let depth = depth.to_string();
    let out = agree("cost", &["--top", "M", "--depth", &depth], &path)?;
    Ok(text(&out).lines().next().unwrap_or_default().to_owned())
}

const DEPTH_3: &str = "error[S015]: ";

/// A read of an aggregate makes a value of the depth of its zero (design section 5.5), so it
/// checks that depth, at the name of the read, before the value exists.
#[test]
fn a_read_of_an_aggregate_checks_the_depth_of_its_zero() -> Test {
    let at = |pos: &str| {
        format!(
            "{DEPTH_3}{pos}: the depth 3 goes above the nesting depth 2; raise --depth to at least 3"
        )
    };
    let read = enum_port_design("  let a = e;\n");
    assert_eq!(cost_at_depth(&read, 2)?, at("8:11"));
    assert!(cost_at_depth(&read, 3)?.starts_with("total"));
    let join = enum_port_design("  let a = if (c) { e } else { e };\n");
    assert_eq!(cost_at_depth(&join, 2)?, at("8:20"));
    assert!(cost_at_depth(&join, 3)?.starts_with("total"));
    // A port that no read uses makes no value.
    assert!(cost_at_depth(&enum_port_design(""), 2)?.starts_with("total"));
    // The depth check comes before the check of the operands of `==`.
    let equal = enum_port_design("  let a = e == e;\n");
    assert_eq!(cost_at_depth(&equal, 2)?, at("8:11"));
    assert!(cost_at_depth(&equal, 3)?.starts_with("error[S010]"));
    Ok(())
}

#[test]
fn a_read_of_a_wire_checks_the_depth_at_its_statement() -> Test {
    let at = |pos: &str| {
        format!(
            "{DEPTH_3}{pos}: the depth 3 goes above the nesting depth 2; raise --depth to at least 3"
        )
    };
    let forward = struct_port_design("  w := s;\n  o := w;\n");
    assert_eq!(cost_at_depth(&forward, 2)?, at("8:8"));
    assert!(cost_at_depth(&forward, 3)?.starts_with("total"));
    let reversed = struct_port_design("  o := w;\n  w := s;\n");
    assert_eq!(cost_at_depth(&reversed, 2)?, at("8:3"));
    let join = struct_port_design("  w := t;\n  o := if (c) { s } else { t };\n");
    assert_eq!(cost_at_depth(&join, 2)?, at("8:8"));
    assert!(cost_at_depth(&join, 3)?.starts_with("total"));
    Ok(())
}

/// A read of a child output and of a register has the depth 3 of its zero. At the depth 2 the
/// instance and the register initializer already fail, so the depth 3 pins that both succeed.
#[test]
fn a_read_of_a_child_output_and_of_a_register_fits_the_depth_3() -> Test {
    let child = "struct S { a: UInt[8] }\nmodule C() {\n  input i: S;\n  output q: S;\n  q := i;\n}\n\
                 module M() {\n  input s: S;\n  output o: S;\n  instance u = C();\n  u.i := s;\n  \
                 o := u.q;\n}\n";
    assert!(cost_at_depth(child, 3)?.starts_with("total"));
    assert!(cost_at_depth(child, 2)?.starts_with("error[S015]: 3:12"));
    let reg = "struct S { a: UInt[8] }\nmodule M() {\n  input s: S;\n  output o: S;\n  \
               reg r: S = S();\n  r := s;\n  o := r;\n}\n";
    assert!(cost_at_depth(reg, 3)?.starts_with("total"));
    assert!(cost_at_depth(reg, 2)?.starts_with("error[S015]: 5:14"));
    Ok(())
}

/// The payload `[S; 1]` has the depth 3, and the value of its binder the depth 4.
#[test]
fn the_binder_of_a_hardware_match_arm_checks_its_depth() -> Test {
    let src = "struct S { a: UInt[8] }\nenum E: UInt[1] { A = 0, B([S; 1]) = 1 }\nmodule M() {\n  \
               input u: UInt[9];\n  output o: UInt[8];\n  \
               o := match (reinterpret(E, u)) { E::B(x) => x[0].a, _ => 0 };\n}\n";
    assert_eq!(
        cost_at_depth(src, 3)?,
        "error[S015]: 6:41: the depth 4 goes above the nesting depth 3; raise --depth to at least 4"
    );
    assert!(cost_at_depth(src, 4)?.starts_with("total"));
    Ok(())
}

/// The binder of a static `match` arm checks its depth before its size limit.
#[test]
fn the_binder_of_a_static_match_arm_checks_its_depth() -> Test {
    let src = "struct S { a: UInt[8] }\nstruct T { s: S }\nenum E: UInt[1] { A = 0, B(T) = 1 }\n";
    let expr = "match (reinterpret(E, UInt[9](1))) { E::B(x) => x.s.a, _ => 0 }";
    let path = file("depth-static-binder.si", src.as_bytes())?;
    let out = agree("eval", &[expr, "--depth", "4"], &path)?;
    assert_eq!(text(&out), "(uint 8 0)\n");
    let out = agree("eval", &[expr, "--depth", "3"], &path)?;
    assert!(text(&out).starts_with("error[S015]: 1:43: the depth 4 goes above"));
    Ok(())
}

/// Runs `silicon COMMAND FILE ARGS --top TOP` with the input `stdin`. Each call has its own
/// file.
fn source(
    command: &str,
    src: &str,
    args: &[&str],
    top: &str,
    stdin: &str,
) -> std::io::Result<(String, Option<i32>)> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let path = file(
        &format!("{command}-{}-{n}.si", std::process::id()),
        src.as_bytes(),
    )?;
    let mut cmd = silicon_command();
    cmd.arg(command).arg(path).args(args).arg("--top").arg(top);
    let out = spawn(&mut cmd, stdin)?;
    Ok((text(&out), out.status.code()))
}

const COUNTER_SI: &str = "module Counter(comptime W: Nat) {\n  input i: UInt[W];\n  \
    output q: UInt[W];\n  reg r: UInt[W] = 0;\n  r := r +% i;\n  q := r;\n}\n";

/// The output of `silicon-check elab` for `COUNTER_SI` with the top `Counter(4)`.
const COUNTER_SIL: &str = "(design Counter$4\n  (module Counter$4\n    \
    (input clock$0clk clock)\n    (input clock$0rst (bits 1))\n    (input i (bits 4))\n    \
    (output q (bits 4))\n    (reg r (bits 4) clock$0clk (reset sync clock$0rst (const 4 0)))\n    \
    (next r (add r i))\n    (assign q r)))\n";

#[test]
fn elab_prints_the_canonical_core_ir() -> Test {
    assert_eq!(
        source("elab", COUNTER_SI, &[], "Counter(4)", "")?,
        (COUNTER_SIL.to_owned(), Some(0))
    );
    Ok(())
}

#[test]
fn elab_reports_the_first_error_and_takes_the_budgets() -> Test {
    assert_eq!(
        source("elab", COUNTER_SI, &[], "Counter(true)", "")?,
        (
            "error[S010]: 1:1: expected Nat, but the value is Bool\n".to_owned(),
            Some(1)
        )
    );
    let (out, code) = source("elab", COUNTER_SI, &["--fuel", "160"], "Counter(4)", "")?;
    assert!(out.starts_with("error[S015]: 1:1: "), "{out}");
    assert_eq!(code, Some(1));
    assert_eq!(
        source("elab", COUNTER_SI, &["--fuel", "161"], "Counter(4)", "")?,
        (COUNTER_SIL.to_owned(), Some(0))
    );
    assert_eq!(
        source("elab", COUNTER_SI, &[], "Counter(4 + 1)", "")?,
        (String::new(), Some(2))
    );
    Ok(())
}

/// A module with a record of a static value and a record of a hardware value, on the lines 4
/// and 5. The lines of `OBSERVE_TWO` and the outcomes below are those of `silicon-check
/// observe`.
const OBSERVE_SI: &str = "module M() {\n  input d: UInt[8];\n  output o: UInt[8];\n  \
    diagnostic(\"one\", 1);\n  diagnostic(\"two\", d);\n  o := d;\n}\n";

const OBSERVE_TWO: &str = "(record 4 3 M () (string \"one\") (int 1))\n\
    (record 5 3 M () (string \"two\") (hw (uint 8)))\n";

#[test]
fn observe_prints_the_records_and_exits_with_0() -> Test {
    assert_eq!(
        source("observe", OBSERVE_SI, &[], "M()", "")?,
        (OBSERVE_TWO.to_owned(), Some(0))
    );
    // A design with no `diagnostic` has no record, and an empty output is valid.
    assert_eq!(
        source("observe", COUNTER_SI, &[], "Counter(4)", "")?,
        (String::new(), Some(0))
    );
    Ok(())
}

#[test]
fn observe_prints_the_records_before_the_first_error() -> Test {
    // An error of the elaboration.
    let bad_message = OBSERVE_SI.replace("diagnostic(\"two\", d)", "diagnostic(2, d)");
    assert_eq!(
        source("observe", &bad_message, &[], "M()", "")?,
        (
            "(record 4 3 M () (string \"one\") (int 1))\n\
             error[S010]: 5:3: the message of `diagnostic` is a String, not Int\n"
                .to_owned(),
            Some(1)
        )
    );
    // An `S018` at the end of the body comes after the record of the body.
    let unbound = OBSERVE_SI.replace(
        "  output o: UInt[8];\n",
        "  output o: UInt[8];\n  reg r: UInt[8] = 0;\n",
    );
    let (out, code) = source("observe", &unbound, &[], "M()", "")?;
    assert_eq!(
        (out.as_str(), code),
        (
            "(record 5 3 M () (string \"one\") (int 1))\n\
             (record 6 3 M () (string \"two\") (hw (uint 8)))\n\
             error[S018]: 4:3: `r` has no binding; bind it with `r := ...;`, or remove its \
             declaration\n",
            Some(1)
        )
    );
    // The fuel ends in the elaboration, and then in the lowering, which makes no record.
    assert_eq!(
        source("observe", OBSERVE_SI, &["--fuel", "150"], "M()", "")?,
        (
            "(record 4 3 M () (string \"one\") (int 1))\n\
             error[S015]: 5:3: the fuel cannot pay 46 unit(s); 39 remain; raise --fuel\n"
                .to_owned(),
            Some(1)
        )
    );
    assert_eq!(
        source("observe", OBSERVE_SI, &["--fuel", "160"], "M()", "")?,
        (
            format!(
                "{OBSERVE_TWO}error[S015]: 1:1: the fuel cannot pay 1 unit(s) of the lowering; \
                 0 remain; raise --fuel\n"
            ),
            Some(1)
        )
    );
    // A syntax error comes before any record.
    let (out, code) = source("observe", "module M( {}", &[], "M", "")?;
    assert!(out.starts_with("error[S001]: "), "{out}");
    assert_eq!(code, Some(1));
    Ok(())
}

#[test]
fn observe_of_a_bad_top_selection_is_a_usage_error() -> Test {
    assert_eq!(
        source("observe", OBSERVE_SI, &[], "M(1 + 1)", "")?,
        (String::new(), Some(2))
    );
    assert_eq!(
        source("observe", OBSERVE_SI, &[], "N", "")?,
        (String::new(), Some(2))
    );
    let mut command = silicon_command();
    command
        .arg("observe")
        .arg(file("observe-no-top.si", OBSERVE_SI.as_bytes())?);
    assert_eq!(spawn(&mut command, "")?.status.code(), Some(2));
    let mut command = silicon_command();
    command.args(["observe", "no-such-file.si", "--top", "M()"]);
    assert_eq!(spawn(&mut command, "")?.status.code(), Some(2));
    Ok(())
}

#[test]
fn validate_compares_the_canonical_core_ir() -> Test {
    let validate = |sil: &str| -> std::io::Result<(String, Option<i32>)> {
        let path = file(
            &format!("validate-{}-{}.sil", std::process::id(), sil.len()),
            sil.as_bytes(),
        )?;
        let path = path.to_string_lossy().into_owned();
        source("validate", COUNTER_SI, &[&path], "Counter(4)", "")
    };
    assert_eq!(validate(COUNTER_SIL)?, ("ok\n".to_owned(), Some(0)));
    assert_eq!(
        validate(&COUNTER_SIL.replace("(add r i)", "(sub r i)"))?,
        (
            "mismatch at line 8: expected `    (next r (add r i))`, found `    (next r (sub r i))`\n"
                .to_owned(),
            Some(1)
        )
    );
    let (out, code) = validate("(design X\n")?;
    assert!(out.starts_with("error[E001]: 2:1: "), "{out}");
    assert_eq!(code, Some(1));
    Ok(())
}

#[test]
fn run_of_a_source_file_reads_source_vectors() -> Test {
    let input = "in=(clock$0rst false i 3)\nin=(clock$0rst false i 15)\n\
        in=(clock$0rst true i 1)\nin=(clock$0rst false i 0)\n";
    assert_eq!(
        source("run", COUNTER_SI, &[], "Counter(4)", input)?,
        (
            "out=(q 0)\nout=(q 3)\nout=(q 2)\nout=(q 0)\n".to_owned(),
            Some(0)
        )
    );
    assert_eq!(
        source(
            "run",
            COUNTER_SI,
            &[],
            "Counter(4)",
            "in=(clock$0rst false i 3)\nin=(i 3)\n"
        )?,
        ("out=(q 0)\n".to_owned(), Some(2))
    );
    Ok(())
}

/// The source vectors take no event field yet, as in Lean.
#[test]
fn run_of_a_source_file_rejects_an_event_field() -> Test {
    assert_eq!(
        source(
            "run",
            COUNTER_SI,
            &[],
            "Counter(4)",
            "in=(clock$0rst false i 3)\nin=(clock$0rst false i 3) ev=(clock)\n"
        )?,
        ("out=(q 0)\n".to_owned(), Some(2))
    );
    Ok(())
}

const COMBINATIONAL_SI: &str =
    "module Id() domains() {\n  input a: UInt[4];\n  output q: UInt[4];\n  q := a;\n}\n";

/// A fresh folder for the artifacts of one build test, with `src` in it as `x.si`. Returns the
/// folder and the path of the source.
fn build_folder(name: &str, src: &str) -> std::io::Result<(PathBuf, PathBuf)> {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("build-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    let path = dir.join("x.si");
    std::fs::write(&path, src)?;
    Ok((dir, path))
}

fn build(path: &Path, top: &str, args: &[&str], checker: Option<&str>) -> std::io::Result<Output> {
    let mut command = silicon_command();
    command
        .arg("build")
        .arg(path)
        .args(args)
        .arg("--top")
        .arg(top);
    if let Some(checker) = checker {
        command.env(CHECK_VARIABLE, checker);
    }
    spawn(&mut command, "")
}

/// The leaves that the reset branches of the `always_ff` blocks of `sv` assign, and the leaves
/// that the other branches and blocks assign. A reset branch runs from `if (clock$0rst)` to its
/// `else`.
fn reset_leaves(sv: &str) -> (Vec<String>, Vec<String>) {
    let (mut reset, mut other) = (Vec::new(), Vec::new());
    let mut in_reset = false;
    for line in sv.lines().map(str::trim) {
        if line.starts_with("if (clock$0rst)") {
            in_reset = true;
        } else if line.starts_with("else") || line.starts_with("end //") {
            in_reset = false;
        }
        if let Some((leaf, _)) = line.split_once(" <= ") {
            let leaf = leaf.trim_start_matches("reg$$").to_owned();
            let branch = if in_reset { &mut reset } else { &mut other };
            branch.push(leaf);
        }
    }
    reset.sort();
    other.sort();
    other.dedup();
    (reset, other)
}

/// The emitted `SystemVerilog` of a register with holes in its reset value (ADR 0056): the reset
/// branch assigns each leaf that no hole covers, and no leaf below a hole. Each leaf takes its next
/// value outside the reset branch. The designs hold one hole, holes in all fields but one, a nested
/// record, an array field and a tuple field, and a comprehension.
#[test]
fn build_resets_only_the_leaves_without_a_hole() -> Test {
    let head = "struct E { l: Bool, a: UInt[2] }\nstruct P { a: UInt[4], b: Bool, c: UInt[3] }\n\
                struct I { u: UInt[2], v: Bool }\nstruct O { i: I, w: UInt[3] }\n\
                struct A { xs: [UInt[2]; 2], t: (Bool, UInt[2]) }\n";
    let designs: [(&str, &str, &[&str], &[&str]); 5] = [
        ("E", "E { l: false, a: _ }", &["r$l"], &["r$a"]),
        ("P", "P { c: 5, .._ }", &["r$c"], &["r$a", "r$b"]),
        (
            "O",
            "O { i: I { u: 1, v: _ }, w: _ }",
            &["r$i$u"],
            &["r$i$v", "r$w"],
        ),
        (
            "A",
            "A { xs: [_, 1], t: (_, 2) }",
            &["r$t$1e", "r$xs$1e"],
            &["r$t$0e", "r$xs$0e"],
        ),
        (
            "[E; 2]",
            "[comptime for i in 0..2 { E { l: true, .._ } }]",
            &["r$0e$l", "r$1e$l"],
            &["r$0e$a", "r$1e$a"],
        ),
    ];
    for (k, (ty, value, reset, free)) in designs.into_iter().enumerate() {
        let src = format!(
            "{head}module M() {{\n    input x: {ty};\n    output y: {ty};\n    \
             reg r: {ty} = {value};\n    r := x;\n    y := r;\n}}\n"
        );
        let (dir, path) = build_folder(&format!("holes-{k}"), &src)?;
        let out = build(&path, "M()", &[], None)?;
        assert_eq!(out.status.code(), Some(0), "{ty}: {}", text(&out));
        let sv = std::fs::read_to_string(dir.join("x.sv"))?;
        let (resets, others) = reset_leaves(&sv);
        assert_eq!(resets, reset, "{ty}: {sv}");
        let mut all: Vec<&str> = reset.iter().chain(free).copied().collect();
        all.sort_unstable();
        assert_eq!(others, all, "{ty}: {sv}");
    }
    Ok(())
}

/// The emitted `SystemVerilog` of the pack of a layout record (ADR 0057): the concatenation puts
/// each field at its range from the high bit down, and a zero constant at each reserved range. The
/// designs hold a layout with a reserved range between two fields, and the `mstatus` fields of an
/// enum and three flags with reserved ranges between them and below them.
#[test]
fn build_packs_a_layout_record_at_its_ranges() -> Test {
    let designs: [(&str, &str, &str); 2] = [
        (
            "struct S: UInt[8] { a[7:4]: UInt[4], _[3:1], b[0]: Bool }\n",
            "input x: UInt[4];\n    input y: Bool;\n    output w: UInt[8];\n    \
             w := reinterpret(UInt[8], S { a: x, b: y });",
            "assign w = {x, 3'h0, y};",
        ),
        (
            "enum Priv: UInt[2] { U = 0, S = 1, M = 3 }\nstruct MS: UInt[16] { sd[15]: Bool, \
             _[14:13], mpp[12:11]: Priv, _[10:8], mpie[7]: Bool, _[6:4], mie[3]: Bool, _[2:0] }\n",
            "input s: MS;\n    output w: UInt[16];\n    w := reinterpret(UInt[16], s);",
            "assign w = {s$sd, 2'h0, s$mpp$tag, 3'h0, s$mpie, 3'h0, s$mie, 3'h0};",
        ),
    ];
    for (k, (head, body, assign)) in designs.into_iter().enumerate() {
        let src = format!("{head}module M() {{\n    {body}\n}}\n");
        let (dir, path) = build_folder(&format!("layout-{k}"), &src)?;
        let out = build(&path, "M()", &[], None)?;
        assert_eq!(out.status.code(), Some(0), "{head}: {}", text(&out));
        let sv = std::fs::read_to_string(dir.join("x.sv"))?;
        assert!(sv.lines().any(|l| l.trim() == assign), "{head}: {sv}");
    }
    Ok(())
}

#[test]
fn build_validates_and_writes_the_artifacts() -> Test {
    let (dir, path) = build_folder("validated", COUNTER_SI)?;
    let out = build(&path, "Counter(4)", &[], None)?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("validated\n", Some(0))
    );
    assert_eq!(std::fs::read_to_string(dir.join("x.sil"))?, COUNTER_SIL);
    assert!(!std::fs::read_to_string(dir.join("x.sv"))?.is_empty());
    Ok(())
}

/// The names of the modules that the Verilog text `sv` defines, sorted.
fn defined_modules(sv: &str) -> Vec<&str> {
    let mut modules: Vec<&str> = sv
        .lines()
        .filter_map(|line| line.strip_prefix("module "))
        .map(|rest| rest.trim_end_matches(['(', ';']))
        .collect();
    modules.sort_unstable();
    modules
}

/// The number of instances of the module `name` in the Verilog text `sv`.
fn instances(sv: &str, name: &str) -> usize {
    let head = format!("{name} ");
    sv.lines()
        .filter(|line| line.trim_start().starts_with(&head))
        .count()
}

/// The artifacts `x.sv` and `x.models.sv` of a build in `dir`, after the checks that hold for
/// each build: `x.sv` has the bytes of `silicon verilog x.sil`, and `x.models.sv` has the bytes
/// of `silicon verilog --models x.sil`. A design without a memory has no models file, and
/// `silicon verilog --models` then prints no module.
fn verilog_artifacts(dir: &Path) -> Result<(String, Option<String>), Box<dyn std::error::Error>> {
    let sil = dir.join("x.sil");
    let sv = std::fs::read(dir.join("x.sv"))?;
    assert_eq!(sv, silicon(&["verilog"], &sil, "")?.stdout);
    let printed = silicon(&["verilog", "--models"], &sil, "")?.stdout;
    let models = if String::from_utf8_lossy(&printed).contains("module ") {
        let models = std::fs::read(dir.join("x.models.sv"))?;
        assert_eq!(models, printed);
        Some(String::from_utf8(models)?)
    } else {
        assert!(!dir.join("x.models.sv").exists());
        None
    };
    Ok((String::from_utf8(sv)?, models))
}

/// The models are a file of their own, so a flow with a RAM macro leaves it out (#654). The
/// two files together are complete, and the design file alone is not.
#[test]
fn build_writes_the_memory_models_next_to_the_design() -> Test {
    let ram = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/source/book/ch06/ram.si");
    let (dir, path) = build_folder("memory", &std::fs::read_to_string(ram)?)?;
    let out = build(&path, "Ram()", &[], None)?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("validated\n", Some(0))
    );
    let (sv, models) = verilog_artifacts(&dir)?;
    let models = models.ok_or("no models file")?;
    assert_eq!(defined_modules(&sv), ["Ram"], "{sv}");
    assert_eq!(defined_modules(&models), ["mem$$16x8_r1w1"], "{models}");
    assert_eq!(instances(&sv, "mem$$16x8_r1w1"), 1, "{sv}");
    let out = circt_verilog(&[&dir.join("x.sv"), &dir.join("x.models.sv")])?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mlir = text(&out);
    assert!(mlir.contains("hw.module @Ram("), "{mlir}");
    assert!(mlir.contains("reg$$mem"), "{mlir}");
    let alone = circt_verilog(&[&dir.join("x.sv")])?;
    let stderr = String::from_utf8_lossy(&alone.stderr);
    assert!(!alone.status.success(), "{stderr}");
    assert!(
        stderr.contains("unknown module 'mem$$16x8_r1w1'"),
        "{stderr}"
    );
    Ok(())
}

/// Two memories of one configuration, one of them in a child, and a memory of a second
/// configuration.
const MEMORIES_SI: &str = "\
module Child() {
    input a: UInt[4];
    input d: UInt[8];
    input we: Bool;
    input re: Bool;
    output q: UInt[8];
    output v: Bool;
    mem store: [UInt[8]; 16];
    let r = store.read_port(a, re);
    store.write_port(a, d, we);
    q := r.data;
    v := r.valid;
}
module Top() {
    input a: UInt[4];
    input b: UInt[3];
    input d: UInt[8];
    input e: UInt[4];
    input we: Bool;
    input re: Bool;
    output p: UInt[8];
    output q: UInt[4];
    output c: UInt[8];
    output v: Bool;
    mem wide: [UInt[8]; 16];
    let x = wide.read_port(a, re);
    wide.write_port(a, d, we);
    mem small: [UInt[4]; 8];
    let y = small.read_port(b, re);
    small.write_port(b, e, we);
    instance f = Child();
    f.a := a;
    f.d := d;
    f.we := we;
    f.re := re;
    p := x.data;
    q := y.data;
    c := f.q;
    v := x.valid && y.valid && f.v;
}
";

/// A configuration that two memories share has one model (#681).
#[test]
fn build_writes_each_memory_model_once() -> Test {
    let (dir, path) = build_folder("memories", MEMORIES_SI)?;
    let out = build(&path, "Top()", &[], None)?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("validated\n", Some(0))
    );
    let (sv, models) = verilog_artifacts(&dir)?;
    let models = models.ok_or("no models file")?;
    assert_eq!(defined_modules(&sv), ["Child", "Top"], "{sv}");
    assert_eq!(
        defined_modules(&models),
        ["mem$$16x8_r1w1", "mem$$8x4_r1w1"],
        "{models}"
    );
    assert_eq!(instances(&sv, "mem$$16x8_r1w1"), 2, "{sv}");
    assert_eq!(instances(&sv, "mem$$8x4_r1w1"), 1, "{sv}");
    assert_eq!(models.matches("// Generated by CIRCT").count(), 1);
    assert_eq!(sv.matches("// Generated by CIRCT").count(), 1);
    let out = circt_verilog(&[&dir.join("x.sv"), &dir.join("x.models.sv")])?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

/// A design without a memory gets no models file, and the build removes the file of an
/// earlier build. Its Verilog is complete alone.
#[test]
fn build_of_a_design_without_a_memory_writes_no_models_file() -> Test {
    let (dir, path) = build_folder("no-memory", COUNTER_SI)?;
    std::fs::write(dir.join("x.models.sv"), "old")?;
    let out = build(&path, "Counter(4)", &[], None)?;
    assert_eq!(out.status.code(), Some(0));
    let (sv, models) = verilog_artifacts(&dir)?;
    assert_eq!(models, None);
    assert_eq!(defined_modules(&sv), ["Counter$4"], "{sv}");
    assert!(circt_verilog(&[&dir.join("x.sv")])?.status.success());
    Ok(())
}

/// The Verilog name map gives each port and register of `x.sv` with its core name.
#[test]
fn build_writes_the_verilog_name_map() -> Test {
    let (dir, path) = build_folder("svnames", COUNTER_SI)?;
    let out = build(&path, "Counter(4)", &[], None)?;
    assert_eq!(out.status.code(), Some(0));
    let map = std::fs::read_to_string(dir.join("x.svnames"))?;
    assert_eq!(
        map,
        "top Counter$4 Counter$4\nclock clock$0clk clock$0clk\ninput clock$0rst clock$0rst 1\n\
         input i i 4\noutput q q 4\nreg r reg$$r 4 clock$0clk clock$0rst 4'h0\n"
    );
    let sv = std::fs::read_to_string(dir.join("x.sv"))?;
    assert!(sv.contains("reg$$r") && sv.contains("clock$0rst"), "{sv}");
    Ok(())
}

#[test]
fn build_without_validation_says_so() -> Test {
    let (dir, path) = build_folder("skipped", COUNTER_SI)?;
    let out = build(
        &path,
        "Counter(4)",
        &["--no-validate"],
        Some("/no/such/silicon-check"),
    )?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("not validated\n", Some(0))
    );
    assert!(dir.join("x.sil").is_file() && dir.join("x.sv").is_file());
    Ok(())
}

#[test]
fn build_out_names_the_artifacts() -> Test {
    let (dir, path) = build_folder("out", COUNTER_SI)?;
    std::fs::create_dir(dir.join("sub"))?;
    let prefix = dir.join("sub/name");
    let out = build(
        &path,
        "Counter(4)",
        &["--out", &prefix.to_string_lossy()],
        None,
    )?;
    assert_eq!(out.status.code(), Some(0));
    assert!(dir.join("sub/name.sil").is_file() && dir.join("sub/name.sv").is_file());
    assert!(!dir.join("x.sil").exists() && !dir.join("x.sv").exists());
    Ok(())
}

#[test]
fn build_of_a_bad_design_writes_nothing() -> Test {
    let (dir, path) = build_folder(
        "bad",
        "module M() domains() {\n  output q: Bool;\n  q := nope;\n}\n",
    )?;
    let out = build(&path, "M()", &[], None)?;
    assert!(text(&out).starts_with("error[S003]"), "{}", text(&out));
    assert_eq!(out.status.code(), Some(1));
    assert!(!dir.join("x.sil").exists() && !dir.join("x.sv").exists());
    Ok(())
}

/// `build` makes each missing directory of the prefix, and it writes the four artifacts of a
/// design with a memory there (front-end spec, section 8.1).
#[test]
fn build_into_a_missing_folder_makes_the_folder() -> Test {
    let ram = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/source/book/ch06/ram.si");
    let (dir, path) = build_folder("missing", &std::fs::read_to_string(ram)?)?;
    let prefix = dir.join("a/b/name");
    let out = build(&path, "Ram()", &["--out", &prefix.to_string_lossy()], None)?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("validated\n", Some(0)),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let names = [
        "name.sil",
        "name.names",
        "name.sv",
        "name.models.sv",
        "name.svnames",
    ];
    for name in names {
        assert!(dir.join("a/b").join(name).is_file(), "{name}");
    }
    Ok(())
}

/// A failed build removes its artifacts and each directory that it made. A directory that it
/// did not make stays, also when it is empty.
#[test]
fn a_failed_build_removes_only_the_folders_that_it_made() -> Test {
    let (dir, path) = build_folder("missing-failed", COUNTER_SI)?;
    std::fs::create_dir(dir.join("kept"))?;
    for prefix in ["a/b/name", "kept/b/name", "kept/name"] {
        let prefix = dir.join(prefix);
        let out = build(
            &path,
            "Counter(4)",
            &["--out", &prefix.to_string_lossy()],
            Some("false"),
        )?;
        assert_eq!((text(&out).as_str(), out.status.code()), ("", Some(2)));
    }
    assert!(!dir.join("a").exists());
    assert!(dir.join("kept").is_dir());
    assert_eq!(std::fs::read_dir(dir.join("kept"))?.count(), 0);
    Ok(())
}

/// The directories come after the elaboration, so a design error makes none.
#[test]
fn build_of_a_bad_design_makes_no_folder() -> Test {
    let (dir, path) = build_folder(
        "missing-bad",
        "module M() domains() {\n  output q: Bool;\n  q := nope;\n}\n",
    )?;
    let prefix = dir.join("a/name");
    let out = build(&path, "M()", &["--out", &prefix.to_string_lossy()], None)?;
    assert!(text(&out).starts_with("error[S003]"), "{}", text(&out));
    assert_eq!(out.status.code(), Some(1));
    assert!(!dir.join("a").exists());
    Ok(())
}

/// A file in the place of a directory of the prefix is a usage error that names the directory,
/// and the file stays.
#[test]
fn build_with_a_file_in_the_place_of_a_folder_is_a_usage_error() -> Test {
    let (dir, path) = build_folder("missing-file", COUNTER_SI)?;
    std::fs::write(dir.join("taken"), "text\n")?;
    let prefix = dir.join("taken/sub/name");
    let out = build(
        &path,
        "Counter(4)",
        &["--out", &prefix.to_string_lossy()],
        None,
    )?;
    assert_eq!((text(&out).as_str(), out.status.code()), ("", Some(2)));
    assert!(String::from_utf8_lossy(&out.stderr).contains("taken/sub"));
    assert_eq!(std::fs::read_to_string(dir.join("taken"))?, "text\n");
    Ok(())
}

/// A folder in the place of `x.sil` makes the write fail, even for a user who may write
/// anywhere.
#[test]
fn build_with_an_unwritable_sil_is_a_usage_error_without_sv() -> Test {
    let (dir, path) = build_folder("unwritable", COUNTER_SI)?;
    std::fs::create_dir(dir.join("x.sil"))?;
    let out = build(&path, "Counter(4)", &[], None)?;
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("x.sil"));
    assert!(!dir.join("x.sv").exists());
    Ok(())
}

#[test]
fn build_with_a_missing_checker_is_a_usage_error() -> Test {
    let (dir, path) = build_folder("no-checker", COUNTER_SI)?;
    let out = build(&path, "Counter(4)", &[], Some("/nonexistent"))?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr.contains("--no-validate"), "{stderr}");
    assert!(!dir.join("x.sv").exists() && !dir.join("x.sil").exists());
    Ok(())
}

/// `false` exits with 1 and prints no line, so it is no verdict on the design.
#[test]
fn build_with_a_checker_that_gives_no_verdict_is_a_usage_error() -> Test {
    let (dir, path) = build_folder("no-verdict", COUNTER_SI)?;
    let out = build(&path, "Counter(4)", &[], Some("false"))?;
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("--no-validate"));
    assert!(!dir.join("x.sv").exists() && !dir.join("x.sil").exists());
    Ok(())
}

/// `true` exits with 0 and prints no `ok`, so it is no verdict on the design.
#[test]
fn build_with_a_checker_that_only_exits_0_is_a_usage_error() -> Test {
    let (dir, path) = build_folder("exit-0", COUNTER_SI)?;
    let out = build(&path, "Counter(4)", &[], Some("true"))?;
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("--no-validate"));
    assert!(!dir.join("x.sv").exists() && !dir.join("x.sil").exists());
    Ok(())
}

#[test]
fn a_failed_build_removes_an_old_sv() -> Test {
    let (dir, path) = build_folder("stale", COUNTER_SI)?;
    assert_eq!(
        build(&path, "Counter(4)", &[], None)?.status.code(),
        Some(0)
    );
    let out = build(&path, "Counter(4)", &[], Some("false"))?;
    assert_eq!(out.status.code(), Some(2));
    assert!(!dir.join("x.sv").exists() && !dir.join("x.sil").exists());
    Ok(())
}

#[test]
fn build_never_overwrites_its_input() -> Test {
    let (dir, _) = build_folder("input", COUNTER_SI)?;
    let path = dir.join("x.sil");
    std::fs::write(&path, COUNTER_SI)?;
    let out = build(&path, "Counter(4)", &[], None)?;
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(std::fs::read_to_string(&path)?, COUNTER_SI);
    assert!(!dir.join("x.sv").exists());
    Ok(())
}

#[test]
fn build_of_a_combinational_top_validates() -> Test {
    let (dir, path) = build_folder("combinational", COMBINATIONAL_SI)?;
    let out = build(&path, "Id()", &[], None)?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("validated\n", Some(0))
    );
    assert!(dir.join("x.sil").is_file() && dir.join("x.sv").is_file());
    Ok(())
}

#[test]
fn build_with_budgets_validates() -> Test {
    let (_, path) = build_folder("budget", COUNTER_SI)?;
    let out = build(
        &path,
        "Counter(4)",
        &["--fuel", "161", "--depth", "50", "--syntax-depth", "100"],
        None,
    )?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("validated\n", Some(0))
    );
    let out = build(&path, "Counter(4)", &["--fuel", "160"], None)?;
    assert!(text(&out).starts_with("error[S015]"), "{}", text(&out));
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

/// Runs `build` on `input` with `--out` set to the prefix, in `dir`, and checks that the
/// command refuses and that the input bytes stay.
fn build_refuses_alias(name: &str, alias: fn(&Path, &Path) -> std::io::Result<()>) -> Test {
    let (dir, path) = build_folder(name, COUNTER_SI)?;
    alias(&path, &dir.join("x.sil"))?;
    let out = build(&path, "Counter(4)", &[], None)?;
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(std::fs::read_to_string(&path)?, COUNTER_SI);
    assert!(!dir.join("x.sv").exists());
    Ok(())
}

#[test]
fn build_refuses_a_symlink_to_the_input() -> Test {
    build_refuses_alias("symlink", |input, link| {
        std::os::unix::fs::symlink(input, link)
    })
}

#[test]
fn build_refuses_a_hard_link_to_the_input() -> Test {
    build_refuses_alias("hardlink", |input, link| std::fs::hard_link(input, link))
}

#[test]
fn build_refuses_another_spelling_of_the_input() -> Test {
    let (dir, path) = build_folder("spelling", COUNTER_SI)?;
    let alias = dir.join("x.sil");
    std::fs::write(&alias, COUNTER_SI)?;
    let mut command = silicon_command();
    command
        .current_dir(&dir)
        .args(["build", "x.sil", "--top", "Counter(4)", "--out"])
        .arg(dir.join("x"));
    let out = spawn(&mut command, "")?;
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(std::fs::read_to_string(&alias)?, COUNTER_SI);
    assert!(path.exists() && !dir.join("x.sv").exists());
    Ok(())
}

/// `write_artifact` removes `PATH.tmp` first, so a temp path must not be the input either.
#[test]
fn build_refuses_an_input_at_a_temp_path() -> Test {
    for name in ["x.sil.tmp", "x.sv.tmp"] {
        let (dir, _) = build_folder(&format!("temp-{name}"), COUNTER_SI)?;
        let path = dir.join(name);
        std::fs::write(&path, COUNTER_SI)?;
        let out = build(
            &path,
            "Counter(4)",
            &["--out", &dir.join("x").to_string_lossy()],
            None,
        )?;
        assert_eq!(out.status.code(), Some(2), "{name}");
        assert_eq!(std::fs::read_to_string(&path)?, COUNTER_SI, "{name}");
        assert!(
            !dir.join("x.sil").exists() && !dir.join("x.sv").exists(),
            "{name}"
        );
    }
    Ok(())
}

/// Lean validates before the backend runs, so without `firtool` the build fails after an
/// accepted verdict and leaves no artifact, also none of an earlier build.
#[test]
fn build_without_firtool_leaves_no_artifact() -> Test {
    let (dir, path) = build_folder("no-firtool", COUNTER_SI)?;
    assert_eq!(
        build(&path, "Counter(4)", &[], None)?.status.code(),
        Some(0)
    );
    for args in [&[][..], &["--no-validate"]] {
        let mut command = silicon_command();
        command
            .arg("build")
            .arg(&path)
            .args(args)
            .args(["--top", "Counter(4)"])
            .env("PATH", "");
        let out = spawn(&mut command, "")?;
        assert_eq!(
            (text(&out).as_str(), out.status.code()),
            ("", Some(2)),
            "{args:?}"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("firtool"), "{stderr}");
        assert!(
            !dir.join("x.sil").exists() && !dir.join("x.sv").exists(),
            "{args:?}"
        );
    }
    Ok(())
}

/// A source file that passes each command.
const EMPTY_MODULE: &[u8] = b"module M() domains() {\n}\n";

/// A map of one package `p` at `p/lib.si` with the digest `digest`.
fn one_package_map(digest: &str) -> String {
    format!(
        "(deps\n  (root (aliases (p 0)))\n  (package 0 \"p\" \"1.0.0\" \"path+p\" {digest} \"p/lib.si\" (aliases)))\n"
    )
}

/// A directory of its own for the files of a `--deps` case. `files` are paths in it with
/// their bytes; a missing entry is a file that the case does not write.
fn deps_dir(name: &str, files: &[(&str, &[u8])]) -> std::io::Result<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("deps-{name}"));
    std::fs::create_dir_all(dir.join("p"))?;
    for (path, bytes) in files {
        std::fs::write(dir.join(path), bytes)?;
    }
    Ok(dir)
}

/// Runs `COMMAND root.si --deps deps.map FLAGS` in the directory `dir` with both front ends,
/// and checks that both exit 2 (a usage error) and print nothing to stdout.
fn both_usage_errors(command: &str, dir: &Path, flags: &[&str]) -> Test {
    let run = |mut front_end: Command| {
        front_end
            .arg(command)
            .arg(dir.join("root.si"))
            .arg("--deps")
            .arg(dir.join("deps.map"))
            .args(flags);
        spawn(&mut front_end, "")
    };
    for (name, out) in [
        ("silicon", run(silicon_command())?),
        ("silicon-check", run(Command::new(bins::silicon_check()))?),
    ] {
        assert_eq!(
            (text(&out).as_str(), out.status.code()),
            ("", Some(2)),
            "{name}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}

#[test]
fn deps_with_a_missing_map_is_a_usage_error() -> Test {
    let dir = deps_dir("missing-map", &[("root.si", EMPTY_MODULE)])?;
    both_usage_errors("parse", &dir, &[])
}

#[test]
fn deps_with_a_missing_root_file_is_a_usage_error() -> Test {
    let map = one_package_map(&"a".repeat(64));
    let dir = deps_dir(
        "missing-root",
        &[("deps.map", map.as_bytes()), ("p/lib.si", EMPTY_MODULE)],
    )?;
    both_usage_errors("parse", &dir, &[])
}

#[test]
fn deps_with_a_missing_package_file_is_a_usage_error() -> Test {
    let map = one_package_map(&"a".repeat(64));
    let dir = deps_dir(
        "missing-package",
        &[("deps.map", map.as_bytes()), ("root.si", EMPTY_MODULE)],
    )?;
    both_usage_errors("parse", &dir, &[])
}

#[test]
fn deps_with_a_package_file_that_is_not_utf8_is_a_usage_error() -> Test {
    let map = one_package_map(&"a".repeat(64));
    let dir = deps_dir(
        "package-not-utf8",
        &[
            ("deps.map", map.as_bytes()),
            ("root.si", EMPTY_MODULE),
            ("p/lib.si", &[0xff, 0xfe]),
        ],
    )?;
    both_usage_errors("parse", &dir, &[])
}

/// The files are read before the digests are checked (section 6.2), so a missing file wins
/// over a wrong digest: the result is a usage error, not an `S023`.
#[test]
fn deps_reads_the_files_before_it_checks_the_digests() -> Test {
    let map = one_package_map(&"0".repeat(64));
    let dir = deps_dir(
        "read-before-digest",
        &[("deps.map", map.as_bytes()), ("root.si", EMPTY_MODULE)],
    )?;
    both_usage_errors("parse", &dir, &[])
}

/// `run` without `--top` reads core IR, which has no dependency map.
#[test]
fn run_with_deps_and_without_top_is_a_usage_error() -> Test {
    let map = one_package_map(&"a".repeat(64));
    let dir = deps_dir(
        "run-without-top",
        &[
            ("deps.map", map.as_bytes()),
            ("root.si", EMPTY_MODULE),
            ("p/lib.si", EMPTY_MODULE),
        ],
    )?;
    both_usage_errors("run", &dir, &[])
}

/// The `elab` file of the source suites with two packages of one name and version and the map
/// of its `DEPS` line.
fn packages_case() -> (PathBuf, String) {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/source");
    let map = root.join("packages/same_name.deps");
    (
        root.join("elab/packages_prefix.si"),
        map.to_string_lossy().into_owned(),
    )
}

/// `names`, `cost`, and `eval` of both front ends agree on a workspace with packages. `cost`
/// charges each package token and each prefix by its bytes, and `eval` prints the full token.
#[test]
fn names_cost_and_eval_agree_on_a_workspace_with_packages() -> Test {
    let (file, map) = packages_case();
    let flags = ["--top", "T()", "--deps", map.as_str()];
    let names = text(&agree("names", &flags, &file)?);
    assert_eq!(names.lines().count(), 6, "{names}");
    assert!(
        names.starts_with("(module Leaf$5 root Leaf ((int 5)) root "),
        "{names}"
    );
    assert!(
        names.contains(" Leaf ((int 5)) \"same1/lib.si\" 6 5)\n"),
        "{names}"
    );
    assert!(
        names.contains(" Leaf ((int 5)) \"same2/lib.si\" 6 5)\n"),
        "{names}"
    );
    agree("cost", &flags, &file)?;
    let digest = "17f008e3f80d1b517752ea112aeeb5d3aaf2237fe8974e2b873411eca0b5c07f";
    assert_eq!(
        text(&agree(
            "eval",
            &["b::Cfg(8)", "--deps", map.as_str()],
            &file
        )?),
        format!(
            "(record (struct (package \"same\" \"1.0.0\" \"path+two\" {digest}) Cfg ()) ((int 8)))\n"
        )
    );
    Ok(())
}

/// `validate --names` reads the name map after the core IR and compares it after the design, in
/// both front ends: `ok`, the first line that differs, or a usage error for a missing file.
/// `--names` on another command is a usage error.
#[test]
fn validate_compares_the_name_map_after_the_design() -> Test {
    let (file, map) = packages_case();
    let flags = ["--top", "T()", "--deps", map.as_str()];
    let elab = silicon_command()
        .arg("elab")
        .arg(&file)
        .args(flags)
        .output()?;
    let names = silicon_command()
        .arg("names")
        .arg(&file)
        .args(flags)
        .output()?;
    let sil = self::file("names-case.sil", &elab.stdout)?;
    let good = self::file("names-case.names", &names.stdout)?;
    let map_text = text(&names);
    let first = map_text.lines().next().unwrap_or_default().to_owned();
    let changed = first.replace(" root ", " roof ");
    let bad = self::file(
        "names-case-bad.names",
        map_text.replacen(&first, &changed, 1).as_bytes(),
    )?;
    let missing = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("names-case-missing.names");
    let run = |mut front_end: Command, names: &Path| {
        front_end
            .arg("validate")
            .arg(&file)
            .arg(&sil)
            .args(flags)
            .arg("--names")
            .arg(names);
        spawn(&mut front_end, "")
    };
    for (name, front_end) in [
        ("silicon", silicon_command as fn() -> Command),
        ("silicon-check", || Command::new(bins::silicon_check())),
    ] {
        let out = run(front_end(), &good)?;
        assert_eq!(
            (text(&out).as_str(), out.status.code()),
            ("ok\n", Some(0)),
            "{name}"
        );
        let out = run(front_end(), &bad)?;
        assert_eq!(
            (text(&out), out.status.code()),
            (
                format!(
                    "mismatch at line 1 of the name map: expected `{first}`, found `{changed}`\n"
                ),
                Some(1)
            ),
            "{name}"
        );
        let out = run(front_end(), &missing)?;
        assert_eq!(
            (text(&out).as_str(), out.status.code()),
            ("", Some(2)),
            "{name}"
        );
        let mut cmd = front_end();
        cmd.arg("elab")
            .arg(&file)
            .args(flags)
            .arg("--names")
            .arg(&good);
        let out = spawn(&mut cmd, "")?;
        assert_eq!(
            (text(&out).as_str(), out.status.code()),
            ("", Some(2)),
            "{name}"
        );
    }
    Ok(())
}

/// `build` writes the name map next to the core IR, and Lean validates it.
#[test]
fn build_writes_the_name_map() -> Test {
    let (dir, path) = build_folder("names", COUNTER_SI)?;
    let out = build(&path, "Counter(4)", &[], None)?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("validated\n", Some(0))
    );
    assert_eq!(
        std::fs::read_to_string(dir.join("x.names"))?,
        "(module Counter$4 root Counter ((int 4)) root 1 1)\n"
    );
    let (file, map) = packages_case();
    let prefix = dir.join("packages");
    let out = build(
        &file,
        "T()",
        &["--deps", &map, "--out", &prefix.to_string_lossy()],
        None,
    )?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("validated\n", Some(0))
    );
    let names = silicon_command()
        .arg("names")
        .arg(&file)
        .args(["--top", "T()", "--deps", map.as_str()])
        .output()?;
    assert_eq!(std::fs::read(dir.join("packages.names"))?, names.stdout);
    Ok(())
}

/// A failed build removes the name map of an earlier build, and a temp path of the name map
/// must not be the input either.
#[test]
fn a_failed_build_removes_the_name_map() -> Test {
    let (dir, path) = build_folder("stale-names", COUNTER_SI)?;
    assert_eq!(
        build(&path, "Counter(4)", &[], None)?.status.code(),
        Some(0)
    );
    assert!(dir.join("x.names").is_file());
    let out = build(&path, "Counter(4)", &[], Some("false"))?;
    assert_eq!(out.status.code(), Some(2));
    assert!(!dir.join("x.names").exists() && !dir.join("x.sil").exists());
    let input = dir.join("x.names.tmp");
    std::fs::write(&input, COUNTER_SI)?;
    let out = build(
        &input,
        "Counter(4)",
        &["--out", &dir.join("x").to_string_lossy()],
        None,
    )?;
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(std::fs::read_to_string(&input)?, COUNTER_SI);
    Ok(())
}

/// A `diagnostic` of a dependency value under `eval` charges the record with the full package
/// token (front-end spec, section 8.2). Both front ends print the same bytes at the smallest
/// fuel that passes, and one unit on each side of it.
#[test]
fn eval_charges_the_token_of_a_record_of_a_dependency() -> Test {
    let lib: &[u8] = b"pub struct P { x: Bool }\n";
    let digest = package::sha256::hex(&package::sha256::hash(lib));
    let map = format!(
        "(deps\n  (root (aliases (one 0)))\n  (package 0 \"dup\" \"1.0.0\" \"path+one\" {digest} \"p/lib.si\" (aliases)))\n"
    );
    let dir = deps_dir(
        "eval-record",
        &[
            ("deps.map", map.as_bytes()),
            ("root.si", b"import one as a;\n"),
            ("p/lib.si", lib),
        ],
    )?;
    let run = |mut front_end: Command, fuel: u64| {
        front_end
            .arg("eval")
            .arg(dir.join("root.si"))
            .arg("diagnostic(\"x\", a::P(true))")
            .arg("--deps")
            .arg(dir.join("deps.map"))
            .arg("--fuel")
            .arg(fuel.to_string());
        spawn(&mut front_end, "")
    };
    let passes = |fuel: u64| -> std::io::Result<bool> {
        Ok(run(silicon_command(), fuel)?.status.code() == Some(0))
    };
    let (mut low, mut high) = (0u64, 100_000u64);
    assert!(passes(high)?);
    while high - low > 1 {
        let mid = low + (high - low) / 2;
        if passes(mid)? {
            high = mid;
        } else {
            low = mid;
        }
    }
    for fuel in [high - 1, high, high + 1] {
        let rust = run(silicon_command(), fuel)?;
        let lean = run(Command::new(bins::silicon_check()), fuel)?;
        assert_eq!(
            (text(&rust), rust.status.code()),
            (text(&lean), lean.status.code()),
            "--fuel {fuel}"
        );
    }
    assert_eq!(text(&run(silicon_command(), high)?), "(unit)\n");
    let below = text(&run(silicon_command(), high - 1)?);
    assert!(
        below.starts_with("error[S015]: 1:1: the fuel cannot pay 6 unit(s) of the result"),
        "{below}"
    );
    Ok(())
}

/// `silicon certify` writes and validates the artifacts, then prints the output of the checker:
/// here `C001` at the `module` keyword of a top without an attachment (contracts spec, 8.6).
#[test]
fn certify_of_a_top_without_a_contract_is_c001() -> Test {
    let (dir, path) = build_folder("certify-c001", COUNTER_SI)?;
    let mut command = silicon_command();
    command
        .arg("certify")
        .arg(&path)
        .arg("--top")
        .arg("Counter(4)")
        .arg(dir.join("x"));
    let out = spawn(&mut command, "")?;
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        (
            "error[C001]: 1:1: the module `Counter` has no contract; add a `conforms` attachment \
             to `Counter`, or certify another module\n",
            Some(1)
        )
    );
    assert_eq!(std::fs::read_to_string(dir.join("x.sil"))?, COUNTER_SIL);
    assert!(!dir.join("x.cert").exists());
    Ok(())
}

/// `certify` makes each missing directory of `OUT` for its artifacts, as `build` does.
#[test]
fn certify_into_a_missing_folder_makes_the_folder() -> Test {
    let (dir, path) = build_folder("certify-missing", COUNTER_SI)?;
    let mut command = silicon_command();
    command
        .arg("certify")
        .arg(&path)
        .arg("--top")
        .arg("Counter(4)")
        .arg(dir.join("a/b/x"));
    let out = spawn(&mut command, "")?;
    assert!(
        text(&out).starts_with("error[C001]: 1:1: "),
        "{}",
        text(&out)
    );
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(std::fs::read_to_string(dir.join("a/b/x.sil"))?, COUNTER_SIL);
    assert!(dir.join("a/b/x.names").is_file());
    Ok(())
}

/// A failed run leaves no earlier certificate: `silicon certify` deletes `OUT.cert` before the
/// source error `S003` (contracts spec, section 9).
#[test]
fn certify_with_a_source_error_deletes_an_earlier_certificate() -> Test {
    let src = "module M() domains() {\n  output q: Bool;\n  q := missing;\n}\n";
    let (dir, path) = build_folder("certify-stale", src)?;
    std::fs::write(dir.join("x.cert"), "(certificate 1\n  (top \"M\"))\n")?;
    let mut command = silicon_command();
    command
        .arg("certify")
        .arg(&path)
        .arg("--top")
        .arg("M()")
        .arg(dir.join("x"));
    let out = spawn(&mut command, "")?;
    assert!(text(&out).starts_with("error[S003]: "), "{}", text(&out));
    assert_eq!(out.status.code(), Some(1));
    assert!(!dir.join("x.cert").exists());
    Ok(())
}

/// A file of `tests/source/`.
fn source_file(path: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/source")
        .join(path)
}

/// Runs `run FILE --top TOP --deps MAP` with both front ends. They must print the same bytes
/// with the same exit code, and `silicon` must print nothing on stderr. Returns the output of
/// `silicon` and its exit code.
fn run_in_both(
    file: &Path,
    top: &str,
    map: &Path,
    stdin: &str,
) -> std::io::Result<(String, Option<i32>)> {
    let run = |mut front_end: Command| {
        front_end
            .arg("run")
            .arg(file)
            .arg("--top")
            .arg(top)
            .arg("--deps")
            .arg(map);
        spawn(&mut front_end, stdin)
    };
    let rust = run(silicon_command())?;
    let lean = run(Command::new(bins::silicon_check()))?;
    assert_eq!(
        (text(&rust), rust.status.code()),
        (text(&lean), lean.status.code())
    );
    assert_eq!(String::from_utf8_lossy(&rust.stderr), "");
    Ok((text(&rust), rust.status.code()))
}

/// A design with an extern has no simulation. That is a property of the input, so `run` of a
/// source file prints `E014` with exit code 1, as `silicon-check run` does, and not a defect
/// with exit code 3 (core IR spec, section 6.4.3). An input line changes nothing.
#[test]
fn run_of_a_source_file_with_an_extern_is_e014_in_both_front_ends() -> Test {
    let file = source_file("book/ch10/ram.si");
    let map = source_file("book/ch10/ram.deps");
    for stdin in ["", "in=(address 1 write_data 2 write_enable true)\n"] {
        assert_eq!(
            run_in_both(&file, "Ram()", &map, stdin)?,
            (
                "error[E014]: 4:1: no environment for extern\n".to_owned(),
                Some(1)
            )
        );
    }
    Ok(())
}

/// The extern of a design can be in a file of a package. Both front ends print the same `E014`
/// line. It has the path of that file in the map before the position, as a source error has
/// (front-end spec, section 8). The package `sram_a` has the lowest file index with an extern.
#[test]
fn run_of_a_source_file_with_an_extern_of_a_package_names_the_file_in_both_front_ends() -> Test {
    assert_eq!(
        run_in_both(
            &source_file("corpus/extern_two_packages.si"),
            "Top()",
            &source_file("packages/extern_two_packages.deps"),
            "",
        )?,
        (
            "error[E014]: sram_a/lib.si:2:5: no environment for extern\n".to_owned(),
            Some(1)
        )
    );
    Ok(())
}

const TOP_FORMS_SI: &str = "\
module M() {
    input a: Bool;
    output b: Bool;
    b := a;
}
module N(comptime W: Nat) {
    input a: UInt[W];
    output b: UInt[W];
    b := a;
}
";

/// A module name without parentheses is the top selection with no argument, in both front ends
/// (front-end spec, section 8). So `M` gives the design of `M()`, and `N` lacks an argument.
#[test]
fn a_top_selection_without_parentheses_has_no_argument_in_both_front_ends() -> Test {
    let path = file("top-forms.si", TOP_FORMS_SI.as_bytes())?;
    let bare = agree("elab", &["--top", "M"], &path)?;
    let call = agree("elab", &["--top", "M()"], &path)?;
    assert_eq!(bare.status.code(), Some(0));
    assert_eq!(text(&bare), text(&call));
    // The top selection parses as an expression, so white space and parentheses around the
    // name or around the whole selection change nothing.
    for form in ["(M)", "(M)()", "M ()", " M ", "(M())"] {
        let out = agree("elab", &["--top", form], &path)?;
        assert_eq!(text(&out), text(&call), "{form}");
    }
    let short = agree("elab", &["--top", "N"], &path)?;
    assert_eq!(
        (text(&short).as_str(), short.status.code()),
        (
            "error[S007]: 1:1: the top takes 1 argument(s), but it has 0\n",
            Some(1)
        )
    );
    Ok(())
}

/// A top selection of another form is a usage error that names the form, in both front ends.
#[test]
fn a_top_selection_of_another_form_is_a_usage_error_in_both_front_ends() -> Test {
    let path = file("top-form-error.si", TOP_FORMS_SI.as_bytes())?;
    for mut front_end in [silicon_command(), Command::new(bins::silicon_check())] {
        front_end.arg("elab").arg(&path).args(["--top", "M("]);
        let out = spawn(&mut front_end, "")?;
        assert_eq!((text(&out).as_str(), out.status.code()), ("", Some(2)));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("the top selection `M(` is not a module name with literal arguments"),
            "{stderr}"
        );
    }
    Ok(())
}

const TWO_EXTERNS_SI: &str = "\
extern module First() = \"vendor::a\" {
    input d: Bool;
    output q: Bool;
}
extern module Second() = \"vendor::b\" {
    input d: Bool;
    output q: Bool;
}
module Top() {
    input d: Bool;
    output q: Bool;
    reg r: Bool = false;
    instance s = Second();
    instance f = First();
    s.d := d;
    f.d := d;
    r := s.q && f.q;
    q := r;
}
";

const TWO_EXTERNS_MAP: &str = "\
(deps
  (root (aliases))
  (extern \"vendor::a\" ext_a (clock CLK) (reset) (deps (q ())))
  (extern \"vendor::b\" ext_b (clock CLK) (reset) (deps (q ()))))
";

/// `E014` reports at the extern item with the lowest position, in both front ends. The top
/// instantiates the second extern first.
// The suites of `core-ir` cannot see this order: in a core IR text, the first extern is the lowest.
#[test]
fn run_of_a_source_file_reports_the_extern_with_the_lowest_position() -> Test {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("run-two-externs");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("root.si"), TWO_EXTERNS_SI)?;
    std::fs::write(dir.join("deps.map"), TWO_EXTERNS_MAP)?;
    assert_eq!(
        run_in_both(&dir.join("root.si"), "Top()", &dir.join("deps.map"), "")?,
        (
            "error[E014]: 1:1: no environment for extern\n".to_owned(),
            Some(1)
        )
    );
    Ok(())
}

/// Each other source command accepts a design with an extern, and both front ends agree.
/// `schema --lean` rejects it with `C002` in both.
#[test]
fn the_other_commands_agree_on_a_design_with_an_extern() -> Test {
    let file = source_file("book/ch10/ram.si");
    let map = source_file("book/ch10/ram.deps");
    let map = map.to_string_lossy();
    let flags = ["--top", "Ram()", "--deps", &*map];
    for command in ["cost", "elab", "observe", "names", "contract", "schema"] {
        let out = agree(command, &flags, &file)?;
        assert_eq!(out.status.code(), Some(0), "{command}");
    }
    let out = agree(
        "schema",
        &["--lean", "--top", "Ram()", "--deps", &*map],
        &file,
    )?;
    assert!(
        text(&out).starts_with("error[C002]: 10:1: "),
        "{}",
        text(&out)
    );
    assert_eq!(out.status.code(), Some(1));
    Ok(())
}

/// The help of `silicon` and of a command, on stdout.
fn help(args: &[&str]) -> std::io::Result<String> {
    let mut command = silicon_command();
    command.args(args).arg("--help");
    let out = spawn(&mut command, "")?;
    assert_eq!(out.status.code(), Some(0));
    Ok(text(&out))
}

/// The help of `names` and of `build` names what the commands print and write. `names` prints a
/// line for an extern, and `build` writes each file that its help names, and no other file.
#[test]
fn the_help_of_names_and_build_names_their_output() -> Test {
    let map = source_file("book/ch10/ram.deps")
        .to_string_lossy()
        .into_owned();
    let flags = ["--top", "Ram()", "--deps", map.as_str()];
    let names = text(&agree("names", &flags, &source_file("book/ch10/ram.si"))?);
    assert!(names.lines().any(|line| line.starts_with("(extern ")));
    assert!(help(&["names"])?.contains("and each extern"));

    let (dir, path) = build_folder(
        "help",
        &std::fs::read_to_string(source_file("book/ch06/ram.si"))?,
    )?;
    assert_eq!(build(&path, "Ram()", &[], None)?.status.code(), Some(0));
    let mut written = Vec::new();
    for entry in std::fs::read_dir(&dir)? {
        let name = entry?.file_name().to_string_lossy().into_owned();
        if let Some(extension) = name.strip_prefix("x.").filter(|e| *e != "si") {
            written.push(format!("F.{extension}"));
        }
    }
    written.sort();
    let help = help(&["build"])?;
    let mut in_help: Vec<&str> = help
        .split('`')
        .filter(|part| part.starts_with("F."))
        .collect();
    in_help.sort_unstable();
    in_help.dedup();
    assert_eq!(in_help, written, "{help}");
    Ok(())
}

/// A folder with the directory `al` and the source of the counter in it as `al/NAME`. Returns
/// the folder and the path of that input.
fn alias_folder(name: &str, input: &str) -> std::io::Result<(PathBuf, PathBuf)> {
    let (dir, _) = build_folder(name, COUNTER_SI)?;
    std::fs::create_dir(dir.join("al"))?;
    let input = dir.join("al").join(input);
    std::fs::write(&input, COUNTER_SI)?;
    Ok((dir, input))
}

/// Runs `build` or `certify` on the counter at `input` with the prefix `prefix`. The command
/// must refuse the prefix as a usage error: it keeps the bytes of the input, it writes no file
/// next to it, and it leaves no directory `new` in `dir`.
fn refuses_the_prefix(command: &str, dir: &Path, input: &Path, prefix: &Path) -> Test {
    let mut silicon = silicon_command();
    silicon
        .arg(command)
        .arg(input)
        .args(["--top", "Counter(4)"]);
    if command == "build" {
        silicon.arg("--out");
    }
    let out = spawn(silicon.arg(prefix), "")?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("", Some(2)),
        "{stderr}"
    );
    assert!(stderr.contains("an input file"), "{stderr}");
    assert_eq!(std::fs::read_to_string(input)?, COUNTER_SI);
    assert_eq!(std::fs::read_dir(dir.join("al"))?.count(), 1);
    assert!(!dir.join("new").exists() && !dir.join("al/new").exists());
    Ok(())
}

/// The answer of the alias check does not depend on a directory that does not exist yet:
/// `al/new/../x.sil` is the input `al/x.sil`, for `build` and for `certify`.
#[test]
fn build_and_certify_refuse_an_input_behind_a_missing_folder() -> Test {
    for command in ["build", "certify"] {
        let (dir, input) = alias_folder(&format!("alias-missing-{command}"), "x.sil")?;
        refuses_the_prefix(command, &dir, &input, &dir.join("al/new/../x"))?;
    }
    Ok(())
}

/// A `..` applies after the links of the parts that exist: `new/../link/x.sil` is the input
/// `al/x.sil` when `link` is a symbolic link to `al`.
#[test]
fn build_and_certify_refuse_an_input_behind_a_symlinked_folder() -> Test {
    for command in ["build", "certify"] {
        let (dir, input) = alias_folder(&format!("alias-link-{command}"), "x.sil")?;
        std::os::unix::fs::symlink(dir.join("al"), dir.join("link"))?;
        refuses_the_prefix(command, &dir, &input, &dir.join("new/../link/x"))?;
        refuses_the_prefix(command, &dir, &input, &dir.join("link/new/../x"))?;
    }
    Ok(())
}

/// The temp file of an artifact must not be the input either, also behind a missing directory.
#[test]
fn build_and_certify_refuse_an_input_at_a_temp_path_behind_a_missing_folder() -> Test {
    for command in ["build", "certify"] {
        let (dir, input) = alias_folder(&format!("alias-temp-{command}"), "x.names.tmp")?;
        refuses_the_prefix(command, &dir, &input, &dir.join("al/new/../x"))?;
    }
    Ok(())
}

/// The plain case stays a usage error: the prefix `al/y` and the input `al/y.sil`.
#[test]
fn build_and_certify_refuse_an_input_at_an_artifact_path() -> Test {
    for command in ["build", "certify"] {
        let (dir, input) = alias_folder(&format!("alias-plain-{command}"), "y.sil")?;
        refuses_the_prefix(command, &dir, &input, &dir.join("al/y"))?;
    }
    Ok(())
}

/// The alias rule covers each file that the command read: here the dependency map `x.names`
/// and the file `p/lib.sil` of a package.
#[test]
fn build_refuses_the_map_and_a_package_file_as_an_artifact() -> Test {
    let lib: &[u8] = b"pub const K: UInt[4] = 3;\n";
    let digest = package::sha256::hex(&package::sha256::hash(lib));
    let map = format!(
        "(deps\n  (root (aliases (p 0)))\n  (package 0 \"p\" \"1.0.0\" \"path+p\" {digest} \
         \"p/lib.sil\" (aliases)))\n"
    );
    let (dir, path) = build_folder("alias-map", COUNTER_SI)?;
    std::fs::create_dir(dir.join("p"))?;
    std::fs::write(dir.join("p/lib.sil"), lib)?;
    std::fs::write(dir.join("x.names"), &map)?;
    let map_path = dir.join("x.names");
    for prefix in ["new/../x", "p/new/../lib"] {
        let prefix = dir.join(prefix);
        let out = build(
            &path,
            "Counter(4)",
            &[
                "--deps",
                &map_path.to_string_lossy(),
                "--out",
                &prefix.to_string_lossy(),
            ],
            None,
        )?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            (text(&out).as_str(), out.status.code()),
            ("", Some(2)),
            "{stderr}"
        );
        assert!(stderr.contains("an input file"), "{stderr}");
    }
    assert_eq!(std::fs::read_to_string(&map_path)?, map);
    assert_eq!(std::fs::read(dir.join("p/lib.sil"))?, lib);
    assert!(!dir.join("new").exists() && !dir.join("p/new").exists());
    assert!(!dir.join("x.sil").exists() && !dir.join("p/lib.names").exists());
    Ok(())
}

/// A prefix without a file name is a usage error for `build` and `certify`. Its artifacts would
/// be hidden files such as `t1/.sil`. The command makes no directory.
#[test]
fn a_prefix_without_a_file_name_is_a_usage_error() -> Test {
    let (dir, path) = build_folder("no-name", COUNTER_SI)?;
    for command in ["build", "certify"] {
        for prefix in ["t1/", "t1/.", "t1/.."] {
            let mut silicon = silicon_command();
            silicon
                .arg(command)
                .arg(&path)
                .args(["--top", "Counter(4)"]);
            if command == "build" {
                silicon.arg("--out");
            }
            let out = spawn(silicon.arg(dir.join(prefix)), "")?;
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(
                (text(&out).as_str(), out.status.code()),
                ("", Some(2)),
                "{stderr}"
            );
            assert!(stderr.contains("has no file name"), "{stderr}");
        }
    }
    assert_eq!(std::fs::read_dir(&dir)?.count(), 1);
    Ok(())
}

/// A fresh folder for one `certify` case, with the counter of the suite `certify`: the root
/// file `counter.si`, the map `c/counter.deps`, and the files of the map under `c/demo/`.
fn certify_folder(name: &str) -> std::io::Result<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("certify-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("c/demo/Demo"))?;
    for (from, to) in [
        ("counter.si", "counter.si"),
        ("counter.deps", "c/counter.deps"),
        ("demo/lib.si", "c/demo/lib.si"),
        ("demo/Demo/Status.lean", "c/demo/Demo/Status.lean"),
        ("demo/Demo/Proof.lean", "c/demo/Demo/Proof.lean"),
    ] {
        std::fs::copy(source_file("certify").join(from), dir.join(to))?;
    }
    Ok(dir)
}

/// Each entry below `dir` in path order: its path, and the bytes of a file or the target of a
/// symbolic link. Two equal results mean that no file changed, came, or went.
fn tree(dir: &Path) -> std::io::Result<Vec<(PathBuf, Option<Vec<u8>>)>> {
    let mut entries = Vec::new();
    let mut folders = vec![dir.to_path_buf()];
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder)? {
            let path = entry?.path();
            let kind = std::fs::symlink_metadata(&path)?.file_type();
            let content = if kind.is_symlink() {
                Some(
                    std::fs::read_link(&path)?
                        .into_os_string()
                        .into_encoded_bytes(),
                )
            } else if kind.is_dir() {
                folders.push(path.clone());
                None
            } else {
                Some(std::fs::read(&path)?)
            };
            entries.push((path, content));
        }
    }
    entries.sort();
    Ok(entries)
}

/// Runs `certify ARGS` in a fresh `certify_folder` after `prepare` changed it, once with
/// `silicon` and once with `silicon-check` alone. Each command must refuse as a usage error
/// that names an input file, and it must leave each file and each directory as it was.
fn certify_refuses(name: &str, prepare: fn(&Path) -> std::io::Result<()>, args: &[&str]) -> Test {
    certify_stops(name, prepare, args, "an input file")
}

/// Moves the file `from` of the map `c/counter.deps` to `to`, in the folder and in the map.
fn move_in_map(dir: &Path, from: &str, to: &str) -> std::io::Result<()> {
    std::fs::rename(dir.join("c").join(from), dir.join("c").join(to))?;
    let map = std::fs::read_to_string(dir.join("c/counter.deps"))?;
    std::fs::write(dir.join("c/counter.deps"), map.replace(from, to))
}

/// The checker removes `OUT.lean/` with all its content, so no input can be in it (#700): not
/// the root file, and not the map with its files.
#[test]
fn certify_refuses_an_input_inside_the_lean_directory() -> Test {
    certify_refuses(
        "lean-root",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::rename(dir.join("counter.si"), dir.join("x.lean/counter.si"))
        },
        &["x.lean/counter.si", "--deps", "c/counter.deps", "x"],
    )?;
    certify_refuses(
        "lean-map",
        |dir| std::fs::rename(dir.join("c"), dir.join("y.lean")),
        &["counter.si", "--deps", "y.lean/counter.deps", "y"],
    )?;
    // `OUT.lean` is a symbolic link to the directory of the Lean files.
    certify_refuses(
        "lean-link",
        |dir| std::os::unix::fs::symlink("c/demo", dir.join("z.lean")),
        &["counter.si", "--deps", "c/counter.deps", "z"],
    )
}

/// `OUT.lean` must not be an input file either: here it is a Lean file of the map.
#[test]
fn certify_refuses_an_input_at_the_lean_directory() -> Test {
    certify_refuses(
        "lean-file",
        |_| Ok(()),
        &[
            "counter.si",
            "--deps",
            "c/counter.deps",
            "c/demo/Demo/Status",
        ],
    )
}

/// Both commands delete an earlier `OUT.cert`, so it must not be an input (#700): not the root
/// file, not the map, and not a source file or a Lean file of the map. The same holds for
/// `OUT.cert.tmp`, and for another spelling of the path.
#[test]
fn certify_refuses_an_input_at_the_certificate() -> Test {
    certify_refuses(
        "cert-root",
        |dir| std::fs::rename(dir.join("counter.si"), dir.join("x.cert")),
        &["x.cert", "--deps", "c/counter.deps", "x"],
    )?;
    certify_refuses(
        "cert-map",
        |dir| std::fs::rename(dir.join("c/counter.deps"), dir.join("c/m.cert")),
        &["counter.si", "--deps", "c/m.cert", "c/m"],
    )?;
    certify_refuses(
        "cert-package",
        |dir| move_in_map(dir, "demo/lib.si", "demo/lib.cert"),
        &["counter.si", "--deps", "c/counter.deps", "c/demo/lib"],
    )?;
    certify_refuses(
        "cert-lean",
        |dir| move_in_map(dir, "demo/Demo/Status.lean", "demo/Demo/Status.cert"),
        &[
            "counter.si",
            "--deps",
            "c/counter.deps",
            "c/demo/Demo/Status",
        ],
    )?;
    certify_refuses(
        "cert-temp",
        |dir| std::fs::rename(dir.join("counter.si"), dir.join("x.cert.tmp")),
        &["x.cert.tmp", "--deps", "c/counter.deps", "x"],
    )?;
    certify_refuses(
        "cert-spelling",
        |dir| {
            std::os::unix::fs::symlink(".", dir.join("link"))?;
            std::fs::rename(dir.join("counter.si"), dir.join("x.cert"))
        },
        &["x.cert", "--deps", "c/counter.deps", "link/new/../x"],
    )?;
    certify_refuses(
        "cert-link",
        |dir| std::os::unix::fs::symlink("counter.si", dir.join("x.cert")),
        &["counter.si", "--deps", "c/counter.deps", "x"],
    )
}

/// The rule reads the paths of the map before pass 0 checks a digest. Thus a package file with
/// a wrong digest at `OUT.cert` stays, and the run is a usage error and not `S023`.
#[test]
fn certify_refuses_an_input_at_the_certificate_before_the_digests() -> Test {
    certify_refuses(
        "cert-digest",
        |dir| {
            move_in_map(dir, "demo/lib.si", "demo/lib.cert")?;
            std::fs::write(dir.join("c/demo/lib.cert"), "// changed\n")
        },
        &["counter.si", "--deps", "c/counter.deps", "c/demo/lib"],
    )
}

/// A path that the command writes or removes must not be a directory above an input, and it
/// must not lie under an input.
#[test]
fn certify_refuses_a_path_above_or_under_an_input() -> Test {
    certify_refuses(
        "cert-above",
        |dir| {
            std::fs::create_dir(dir.join("x.cert"))?;
            std::fs::rename(dir.join("counter.si"), dir.join("x.cert/counter.si"))
        },
        &["x.cert/counter.si", "--deps", "c/counter.deps", "x"],
    )?;
    certify_refuses(
        "under",
        |_| Ok(()),
        &["counter.si", "--deps", "c/counter.deps", "counter.si/x"],
    )
}

/// A map that does not read names no file, so the rule still knows the root file and the map:
/// the root file at `OUT.cert` stays.
#[test]
fn certify_refuses_the_root_file_at_the_certificate_without_a_map() -> Test {
    certify_refuses(
        "cert-no-map",
        |dir| std::fs::rename(dir.join("counter.si"), dir.join("x.cert")),
        &["x.cert", "--deps", "c/missing.deps", "x"],
    )
}

/// `certify_refuses` for a usage error with the text `message`: both commands, exit code 2, and
/// each file and each directory as it was.
fn certify_stops(
    name: &str,
    prepare: fn(&Path) -> std::io::Result<()>,
    args: &[&str],
    message: &str,
) -> Test {
    for (tool, mut command) in [
        ("silicon", silicon_command()),
        ("silicon-check", Command::new(bins::silicon_check())),
    ] {
        let dir = certify_folder(&format!("{name}-{tool}"))?;
        prepare(&dir)?;
        let before = tree(&dir)?;
        command
            .current_dir(&dir)
            .arg("certify")
            .args(args)
            .args(["--top", "Counter(4)"]);
        let out = spawn(&mut command, "")?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            (text(&out).as_str(), out.status.code()),
            ("", Some(2)),
            "{name}, {tool}: {stderr}"
        );
        assert!(stderr.contains(message), "{name}, {tool}: {stderr}");
        assert!(tree(&dir)? == before, "{name}, {tool}: a file changed");
    }
    Ok(())
}

/// Replaces the text `from` of the map `c/counter.deps` with `to`.
fn edit_map(dir: &Path, from: &str, to: &str) -> std::io::Result<()> {
    let map = std::fs::read_to_string(dir.join("c/counter.deps"))?;
    assert!(map.contains(from), "the map has no `{from}`");
    std::fs::write(dir.join("c/counter.deps"), map.replace(from, to))
}

/// Cuts the map `c/counter.deps` in the middle, so it does not parse.
fn cut_map(dir: &Path) -> std::io::Result<()> {
    let map = std::fs::read(dir.join("c/counter.deps"))?;
    std::fs::write(dir.join("c/counter.deps"), &map[..map.len() / 2])
}

const PACKAGE_AT_CERT: [&str; 4] = ["counter.si", "--deps", "c/counter.deps", "c/demo/lib"];

/// The paths of the map come from its syntax alone. Thus a map that fails a later check of
/// pass 0 still protects the package file at `OUT.cert`: here a wrong version and an alias
/// that the root table has twice. The run is a usage error and not `S023`.
#[test]
fn certify_refuses_a_file_of_a_map_that_fails_its_checks() -> Test {
    certify_refuses(
        "fault-version",
        |dir| {
            move_in_map(dir, "demo/lib.si", "demo/lib.cert")?;
            edit_map(dir, "\"1.0.0\"", "\"1.0\"")
        },
        &PACKAGE_AT_CERT,
    )?;
    certify_refuses(
        "fault-alias",
        |dir| {
            move_in_map(dir, "demo/lib.si", "demo/lib.cert")?;
            edit_map(dir, "(aliases (demo 0))", "(aliases (demo 0) (demo 0))")
        },
        &PACKAGE_AT_CERT,
    )
}

/// A map that does not parse lists no file. Then the rule of the certificate holds: the
/// command removes no file at `OUT.cert` that is not a certificate. Here the map has a digest
/// that is not hexadecimal, or it stops in the middle, and a package file or a Lean file of the
/// map is at `OUT.cert`.
#[test]
fn certify_keeps_a_file_of_a_map_that_does_not_parse() -> Test {
    let message = "is not a certificate";
    certify_stops(
        "fault-digest",
        |dir| {
            move_in_map(dir, "demo/lib.si", "demo/lib.cert")?;
            edit_map(dir, " 11cb44b0", " zzcb44b0")
        },
        &PACKAGE_AT_CERT,
        message,
    )?;
    certify_stops(
        "fault-cut",
        |dir| {
            move_in_map(dir, "demo/lib.si", "demo/lib.cert")?;
            cut_map(dir)
        },
        &PACKAGE_AT_CERT,
        message,
    )?;
    certify_stops(
        "fault-cut-lean",
        |dir| {
            move_in_map(dir, "demo/Demo/Status.lean", "demo/Demo/Status.cert")?;
            cut_map(dir)
        },
        &[
            "counter.si",
            "--deps",
            "c/counter.deps",
            "c/demo/Demo/Status",
        ],
        message,
    )
}

/// A file at `OUT.cert` or at `OUT.cert.tmp` that is no certificate is not a file of the
/// command, also when it is no input. The command keeps it and stops.
#[test]
fn certify_keeps_a_file_at_the_certificate_that_is_no_certificate() -> Test {
    let args = ["counter.si", "--deps", "c/counter.deps", "x"];
    let message = "is not a certificate";
    certify_stops(
        "foreign-cert",
        |dir| std::fs::write(dir.join("x.cert"), "notes\n"),
        &args,
        message,
    )?;
    certify_stops(
        "foreign-empty",
        |dir| std::fs::write(dir.join("x.cert"), ""),
        &args,
        message,
    )?;
    certify_stops(
        "foreign-temp",
        |dir| std::fs::write(dir.join("x.cert.tmp"), "(certificate x\n"),
        &args,
        message,
    )
}

/// An earlier certificate goes before the source error, in both commands: a file with the
/// header of a certificate of each format version, and an empty `OUT.cert.tmp` of a stopped
/// write of the checker.
#[test]
fn certify_removes_an_earlier_certificate_of_each_version() -> Test {
    let src = "module M() domains() {\n  output q: Bool;\n  q := missing;\n}\n";
    for (tool, command) in [
        ("silicon", silicon_command as fn() -> Command),
        ("silicon-check", || Command::new(bins::silicon_check())),
    ] {
        for version in ["0", "1", "27"] {
            let (dir, path) = build_folder(&format!("certify-version-{tool}-{version}"), src)?;
            std::fs::write(dir.join("x.cert"), format!("(certificate {version}\n"))?;
            std::fs::write(dir.join("x.cert.tmp"), "")?;
            let mut command = command();
            command
                .arg("certify")
                .arg(&path)
                .args(["--top", "M()"])
                .arg(dir.join("x"));
            let out = spawn(&mut command, "")?;
            assert!(text(&out).starts_with("error[S003]: "), "{tool}");
            assert_eq!(out.status.code(), Some(1), "{tool}");
            assert!(!dir.join("x.cert").exists(), "{tool}, {version}");
            assert!(
                tool == "silicon" || !dir.join("x.cert.tmp").exists(),
                "{tool}"
            );
        }
    }
    Ok(())
}

const CERTIFY_X: [&str; 4] = ["counter.si", "--deps", "c/counter.deps", "x"];

/// The marker of `OUT.lean/` (contracts spec, section 9): the name of the file and its bytes.
const MARKER: (&str, &str) = ("silicon-certify.marker", "silicon-certify 1\n");

/// A directory `OUT.lean` of the user stays byte-equal (#704): the checker cleared it with all
/// its content. A directory with content and no marker is not a directory of the command. The
/// same holds for the directory of a checker before the marker, which the user removes one
/// time.
#[test]
fn certify_keeps_a_user_directory_at_the_lean_directory() -> Test {
    let message = "has content and no marker `silicon-certify.marker`";
    certify_stops(
        "folder-user",
        |dir| {
            std::fs::create_dir_all(dir.join("x.lean/notes"))?;
            std::fs::write(dir.join("x.lean/notes/plan.txt"), "keep\n")?;
            // The run must stop before it removes an earlier certificate.
            std::fs::write(dir.join("x.cert"), "(certificate 1\n")
        },
        &CERTIFY_X,
        message,
    )?;
    certify_stops(
        "folder-before-marker",
        |dir| {
            std::fs::create_dir_all(dir.join("x.lean/SiliconActual"))?;
            std::fs::write(dir.join("x.lean/SiliconActual/Counter$4.lean"), "")
        },
        &CERTIFY_X,
        message,
    )
}

/// Only a regular file with the bytes of a marker shows a directory of the command. A marker
/// with text after the LF, a partial marker, a marker without a version, a marker that is a
/// symbolic link to such a file, and a marker that is a directory show nothing. An empty marker
/// next to another entry is no rest of a stopped write.
#[test]
fn certify_keeps_a_directory_with_a_wrong_marker() -> Test {
    let message = "has content and no marker";
    certify_stops(
        "marker-text",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::write(
                dir.join("x.lean").join(MARKER.0),
                "silicon-certify 1\nmore\n",
            )
        },
        &CERTIFY_X,
        message,
    )?;
    certify_stops(
        "marker-partial",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::write(dir.join("x.lean").join(MARKER.0), "silicon-certify 1")
        },
        &CERTIFY_X,
        message,
    )?;
    certify_stops(
        "marker-no-version",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::write(dir.join("x.lean").join(MARKER.0), "silicon-certify \n")
        },
        &CERTIFY_X,
        message,
    )?;
    certify_stops(
        "marker-other",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::write(dir.join("x.lean").join(MARKER.0), "silicon-certify 1x\n")
        },
        &CERTIFY_X,
        message,
    )?;
    certify_stops(
        "marker-link",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::write(dir.join("real"), MARKER.1)?;
            std::os::unix::fs::symlink("../real", dir.join("x.lean").join(MARKER.0))
        },
        &CERTIFY_X,
        message,
    )?;
    certify_stops(
        "marker-folder",
        |dir| std::fs::create_dir_all(dir.join("x.lean").join(MARKER.0)),
        &CERTIFY_X,
        message,
    )?;
    certify_stops(
        "marker-empty-and-file",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::write(dir.join("x.lean").join(MARKER.0), "")?;
            std::fs::write(dir.join("x.lean/plan.txt"), "keep\n")
        },
        &CERTIFY_X,
        message,
    )
}

/// An `OUT.lean` that is a symbolic link is never a directory of the command, also a link to a
/// directory with the marker. A file at `OUT.lean` is none either. Each one stays.
#[test]
fn certify_keeps_a_link_or_a_file_at_the_lean_directory() -> Test {
    let link = "is a symbolic link";
    certify_stops(
        "link-marker",
        |dir| {
            std::fs::create_dir(dir.join("real"))?;
            std::fs::write(dir.join("real").join(MARKER.0), MARKER.1)?;
            std::fs::write(dir.join("real/plan.txt"), "keep\n")?;
            std::os::unix::fs::symlink("real", dir.join("x.lean"))
        },
        &CERTIFY_X,
        link,
    )?;
    certify_stops(
        "link-folder",
        |dir| {
            std::fs::create_dir(dir.join("real"))?;
            std::fs::write(dir.join("real/plan.txt"), "keep\n")?;
            std::os::unix::fs::symlink("real", dir.join("x.lean"))
        },
        &CERTIFY_X,
        link,
    )?;
    certify_stops(
        "link-empty",
        |dir| {
            std::fs::create_dir(dir.join("real"))?;
            std::os::unix::fs::symlink("real", dir.join("x.lean"))
        },
        &CERTIFY_X,
        link,
    )?;
    certify_stops(
        "link-file",
        |dir| {
            std::fs::write(dir.join("real"), "keep\n")?;
            std::os::unix::fs::symlink("real", dir.join("x.lean"))
        },
        &CERTIFY_X,
        link,
    )?;
    certify_stops(
        "file",
        |dir| std::fs::write(dir.join("x.lean"), "keep\n"),
        &CERTIFY_X,
        "is not a directory",
    )
}

/// A link at `OUT.lean` without a file behind it does not resolve, so the rule of the input
/// files stops the run first.
#[test]
fn certify_keeps_a_dangling_link_at_the_lean_directory() -> Test {
    certify_stops(
        "link-dangling",
        |dir| std::os::unix::fs::symlink("none", dir.join("x.lean")),
        &CERTIFY_X,
        "cannot resolve the path",
    )
}

/// Runs `certify` with the prefix `x` in a fresh `certify_folder` after `prepare` changed it,
/// once with `silicon` and once with `silicon-check` alone. Each run must print `ok`. Then
/// `x.lean/` must hold the marker, and no entry of `gone`, and the file `kept/file` must stay.
/// Returns the folders, so a test can run again in them.
fn certify_clears(
    name: &str,
    prepare: fn(&Path) -> std::io::Result<()>,
    gone: &[&str],
) -> Result<Vec<PathBuf>, Box<dyn std::error::Error>> {
    let mut folders = Vec::new();
    for tool in ["silicon", "silicon-check"] {
        let dir = certify_folder(&format!("{name}-{tool}"))?;
        std::fs::create_dir(dir.join("kept"))?;
        std::fs::write(dir.join("kept/file"), "keep\n")?;
        prepare(&dir)?;
        certify_again(tool, &dir, gone)?;
        folders.push(dir);
    }
    Ok(folders)
}

/// One run of `certify_clears` with `tool` in the folder `dir`.
fn certify_again(tool: &str, dir: &Path, gone: &[&str]) -> Test {
    let mut command = match tool {
        "silicon" => silicon_command(),
        _ => Command::new(bins::silicon_check()),
    };
    command
        .current_dir(dir)
        .arg("certify")
        .args(CERTIFY_X)
        .args(["--top", "Counter(4)"]);
    let out = spawn(&mut command, "")?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        (text(&out).as_str(), out.status.code()),
        ("ok\n", Some(0)),
        "{tool}: {stderr}"
    );
    let folder = dir.join("x.lean");
    assert_eq!(std::fs::read_to_string(folder.join(MARKER.0))?, MARKER.1);
    for entry in gone {
        assert!(
            std::fs::symlink_metadata(folder.join(entry)).is_err(),
            "{tool}: {entry} stays"
        );
    }
    assert_eq!(std::fs::read_to_string(dir.join("kept/file"))?, "keep\n");
    assert!(dir.join("x.cert").is_file(), "{tool}");
    Ok(())
}

/// A run uses a directory `OUT.lean` that holds no entry, and it writes the marker there.
#[test]
fn certify_uses_an_empty_lean_directory() -> Test {
    certify_clears(
        "folder-empty",
        |dir| std::fs::create_dir(dir.join("x.lean")),
        &[],
    )?;
    Ok(())
}

/// A run that stops after the write of the marker leaves a directory with only the marker, and
/// a run that stops during that write leaves an empty marker. The next run clears both.
#[test]
fn certify_clears_the_directory_of_a_stopped_run() -> Test {
    certify_clears(
        "folder-stopped",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::write(dir.join("x.lean").join(MARKER.0), MARKER.1)
        },
        &[],
    )?;
    certify_clears(
        "folder-stopped-write",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::write(dir.join("x.lean").join(MARKER.0), "")
        },
        &[],
    )?;
    Ok(())
}

/// A second run with the same `OUT` needs no manual step: the first run wrote the marker, so
/// the second run clears the directory. Each entry that the build does not write goes. A
/// symbolic link goes as a link, at the top and in a directory, and the file behind it stays.
#[test]
fn certify_clears_the_directory_of_an_earlier_run() -> Test {
    let folders = certify_clears("folder-again", |_| Ok(()), &[])?;
    for (tool, dir) in ["silicon", "silicon-check"].iter().zip(folders) {
        let folder = dir.join("x.lean");
        std::fs::create_dir(folder.join("old"))?;
        std::fs::write(folder.join("old/file"), "old\n")?;
        std::fs::write(folder.join("old.txt"), "old\n")?;
        std::os::unix::fs::symlink("../../kept", folder.join("old/link"))?;
        std::os::unix::fs::symlink("../kept", folder.join("link"))?;
        std::os::unix::fs::symlink("../kept/file", folder.join("file-link"))?;
        certify_again(tool, &dir, &["old", "old.txt", "link", "file-link"])?;
    }
    Ok(())
}

/// A marker of each format version counts, as for the certificate: a run clears the directory
/// of a checker of another version, and it writes its own marker.
#[test]
fn certify_clears_a_directory_with_a_marker_of_another_version() -> Test {
    certify_clears(
        "marker-version-2",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::write(dir.join("x.lean/old.txt"), "old\n")?;
            std::fs::write(dir.join("x.lean").join(MARKER.0), "silicon-certify 2\n")
        },
        &["old.txt"],
    )?;
    certify_clears(
        "marker-version-27",
        |dir| {
            std::fs::create_dir(dir.join("x.lean"))?;
            std::fs::write(dir.join("x.lean/old.txt"), "old\n")?;
            std::fs::write(dir.join("x.lean").join(MARKER.0), "silicon-certify 27\n")
        },
        &["old.txt"],
    )?;
    Ok(())
}

/// A directory of an earlier run that the checker cannot clear is a usage error. The message
/// names the path that stays, and it says what the user can do.
#[test]
fn certify_names_the_path_that_it_cannot_clear() -> Test {
    use std::os::unix::fs::PermissionsExt;
    for (tool, mut command) in [
        ("silicon", silicon_command()),
        ("silicon-check", Command::new(bins::silicon_check())),
    ] {
        let dir = certify_folder(&format!("folder-locked-{tool}"))?;
        let locked = dir.join("x.lean/locked");
        std::fs::create_dir_all(&locked)?;
        std::fs::write(dir.join("x.lean").join(MARKER.0), MARKER.1)?;
        std::fs::write(locked.join("file"), "old\n")?;
        std::fs::set_permissions(&locked, std::fs::Permissions::from_mode(0o555))?;
        command
            .current_dir(&dir)
            .arg("certify")
            .args(CERTIFY_X)
            .args(["--top", "Counter(4)"]);
        let out = spawn(&mut command, "");
        // The next run of the test must be able to remove the folder.
        std::fs::set_permissions(&locked, std::fs::Permissions::from_mode(0o755))?;
        let out = out?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{tool}: {stderr}");
        assert!(
            stderr.contains("cannot clear the directory") && stderr.contains("locked"),
            "{tool}: {stderr}"
        );
        assert!(stderr.contains("remove the directory by hand"), "{tool}");
        assert_eq!(std::fs::read_to_string(locked.join("file"))?, "old\n");
    }
    Ok(())
}
