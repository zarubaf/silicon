// SPDX-License-Identifier: Apache-2.0
//! The testbench of `cargo xtask svsim` for one design, and the compare of
//! its output with the source vectors of the design.
//!
//! Each step is one line of the vectors (front-end spec, section 11.2). The
//! testbench sets the inputs with each clock low and waits. It prints the
//! outputs, and then it raises the clocks of the event in one time step, so
//! simultaneous edges read the old state. Then it lowers them. A step with
//! an empty event raises no clock. The testbench declares each input as a
//! `bit`, so a clock and an input start at 0.
//!
//! The top module of the emitted file keeps the name of the core top, and
//! each of its ports keeps the name of its core port. The testbench connects
//! each port by that name. It takes each name in the Verilog from
//! `backend_circt::names::verilog`, the rule of the emitted text, so a core
//! name that is a Verilog keyword is an escaped identifier in both. An entry
//! of a vector has the source name of its core port (front-end spec, sections
//! 7.2 and 11.2), and [`leaf_name`] checks each entry against that rule.

use std::fmt::Write as _;

use anyhow::{Context, Result, anyhow, ensure};
use backend_circt::names::verilog;
use core_ir::typed::{Module, Port};
use core_ir::vectors::{event, input_tokens};
use num_bigint::BigUint;

/// The module name of the testbench. A core name never holds `$$`, so no
/// emitted module has this name.
pub const NAME: &str = "svsim$$tb";

/// The instance name of the design. No port of the top has this name, for
/// the same reason.
const DESIGN: &str = "svsim$$dut";

/// The first word of each line that the testbench prints.
const MARK: &str = "svsim";

/// The word after [`MARK`] on the last line. A hex value never equals it.
const DONE: &str = "done";

/// One line of the vectors, as the values of the core ports.
#[derive(Debug, PartialEq, Eq)]
pub struct Step {
    /// The value of each data input of the top, in port order.
    inputs: Vec<BigUint>,
    /// The edge bit of each clock of the top, in port order.
    edges: Vec<bool>,
    /// The expected value of each output of the top, in port order.
    expected: Vec<BigUint>,
}

/// The name of the core port `core` in a source vector. A user field after
/// the first one is a record field. The made field `<n>e` is an element,
/// `<n>f` is an entry of a port family, and `0k` only escapes a core keyword.
/// Each other made field, for example the reset `0rst`, stays as it is.
fn leaf_name(core: &str) -> String {
    let mut fields = core.split('$');
    let mut name = fields.next().unwrap_or_default().to_owned();
    for field in fields {
        let made = field.starts_with(|c: char| c.is_ascii_digit());
        let index = |kind: char| {
            field
                .strip_suffix(kind)
                .filter(|digits| made && digits.bytes().all(|b| b.is_ascii_digit()))
        };
        // A write to a `String` cannot fail.
        let _ = match (index('e'), index('f')) {
            _ if field == "0k" => Ok(()),
            (Some(element), _) => write!(name, ".{element}"),
            (_, Some(entry)) => write!(name, "[{entry}]"),
            _ if made => write!(name, "${field}"),
            _ => write!(name, ".{field}"),
        };
    }
    name
}

/// Whether the core port `core` has the made field of an entry of a port
/// family.
pub fn in_family(core: &str) -> bool {
    let entry = |field: &str| {
        field
            .strip_suffix('f')
            .is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()))
    };
    core.split('$').skip(1).any(entry)
}

/// The bits of the source value `token` in a port of `width` bits (front-end
/// spec, section 11.2). `true` and `false` are values of one bit. A decimal
/// number is at most `2^width - 1`. A number with `-` is a signed value in
/// two's complement, so its size is at most `2^(width - 1)`. The core port
/// has no sign and no `Bool`, so this is the strictest rule that the width
/// gives. The suites check each vector against its source type.
fn bits(token: &str, width: u32) -> Result<BigUint> {
    let modulus = BigUint::from(1u8) << width;
    let fits = |ok: bool| -> Result<()> {
        ensure!(ok, "`{token}` does not fit {width} bits");
        Ok(())
    };
    let digits = token.strip_prefix('-').unwrap_or(token);
    Ok(match token {
        "true" | "false" => {
            fits(width == 1)?;
            BigUint::from(u8::from(token == "true"))
        }
        _ => {
            ensure!(
                !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()),
                "`{token}` is not a value"
            );
            let size = BigUint::parse_bytes(digits.as_bytes(), 10)
                .with_context(|| format!("`{token}` is not a value"))?;
            if token.starts_with('-') {
                fits(size <= (&modulus >> 1u8))?;
                (&modulus - size) % &modulus
            } else {
                fits(size < modulus)?;
                size
            }
        }
    })
}

/// The value of each port of `ports` from the name and value tokens of one
/// field of a vector line. The entries follow the port order.
fn values(tokens: &[&str], ports: &[Port]) -> Result<Vec<BigUint>> {
    let (pairs, odd) = tokens.as_chunks::<2>();
    ensure!(
        odd.is_empty() && pairs.len() == ports.len(),
        "the vector has {} tokens for {} ports",
        tokens.len(),
        ports.len()
    );
    pairs
        .iter()
        .zip(ports)
        .map(|(&[name, value], port)| {
            ensure!(
                leaf_name(&port.name) == name,
                "the entry `{name}` is at the place of the core port `{}`",
                port.name
            );
            bits(value, port.width.get()).with_context(|| format!("the entry `{name}`"))
        })
        .collect()
}

/// The steps of the input lines `stdin` and the output lines `stdout` of a
/// `run` file, for the core top `top`.
pub fn steps(top: &Module, stdin: &str, stdout: &str) -> Result<Vec<Step>> {
    stdin
        .lines()
        .zip(stdout.lines())
        .map(|(input, output)| {
            let (tokens, edges) = input_tokens(input).map_err(|e| anyhow!("`{input}`: {e}"))?;
            let edges = event(edges.as_deref(), top).map_err(|e| anyhow!("`{input}`: {e}"))?;
            let outputs: Vec<&str> = output
                .strip_prefix("out=(")
                .and_then(|rest| rest.strip_suffix(')'))
                .with_context(|| format!("`{output}` is not `out=(...)`"))?
                .split_whitespace()
                .collect();
            Ok(Step {
                inputs: values(&tokens, top.inputs()).with_context(|| format!("`{input}`"))?,
                edges: edges.edges().to_vec(),
                expected: values(&outputs, top.outputs()).with_context(|| format!("`{output}`"))?,
            })
        })
        .collect()
}

/// The identifier of the core name `name` in the Verilog, with a space that
/// ends an escaped identifier.
fn identifier(name: &str) -> String {
    format!("{} ", verilog(name))
}

fn names(ports: &[Port]) -> impl Iterator<Item = String> {
    ports.iter().map(|p| identifier(&p.name))
}

/// The Verilog testbench that runs `steps` on the emitted module of
/// `top`.
pub fn testbench(top: &Module, steps: &[Step]) -> String {
    let clocks = || top.clocks().iter().map(|c| identifier(&c.name));
    let mut sv = format!("module {NAME};\n");
    // A write to a `String` cannot fail.
    for clock in clocks() {
        let _ = writeln!(sv, "  bit {clock};");
    }
    for (kind, ports) in [("bit", top.inputs()), ("wire", top.outputs())] {
        for port in ports {
            let name = identifier(&port.name);
            let _ = writeln!(sv, "  {kind} [{}:0] {name};", port.width.get() - 1);
        }
    }
    let connections: Vec<String> = clocks()
        .chain(names(top.inputs()))
        .chain(names(top.outputs()))
        .map(|name| format!(".{name}({name})"))
        .collect();
    let _ = writeln!(
        sv,
        "  {}{DESIGN} ({});",
        identifier(top.name()),
        connections.join(", ")
    );
    let mut sample = format!("$display(\"{MARK}{}\"", " %h".repeat(top.outputs().len()));
    for output in names(top.outputs()) {
        let _ = write!(sample, ", {output}");
    }
    sv.push_str("  initial begin\n");
    for step in steps {
        for (port, value) in top.inputs().iter().zip(&step.inputs) {
            let name = identifier(&port.name);
            let _ = writeln!(sv, "    {name}= {}'h{value:x};", port.width);
        }
        let _ = writeln!(sv, "    #1;\n    {sample});");
        for level in [1, 0] {
            for (clock, _) in clocks().zip(&step.edges).filter(|(_, edge)| **edge) {
                let _ = writeln!(sv, "    {clock}= 1'b{level};");
            }
            sv.push_str("    #1;\n");
        }
    }
    let _ = writeln!(
        sv,
        "    $display(\"{MARK} {DONE}\");\n    $finish;\n  end\nendmodule"
    );
    sv
}

/// Compares the output `stdout` of the simulation with the expected outputs
/// of `steps`. The lines `stdin` of the vectors name the step of a mismatch.
///
/// # Errors
/// Returns the first mismatch, or the fault of the output.
pub fn compare(top: &Module, steps: &[Step], stdin: &str, stdout: &str) -> Result<()> {
    let mut lines = stdout
        .lines()
        .filter_map(|line| line.strip_prefix(MARK))
        .map(str::trim);
    for ((number, step), input) in steps.iter().enumerate().zip(stdin.lines()) {
        let place = format!("step {} `{input}`", number + 1);
        let line = lines
            .next()
            .with_context(|| format!("{place}: the simulation printed no outputs"))?;
        let words: Vec<&str> = line.split_whitespace().collect();
        ensure!(
            words.len() == step.expected.len() && line != DONE,
            "{place}: the simulation printed `{line}`"
        );
        for ((word, expected), port) in words.iter().zip(&step.expected).zip(top.outputs()) {
            let simulated = BigUint::parse_bytes(word.as_bytes(), 16)
                .with_context(|| format!("{place}: `{word}` is not a hex value"))?;
            ensure!(
                simulated == *expected,
                "{place}: the output `{}` is {simulated} in the simulation, and the vector expects {expected} (both as unsigned bits)",
                leaf_name(&port.name)
            );
        }
    }
    ensure!(
        lines.next() == Some(DONE) && lines.next().is_none(),
        "the simulation did not end after the last step"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::check::check;
    use core_ir::text::parse;

    const TWO: &str = "(design Two
  (module Two
    (input a$0clk clock)
    (input a$0rst (bits 1))
    (input b$0clk clock)
    (input req$1f$0e (bits 8))
    (output q$tag (bits 4))
    (output add$0k (bits 1))
    (assign q$tag (const 4 3))
    (assign add$0k a$0rst)))
";

    fn top(text: &str) -> Module {
        let design = check(&parse(text).unwrap()).unwrap();
        design.modules()[design.top().index()].clone()
    }

    #[test]
    fn a_core_name_gives_the_name_of_its_vector_entry() {
        for (core, source) in [
            ("x", "x"),
            ("clock$0rst", "clock$0rst"),
            ("add$0k", "add"),
            ("pkt$hdr$0e", "pkt.hdr.0"),
            ("req$3f", "req[3]"),
            ("req$3f$a$12e", "req[3].a.12"),
            ("op$tag", "op.tag"),
            ("p$e", "p.e"),
        ] {
            assert_eq!(leaf_name(core), source);
        }
    }

    #[test]
    fn a_family_entry_has_its_made_field() {
        for (core, family) in [
            ("req$3f", true),
            ("req$3f$a", true),
            ("f", false),
            ("p$f", false),
            ("v$3e", false),
            ("clock$0rst", false),
        ] {
            assert_eq!(in_family(core), family, "{core}");
        }
    }

    #[test]
    fn a_source_value_gives_its_bits() {
        for (token, width, value) in [
            ("true", 1, 1u32),
            ("false", 1, 0),
            ("200", 8, 200),
            ("-1", 8, 255),
            ("-128", 8, 128),
            ("-0", 4, 0),
            ("-1", 1, 1),
        ] {
            assert_eq!(bits(token, width).unwrap(), BigUint::from(value));
        }
        for (token, width) in [
            ("256", 8),
            ("-257", 8),
            ("-129", 8),
            ("-256", 8),
            ("-2", 1),
            ("2", 1),
            ("true", 8),
            ("false", 2),
            ("yes", 1),
            ("+1", 4),
            ("1_0", 8),
            ("-", 4),
            ("", 4),
        ] {
            assert!(bits(token, width).is_err(), "{token}");
        }
        let wide = "340282366920938463463374607431768211455";
        assert_eq!(bits(wide, 128).unwrap(), (BigUint::from(1u8) << 128) - 1u8);
        assert!(bits(wide, 127).is_err());
    }

    #[test]
    fn a_step_maps_each_entry_to_its_core_port() {
        let top = top(TWO);
        let stdin = "in=(a$0rst true req[1].0 -2) ev=(b$0clk)\nin=(a$0rst false req[1].0 7)\n";
        let stdout = "out=(q.tag 3 add true)\nout=(q.tag 3 add false)\n";
        let steps = steps(&top, stdin, stdout).unwrap();
        let big = |values: &[u32]| values.iter().copied().map(BigUint::from).collect();
        assert_eq!(
            steps,
            [
                Step {
                    inputs: big(&[1, 254]),
                    edges: vec![false, true],
                    expected: big(&[3, 1]),
                },
                Step {
                    inputs: big(&[0, 7]),
                    edges: vec![true, true],
                    expected: big(&[3, 0]),
                },
            ]
        );
    }

    #[test]
    fn a_vector_with_another_name_or_count_is_an_error() {
        let top = top(TWO);
        let out = "out=(q.tag 3 add true)\n";
        for (stdin, stdout, message) in [
            (
                "in=(a$0rst true req[1] 0)\n",
                out,
                "the entry `req[1]` is at the place of the core port `req$1f$0e`",
            ),
            (
                "in=(a$0rst true)\n",
                out,
                "the vector has 2 tokens for 2 ports",
            ),
            (
                "in=(a$0rst true req[1].0 0)\n",
                "out=(q.tag 16 add true)\n",
                "`16` does not fit 4 bits",
            ),
            (
                "in=(a$0rst true req[1].0 0) ev=(c$0clk)\n",
                out,
                "the top module has no clock input `c$0clk`",
            ),
        ] {
            let error = format!("{:#}", steps(&top, stdin, stdout).unwrap_err());
            assert!(error.ends_with(message), "{error}");
        }
    }

    #[test]
    fn the_testbench_runs_each_step_on_the_core_names() {
        let top = top(TWO);
        let stdin = "in=(a$0rst true req[1].0 -2) ev=(b$0clk)\n";
        let steps = steps(&top, stdin, "out=(q.tag 3 add true)\n").unwrap();
        assert_eq!(
            testbench(&top, &steps),
            "module svsim$$tb;
  bit \\a$0clk ;
  bit \\b$0clk ;
  bit [0:0] \\a$0rst ;
  bit [7:0] \\req$1f$0e ;
  wire [3:0] \\q$tag ;
  wire [0:0] \\add$0k ;
  \\Two svsim$$dut (.\\a$0clk (\\a$0clk ), .\\b$0clk (\\b$0clk ), .\\a$0rst (\\a$0rst ), \
             .\\req$1f$0e (\\req$1f$0e ), .\\q$tag (\\q$tag ), .\\add$0k (\\add$0k ));
  initial begin
    \\a$0rst = 1'h1;
    \\req$1f$0e = 8'hfe;
    #1;
    $display(\"svsim %h %h\", \\q$tag , \\add$0k );
    \\b$0clk = 1'b1;
    #1;
    \\b$0clk = 1'b0;
    #1;
    $display(\"svsim done\");
    $finish;
  end
endmodule
"
        );
    }

    #[test]
    fn the_compare_passes_only_on_the_expected_outputs() {
        let top = top(TWO);
        let stdin = "in=(a$0rst true req[1].0 0)\nin=(a$0rst false req[1].0 0)\n";
        let stdout = "out=(q.tag 3 add true)\nout=(q.tag 3 add false)\n";
        let steps = steps(&top, stdin, stdout).unwrap();
        let run = |sim: &str| compare(&top, &steps, stdin, sim).map_err(|e| format!("{e:#}"));
        assert_eq!(
            run("- note\nsvsim 3 1\nsvsim 3 0\nsvsim done\n- end\n"),
            Ok(())
        );
        for (sim, message) in [
            (
                "svsim 3 1\nsvsim 3 1\nsvsim done\n",
                "step 2 `in=(a$0rst false req[1].0 0)`: the output `add` is 1 in the simulation, and the vector expects 0 (both as unsigned bits)",
            ),
            (
                "svsim 3 1\nsvsim done\n",
                "step 2 `in=(a$0rst false req[1].0 0)`: the simulation printed `done`",
            ),
            (
                "svsim 3 1\n",
                "step 2 `in=(a$0rst false req[1].0 0)`: the simulation printed no outputs",
            ),
            (
                "svsim 3 x\nsvsim 3 0\nsvsim done\n",
                "step 1 `in=(a$0rst true req[1].0 0)`: `x` is not a hex value",
            ),
            (
                "svsim 3 1\nsvsim 3 0\n",
                "the simulation did not end after the last step",
            ),
            (
                "svsim 3 1\nsvsim 3 0\nsvsim 3 0\nsvsim done\n",
                "the simulation did not end after the last step",
            ),
        ] {
            assert_eq!(run(sim), Err(message.to_owned()));
        }
    }
}
