// SPDX-License-Identifier: Apache-2.0
//! The tools of the check, run as processes: Yosys reads each side and
//! builds the miter, and `sby` runs an engine on it. Each warning of Yosys
//! is an error, as in `cargo xtask svsim`.

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail};

use super::miter::{FREE, Miter, SIDES, TOP};
use super::pattern::concatenations;
use super::rtlil;
use crate::lec::sv::escaped;

/// The tools that the check runs. The development shell has each of them.
/// The engine `abc pdr` uses the `yosys-abc` of Yosys.
const TOOLS: [(&str, &str); 3] = [
    ("yosys", "-V"),
    ("sby", "--version"),
    ("yices", "--version"),
];

/// The cycles of the bounded check of `smtbmc`, and the depth of its induction.
pub const DEPTH: usize = 5;

/// The limit of one engine run, in seconds.
const TIMEOUT: usize = 300;

/// Fails with a message that names the first tool that does not start.
pub fn require() -> Result<()> {
    for (tool, flag) in TOOLS {
        let help = "run `cargo xtask sec` in the development shell (`nix develop`)";
        let started = Command::new(tool).arg(flag).output();
        started.with_context(|| format!("cannot run `{tool}`: {help}"))?;
    }
    Ok(())
}

/// Runs Yosys with `commands` in the directory `dir`. The commands go to a
/// script file: a query for each register of a large side is longer than
/// the limit of one argument of a process.
fn yosys(dir: &Path, commands: &[String]) -> Result<()> {
    std::fs::write(dir.join("run.ys"), commands.join("\n") + "\n")?;
    let mut command = Command::new("yosys");
    command
        .args(["-q", "-e", ".", "-s", "run.ys"])
        .current_dir(dir);
    let out = command.output().context("cannot run `yosys`")?;
    let (stdout, stderr) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    if !out.status.success() {
        bail!("Yosys fails ({}):\n{stdout}{stderr}", out.status);
    }
    Ok(())
}

/// Reads the module `top` of the Verilog `file` as the side `side` (0 or 1)
/// into `dir`. Each constant table of `firtool` becomes a concatenation
/// ([`concatenations`]). Yosys reads the text with the macro `SYNTHESIS`,
/// makes each process a cell, and flattens the hierarchy. Returns the RTLIL
/// of the side.
///
/// Each memory becomes registers (`memory_map`): the word `i` of the memory
/// `m` is the register `m[i]`. It has a reset exactly when the reset writes
/// it, as each other register. A read decodes the address
/// with multiplexers, and a write sets each word whose index equals the
/// address. Thus a write outside the range sets no word. A read outside the
/// range has no driver. `check -assert` runs before the map, so each wire
/// with no driver after it comes from the map. `opt_clean` removes the
/// registers of the write ports of `proc`, which nothing reads after the map.
/// These registers have private names. Each register with a public name keeps
/// its cell (`keep`), also when nothing reads it, so a line of the map still
/// names it.
///
/// Each `x` constant and each wire with no driver then gets its own value
/// of `$anyseq` (`setundef -anyseq`), in each cycle and on each side. This
/// is the reading of an `x` of the design (section 4.5).
pub fn read_side(dir: &Path, file: &Path, top: &str, side: usize) -> Result<String> {
    let module = SIDES[side].0;
    let text = std::fs::read_to_string(file).with_context(|| format!("{}", file.display()))?;
    std::fs::write(dir.join(format!("{module}.sv")), concatenations(&text))?;
    // A name with `\` is a public name of Yosys, exactly as the text has it.
    // The second `hierarchy` removes each module that `flatten` made unused.
    let script = format!(
        "read_verilog -sv -DSYNTHESIS {module}.sv; hierarchy -check -top \\{top}; proc; \
         flatten; hierarchy -top \\{top}; check -assert; \
         setattr -set keep 1 w:\\* %ci1:+$dff[Q] t:$dff %i; memory_collect; memory_map; \
         opt_clean; setundef -undriven -anyseq; rename -top {module}; \
         write_rtlil {module}.il"
    );
    yosys(dir, &[script]).with_context(|| format!("the module `{top}` of {}", file.display()))?;
    Ok(std::fs::read_to_string(dir.join(format!("{module}.il")))?)
}

/// The RTLIL of the side `side` that [`read_side`] wrote, with the input
/// `reset` at the bit `active`, after the constant propagation of Yosys. The
/// propagation keeps each `x` (`-keepdc`), so a constant there is a constant
/// for each value of the state and of the other inputs. `-nounset` keeps the
/// connections that read the input. Each register cell is kept: with the
/// reset active, a register that only other registers read has no reader,
/// and `opt_clean` would remove it and its reset with it. The attribute
/// changes no value, so the probe still finds a reset only where the `D`
/// input of the register is a constant.
pub fn reset_probe(dir: &Path, side: usize, reset: &str, active: bool) -> Result<String> {
    let module = SIDES[side].0;
    let script = format!(
        "read_rtlil {module}.il; setattr -set keep 1 t:$dff; \
         connect -nounset -set \\{reset} 1'{}; opt_expr -keepdc -fine; opt_clean; \
         write_rtlil {module}.reset.il",
        u8::from(active)
    );
    yosys(dir, &[script]).context("the reset probe")?;
    Ok(std::fs::read_to_string(
        dir.join(format!("{module}.reset.il")),
    )?)
}

/// The limit of one SAT query of Yosys, in seconds.
const SAT_TIMEOUT: usize = 60;

/// Asks Yosys for each register of `starts` of the side `side` that
/// [`read_side`] wrote: does a proof show that the reset does not set it?
/// Two copies `a` and `b` of the side share each input other than the
/// reset, which is active in `a` and not in `b`. `sat -seq 2` gives both
/// copies one free state in step 1, so step 2 holds the two next values of
/// cycle 0. A register has a proof when the two next values are equal for
/// each state and each input. `controls` names the clock and the reset, and
/// whether the reset acts on 0; `inputs` are the other inputs, and
/// `registers` each register of the side. A model, a time-out, and no answer
/// give no proof.
pub fn reset_sets(
    dir: &Path,
    side: usize,
    controls: (&str, &str, bool),
    inputs: &[(&str, usize)],
    registers: &[&str],
    starts: &[&str],
) -> Result<Vec<bool>> {
    let module = SIDES[side].0;
    let (clock, reset, low) = controls;
    let mut text = format!("module sec_probe(input {}", escaped(clock));
    for (name, width) in inputs {
        let _ = write!(text, ", input [{}:0] {}", width - 1, escaped(name));
    }
    text.push_str(
        ");
",
    );
    for (copy, active) in [("a", true), ("b", false)] {
        let level = u8::from(active != low);
        let mut pins = vec![format!(".{}({})", escaped(clock), escaped(clock))];
        pins.push(format!(".{}(1'b{level})", escaped(reset)));
        pins.extend(
            inputs
                .iter()
                .map(|(n, _)| format!(".{}({})", escaped(n), escaped(n))),
        );
        let _ = writeln!(text, "  {module} {copy} ({});", pins.join(", "));
    }
    text.push_str("endmodule\n");
    std::fs::write(dir.join(format!("{module}.probe.sv")), text)?;
    let both = |option: &str, names: &[&str]| {
        names.iter().fold(String::new(), |mut text, r| {
            let _ = write!(text, " {option} \\a.{r} \\b.{r}");
            text
        })
    };
    let same = both("-set-at 1", registers);
    let query = |name: &str, proves: &[&str]| {
        let proves = both("-prove", proves);
        format!(
            "tee -q -o {module}.{name}.log sat -seq 2{same} -prove-skip 1{proves} \
             -timeout {SAT_TIMEOUT}"
        )
    };
    let proved = |name: &str| {
        let log = std::fs::read_to_string(dir.join(format!("{module}.{name}.log")));
        log.map(|log| log.contains("SAT proof finished - no model found: SUCCESS!"))
    };
    let read = format!(
        "read_rtlil {module}.il; read_verilog -sv {module}.probe.sv; \
         hierarchy -top sec_probe; proc; flatten"
    );
    // One query for all registers first: it is the usual case, and it is one
    // run of the solver.
    let all = format!("{read}; {}", query("all", starts));
    yosys(dir, &[all]).context("the reset query of the start relation")?;
    if proved("all")? {
        return Ok(vec![true; starts.len()]);
    }
    let mut each = read;
    for (index, start) in starts.iter().enumerate() {
        let _ = write!(each, "; {}", query(&format!("start{index}"), &[start]));
    }
    yosys(dir, &[each]).context("the reset query of the start relation")?;
    let mut found = Vec::new();
    for index in 0..starts.len() {
        found.push(proved(&format!("start{index}"))?);
    }
    Ok(found)
}

/// Builds the flat netlist `miter.il` of `miter` in `dir`, from the two
/// sides that [`read_side`] wrote there. The map [`FREE`] then gives each
/// `x` of a cell a free value. One iteration of `techmap` maps each such
/// cell once, so the cell inside its map stays.
///
/// `prep` runs once on the netlist after the cut, and each run of [`sby`]
/// reads its result. Thus the cover and each engine share one `prep`, and
/// the time limit of an engine run does not count it. On a large miter
/// `prep` takes minutes.
pub fn build(dir: &Path, miter: &Miter) -> Result<()> {
    std::fs::write(dir.join("miter.sv"), &miter.verilog)?;
    std::fs::write(dir.join("free.v"), FREE)?;
    let script = format!(
        "read_rtlil {}.il; read_rtlil {}.il; read_verilog -sv -formal miter.sv; \
         hierarchy -check -top {TOP}; proc; flatten; hierarchy -top {TOP}; \
         techmap -max_iter 1 -map free.v; write_rtlil flat.il",
        SIDES[0].0, SIDES[1].0
    );
    yosys(dir, &[script]).context("the miter")?;
    let flat = std::fs::read_to_string(dir.join("flat.il"))?;
    std::fs::write(dir.join("cut.il"), rtlil::cut(&flat, &miter.cuts)?)?;
    let prep = format!("read_rtlil cut.il; prep -top {TOP}; write_rtlil miter.il");
    yosys(dir, &[prep]).context("`prep` of the miter")?;
    Ok(())
}

/// The result of one run of `sby`. `Unknown` is no result, or the time limit.
#[derive(Debug, PartialEq, Eq)]
pub enum Status {
    Pass,
    Fail,
    Unknown,
}

/// Reads the log of `sby`: the status, and each failed assertion and each
/// reached cover of a trace from the start, by label and cycle.
fn parse_log(log: &str) -> Result<(Status, Vec<(String, usize)>)> {
    let done = log
        .lines()
        .rev()
        .find_map(|l| l.split_once("DONE (")?.1.split_once(','));
    let status = match done {
        Some(("PASS", _)) => Status::Pass,
        Some(("FAIL", _)) => Status::Fail,
        Some(("UNKNOWN" | "TIMEOUT", _)) => Status::Unknown,
        _ => bail!("`sby` gives no result:\n{log}"),
    };
    let prefix = format!("{TOP}.");
    let mut events = Vec::new();
    for line in log.lines().filter(|l| l.contains(" summary: ")) {
        let words: Vec<&str> = line.split_whitespace().collect();
        let label = words.iter().find_map(|w| w.strip_prefix(&prefix));
        // The trace of a failed induction step has no cycle: it does not start at cycle 0.
        if let (Some(label), [.., "step", step]) = (label, words.as_slice()) {
            events.push((label.to_owned(), step.parse()?));
        }
    }
    Ok((status, events))
}

/// Fails the script of `sby` when a cell that can make an `x` has no module
/// of the map [`FREE`] around it. `prep` runs after the map ([`build`]), so
/// this checks that no pass of `prep` makes such a cell. The cells inside the map carry
/// the attribute `sec_free`.
const UNMODELED: &str = "select -assert-none t:$shiftx t:$div t:$mod t:$pmux t:$divfloor \
     t:$modfloor t:$pow %u %u %u %u %u %u a:sec_free %d";

/// Runs the engine `engine` of `sby` in the mode `mode` (`prove` or `cover`)
/// on `miter.il` of `dir`, after `prep` ([`build`]). `name` names the files
/// of the run.
pub fn sby(
    dir: &Path,
    name: &str,
    mode: &str,
    engine: &str,
) -> Result<(Status, Vec<(String, usize)>)> {
    let config = format!(
        "[options]\nmode {mode}\ndepth {DEPTH}\ntimeout {TIMEOUT}\n[engines]\n{engine}\n\
         [script]\nread_rtlil miter.il\nhierarchy -top {TOP}\n{UNMODELED}\ncheck -assert\n\
         [files]\nmiter.il\n"
    );
    std::fs::write(dir.join(format!("{name}.sby")), config)?;
    let mut command = Command::new("sby");
    command
        .args(["-f", &format!("{name}.sby")])
        .current_dir(dir);
    let out = command.output().context("cannot run `sby`")?;
    let log = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    parse_log(&log).with_context(|| format!("`{engine}` in the mode `{mode}`"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(lines: &[&str]) -> Result<(Status, Vec<(String, usize)>)> {
        let lines: Vec<String> = lines
            .iter()
            .map(|l| format!("SBY 0:00:00 [p] {l}\n"))
            .collect();
        parse_log(&lines.concat())
    }

    #[test]
    fn the_check_after_prep_names_each_cell_of_the_map() {
        for kind in rtlil::FREE {
            assert!(UNMODELED.contains(&format!("t:{kind} ")), "{kind}");
        }
    }

    #[test]
    fn a_counterexample_from_the_start_gives_its_assertions_and_the_cycle() {
        let run = parse(&[
            "summary: counterexample trace [basecase]: p/engine_0/trace.vcd",
            "summary:   failed assertion sec_miter.out_0 at miter.sv:17.7-17.33 step 2",
            "summary: counterexample trace [induction]: p/engine_0/trace_induct.vcd",
            "summary:   failed assertion sec_miter.inv_1 at miter.sv:19.7-19.44",
            "DONE (FAIL, rc=2)",
        ]);
        assert_eq!(run.unwrap(), (Status::Fail, vec![("out_0".to_owned(), 2)]));
    }

    #[test]
    fn a_failed_induction_step_alone_is_no_result() {
        let run = parse(&[
            "summary: engine_0 (smtbmc yices) returned pass for basecase",
            "summary: engine_0 (smtbmc yices) returned FAIL for induction",
            "summary:   failed assertion sec_miter.out_0 at miter.sv:17.7-17.33",
            "DONE (UNKNOWN, rc=4)",
        ]);
        assert_eq!(run.unwrap(), (Status::Unknown, Vec::new()));
        assert_eq!(parse(&["DONE (TIMEOUT, rc=8)"]).unwrap().0, Status::Unknown);
    }

    #[test]
    fn a_cover_gives_its_cycle_and_an_error_of_the_tool_is_an_error() {
        let cover =
            "summary:   reached cover statement sec_miter.reach at miter.sv:22.5-22.33 step 2";
        let run = parse(&[cover, "DONE (PASS, rc=0)"]);
        assert_eq!(run.unwrap(), (Status::Pass, vec![("reach".to_owned(), 2)]));
        assert!(parse(&["DONE (ERROR, rc=16)"]).is_err());
        assert!(parse(&["Traceback"]).is_err());
    }
}
