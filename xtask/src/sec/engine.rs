// SPDX-License-Identifier: Apache-2.0
//! The tools of the check, run as processes: Yosys reads each side and
//! builds the miter, and `sby` runs an engine on it. Each warning of Yosys
//! is an error, as in `cargo xtask svsim`.

use std::fmt::Write as _;
use std::os::unix::process::CommandExt as _;
use std::path::Path;
use std::process::{Command, Output, Stdio};

use anyhow::{Context, Result, bail};

use super::child::{self, Kept};
use super::miter::{FREE, Miter, SIDES, TOP};
use super::pattern::concatenations;
use super::rtlil;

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
/// script file, so their length has no limit of a process argument.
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

/// The selection of each register cell of [`rtlil::REGISTERS`] that drives
/// a wire of the selection before it.
const KEEP: &str = "%ci1:+$dff[Q]:+$adff[Q]:+$adffe[Q] t:$dff t:$adff t:$adffe %u %u %i";

/// Reads the module `top` of the Verilog `file` as the side `side` (0 or 1)
/// into `dir`, with a stand-in for each instance of `paths`. Each constant
/// table of `firtool` becomes a concatenation ([`concatenations`]). Yosys
/// reads the text with the macro `SYNTHESIS` and makes each process a cell.
/// It writes this hierarchy, and a second run reads it and flattens it. The
/// marks of the stand-ins go to a copy, so the file of the hierarchy stays as
/// Yosys wrote it.
/// Returns the RTLIL of the side and the module of each stand-in, or the
/// fault of a path that names no instance.
///
/// The module of a stand-in keeps its hierarchy ([`child::keep`]), so
/// `flatten` does not put it into the side. `flatten` puts each level below
/// it into it, and `opt_clean` removes its cells that nothing reads.
/// `expose -evert` then removes each instance of a stand-in: each input pin
/// becomes an output of the side `<path>.<pin>`, and each output pin an
/// input. The other instances of such a module then go into the side. Thus
/// a memory of a stand-in never becomes registers.
///
/// Each other memory becomes registers (`memory_map`): the word `i` of the
/// memory `m` is the register `m[i]`. It has a reset exactly when the reset
/// writes it, as each other register. A read decodes the address
/// with multiplexers, and a write sets each word whose index equals the
/// address. Thus a write outside the range sets no word. A read outside the
/// range has no driver. `check -assert` runs before the map, so each wire
/// with no driver after it comes from the map. `opt_clean` removes the
/// registers of the write ports of `proc`, which nothing reads after the map.
/// These registers have private names. Each register with a public name,
/// also each word of a memory, keeps its cell (`keep`), also when nothing
/// reads it. Thus a line of the map still names it, and no later pass of
/// Yosys merges it or replaces it with a constant.
///
/// Each `x` constant and each wire with no driver then gets its own value
/// of `$anyseq` (`setundef -anyseq`), in each cycle and on each side. This
/// is the reading of an `x` of the design (section 4.5).
pub fn read_side(
    dir: &Path,
    file: &Path,
    top: &str,
    side: usize,
    paths: &[&str],
) -> Result<Result<(String, Vec<Kept>), String>> {
    let module = SIDES[side].0;
    let text = std::fs::read_to_string(file).with_context(|| format!("{}", file.display()))?;
    std::fs::write(dir.join(format!("{module}.sv")), concatenations(&text))?;
    let context = || format!("the module `{top}` of {}", file.display());
    // A name with `\` is a public name of Yosys, exactly as the text has it.
    let hierarchy = format!(
        "read_verilog -sv -DSYNTHESIS {module}.sv; hierarchy -check -top \\{top}; proc; \
         write_rtlil {module}.hier.il"
    );
    yosys(dir, &[hierarchy]).with_context(context)?;
    let hier = std::fs::read_to_string(dir.join(format!("{module}.hier.il")))?;
    let (hier, kinds) = match child::keep(&hier, top, paths) {
        Ok(kept) => kept,
        Err(fault) => return Ok(Err(fault)),
    };
    std::fs::write(dir.join(format!("{module}.marked.il")), hier)?;
    // The second `hierarchy` removes each module that `flatten` made unused.
    let mut script = format!(
        "read_rtlil {module}.marked.il; flatten; hierarchy -top \\{top}; rename -top {module}; \
         check -assert"
    );
    if !paths.is_empty() {
        let instances: Vec<String> = paths.iter().map(|p| format!("{module}/{p}")).collect();
        let _ = write!(
            script,
            "; opt_clean A:keep_hierarchy; write_rtlil {module}.kept.il; expose -evert {}; \
             setattr -mod -unset keep_hierarchy A:keep_hierarchy; flatten; hierarchy -top {module}",
            instances.join(" ")
        );
    }
    let _ = write!(
        script,
        "; memory_collect; memory_map; setattr -set keep 1 w:\\* {KEEP}; \
         opt_clean; setundef -undriven -anyseq; write_rtlil {module}.il"
    );
    yosys(dir, &[script]).with_context(context)?;
    let mut kept = Vec::new();
    if !paths.is_empty() {
        let text = std::fs::read_to_string(dir.join(format!("{module}.kept.il")))?;
        for kind in &kinds {
            kept.push(child::kept(&text, kind)?);
        }
    }
    let plain = std::fs::read_to_string(dir.join(format!("{module}.il")))?;
    Ok(Ok((plain, kept)))
}

/// The top `top` of the side `side` (0 or 1), which [`read_side`] read in
/// `dir`, as a stand-in reads the module of a child: after `proc`, with
/// each level below it flattened into it, and after `opt_clean`. The text
/// of an instance of the same module in a parent is then the same text.
pub fn top_kept(dir: &Path, side: usize, top: &str) -> Result<Kept> {
    let module = SIDES[side].0;
    let hier = std::fs::read_to_string(dir.join(format!("{module}.hier.il")))?;
    let kind = format!("\\{top}");
    let marked = child::mark(&hier, std::slice::from_ref(&kind));
    std::fs::write(dir.join(format!("{module}.top.il")), marked)?;
    let script = format!(
        "read_rtlil {module}.top.il; flatten; hierarchy -top {kind}; \
         opt_clean A:keep_hierarchy; write_rtlil {module}.top.kept.il"
    );
    yosys(dir, &[script]).context("the top of a proof")?;
    let text = std::fs::read_to_string(dir.join(format!("{module}.top.kept.il")))?;
    child::kept(&text, &kind)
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
/// reached cover of a trace from the start, by label and cycle. `sby` gives
/// no step for an event of step 0. An event of a failed induction step has
/// no step either, and its trace does not start at cycle 0, so it does not
/// count.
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
    let mut induction = false;
    for line in log.lines().filter(|l| l.contains(" summary: ")) {
        if line.contains(" counterexample trace") {
            induction = line.contains("[induction]");
        } else if line.contains(" returned ") {
            induction = line.ends_with(" for induction");
        }
        let words: Vec<&str> = line.split_whitespace().collect();
        let Some(label) = words.iter().find_map(|w| w.strip_prefix(&prefix)) else {
            continue;
        };
        match words.as_slice() {
            [.., "step", step] => events.push((label.to_owned(), step.parse()?)),
            _ if !induction => events.push((label.to_owned(), 0)),
            _ => {}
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

/// Runs `command` in a process group of its own, waits for it, and then
/// kills each process of the group that is still alive. `sby` can return
/// while an engine process that it started still runs (#776), and no
/// process of a pair may outlive the pair. `sby` ends at its own time limit,
/// so this also covers a run that reaches the limit.
fn grouped(command: &mut Command) -> Result<Output> {
    let child = command
        .process_group(0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    // The leader of a new process group has the id of the group.
    let group = format!("-{}", child.id());
    let out = child.wait_with_output();
    // A group with no process left gives an error, which changes nothing.
    let _ = Command::new("kill").args(["-KILL", "--", &group]).output();
    Ok(out?)
}

/// Runs the engine `engine` of `sby` in the mode `mode` (`prove` or `cover`)
/// on `miter.il` of `dir`, after `prep` ([`build`]). `name` names the files
/// of the run. With `multiclock`, `sby` runs `clk2fflogic`: each step of the
/// engine gives each clock a free value, and a register takes its next value
/// of the step before in a step where its clock rises.
pub fn sby(
    dir: &Path,
    name: &str,
    mode: &str,
    engine: &str,
    multiclock: bool,
) -> Result<(Status, Vec<(String, usize)>)> {
    let clocks = if multiclock { "multiclock on\n" } else { "" };
    let config = format!(
        "[options]\nmode {mode}\ndepth {DEPTH}\ntimeout {TIMEOUT}\n{clocks}[engines]\n{engine}\n\
         [script]\nread_rtlil miter.il\nhierarchy -top {TOP}\n{UNMODELED}\ncheck -assert\n\
         [files]\nmiter.il\n"
    );
    std::fs::write(dir.join(format!("{name}.sby")), config)?;
    let mut command = Command::new("sby");
    command
        .args(["-f", &format!("{name}.sby")])
        .current_dir(dir);
    let out = grouped(&mut command).context("cannot run `sby`")?;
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
    fn no_process_of_a_run_outlives_the_run() {
        // The sleeper has its own output, so the run does not wait for it.
        let mut command = Command::new("sh");
        command.args(["-c", "sleep 600 >/dev/null 2>&1 & echo $!"]);
        let out = grouped(&mut command).unwrap();
        let sleeper = String::from_utf8(out.stdout).unwrap();
        let stat = format!("/proc/{}/stat", sleeper.trim());
        // A killed process stays a zombie until its new parent reaps it.
        let gone = (0..100).any(|_| {
            let alive = std::fs::read_to_string(&stat).is_ok_and(|s| !s.contains(") Z "));
            if alive {
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
            !alive
        });
        assert!(gone, "the sleeper of the run is alive");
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
    fn an_event_of_step_0_has_no_step_in_the_log() {
        let run = parse(&[
            "summary: counterexample trace [basecase]: p/engine_0/trace.vcd",
            "summary:   failed assertion sec_miter.out_1 at miter.sv:17.5-17.39",
            "summary: counterexample trace [induction]: p/engine_0/trace_induct.vcd",
            "summary:   failed assertion sec_miter.out_0 at miter.sv:16.5-16.39",
            "DONE (FAIL, rc=2)",
        ]);
        assert_eq!(run.unwrap(), (Status::Fail, vec![("out_1".to_owned(), 0)]));
        // `abc pdr` names its trace with no kind.
        let run = parse(&[
            "summary: counterexample trace: p/engine_0/trace.vcd",
            "summary:   failed assertion sec_miter.out_0 at miter.sv:16.5-16.39",
            "DONE (FAIL, rc=2)",
        ]);
        assert_eq!(run.unwrap(), (Status::Fail, vec![("out_0".to_owned(), 0)]));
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
