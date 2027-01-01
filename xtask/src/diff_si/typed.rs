// SPDX-License-Identifier: Apache-2.0
//! The typed mode. A random typed program and its twin, which has no
//! comptime construct, go through both front ends. The oracles are the
//! front-end spec, section 11.4: `silicon-check validate` accepts the
//! elaboration of `silicon elab`; the probe `eval` gives the value of the
//! generator in both front ends; `cost` is equal in both; `observe` is equal
//! in both, and its record lines are those that the generator predicts; and
//! the program and its twin give equal outputs in `run` on the same input
//! lines. One program in two moves into a dependency: then all but `eval`
//! run on its workspace, and the records are those of the workspace. Each
//! program also gets an extern in its root file. Only `validate` checks that
//! workspace, with `cost` and the name map of both front ends, because the
//! interpreters reject an extern (`E014`). Both front ends print the binding
//! schema that the generator predicts. Each program also gets an attachment in
//! a third workspace. There both front ends print the predicted line of
//! `contract` and the predicted schema, they agree on `cost`, and `validate`
//! accepts the elaboration.

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};
use proptest::prelude::any;
use proptest::strategy::{Just, Strategy};
use srcgen::{BuildFault, LineError, Program, Twin, lines, twin, typed, typed_lists};
use testkit::source::{compare_observe, split_observed};

use super::{
    Mode, Tools, deps, observe_pair, repeat, reproducer, run_trace, stdin, validated,
    validated_with, verdict_of, write, write_workspace,
};
use crate::diff::{CYCLES, Trace, compare, difference, output};

/// A typed program, or the fault of its builder, its `in=` lines, and
/// whether it runs as a workspace with a dependency.
pub(super) type Case = (Result<Program, BuildFault>, Vec<String>, bool);

/// Random typed programs, each with `CYCLES` input lines for its top. A
/// builder fault gets no lines; its verdict is a tooling error. The draw of
/// the workspace comes last, so the seed `n` keeps its program and lines.
pub(super) fn cases() -> impl Strategy<Value = Case> {
    with_lines(typed())
}

/// The cases of `cases` from programs with many lists of patterns (ADR 0054).
pub(super) fn list_cases() -> impl Strategy<Value = Case> {
    with_lines(typed_lists())
}

fn with_lines(
    programs: impl Strategy<Value = Result<Program, BuildFault>>,
) -> impl Strategy<Value = Case> {
    programs.prop_flat_map(|program| {
        let lines = match &program {
            Ok(program) => lines(program.ports(), CYCLES).boxed(),
            Err(_) => Just(Vec::new()).boxed(),
        };
        (Just(program), lines, any::<bool>())
    })
}

/// Whether the top of `program` has two or more domains. Such a program
/// runs in one file only: the workspaces forward a top with one domain or
/// none (`doc/guide/testing.md`).
pub(super) fn has_domains(program: &Program) -> bool {
    program.ports().domains.len() > 1
}

/// Whether `case` runs as a workspace with a dependency.
pub(super) fn in_workspace(case: &Case) -> bool {
    matches!(case, (Ok(program), _, true) if !has_domains(program))
}

/// The number of input lines of `case` with an empty event, with the edge
/// of one domain, and with the edge of each domain, or `None` for a top with
/// one domain or none.
pub(super) fn events(case: &Case) -> Option<[u64; 3]> {
    let (Ok(program), lines, _) = case else {
        return None;
    };
    let n = program.ports().domains.len();
    let mut counts = [0; 3];
    for line in lines {
        // A line without the field has an edge in each domain.
        let edges = line.split_once(" ev=(").map_or(n, |(_, e)| {
            e.trim_end_matches(')').split_whitespace().count()
        });
        counts[usize::from(edges > 0) + usize::from(edges == n)] += 1;
    }
    (n > 1).then_some(counts)
}

/// The counts of the success line of the typed mode.
#[derive(Default)]
pub(super) struct Counts {
    workspaces: u64,
    root_frames: u64,
    /// The forms of `deps` and the domains of the externs (`extern_forms`).
    externs: [[u64; 3]; 2],
    domains: u64,
    /// The empty, single, and full events (`events`).
    events: [u64; 3],
    /// The programs with a list of patterns, and the lists (ADR 0054).
    listed: u64,
    lists: u64,
}

impl Counts {
    pub(super) fn add(&mut self, case: &Case) {
        self.workspaces += u64::from(in_workspace(case));
        if let Some(counts) = events(case) {
            self.domains += 1;
            self.events
                .iter_mut()
                .zip(counts)
                .for_each(|(e, c)| *e += c);
        }
        self.root_frames += u64::from(root_frame(case));
        if let (Ok(program), _, _) = case {
            let lists = program.pattern_lists() as u64;
            self.listed += u64::from(lists > 0);
            self.lists += lists;
        }
        if let Some((deps, domain)) = extern_forms(case) {
            self.externs[0][deps] += 1;
            self.externs[1][domain] += 1;
        }
    }

    pub(super) fn line(&self, count: u64, seed: u64, last: u64) -> String {
        let (e, v) = (self.externs, self.events);
        format!(
            "diff-si: {count} typed programs agree (seeds {seed} to {last}), each with its schema and an attachment, {} with a dependency, {} with a frame from the root into it, externs with deps (y (a)) {}, (y ()) {}, no entry {}, with a domain {}, with no domain in a clocked top {}, with no domain in a top with no clock {}, {} with two or more domains, with events empty {}, single {}, full {}, {} with lists of patterns ({} lists)",
            self.workspaces,
            self.root_frames,
            e[0][0],
            e[0][1],
            e[0][2],
            e[1][0],
            e[1][1],
            e[1][2],
            self.domains,
            v[0],
            v[1],
            v[2],
            self.listed,
            self.lists
        )
    }
}

/// The root file of `case` and the records that `observe` must print: the
/// workspace, or the program in one file.
fn source(dir: &Path, case: &Case) -> Result<(PathBuf, Vec<String>)> {
    let program = case.0.as_ref().map_err(|e| anyhow::Error::new(e.clone()))?;
    if in_workspace(case) {
        let workspace = program.workspace()?;
        Ok((
            write_workspace(dir, "ws.si", &workspace)?,
            workspace.records,
        ))
    } else {
        Ok((
            write(dir, "typed.si", &program.text())?,
            program.records().to_vec(),
        ))
    }
}

/// The forms of the extern of `case`: the form of the `deps` field in its
/// entry, and its domain. The `deps` form is 0 for the entry `(y (a))`, 1 for
/// `(y ())`, and 2 for no entry. The domain is 0 for the domain `clk`, 1 for no
/// domain in a top with a clock, and 2 for no domain in a top with no clock. A
/// builder fault has no extern.
pub(super) fn extern_forms(case: &Case) -> Option<(usize, usize)> {
    let (Ok(program), ..) = case else {
        return None;
    };
    if has_domains(program) {
        return None;
    }
    let mut files = program.extern_workspace().ok()?;
    let map = files.files.pop()?.1;
    let deps = if map.contains("(y (a))") {
        0
    } else {
        usize::from(!map.contains("(y ())")) + 1
    };
    let domain = if files.root.contains("domains(clk)") {
        0
    } else {
        1 + usize::from(!program.ports().clocked)
    };
    Some((deps, domain))
}

/// `None` if the extern workspace of `program` passes the checks that need no
/// interpreter. Both front ends print one `cost` and one name map, and the
/// Lean `validate` accepts the elaboration and the name map. A failure of the
/// check, also a failure of a tool, has the prefix `extern:`. The check writes
/// to its own directory, so it leaves the files of the plain workspace alone.
fn extern_verdict(tools: &Tools, dir: &Path, program: &Program) -> Result<Option<String>> {
    let verdict = verdict_of(extern_check(tools, &dir.join("extern"), program));
    Ok(verdict?.map(|message| format!("extern: {message}")))
}

fn extern_check(tools: &Tools, dir: &Path, program: &Program) -> Result<Option<String>> {
    let file = write_workspace(dir, "ext.si", &program.extern_workspace()?)?;
    let top = program.top();
    let mut names = String::new();
    for command in ["cost", "names"] {
        let traces = [
            command_trace("silicon", &tools.silicon, command, &file, &top)?,
            command_trace("lean", &tools.lean, command, &file, &top)?,
        ];
        if let Some((_, message)) = difference(&traces) {
            return Ok(Some(format!("{command}: {message}")));
        }
        if command == "names" {
            names = traces[0].lines.join("\n") + "\n";
        }
    }
    // `validate --names` also checks the design, so no plain `validate` runs.
    validated_with(tools, &file, &top, Some(&names))
}

/// `None` if both front ends print the text `want` of the generator for
/// `command` (`contract` or `schema`) on `file`, byte for byte. The text has
/// one LF at its end, and no CR.
fn printed(
    tools: &Tools,
    command: &str,
    file: &Path,
    top: &str,
    want: &str,
) -> Result<Option<String>> {
    let texts = [
        ("gen", want.to_owned()),
        (
            "silicon",
            command_output(&tools.silicon, command, file, top)?,
        ),
        ("lean", command_output(&tools.lean, command, file, top)?),
    ];
    Ok(same_bytes(&texts).map(|message| format!("{command}: {message}")))
}

/// `None` if the texts of the tools are equal, byte for byte. Else the first
/// line that differs. If no line differs, the texts differ only in their line
/// ends, and the message shows each text with its escapes.
fn same_bytes(texts: &[(&'static str, String)]) -> Option<String> {
    let (_, first) = texts.first()?;
    if texts.iter().all(|(_, text)| text == first) {
        return None;
    }
    let traces: Vec<Trace> = texts
        .iter()
        .map(|(tool, text)| Trace {
            tool,
            lines: text.lines().map(str::to_owned).collect(),
        })
        .collect();
    Some(difference(&traces).map_or_else(
        || {
            let shown: Vec<String> = texts
                .iter()
                .map(|(tool, text)| format!("{tool}: {text:?}"))
                .collect();
            format!(
                "the texts differ only in their line ends:\n{}",
                shown.join("\n")
            )
        },
        |(_, message)| message,
    ))
}

/// `None` if the workspace of `program` with an attachment passes its checks.
/// Both front ends print the line of `contract` and the schema that the
/// generator predicts, they print one `cost`, and the Lean `validate` accepts
/// the elaboration. A failure has the prefix `contract:`. The check writes to
/// its own directory.
fn contract_verdict(tools: &Tools, dir: &Path, program: &Program) -> Result<Option<String>> {
    let verdict = verdict_of(contract_check(tools, &dir.join("contract"), program));
    Ok(verdict?.map(|message| format!("contract: {message}")))
}

fn contract_check(tools: &Tools, dir: &Path, program: &Program) -> Result<Option<String>> {
    let workspace = program.contract_workspace()?;
    let file = write_workspace(dir, "con.si", &workspace)?;
    let top = program.top();
    for (command, want) in [
        ("contract", workspace.contract + "\n"),
        ("schema", program.schema()?),
    ] {
        if let Some(message) = printed(tools, command, &file, &top, &want)? {
            return Ok(Some(message));
        }
    }
    let traces = [
        command_trace("silicon", &tools.silicon, "cost", &file, &top)?,
        command_trace("lean", &tools.lean, "cost", &file, &top)?,
    ];
    if let Some((_, message)) = difference(&traces) {
        return Ok(Some(format!("cost: {message}")));
    }
    validated(tools, &file, &top)
}

/// Whether `case` runs as a workspace with a record of the package that has
/// a frame in the root: a frame without the file field (front-end spec 8.2).
pub(super) fn root_frame(case: &Case) -> bool {
    let (Ok(program), _, true) = case else {
        return false;
    };
    if has_domains(program) {
        return false;
    }
    let records = program.workspace().map(|w| w.records).unwrap_or_default();
    records.iter().any(|r| frame_in_root(r))
}

/// Whether the record line `record` is in a dependency and has a frame of a
/// call in the root.
fn frame_in_root(record: &str) -> bool {
    record.starts_with("(record (file ")
        && record.split("(call ").skip(1).any(|frame| {
            frame
                .split_once(' ')
                .is_some_and(|(_, at)| at.starts_with(|c: char| c.is_ascii_digit()))
        })
}

/// `None` if the front ends agree on `case` and the generator, else the
/// message of the disagreement or of a tool failure. A tooling error, and
/// a fault of the builder, is an `Err`.
pub(super) fn verdict(tools: &Tools, dir: &Path, case: &Case) -> Result<Option<String>> {
    verdict_of(try_verdict(tools, dir, case))
}

fn try_verdict(tools: &Tools, dir: &Path, case: &Case) -> Result<Option<String>> {
    let (program, input, _) = case;
    let program = program
        .as_ref()
        .map_err(|e| anyhow::Error::new(e.clone()))?;
    if !has_domains(program) {
        if let Some(message) = extern_verdict(tools, dir, program)? {
            return Ok(Some(message));
        }
        if let Some(message) = contract_verdict(tools, dir, program)? {
            return Ok(Some(message));
        }
    }
    // The probe names items of the file scope, so it runs on the one file.
    let one = write(dir, "one.si", &program.text())?;
    let (file, records) = source(dir, case)?;
    let top = program.top();
    if let Some(message) = validated(tools, &file, &top)? {
        return Ok(Some(message));
    }
    if let Some(message) = printed(tools, "schema", &file, &top, &program.schema()?)? {
        return Ok(Some(message));
    }
    let (expr, value) = program.probe();
    let traces = [
        Trace {
            tool: "gen",
            lines: vec![value],
        },
        eval_trace("silicon", &tools.silicon, &one, &expr)?,
        eval_trace("lean", &tools.lean, &one, &expr)?,
    ];
    if let Some((_, message)) = difference(&traces) {
        return Ok(Some(format!("eval `{expr}`: {message}")));
    }
    let traces = [
        command_trace("silicon", &tools.silicon, "cost", &file, &top)?,
        command_trace("lean", &tools.lean, "cost", &file, &top)?,
    ];
    if let Some((_, message)) = difference(&traces) {
        return Ok(Some(format!("cost: {message}")));
    }
    if let Some(message) = observed(tools, &file, &top, &records)? {
        return Ok(Some(format!("observe: {message}")));
    }
    let twin = twin(program);
    let names = twin.static_names();
    if !names.is_empty() {
        bail!(
            "the twin keeps the static names {names:?}, a fault of the builder:\n{}",
            twin.text
        );
    }
    let twin_file = write(dir, "twin.si", &twin.text)?;
    let program_stdin = stdin(input.iter().map(String::as_str));
    let twin_input = twin_lines(&twin, input)?;
    let twin_stdin = stdin(twin_input.iter().map(String::as_str));
    let mut traces = vec![
        run_trace("silicon", &tools.silicon, &file, &top, &program_stdin)?,
        run_trace("lean", &tools.lean, &file, &top, &program_stdin)?,
    ];
    for (tool, binary) in [("silicon twin", &tools.silicon), ("lean twin", &tools.lean)] {
        let trace = run_trace(tool, binary, &twin_file, &twin.top, &twin_stdin)?;
        match program_trace(&twin, &trace) {
            Ok(trace) => traces.push(trace),
            Err(error) => return Ok(Some(format!("run: {tool}: {error}"))),
        }
    }
    if let Some(message) = compare(&traces) {
        return Ok(Some(format!("run: {message}")));
    }
    Ok(validated(tools, &twin_file, &twin.top)?.map(|m| format!("twin: {m}")))
}

/// The input lines of the program for the twin: the names and the order of
/// the twin (front-end spec 11.4). The lines come from the ports of the
/// program, so a name that the twin lacks is a fault of the generator.
fn twin_lines(twin: &Twin, input: &[String]) -> Result<Vec<String>> {
    input
        .iter()
        .map(|line| twin.input_line(line))
        .collect::<std::result::Result<_, LineError>>()
        .context("the generator cannot map an input line to the twin")
}

/// The trace of a run of the twin with its output lines in the names and
/// the order of the program. A line that the twin ports do not explain is
/// an error: the generator predicted other outputs than the front end gave.
fn program_trace(twin: &Twin, trace: &Trace) -> std::result::Result<Trace, LineError> {
    let lines = trace
        .lines
        .iter()
        .map(|line| twin.output_line(line))
        .collect::<std::result::Result<_, _>>()?;
    Ok(Trace {
        tool: trace.tool,
        lines,
    })
}

/// `None` if both front ends print the same `observe` output for `file`, with
/// no error line, and its record lines are the lines `want` that the
/// generator predicts, byte for byte and in order.
fn observed(tools: &Tools, file: &Path, top: &str, want: &[String]) -> Result<Option<String>> {
    let (rust, lean) = observe_pair(tools, file, top)?;
    if let Err(message) = compare_observe(&rust, &lean, None) {
        return Ok(Some(message));
    }
    let seen = match split_observed(&rust) {
        Ok(seen) => seen,
        Err(message) => return Ok(Some(message)),
    };
    if let Some(line) = seen.error {
        return Ok(Some(format!(
            "an error line for an accepted program: {line}"
        )));
    }
    let Ok(text) = std::str::from_utf8(&seen.records) else {
        return Ok(Some("the records are not UTF-8".to_owned()));
    };
    let got: Vec<&str> = text.lines().collect();
    Ok((got != want).then(|| {
        format!("the records differ from the generator\nobserved:  {got:#?}\npredicted: {want:#?}")
    }))
}

/// The trace of `eval` for the expression `expr` in the file scope of `file`.
fn eval_trace(tool: &'static str, binary: &Path, file: &Path, expr: &str) -> Result<Trace> {
    let stdout = output(
        Command::new(binary)
            .arg("eval")
            .arg(file)
            .arg(expr)
            .args(deps(file)?),
        "",
    )?;
    Ok(Trace {
        tool,
        lines: stdout.lines().map(str::to_owned).collect(),
    })
}

/// The trace of `command` (`cost` or `names`) for the top selection `top` of
/// `file`. A nonzero exit is a tool failure.
fn command_trace(
    tool: &'static str,
    binary: &Path,
    command: &str,
    file: &Path,
    top: &str,
) -> Result<Trace> {
    let stdout = command_output(binary, command, file, top)?;
    Ok(Trace {
        tool,
        lines: stdout.lines().map(str::to_owned).collect(),
    })
}

/// The stdout of `command` for the top selection `top` of `file`. A nonzero
/// exit is a tool failure.
fn command_output(binary: &Path, command: &str, file: &Path, top: &str) -> Result<String> {
    output(
        Command::new(binary)
            .arg(command)
            .arg(file)
            .args(["--top", top])
            .args(deps(file)?),
        "",
    )
}

/// Prints the failure of seed `seed` in `mode`: the message, the reproducer
/// of the program, the twin, the probe, and the repeat command. The `STEP`
/// outputs come from `silicon-check run`, the reference elaborator. A
/// spawn or run error of it is an `Err`.
pub(super) fn report(
    tools: &Tools,
    dir: &Path,
    seed: u64,
    case: &Case,
    message: &str,
    mode: Mode,
) -> Result<()> {
    println!("FAIL seed {seed} ({}): {message}", mode.name());
    // A failure has a program: a builder fault is an error, not a failure.
    let (Ok(program), input, _) = case else {
        return Ok(());
    };
    let top = program.top();
    let (file, _) = source(dir, case)?;
    let source = std::fs::read_to_string(&file)
        .with_context(|| format!("cannot read {}", file.display()))?;
    if in_workspace(case) {
        for (path, text) in program.workspace()?.files {
            println!("// file {path}\n{text}");
        }
    }
    if message.starts_with("extern:") {
        let ext = program.extern_workspace()?;
        println!("// extern root\n{}", ext.root);
        for (path, text) in ext.files {
            println!("// extern file {path}\n{text}");
        }
    }
    if message.starts_with("contract:") {
        let attached = program.contract_workspace()?;
        println!("// contract root\n{}", attached.root);
        for (path, text) in attached.files {
            println!("// contract file {path}\n{text}");
        }
    }
    let trace = run_trace(
        "lean",
        &tools.lean,
        &file,
        &top,
        &stdin(input.iter().map(String::as_str)),
    )?;
    if trace.lines.len() != input.len() {
        bail!(
            "{} gave {} output lines for {} input lines",
            tools.lean.display(),
            trace.lines.len(),
            input.len()
        );
    }
    let steps: Vec<(String, String)> = input.iter().cloned().zip(trace.lines).collect();
    print!("{}", reproducer(&source, &top, &steps));
    let twin = twin(program);
    // A run error of the twin keeps the twin text and the repeat command.
    let (section, failed) = match twin_section(tools, dir, &twin, input) {
        Ok(section) => (section, None),
        Err(error) => (twin_unrun(&twin), Some(error)),
    };
    print!("{section}");
    let (expr, value) = program.probe();
    println!("// probe: eval `{expr}` gives `{value}` in the generator");
    println!("Run `{}` to repeat it.", repeat(mode, seed));
    failed.map_or(Ok(()), Err)
}

/// The twin section of a report: the twin with the `STEP` lines of its run.
fn twin_section(tools: &Tools, dir: &Path, twin: &Twin, input: &[String]) -> Result<String> {
    let twin_input = twin_lines(twin, input)?;
    let twin_file = write(dir, "report-twin.si", &twin.text)?;
    let twin_trace = run_trace(
        "lean twin",
        &tools.lean,
        &twin_file,
        &twin.top,
        &stdin(twin_input.iter().map(String::as_str)),
    )?;
    if twin_trace.lines.len() != twin_input.len() {
        bail!(
            "{} gave {} output lines for {} input lines of the twin",
            tools.lean.display(),
            twin_trace.lines.len(),
            twin_input.len()
        );
    }
    let twin_steps: Vec<(String, String)> = twin_input.into_iter().zip(twin_trace.lines).collect();
    Ok(format!(
        "// twin\n{}",
        reproducer(&twin.text, &twin.top, &twin_steps)
    ))
}

/// The twin section when its run failed: the twin with no `STEP` line.
fn twin_unrun(twin: &Twin) -> String {
    format!(
        "// twin (its run failed)\n{}",
        reproducer(&twin.text, &twin.top, &[])
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diff::runner;
    use proptest::strategy::ValueTree;

    fn case(seed: u64) -> Case {
        cases().new_tree(&mut runner(seed)).unwrap().current()
    }

    #[test]
    fn a_text_must_match_byte_for_byte() {
        let texts = |silicon: &str, lean: &str| {
            [
                ("gen", "(schema 1\n  (input))\n".to_owned()),
                ("silicon", silicon.to_owned()),
                ("lean", lean.to_owned()),
            ]
        };
        let good = "(schema 1\n  (input))\n";
        assert_eq!(same_bytes(&texts(good, good)), None);
        assert!(same_bytes(&texts(good, "(schema 1\n  (input))\n\n")).is_some());
        for bad in ["(schema 1\n  (input))", "(schema 1\r\n  (input))\r\n"] {
            let message = same_bytes(&texts(good, bad)).expect("a difference");
            assert!(message.contains(&format!("lean: {bad:?}")), "{message}");
            assert!(same_bytes(&texts(bad, good)).is_some());
        }
        let message = same_bytes(&texts(good, "(schema 2\n  (input))\n")).expect("a difference");
        assert!(!message.contains("line ends"), "{message}");
    }

    #[test]
    fn a_frame_in_the_root_has_no_file_field() {
        let file = "(file \"lib/lib.si\") ";
        let record =
            |frames: &str| format!("(record {file}4 5 M0 ({frames}) (string \"d0\") (int 1))");
        assert!(frame_in_root(&record("(call k0 7 14)")));
        let nested = format!("(call k1 7 14) (call k0 {file}3 9)");
        assert!(frame_in_root(&record(&nested)));
        assert!(!frame_in_root(&record(&format!("(call k0 {file}3 9)"))));
        assert!(!frame_in_root(&record("")));
        let root = "(record 4 5 M0 ((call k0 7 14)) (string \"d0\") (int 1))";
        assert!(!frame_in_root(root));
    }

    #[test]
    fn a_run_error_in_the_report_is_a_tooling_error() {
        let dir = tempfile::tempdir().unwrap();
        let missing = dir.path().join("no-such-tool");
        let tools = Tools {
            lean: missing.clone(),
            silicon: missing,
            texts: std::collections::BTreeSet::new(),
        };
        let error = report(&tools, dir.path(), 7, &case(7), "x", Mode::Typed).unwrap_err();
        assert!(format!("{error:#}").contains("no-such-tool"), "{error:#}");
    }

    #[test]
    fn a_failed_twin_run_keeps_the_twin_text() {
        let (program, _, _) = case(7);
        let twin = twin(&program.unwrap());
        let section = twin_unrun(&twin);
        assert!(section.contains(&twin.text), "{section}");
        assert!(
            section.contains(&format!("// TOP {}", twin.top)),
            "{section}"
        );
        assert!(!section.contains("// STEP"), "{section}");
    }

    #[test]
    fn typed_cases_are_deterministic() {
        let (program_a, lines_a, _) = case(7);
        let (program_b, lines_b, _) = case(7);
        assert_eq!(program_a.unwrap().text(), program_b.unwrap().text());
        assert_eq!(lines_a, lines_b);
        assert_eq!(lines_a.len(), CYCLES);
    }

    #[test]
    fn the_seeds_cover_each_deps_form_and_domain_of_the_extern() {
        let forms: Vec<_> = (1..=64)
            .filter_map(|seed| extern_forms(&case(seed)))
            .collect();
        for (n, name) in [(0, "deps"), (1, "domain")] {
            let seen: std::collections::BTreeSet<_> = forms.iter().map(|f| [f.0, f.1][n]).collect();
            assert_eq!(seen.len(), 3, "{name}: {forms:?}");
        }
    }

    #[test]
    fn typed_lines_follow_the_top() {
        for seed in 1..=20 {
            let (program, lines, _) = case(seed);
            let program = program.unwrap();
            let ports = program.ports();
            for line in &lines {
                let body = line.strip_prefix("in=(").and_then(|l| l.strip_suffix(')'));
                let body = body.unwrap_or_else(|| panic!("seed {seed}: {line}"));
                if has_domains(&program) {
                    let first = format!("{}$0rst ", ports.domains[0]);
                    assert!(
                        line.starts_with(&format!("in=({first}")),
                        "seed {seed}: {line}"
                    );
                    // The event field is optional: without it, each domain has an edge.
                    assert!(line.ends_with(')'), "seed {seed}: {line}");
                    continue;
                }
                let rest = if let Some(rest) = body.strip_prefix("clock$0rst ") {
                    assert!(ports.clocked, "seed {seed}: {line}");
                    rest.split_once(' ').map_or("", |(_, rest)| rest)
                } else {
                    assert!(!ports.clocked, "seed {seed}: {line}");
                    body
                };
                let words: Vec<&str> = rest.split_whitespace().collect();
                assert_eq!(words.len(), 2 * ports.inputs.len(), "seed {seed}: {line}");
            }
        }
    }
}
