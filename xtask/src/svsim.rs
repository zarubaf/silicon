// SPDX-License-Identifier: Apache-2.0
//! `cargo xtask svsim`: the simulation of the emitted Verilog. For
//! each file with `STEP` lines of the suites `run`, `book`, and `lib`, `silicon
//! build` writes the design, and Verilator simulates the emitted files alone
//! under a testbench with the vectors of the file. The outputs must equal
//! the expected outputs of the vectors, which the two interpreters check in
//! the suites.
//!
//! Then Yosys reads the same emitted files, and Verilator simulates the
//! reading of Yosys under the same testbench (#697). Thus each design shows
//! that Yosys accepts its text, and that the two readers give the vectors the
//! same outputs.
//!
//! Verilator has two states and starts each variable at 0 with `--x-initial
//! 0`. This is the all-zero start state of the interpreters (core IR spec,
//! section 6.4.3), so each output of each step compares.

mod bench;
mod yosys;

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context, Result, anyhow, bail};
use core_ir::check::check;
use core_ir::text::parse;
use core_ir::typed::{Callee, Design, Module};
use testkit::Marker;

use crate::repo::Repo;
use crate::{corpus, paths, silicon};

/// The kinds of design that the corpus must hold (#679). A run without a
/// design of a kind fails, so a kind cannot leave the corpus unseen.
const KINDS: [&str; 6] = [
    "a memory",
    "two memory configurations",
    "a memory in a child",
    "a hierarchy",
    "two domains",
    "a port family",
];

/// A design that fails for a known defect: its file, the issue, and a text
/// of its failure.
type Known = (&'static str, &'static str, &'static str);

/// The designs that fail for a known defect. Such a design must fail with
/// the text of its entry. A design that passes or fails in another way fails
/// the run, and so does an entry whose file is not a design of the corpus.
/// Thus the list can only shrink.
const KNOWN: [Known; 0] = [];

/// The files of `known` that are not in `designs`, the designs of the run.
fn stale(known: &[Known], designs: &[PathBuf]) -> Vec<&'static str> {
    let files = known.iter().map(|(file, _, _)| *file);
    files
        .filter(|file| !designs.iter().any(|d| d == Path::new(file)))
        .collect()
}

/// What one design that passed adds to the summary.
struct Passed {
    steps: usize,
    /// Whether the design is of each kind of [`KINDS`].
    kinds: [bool; KINDS.len()],
}

/// Whether `design` is of each kind of [`KINDS`]. `models` is the text of
/// its models file, which has one module for each memory configuration.
fn kinds(design: &Design, models: &str) -> [bool; KINDS.len()] {
    let top = design.top().index();
    let has_memory = |(_, m): (usize, &Module)| !m.mems().is_empty();
    let modules = || design.modules().iter().enumerate();
    let top_module = design.modules().get(top);
    [
        modules().any(has_memory),
        models.lines().filter(|l| l.starts_with("module ")).count() >= 2,
        modules().filter(|(k, _)| *k != top).any(has_memory),
        top_module.is_some_and(|m| {
            m.insts()
                .iter()
                .any(|i| matches!(i.callee, Callee::Module(_)))
        }),
        top_module.is_some_and(|m| m.clocks().len() >= 2),
        top_module.is_some_and(|m| {
            let mut ports = m.inputs().iter().chain(m.outputs());
            ports.any(|p| bench::in_family(&p.name))
        }),
    ]
}

/// The time limit in seconds of a build or a run of a simulation (#817).
pub(crate) const LIMIT: u64 = 600;

/// The error of a process at its time limit.
pub(crate) const TIME_LIMIT: &str = "the process reaches its time limit";

/// The command `program` under `timeout` with the limit `seconds`. `timeout`
/// makes a new process group for itself and the one run, and at the limit it
/// stops only that group, and 5 s later it kills it.
pub(crate) fn limited(program: impl AsRef<OsStr>, seconds: u64) -> Command {
    let mut command = Command::new("timeout");
    command.args(["-k", "5", &seconds.to_string()]).arg(program);
    command
}

/// Runs `command` and returns its standard output. The exit codes 124 and
/// 137 of `timeout` give the error [`TIME_LIMIT`].
pub(crate) fn output(command: &mut Command) -> Result<String> {
    let shown = command.get_program().to_string_lossy().into_owned();
    let out = command
        .output()
        .with_context(|| format!("cannot run `{shown}`"))?;
    if shown == "timeout" && matches!(out.status.code(), Some(124 | 137)) {
        bail!(TIME_LIMIT);
    }
    if !out.status.success() {
        bail!(
            "`{shown}` failed ({}):\n{}{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// The object files of the Verilator runtime in the build directory
/// `objects` of a design. They do not depend on the design.
pub(crate) fn runtime(objects: &Path) -> Vec<PathBuf> {
    let Ok(entries) = std::fs::read_dir(objects) else {
        return Vec::new();
    };
    entries
        .filter_map(|entry| Some(entry.ok()?.path()))
        .filter(|path| {
            let name = path.file_name().unwrap_or_default().to_string_lossy();
            name.starts_with("verilated") && name.ends_with(".o")
        })
        .collect()
}

/// Builds the simulation of the files `sources` with Verilator in the
/// directory `objects`, and runs it. Returns its output.
fn verilate(sources: &[PathBuf], objects: &Path, runtime: &[PathBuf]) -> Result<String> {
    // Each warning is an error. A warning of the class `PINMISSING` or of a class
    // `WIDTH*` shows a port that differs from the core port.
    let flags = ["--x-initial", "0", "--x-assign", "0", "--prefix", "Vsvsim"];
    let sim = build(sources, objects, runtime, bench::NAME, &flags)?;
    output(&mut limited(sim, LIMIT))
}

/// Builds the simulation `sim` of the files `sources` with the top module
/// `top` and the options `flags` of Verilator in the directory `objects`, and
/// returns its path. A copy of each object of `runtime` goes to `objects`,
/// and `make` does not build it again. The compile of the runtime is most of
/// the cost of a small design.
pub(crate) fn build(
    sources: &[PathBuf],
    objects: &Path,
    runtime: &[PathBuf],
    top: &str,
    flags: &[&str],
) -> Result<PathBuf> {
    std::fs::create_dir_all(objects)?;
    let mut kept = Vec::new();
    for object in runtime {
        let name = object.file_name().context("an object has no name")?;
        std::fs::copy(object, objects.join(name))?;
        kept.push(format!("-o {}", name.to_string_lossy()));
    }
    let mut build = limited("verilator", LIMIT);
    build
        .args(["--binary", "--timing", "-j", "1", "-CFLAGS", "-O0"])
        .args(flags)
        .args(["-o", "sim", "--top-module", top, "--Mdir"])
        .arg(objects)
        .args(sources);
    if !kept.is_empty() {
        build.arg("-MAKEFLAGS").arg(kept.join(" "));
    }
    output(&mut build)?;
    Ok(objects.join("sim"))
}

/// Builds the design of the file `name` with `silicon` in the directory
/// `dir` and simulates it against the `STEP` lines of the file.
fn simulate(
    silicon: &Path,
    root: &Path,
    name: &Path,
    dir: &Path,
    runtime: &[PathBuf],
) -> Result<Passed> {
    let file = root.join(name);
    let source = std::fs::read_to_string(&file)?;
    let top = testkit::top(&source).map_err(|e| anyhow!(e))?;
    let (stdin, stdout) = testkit::steps(&source, Marker::Si).map_err(|e| anyhow!(e))?;
    let deps = testkit::source::deps_flags(&file, &source).map_err(|e| anyhow!(e))?;
    std::fs::create_dir_all(dir)?;
    let prefix = dir.join("design");
    // The suites compare the elaboration with Lean. This check starts after it.
    output(
        limited(silicon, LIMIT)
            .arg("build")
            .arg(&file)
            .args(["--top", &top, "--no-validate", "--out"])
            .arg(&prefix)
            .args(&deps),
    )?;
    let sil = std::fs::read_to_string(prefix.with_extension("sil"))?;
    let design = parse(&sil)
        .and_then(|ast| check(&ast))
        .map_err(|e| anyhow!("the core design of `build`: {e}"))?;
    let top = design
        .modules()
        .get(design.top().index())
        .context("the core design of `build` has no top")?;
    let steps = bench::steps(top, &stdin, &stdout)?;
    let bench = dir.join("bench.sv");
    std::fs::write(&bench, bench::testbench(top, &steps))?;
    // A design without a memory has no models file.
    let models = prefix.with_extension("models.sv");
    let mut emitted = vec![prefix.with_extension("sv")];
    emitted.extend(models.exists().then(|| models.clone()));
    let run = |mut sources: Vec<PathBuf>, objects: &str, runtime: &[PathBuf]| {
        sources.push(bench.clone());
        let simulated = verilate(&sources, &dir.join(objects), runtime)?;
        bench::compare(top, &steps, &stdin, &simulated)
    };
    run(emitted.clone(), "obj", runtime)?;
    let netlist = yosys::netlist(&emitted, top.name(), dir)?;
    // The objects of the first simulation hold the runtime, also for the first design.
    let own = self::runtime(&dir.join("obj"));
    run(netlist, "obj-yosys", &own).context("the reading of Yosys in Verilator")?;
    Ok(Passed {
        steps: steps.len(),
        kinds: kinds(
            &design,
            &std::fs::read_to_string(models).unwrap_or_default(),
        ),
    })
}

/// The files of the suites `run`, `book`, and `lib` with a `STEP` line, and the
/// number of the other `.si` files. A file without a `STEP` line expects an
/// error, has an extern without a definition, or is a package file.
fn designs(repo: &Repo) -> Result<(Vec<PathBuf>, usize)> {
    let mut with_steps = Vec::new();
    let mut others = 0;
    for dir in paths::vector_dirs() {
        for name in corpus::tracked(repo, &dir, "si") {
            let source = repo.read(&name)?;
            let (stdin, _) = testkit::steps(&source, Marker::Si)
                .map_err(|e| anyhow!("{}: {e}", name.display()))?;
            if stdin.is_empty() {
                others += 1;
            } else {
                with_steps.push(name);
            }
        }
    }
    Ok((with_steps, others))
}

/// Calls `work` on each item of `items` with its index, on each processor,
/// and returns the results in the order of the items.
pub(crate) fn each<T: Sync, R: Send>(
    items: &[T],
    work: impl Fn(usize, &T) -> R + Sync,
) -> Result<Vec<R>> {
    let next = AtomicUsize::new(0);
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let mut results = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let index = next.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(index) else {
                            return done;
                        };
                        done.push((index, work(index, item)));
                    }
                })
            })
            .collect();
        let mut results = Vec::new();
        for handle in handles {
            results.extend(handle.join().map_err(|_| anyhow!("a worker panicked"))?);
        }
        anyhow::Ok(results)
    })?;
    results.sort_by_key(|(index, _)| *index);
    Ok(results.into_iter().map(|(_, result)| result).collect())
}

/// Simulates each design and prints each failure, then the summary. Returns
/// whether each design passed or failed as [`KNOWN`] says, and the corpus
/// has a design of each kind of [`KINDS`].
pub fn run(repo: &Repo) -> Result<bool> {
    let Some(silicon) = silicon::build(&repo.root)? else {
        return Ok(false);
    };
    let (names, others) = designs(repo)?;
    let work = tempfile::tempdir().context("cannot make a temporary directory")?;
    let dir = |index: usize| work.path().join(index.to_string());
    let Some((first, rest)) = names.split_first() else {
        bail!("no file of the suites `run`, `book`, and `lib` has a `STEP` line");
    };
    // The first design compiles the runtime of Verilator for each later one.
    let mut results = vec![simulate(&silicon, &repo.root, first, &dir(0), &[])];
    let runtime = runtime(&dir(0).join("obj"));
    results.extend(each(rest, |index, name| {
        simulate(&silicon, &repo.root, name, &dir(index + 1), &runtime)
    })?);
    let mut steps = 0;
    let mut passed = 0;
    let mut known = 0;
    let mut counts = [0; KINDS.len()];
    for (name, result) in names.iter().zip(&results) {
        let name = name.to_string_lossy();
        let failure = result.as_ref().map_err(|e| format!("{e:#}"));
        let defect = KNOWN.iter().find(|(file, _, _)| *file == name);
        match (failure, defect) {
            (Ok(design), None) => {
                passed += 1;
                steps += design.steps;
                for (count, kind) in counts.iter_mut().zip(design.kinds) {
                    *count += usize::from(kind);
                }
            }
            (Err(e), Some((_, issue, text))) if e.contains(text) => {
                known += 1;
                println!("KNOWN {name} ({issue})");
            }
            (Ok(_), Some((_, issue, _))) => {
                println!(
                    "FAIL {name}\nthe design passes; remove its entry of {issue} from `KNOWN`"
                );
            }
            (Err(e), _) => println!("FAIL {name}\n{}", e.trim_end()),
        }
    }
    let with: Vec<String> = counts
        .iter()
        .zip(KINDS)
        .map(|(count, kind)| format!("{count} with {kind}"))
        .collect();
    println!(
        "svsim: {passed} of {} designs pass in Verilator, as emitted and as Yosys reads them ({steps} steps), and {known} fail for a known defect: {}; {others} files have no `STEP` line",
        names.len(),
        with.join(", ")
    );
    for (count, kind) in counts.iter().zip(KINDS) {
        if *count == 0 {
            println!("svsim: no design with {kind} passed");
        }
    }
    let stale = stale(&KNOWN, &names);
    for file in &stale {
        println!("svsim: {file} is in `KNOWN`, and it is not a design of the corpus");
    }
    Ok(passed + known == names.len() && counts.iter().all(|count| *count > 0) && stale.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_run_at_its_time_limit_ends_its_own_group_and_no_sibling() {
        // A sibling in the process group and the session of the test runner.
        let mut sibling = Command::new("sleep").arg("600").spawn().unwrap();
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("pid");
        let script = format!("sleep 600 & echo $! > {}; wait", file.display());
        let error = output(limited("sh", 1).args(["-c", &script])).unwrap_err();
        assert_eq!(error.to_string(), TIME_LIMIT);
        let pid = std::fs::read_to_string(&file).unwrap();
        let stat = format!("/proc/{}/stat", pid.trim());
        // A killed process stays a zombie until its new parent reaps it.
        let gone = (0..100).any(|_| {
            std::thread::sleep(std::time::Duration::from_millis(20));
            !std::fs::read_to_string(&stat).is_ok_and(|s| !s.contains(") Z "))
        });
        let alive = sibling.try_wait().unwrap().is_none();
        sibling.kill().unwrap();
        assert!(gone && alive);
    }

    #[test]
    fn a_known_file_that_is_no_design_is_stale() {
        let known = [("tests/source/run/a.si", "#1", "a text of the failure")];
        let other = [PathBuf::from("tests/source/run/other.si")];
        assert_eq!(stale(&known, &other), ["tests/source/run/a.si"]);
        assert!(stale(&known, &[PathBuf::from("tests/source/run/a.si")]).is_empty());
        assert!(stale(&KNOWN, &other).is_empty());
    }

    #[test]
    fn each_known_file_is_in_this_tree() {
        let repo = paths::this_repo();
        for (file, _, _) in KNOWN {
            assert!(repo.root.join(file).exists(), "{file}");
        }
    }
}
