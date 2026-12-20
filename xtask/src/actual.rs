// SPDX-License-Identifier: Apache-2.0
//! Builds the actual module of each design of the source corpus with the pinned Lean
//! (contracts spec, section 5.1). The kernel then checks `checkK design schema = true` of each
//! design by `decide +kernel`, and `checkK_sound` gives `accepts`. `checkK_sound` is one-way, so
//! this recipe is the test that `checkK` holds on each valid corpus design.
//!
//! Budget: the 133 KB module of `names_keywords` is the slowest, at about 30 s and 7 GB, within
//! the 16 GB of the CI job. Each other module builds in a few seconds. A module that takes more
//! than [`LIMIT`] fails, so a slow design shows.

use std::fs::File;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, anyhow, bail};

use crate::paths;
use crate::repo::Repo;
use crate::silicon;

/// The Lean module that each actual module imports.
const LIBRARY: &str = "Silicon.Contract.Actual.Proof.Kernel";

/// The proof `checked` of each actual module (contracts spec, section 5.1). The kernel checks
/// `checkK`, never `Core.check`, so a text without it is an error.
const CHECKED: &str = "theorem checked : Silicon.Contract.Actual.accepts design schema = true :=\n  \
                       Silicon.Contract.Actual.checkK_sound (by decide +kernel)\n";

/// The axioms that `checked` may use: those of the base policy (contracts spec, section 10).
const AXIOMS: &[&str] = &["Classical.choice", "Quot.sound", "propext"];

/// The longest build of one actual module. The slowest corpus module takes about 30 s.
const LIMIT: Duration = Duration::from_secs(60);

/// The answer of `silicon schema --lean` for one design.
#[derive(Debug, PartialEq)]
enum Module {
    /// The text of the actual module.
    Text(String),
    /// `C002`: the design reaches an extern, so it has no actual module.
    Extern,
}

/// Reads the answer of `silicon schema --lean`. Any error other than `C002` is an error of the
/// corpus. A text without the proof [`CHECKED`], or with `sorry` or `native_decide`, is an error
/// too, because the kernel must check the design itself.
fn module(success: bool, stdout: &str) -> Result<Module> {
    if !success {
        if stdout.starts_with("error[C002]") {
            return Ok(Module::Extern);
        }
        bail!("`schema --lean` failed:\n{stdout}");
    }
    for word in ["sorry", "native_decide"] {
        if stdout.contains(word) {
            bail!("the actual module holds `{word}`");
        }
    }
    if !stdout.contains(CHECKED) {
        bail!("the actual module does not prove `checked` by `checkK_sound`");
    }
    Ok(Module::Text(stdout.to_owned()))
}

/// The command that prints the axioms of `checked` of the actual module `text`, after its end.
fn print_axioms(text: &str) -> Result<String> {
    let space = text
        .lines()
        .find_map(|l| l.strip_prefix("namespace "))
        .context("the actual module has no namespace")?;
    Ok(format!("\n#print axioms {space}.checked\n"))
}

/// Checks the output of `#print axioms` in the build log `log`: `checked` uses only [`AXIOMS`].
fn axioms(log: &str) -> std::result::Result<(), String> {
    let marker = "depends on axioms: [";
    let Some(start) = log.find(marker).map(|i| i + marker.len()) else {
        return Err(format!("no axioms of `checked` in the build log:\n{log}"));
    };
    let list = &log[start..log[start..].find(']').map_or(log.len(), |e| start + e)];
    match list.split(", ").find(|a| !AXIOMS.contains(a)) {
        Some(a) => Err(format!("`checked` uses the axiom `{a}`")),
        None => Ok(()),
    }
}

/// Runs `silicon schema --lean` on the corpus file `name` (relative to the root).
fn generate(repo: &Repo, silicon: &Path, name: &Path) -> Result<Module> {
    let file = repo.root.join(name);
    let source = repo.read(name)?;
    let top = testkit::top(&source).map_err(|e| anyhow!("{e}"))?;
    let deps = testkit::source::deps_flags(&file, &source).map_err(|e| anyhow!("{e}"))?;
    let out = Command::new(silicon)
        .arg("schema")
        .arg("--lean")
        .arg(&file)
        .arg("--top")
        .arg(&top)
        .args(&deps)
        .output()
        .with_context(|| format!("cannot run {}", silicon.display()))?;
    module(out.status.success(), &String::from_utf8_lossy(&out.stdout))
}

/// Builds the Lean file `file` against the library within [`LIMIT`]. Returns the seconds of the
/// build, or the reason of the failure. `lake env` starts `lean` as its child, so the build runs
/// in its own process group, and a timeout stops the whole group: a `lean` left alive can hold
/// tens of GB.
fn build(repo: &Repo, file: &Path) -> Result<std::result::Result<f64, String>> {
    let log = file.with_extension("log");
    let out = File::create(&log).with_context(|| format!("cannot write {}", log.display()))?;
    let start = Instant::now();
    let mut child = Command::new("lake")
        .args(["-d", "lean", "env", "lean"])
        .arg(file)
        .current_dir(&repo.root)
        .stdout(Stdio::from(out.try_clone()?))
        .stderr(Stdio::from(out))
        .process_group(0)
        .spawn()
        .context("cannot run lake")?;
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if start.elapsed() > LIMIT {
            Command::new("kill")
                .args(["-KILL", "--", &format!("-{}", child.id())])
                .status()
                .context("cannot run kill")?;
            child.wait()?;
            return Ok(Err(format!(
                "the build takes more than {} s, the limit of one actual module",
                LIMIT.as_secs()
            )));
        }
        std::thread::sleep(Duration::from_millis(100));
    };
    let seconds = start.elapsed().as_secs_f64();
    let output = std::fs::read_to_string(&log).unwrap_or_default();
    Ok(if status.success() {
        axioms(&output).map(|()| seconds)
    } else {
        Err(output)
    })
}

/// Generates and builds the actual module of each design of the source corpus, and prints one
/// line for each with its size and build time. The summary line names the slowest module.
/// Returns whether each module built and at least one module ran.
pub fn run(repo: &Repo) -> Result<bool> {
    let Some(silicon) = silicon::build(&repo.root)? else {
        return Ok(false);
    };
    let library = Command::new("lake")
        .args(["-d", "lean", "build", LIBRARY])
        .current_dir(&repo.root)
        .status()
        .context("cannot run lake")?;
    if !library.success() {
        return Ok(false);
    }
    let dir = tempfile::tempdir().context("cannot make a temporary directory")?;
    let mut names: Vec<_> = repo
        .files
        .iter()
        .map(|f| f.path.clone())
        .filter(|p| {
            p.starts_with(paths::source_corpus_dir()) && p.extension() == Some("si".as_ref())
        })
        .collect();
    names.sort();
    let mut passed = true;
    let mut built = 0;
    let mut slowest: Option<(String, f64)> = None;
    let start = Instant::now();
    for name in &names {
        let shown = name.display();
        let text = match generate(repo, &silicon, name) {
            Ok(Module::Text(text)) => text,
            Ok(Module::Extern) => {
                println!("SKIP {shown} (C002: the design reaches an extern)");
                continue;
            }
            Err(e) => {
                println!("FAIL {shown}\n{e:#}");
                passed = false;
                continue;
            }
        };
        let stem = name.file_stem().context("a source file has no name")?;
        let file = dir.path().join(stem).with_extension("lean");
        let lean = text.clone() + &print_axioms(&text)?;
        std::fs::write(&file, &lean).with_context(|| format!("cannot write {}", file.display()))?;
        match build(repo, &file)? {
            Ok(seconds) => {
                built += 1;
                println!("PASS {shown} ({} bytes, {seconds:.1} s)", text.len());
                if slowest.as_ref().is_none_or(|(_, s)| seconds > *s) {
                    slowest = Some((shown.to_string(), seconds));
                }
            }
            Err(output) => {
                passed = false;
                println!("FAIL {shown} ({} bytes)\n{}", text.len(), output.trim_end());
            }
        }
    }
    let slowest = slowest.map_or(String::new(), |(name, s)| {
        format!(", the slowest {name} in {s:.1} s")
    });
    println!(
        "actual: {built} modules built in {:.1} s{slowest}",
        start.elapsed().as_secs_f64()
    );
    Ok(passed && built > 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_text_is_the_module() {
        let text = "import Silicon.Contract.Actual.Proof.Kernel\n\n\
                    theorem checked : Silicon.Contract.Actual.accepts design schema = true :=\n  \
                    Silicon.Contract.Actual.checkK_sound (by decide +kernel)\n";
        assert_eq!(module(true, text).unwrap(), Module::Text(text.to_owned()));
    }

    #[test]
    fn c002_is_a_design_with_an_extern() {
        let out = "error[C002]: a.si:1:1: the design of `M` reaches the extern `x`\n";
        assert_eq!(module(false, out).unwrap(), Module::Extern);
    }

    #[test]
    fn another_error_is_an_error() {
        let out = "error[S003]: a.si:1:1: unknown name\n";
        assert!(module(false, out).is_err());
    }

    #[test]
    fn a_text_without_checked_is_an_error() {
        assert!(module(true, "import Silicon.Contract.Actual\n").is_err());
    }

    #[test]
    fn print_axioms_names_checked_in_the_namespace() {
        let text = "import X\n\nnamespace SiliconActual.«Counter$4»\n";
        assert_eq!(
            print_axioms(text).unwrap(),
            "\n#print axioms SiliconActual.«Counter$4».checked\n"
        );
    }

    #[test]
    fn checked_uses_only_the_axioms_of_the_policy() {
        let ok = "'A.checked' depends on axioms: [propext, Classical.choice, Quot.sound]\n";
        assert_eq!(axioms(ok), Ok(()));
        let native = "'A.checked' depends on axioms: [propext, Lean.ofReduceBool]\n";
        assert!(axioms(native).unwrap_err().contains("Lean.ofReduceBool"));
        assert!(axioms("'A.checked' does not depend on any axioms\n").is_err());
    }

    #[test]
    fn a_text_with_an_escape_is_an_error() {
        for word in ["sorry", "native_decide"] {
            let text = format!("theorem checked : x := by {word}\n");
            assert!(module(true, &text).is_err(), "{word}");
        }
    }
}
