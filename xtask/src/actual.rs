// SPDX-License-Identifier: Apache-2.0
//! Builds the actual module of each design of the source corpus with the pinned Lean
//! (contracts spec, section 5.1). The kernel then checks `accepts design schema = true` of
//! each design by `decide +kernel`.
//!
//! Budget: the corpus builds in about 40 s in total, each module in at most 4 s, within the
//! 16 GB of the CI job. A module that takes more than [`LIMIT`] fails, so a slow design shows.

use std::fs::File;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, anyhow, bail};

use crate::paths;
use crate::repo::Repo;
use crate::silicon;

/// The Lean module that each actual module imports.
const LIBRARY: &str = "Silicon.Contract.Actual";

/// The longest build of one actual module. The slowest corpus module takes about 4 s.
const LIMIT: Duration = Duration::from_secs(60);

/// The corpus designs that the kernel cannot check yet, with the reason. The recipe does not
/// build them at all: the kernel check of `names_keywords` takes more than 172 s and 43 GB, so a
/// test that it still fails would cost more than the rest of the recipe. A skip that names no
/// corpus file fails the recipe, so the list cannot go stale by a rename.
const SKIPS: &[(&str, &str)] = &[(
    "tests/source/corpus/names_keywords.si",
    "#585: the kernel check does not finish",
)];

/// The answer of `silicon schema --lean` for one design.
#[derive(Debug, PartialEq)]
enum Module {
    /// The text of the actual module.
    Text(String),
    /// `C002`: the design reaches an extern, so it has no actual module.
    Extern,
}

/// Reads the answer of `silicon schema --lean`. Any error other than `C002` is an error of the
/// corpus. A text that holds `sorry` or `native_decide` is an error too, because the kernel
/// must check the design itself.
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
    Ok(Module::Text(stdout.to_owned()))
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
/// build, or the reason of the failure.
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
        .spawn()
        .context("cannot run lake")?;
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if start.elapsed() > LIMIT {
            child.kill()?;
            child.wait()?;
            return Ok(Err(format!(
                "the build takes more than {} s, the limit of one actual module",
                LIMIT.as_secs()
            )));
        }
        std::thread::sleep(Duration::from_millis(100));
    };
    let seconds = start.elapsed().as_secs_f64();
    Ok(if status.success() {
        Ok(seconds)
    } else {
        Err(std::fs::read_to_string(&log).unwrap_or_default())
    })
}

/// The reason of the skip of the corpus file `name`, if [`SKIPS`] lists it.
fn skip(name: &Path) -> Option<&'static str> {
    SKIPS
        .iter()
        .find(|(file, _)| Path::new(file) == name)
        .map(|(_, why)| *why)
}

/// Generates and builds the actual module of each design of the source corpus, and prints one
/// line for each with its size and build time. Returns whether each module built and at least
/// one module ran.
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
    for (file, _) in SKIPS {
        if !names.iter().any(|n| n == Path::new(file)) {
            println!("FAIL {file}: the skip names no corpus design");
            passed = false;
        }
    }
    let mut built = 0;
    let start = Instant::now();
    for name in &names {
        let shown = name.display();
        if let Some(why) = skip(name) {
            println!("SKIP {shown} ({why})");
            continue;
        }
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
        std::fs::write(&file, &text).with_context(|| format!("cannot write {}", file.display()))?;
        match build(repo, &file)? {
            Ok(seconds) => {
                built += 1;
                println!("PASS {shown} ({} bytes, {seconds:.1} s)", text.len());
            }
            Err(output) => {
                passed = false;
                println!("FAIL {shown} ({} bytes)\n{}", text.len(), output.trim_end());
            }
        }
    }
    println!(
        "actual: {built} modules built in {:.1} s",
        start.elapsed().as_secs_f64()
    );
    Ok(passed && built > 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_keywords_is_skipped_with_its_issue() {
        let why = skip(Path::new("tests/source/corpus/names_keywords.si")).unwrap();
        assert!(why.starts_with("#585: "), "{why}");
        assert_eq!(
            skip(Path::new("tests/source/corpus/counter_width.si")),
            None
        );
    }

    #[test]
    fn a_text_is_the_module() {
        let text = "import Silicon.Contract.Actual\n";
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
    fn a_text_with_an_escape_is_an_error() {
        for word in ["sorry", "native_decide"] {
            let text = format!("theorem checked : x := by {word}\n");
            assert!(module(true, &text).is_err(), "{word}");
        }
    }
}
