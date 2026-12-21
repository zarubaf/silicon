// SPDX-License-Identifier: Apache-2.0
//! The mutation mode. One mutation of a typed program goes through both
//! front ends (front-end spec 11.4, mode 3). They must reject it with the
//! same first code, line, and column, or accept it with the same design.
//! Where the pass order makes the first code certain, the generator
//! predicts it, and an agreed code that differs is a failure of the
//! generator. A mutant that holds a `diagnostic` call also runs `observe`
//! in both front ends, and the records before the error line must be equal.
//! One draw in `WORKSPACE_ODDS` mutates the workspace of the program instead:
//! a private top of the package, an import of an unknown name, a loop
//! through the extern of the extern workspace, or one of the three errors of
//! an attachment.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Output;

use anyhow::{Context, Result, anyhow};
use proptest::prelude::any;
use proptest::strategy::{Just, Strategy};
use srcgen::{
    BuildFault, DomainMutation, Mutant, Prediction, Program, WorkspaceMutation, mutate,
    mutate_domain, mutate_workspace, typed,
};
use testkit::source::{compare_observe, makes_records};
use testkit::{Outcome, Report, parse_report};

use super::{Mode, Tools, deps, observe_pair, outcome, repeat, write, write_workspace};

/// A typed program, or the fault of its builder, the draws of the kind and
/// the site of the mutation, and the draw of a mutant of the workspace.
pub(super) type Case = (Result<Program, BuildFault>, u32, u32, u32);

/// The number of mutants by the code that both front ends reported, or by
/// `accepted`.
pub(super) type Tally = BTreeMap<String, u64>;

/// The key of a mutant that both front ends accept.
const ACCEPTED: &str = "accepted";

/// The key of the mutants that `observe` compared. It counts besides the
/// code of the mutant, so `summary` leaves it out of the rejections.
const OBSERVED: &str = "observed";

/// The keys of the mutants of a workspace, which count besides their code.
const PRIVATE: &str = "private top";
const UNKNOWN: &str = "unknown dependency";
const LOOP: &str = "extern loop";
const CONTRACT_PATH: &str = "contract path";
const NO_LEAN: &str = "contract without Lean modules";
const CONTRACT_ARG: &str = "contract argument type";

/// The keys of the mutants of `S024` of a top with domains.
const ANNOTATION: &str = "declaration without a domain";
const UNKNOWN_FORMAL: &str = "unknown domain of the child";
const MISSING_ENTRY: &str = "missing domain map entry";
const CROSSING: &str = "crossing";

/// The keys that count besides the code of a mutant.
const BESIDES: [&str; 12] = [
    ACCEPTED,
    OBSERVED,
    PRIVATE,
    UNKNOWN,
    LOOP,
    CONTRACT_PATH,
    NO_LEAN,
    CONTRACT_ARG,
    ANNOTATION,
    UNKNOWN_FORMAL,
    MISSING_ENTRY,
    CROSSING,
];

/// A top with domains gives one draw of its program mutants in this many to a
/// mutant of `S024`.
const DOMAIN_ODDS: u32 = 4;

/// One draw in this many mutates the workspace of the program.
const WORKSPACE_ODDS: u32 = 4;

/// The draws of 16 that mutate the attachment of the workspace. No one is a
/// multiple of `WORKSPACE_ODDS`, so the other kinds keep their seeds.
const CONTRACT_DRAWS: std::ops::RangeInclusive<u32> = 1..=3;

/// Random typed programs, each with a kind and a site. The program comes
/// first in the draw, so the seed `n` gives the program of the typed mode.
pub(super) fn cases() -> impl Strategy<Value = Case> {
    typed().prop_flat_map(|program| (Just(program), any::<u32>(), any::<u32>(), any::<u32>()))
}

/// `None` if the front ends agree on the mutant of `case` and the
/// prediction of the generator holds; the agreed code goes into `tally`.
/// Else the message of the disagreement. A tooling error, and a fault of
/// the builder, is an `Err`.
pub(super) fn verdict(
    tools: &Tools,
    dir: &Path,
    case: &Case,
    tally: &mut Tally,
) -> Result<Option<String>> {
    let program = case.0.as_ref().map_err(|e| anyhow::Error::new(e.clone()))?;
    let Drawn {
        mutant,
        file,
        records,
        workspace,
        domain,
        report,
        unchanged,
        ..
    } = mutant(dir, program, case)?;
    if unchanged {
        return Ok(Some("gen: the mutant equals the program".to_owned()));
    }
    let top = program.top();
    let want = report.as_ref();
    let agreed = match outcome(tools, &tools.texts, "elab", &file, &top, &[], want)? {
        Ok(agreed) => agreed,
        Err(message) => return Ok(Some(message)),
    };
    let code = key(&agreed)?;
    if let Some(message) = check_prediction(mutant.expect, &code, &mutant.what) {
        return Ok(Some(message));
    }
    if records {
        let (rust, lean) = observe_pair(tools, &file, &top)?;
        if let Some(message) = same_records(&rust, &lean) {
            return Ok(Some(format!("observe: `{}`: {message}", mutant.what)));
        }
        *tally.entry(OBSERVED.to_owned()).or_default() += 1;
    }
    if let Some(kind) = workspace {
        let key = match kind {
            WorkspaceMutation::Private => PRIVATE,
            WorkspaceMutation::Unknown => UNKNOWN,
            WorkspaceMutation::Loop => LOOP,
            WorkspaceMutation::ContractPath => CONTRACT_PATH,
            WorkspaceMutation::NoLean => NO_LEAN,
            WorkspaceMutation::ContractArg => CONTRACT_ARG,
        };
        *tally.entry(key.to_owned()).or_default() += 1;
    }
    if let Some(kind) = domain {
        let key = match kind {
            DomainMutation::Annotation => ANNOTATION,
            DomainMutation::Unknown => UNKNOWN_FORMAL,
            DomainMutation::Missing => MISSING_ENTRY,
            DomainMutation::Crossing => CROSSING,
        };
        *tally.entry(key.to_owned()).or_default() += 1;
    }
    *tally.entry(code).or_default() += 1;
    Ok(None)
}

/// A mutant of a case, written to the directory of the run.
struct Drawn {
    mutant: Mutant,
    /// The root file of the mutant.
    file: PathBuf,
    /// Whether a file of the mutant makes records.
    records: bool,
    /// The kind of a mutant of the workspace.
    workspace: Option<WorkspaceMutation>,
    /// The kind of a mutant of `S024` of a top with domains.
    domain: Option<DomainMutation>,
    /// The first report line that the generator predicts, with the text and
    /// the position: only for a mutant of the workspace or of `S024`.
    report: Option<Prediction>,
    /// The files besides the root, each with its path and its text.
    files: Vec<(String, String)>,
    /// Whether the mutant equals the program, or its workspace.
    unchanged: bool,
}

/// The kind of the mutant of the workspace that `case` draws, or `None` if it
/// draws a mutant of the program. The site picks the kind, so each of the three
/// kinds gets one third of the draws of the workspace. The kinds of an
/// attachment have their own draws, and the site picks one of the three.
fn workspace_kind(case: &Case) -> Option<WorkspaceMutation> {
    let (_, _, site, workspace) = case;
    workspace
        .is_multiple_of(WORKSPACE_ODDS)
        .then(|| match site % 3 {
            0 => WorkspaceMutation::Private,
            1 => WorkspaceMutation::Unknown,
            _ => WorkspaceMutation::Loop,
        })
        .or_else(|| {
            CONTRACT_DRAWS
                .contains(&(workspace % 16))
                .then(|| match site % 3 {
                    0 => WorkspaceMutation::ContractPath,
                    1 => WorkspaceMutation::NoLean,
                    _ => WorkspaceMutation::ContractArg,
                })
        })
}

/// The kind of the mutant of `S024` that `case` draws: a top with domains has
/// no workspace, so it takes the draws of a workspace. It also takes one draw
/// of the program in `DOMAIN_ODDS`. The site picks the kind.
fn domain_kind(case: &Case) -> Option<DomainMutation> {
    let (Ok(program), _, site, _) = case else {
        return None;
    };
    let kinds = [
        DomainMutation::Annotation,
        DomainMutation::Unknown,
        DomainMutation::Missing,
        DomainMutation::Crossing,
    ];
    let drawn = workspace_kind(case).is_some() || case.1 % DOMAIN_ODDS == DOMAIN_ODDS - 1;
    (super::typed::has_domains(program) && drawn).then(|| kinds[(site % 4) as usize])
}

/// The counts of the mutants of `S024` by kind, in the order of the kinds.
pub(super) fn domain_summary(tally: &Tally) -> String {
    let count = |key| tally.get(key).copied().unwrap_or(0);
    format!(
        "diff-si: mutants of S024: {} without a domain, {} unknown domains of the child, {} missing map entries, {} crossings",
        count(ANNOTATION),
        count(UNKNOWN_FORMAL),
        count(MISSING_ENTRY),
        count(CROSSING)
    )
}

/// The mutant of `case`. A mutant of a workspace writes the workspace.
fn mutant(dir: &Path, program: &Program, case: &Case) -> Result<Drawn> {
    let (_, kind, site, _) = case;
    if let Some(pick) = domain_kind(case)
        && let Some((mutant, report, kind)) = mutate_domain(program, pick, *site / 4)
    {
        return Ok(Drawn {
            file: write(dir, "mutant.si", &mutant.text)?,
            records: makes_records(&mutant.text),
            workspace: None,
            domain: Some(kind),
            report: Some(report),
            files: Vec::new(),
            unchanged: mutant.text == program.text(),
            mutant,
        });
    }
    if let Some(kind) = workspace_kind(case).filter(|_| !super::typed::has_domains(program)) {
        let (mutant, workspace, report) = mutate_workspace(program, kind)?;
        let accepted = program.workspace()?;
        return Ok(Drawn {
            file: write_workspace(dir, "ws-mutant.si", &workspace)?,
            records: workspace.files.iter().any(|(_, text)| makes_records(text)),
            workspace: Some(kind),
            domain: None,
            report: Some(report),
            unchanged: workspace.root == accepted.root && workspace.files == accepted.files,
            files: workspace.files,
            mutant,
        });
    }
    let mutant = mutate(program, *kind, *site);
    Ok(Drawn {
        file: write(dir, "mutant.si", &mutant.text)?,
        records: makes_records(&mutant.text),
        workspace: None,
        domain: None,
        report: None,
        files: Vec::new(),
        unchanged: mutant.text == program.text(),
        mutant,
    })
}

/// `None` if the `observe` runs print the same records, and the same first
/// error where both fail, else the difference with both outputs.
fn same_records(rust: &Output, lean: &Output) -> Option<String> {
    compare_observe(rust, lean, None).err()
}

/// The tally key of the outcome `agreed`: its code, or `accepted`. A
/// rejection without a report is an `Err`, since `agree` checks it.
fn key(agreed: &Outcome) -> Result<String> {
    if agreed.code == 0 {
        return Ok(ACCEPTED.to_owned());
    }
    Ok(parse_report(&String::from_utf8_lossy(&agreed.report))
        .ok_or_else(|| anyhow!("the agreed rejection has no report"))?
        .code)
}

/// `None` if the prediction `expect` of the generator for the mutation
/// `what` holds for the agreed `code`, else the failure of `gen`.
fn check_prediction(expect: Option<&str>, code: &str, what: &str) -> Option<String> {
    let expect = expect.filter(|&expect| expect != code)?;
    Some(format!(
        "gen: predicted {expect} for `{what}`, both front ends gave {code}"
    ))
}

/// Prints the failure of seed `seed`: the message, the shrunk mutant as a
/// `tests/source/check` file, and the repeat command. The expected error
/// comes from `silicon-check`, the reference elaborator. A spawn error is
/// an `Err`.
pub(super) fn report(
    tools: &Tools,
    dir: &Path,
    seed: u64,
    case: &Case,
    message: &str,
) -> Result<()> {
    println!("FAIL seed {seed} (mutation): {message}");
    // A failure has a program: a builder fault is an error, not a failure.
    let Ok(program) = &case.0 else {
        return Ok(());
    };
    let Drawn {
        mutant,
        file,
        files,
        ..
    } = mutant(dir, program, case)?;
    let top = program.top();
    let lean = lean_report(tools, &file, &top)?;
    print!(
        "{}",
        check_file(&mutant.text, &top, &mutant.what, lean.as_ref())
    );
    // A mutant of a workspace needs its package file and its map too, at
    // their paths relative to the root file.
    for (path, text) in &files {
        print!("// ---- {path}\n{text}");
    }
    println!("Run `{}` to repeat it.", repeat(Mode::Mutation, seed));
    Ok(())
}

/// The report of `silicon-check elab` on `file`, or why it has none. A
/// spawn error is an `Err`.
fn lean_report(
    tools: &Tools,
    file: &Path,
    top: &str,
) -> Result<std::result::Result<Report, String>> {
    let out = testkit::spawn::spawn(
        std::process::Command::new(&tools.lean)
            .arg("elab")
            .arg(file)
            .args(["--top", top])
            .args(deps(file)?),
        "",
    )
    .with_context(|| format!("cannot run {}", tools.lean.display()))?;
    let code = out.status.code();
    Ok(match parse_report(&String::from_utf8_lossy(&out.stdout)) {
        Some(report) if code == Some(1) => Ok(report),
        _ if code == Some(0) => Err("silicon-check accepts the mutant".to_owned()),
        _ => Err(format!("silicon-check gave no report, exit {code:?}")),
    })
}

/// The text of a `tests/source/check` file for the mutant `text`. The
/// directive is on line 3, so mutant line `L` is file line `3 + L` and the
/// offset is `L`. An error in a dependency file names its path and its
/// line. Without a Lean report, line 3 is a comment that says why, and the
/// file expects success.
fn check_file(
    text: &str,
    top: &str,
    what: &str,
    lean: std::result::Result<&Report, &String>,
) -> String {
    let line3 = match lean {
        Ok(Report {
            code,
            file: Some(path),
            line,
            ..
        }) => format!("// expected-error {code} @{path}:{line}\n"),
        Ok(r) => format!("// expected-error {} @+{}\n", r.code, r.line),
        Err(why) => format!("// {why}: no expected-error\n"),
    };
    format!("// TOP {top}\n// mutation: {what}\n{line3}{text}")
}

/// The part of the success line for the mutants of an attachment in `tally`.
pub(super) fn attachments(tally: &Tally) -> String {
    let count = |key| tally.get(key).copied().unwrap_or(0);
    format!(
        ", {} contract paths, {} contracts without Lean modules, {} contract argument types",
        count(CONTRACT_PATH),
        count(NO_LEAN),
        count(CONTRACT_ARG)
    )
}

/// The success line for `count` mutants of the seeds `seed` to `last`.
pub(super) fn summary(count: u64, seed: u64, last: u64, tally: &Tally) -> String {
    let accepted = tally.get(ACCEPTED).copied().unwrap_or(0);
    let observed = tally.get(OBSERVED).copied().unwrap_or(0);
    let private = tally.get(PRIVATE).copied().unwrap_or(0);
    let unknown = tally.get(UNKNOWN).copied().unwrap_or(0);
    let looped = tally.get(LOOP).copied().unwrap_or(0);
    let rejected: Vec<(&String, &u64)> = tally
        .iter()
        .filter(|(code, _)| !BESIDES.contains(&code.as_str()))
        .collect();
    let total: u64 = rejected.iter().map(|(_, n)| **n).sum();
    let codes = if rejected.is_empty() {
        String::new()
    } else {
        let codes: Vec<String> = rejected
            .iter()
            .map(|(code, n)| format!("{code} {n}"))
            .collect();
        format!(" ({})", codes.join(", "))
    };
    format!(
        "diff-si: {count} mutants agree (seeds {seed} to {last}): {total} rejected{codes}, {accepted} accepted, {observed} with records, {private} private tops, {unknown} unknown dependencies, {looped} extern loops"
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diff::runner;

    #[test]
    fn the_check_reproducer_points_at_the_lean_error() {
        let text = "module M0() domains() {\n    output o0: Bool;\n}\n";
        let lean = Report {
            code: "S018".into(),
            file: None,
            line: 1,
            col: 1,
        };
        assert_eq!(
            check_file(text, "M0()", "delete statement 2 of M0", Ok(&lean)),
            format!(
                "// TOP M0()\n// mutation: delete statement 2 of M0\n// expected-error S018 @+1\n{text}"
            )
        );
        let accepted = "silicon-check accepts the mutant".to_owned();
        assert_eq!(
            check_file(text, "M0()", "delete statement 2 of M0", Err(&accepted)),
            format!(
                "// TOP M0()\n// mutation: delete statement 2 of M0\n// silicon-check accepts the mutant: no expected-error\n{text}"
            )
        );
    }

    fn observe_run(code: i32, stdout: &str) -> Output {
        use std::os::unix::process::ExitStatusExt;
        Output {
            status: std::process::ExitStatus::from_raw(code << 8),
            stdout: stdout.as_bytes().to_vec(),
            stderr: Vec::new(),
        }
    }

    #[test]
    fn the_check_reproducer_names_a_dependency_file() {
        let lean = Report {
            code: "S003".into(),
            file: Some("lib/lib.si".into()),
            line: 4,
            col: 9,
        };
        assert_eq!(
            check_file("x\n", "M0()", "w", Ok(&lean)),
            "// TOP M0()\n// mutation: w\n// expected-error S003 @lib/lib.si:4\nx\n"
        );
    }

    #[test]
    fn both_front_ends_must_print_the_predicted_report() {
        let line = "error[S003]: 2:8: `q0` is not a dependency";
        let want = Prediction::Line(line.to_owned());
        let good = observe_run(1, &format!("{line}\n"));
        let other = observe_run(1, "error[S003]: 2:9: `q0` is not a dependency\n");
        assert_eq!(super::super::predicted(&want, &good, &good), Ok(()));
        let message = super::super::predicted(&want, &good, &other).unwrap_err();
        assert!(
            message.starts_with("gen: predicted the report"),
            "{message}"
        );
        assert!(message.contains("Lean: error[S003]: 2:9:"), "{message}");
        assert!(super::super::predicted(&want, &other, &good).is_err());
        // A whole line is exact: extra text after it fails.
        let longer = observe_run(1, &format!("{line} and more\n"));
        assert!(super::super::predicted(&want, &longer, &good).is_err());
        assert!(super::super::predicted(&want, &good, &longer).is_err());
    }

    #[test]
    fn a_position_prediction_leaves_the_text_free_but_not_the_column() {
        let want = Prediction::Position("error[S020]: 2:8: ".to_owned());
        let text = observe_run(1, "error[S020]: 2:8: any text\n");
        let later = observe_run(1, "error[S020]: 2:80: any text\n");
        let other = observe_run(1, "error[S003]: 2:8: any text\n");
        assert_eq!(super::super::predicted(&want, &text, &text), Ok(()));
        assert!(super::super::predicted(&want, &later, &text).is_err());
        assert!(super::super::predicted(&want, &text, &later).is_err());
        assert!(super::super::predicted(&want, &other, &text).is_err());
    }

    /// Each kind of workspace mutant gets at least 10 of 256 seeds, and
    /// the other draws are mutants of the program.
    #[test]
    fn the_seeds_draw_each_kind_of_workspace_mutant() {
        use proptest::strategy::ValueTree;
        let mut kinds = BTreeMap::<String, usize>::new();
        for seed in 1..=256 {
            let case = cases().new_tree(&mut runner(seed)).unwrap().current();
            let kind = workspace_kind(&case).map_or("program".to_owned(), |k| format!("{k:?}"));
            *kinds.entry(kind).or_default() += 1;
        }
        for kind in ["Private", "Unknown", "Loop"] {
            assert!(kinds.get(kind).copied().unwrap_or(0) >= 10, "{kinds:?}");
        }
        for kind in ["ContractPath", "NoLean", "ContractArg"] {
            assert!(kinds.get(kind).copied().unwrap_or(0) >= 5, "{kinds:?}");
        }
    }

    /// A top with domains takes the draws of a workspace for its mutants of
    /// `S024`. Each kind of `S024` gets at least 5 of 256 seeds, and each kind
    /// of a workspace and of an attachment keeps its floor.
    #[test]
    fn the_seeds_draw_each_kind_of_domain_mutant() {
        use proptest::strategy::ValueTree;
        let mut kinds = BTreeMap::<String, usize>::new();
        // The seeds of `just ci`, 1 to 100, draw each kind of `S024` too.
        let mut ci = BTreeMap::<String, usize>::new();
        for seed in 1..=256 {
            let case = cases().new_tree(&mut runner(seed)).unwrap().current();
            let Ok(program) = &case.0 else { continue };
            let kind = match (domain_kind(&case), workspace_kind(&case)) {
                (Some(pick), _) => mutate_domain(program, pick, case.2 / 4)
                    .map_or("none".to_owned(), |(.., k)| format!("domain {k:?}")),
                (None, Some(k)) => format!("{k:?}"),
                (None, None) => "program".to_owned(),
            };
            if seed <= 100 {
                *ci.entry(kind.clone()).or_default() += 1;
            }
            *kinds.entry(kind).or_default() += 1;
        }
        for kind in ["Annotation", "Unknown", "Missing", "Crossing"] {
            let n = kinds.get(&format!("domain {kind}")).copied().unwrap_or(0);
            assert!(n >= 5, "{kinds:?}");
            let n = ci.get(&format!("domain {kind}")).copied().unwrap_or(0);
            assert!(n >= 1, "{ci:?}");
        }
        for (kind, floor) in [
            ("Private", 10),
            ("Unknown", 10),
            ("Loop", 10),
            ("ContractPath", 5),
            ("NoLean", 5),
            ("ContractArg", 5),
        ] {
            assert!(kinds.get(kind).copied().unwrap_or(0) >= floor, "{kinds:?}");
        }
    }

    #[test]
    fn a_record_difference_fails_the_observe_compare() {
        let record = |n: u8| format!("(record 3 5 M0 () (string \"d0\") (int {n}))\n");
        let error = "error[S013]: 7:3: index out of range\n";
        let same = observe_run(1, &format!("{}{error}", record(1)));
        assert_eq!(same_records(&same, &same), None);
        let other = observe_run(1, &format!("{}{error}", record(2)));
        let message = same_records(&same, &other).expect("a difference");
        assert!(message.contains("the records differ"), "{message}");
        assert!(
            message.contains("(int 1)") && message.contains("(int 2)"),
            "{message}"
        );
    }

    #[test]
    fn the_key_is_the_code_or_accepted() {
        let outcome = |code, report: &str| Outcome {
            code,
            report: report.as_bytes().to_vec(),
        };
        assert_eq!(key(&outcome(0, "")).unwrap(), "accepted");
        assert_eq!(key(&outcome(1, "error[S007]: 4:8:")).unwrap(), "S007");
        assert!(key(&outcome(1, "no report")).is_err());
    }

    #[test]
    fn a_failed_prediction_names_gen() {
        assert_eq!(check_prediction(None, "S010", "x"), None);
        assert_eq!(check_prediction(Some("S003"), "S003", "x"), None);
        assert_eq!(
            check_prediction(Some("S003"), "accepted", "rename w0 to q0 in M0").as_deref(),
            Some("gen: predicted S003 for `rename w0 to q0 in M0`, both front ends gave accepted")
        );
    }

    #[test]
    fn an_empty_tally_counts_nothing() {
        assert_eq!(
            summary(2, 5, 6, &Tally::new()),
            "diff-si: 2 mutants agree (seeds 5 to 6): 0 rejected, 0 accepted, 0 with records, 0 private tops, 0 unknown dependencies, 0 extern loops"
        );
        let accepted: Tally = [("accepted".to_owned(), 2)].into_iter().collect();
        assert_eq!(
            summary(2, 5, 6, &accepted),
            "diff-si: 2 mutants agree (seeds 5 to 6): 0 rejected, 2 accepted, 0 with records, 0 private tops, 0 unknown dependencies, 0 extern loops"
        );
    }

    #[test]
    fn the_tally_names_each_code() {
        let tally: Tally = [("S003", 2), ("S007", 1), ("accepted", 1)]
            .into_iter()
            .map(|(code, n)| (code.to_owned(), n))
            .collect();
        assert_eq!(
            summary(4, 1, 4, &tally),
            "diff-si: 4 mutants agree (seeds 1 to 4): 3 rejected (S003 2, S007 1), 1 accepted, 0 with records, 0 private tops, 0 unknown dependencies, 0 extern loops"
        );
    }
}
