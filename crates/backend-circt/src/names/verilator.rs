// SPDX-License-Identifier: Apache-2.0
//! Tests of the reserved words against the tools of the development shell:
//! the version of `firtool` that the word list follows, and the lint of
//! Verilator on the Verilog of a design with each word as a name.

use std::fmt::Write as _;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use core_ir::check::check;
use core_ir::text::{is_keyword, parse};

use super::{FIRTOOL_VERSION, FIRTOOL_WORDS, KEYWORDS, is_reserved};

/// The place of a name in a design.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    /// A port of the top module, which the logic reads.
    Port,
    Instance,
    Module,
}

const PLACES: [Place; 3] = [Place::Port, Place::Instance, Place::Module];

/// A name that Verilator rejects in a place, with a text of its message.
type Rejected = (&'static str, Place, &'static str);

/// The keywords that are keywords of C++ too. Verilator makes a member of a
/// C++ class of each port of the top module, and it gives the warning
/// `SYMRSVDWORD` for such a port. A warning is an error by default.
const CPP_WORDS: &str = "\
    break case class continue default do else enum export for if import int new protected \
    restrict return signed static struct typedef union unsigned virtual void while";

/// The reserved words that Verilator 5.052 rejects as escaped identifiers.
/// The Verilog is legal, and `circt-verilog` reads it. A name of this table
/// must fail with its text. An entry that passes fails the test, so the
/// table can only shrink.
// TODO(#705): Verilator rejects these legal names.
const REJECTED: [Rejected; 2] = [
    ("super", Place::Port, "Unsupported: super"),
    ("this", Place::Port, "'this' used outside class"),
];

/// The names that are no reserved words and that Verilator 5.052 rejects.
/// The Verilog has such a name as a simple identifier.
// TODO(#705): Verilator rejects these legal names.
const REJECTED_PLAIN: [Rejected; 4] = [
    ("randomize", Place::Instance, "syntax error"),
    ("randomize", Place::Module, "syntax error"),
    ("std", Place::Port, "Unsupported in C"),
    ("std", Place::Module, "MODDUP"),
];

/// Each entry of the tables.
fn rejected() -> Vec<Rejected> {
    let cpp = CPP_WORDS
        .split(' ')
        .map(|word| (word, Place::Port, "SYMRSVDWORD"));
    cpp.chain(REJECTED).chain(REJECTED_PLAIN).collect()
}

/// The core IR text of a design with the top module `m` that has each name
/// of `names` in the place `place`. The output of the top reads each port,
/// or an output of each instance.
fn design(place: Place, names: &[&str]) -> String {
    let mut modules =
        String::from("(module kid (input a (bits 1)) (output y (bits 1)) (assign y a))");
    let mut ports = String::new();
    let mut body = String::new();
    let mut last = String::from("a");
    for (i, name) in names.iter().enumerate() {
        let value = match place {
            Place::Port => {
                let _ = write!(ports, " (input {name} (bits 1))");
                (*name).to_owned()
            }
            Place::Instance => {
                let _ = write!(body, " (inst {name} kid (a a))");
                format!("{name}.y")
            }
            Place::Module => {
                let _ = write!(
                    modules,
                    " (module {name} (input a (bits 1)) (output y (bits 1)) (assign y a))"
                );
                let _ = write!(body, " (inst u{i} {name} (a a))");
                format!("u{i}.y")
            }
        };
        let _ = write!(body, " (let t{i} (bits 1) (xor {last} {value}))");
        last = format!("t{i}");
    }
    format!(
        "(design m {modules} (module m (input a (bits 1)){ports} (output y (bits 1)){body} \
         (assign y {last})))"
    )
}

/// The lint of Verilator on the Verilog of the design `src`, in the way of
/// the simulation of the emitted files: each warning is an error. The error
/// is the message of Verilator.
fn lint(src: &str) -> Result<(), String> {
    static FILES: AtomicUsize = AtomicUsize::new(0);
    let design = check(&parse(src).unwrap()).unwrap();
    let verilog = crate::design_verilog(&design).unwrap();
    let name = format!(
        "silicon-names-{}-{}.sv",
        std::process::id(),
        FILES.fetch_add(1, Ordering::Relaxed)
    );
    let file = std::env::temp_dir().join(name);
    std::fs::write(&file, verilog).unwrap();
    let output = Command::new("verilator")
        .args(["--lint-only", "--top-module", "m"])
        .arg(&file)
        .output();
    std::fs::remove_file(&file).unwrap();
    let output = output.expect("cannot run `verilator`: use the development shell");
    if output.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&output.stderr).into_owned())
    }
}

/// Nothing else fails when the pin of CIRCT changes, and a later `firtool`
/// can reserve another word.
#[test]
fn the_word_list_follows_the_pinned_firtool() {
    let output = Command::new("firtool").arg("--version").output().unwrap();
    let version = String::from_utf8_lossy(&output.stdout);
    assert!(
        version.contains(FIRTOOL_VERSION),
        "`firtool` is not {FIRTOOL_VERSION}: review the reserved word list of `names.rs` against \
         `lib/Dialect/SV/ReservedWords.def` of the new version, then change `FIRTOOL_VERSION`\n\
         {version}"
    );
}

#[test]
fn each_entry_of_the_tables_is_a_name_of_its_kind() {
    for (word, _, _) in REJECTED {
        assert!(is_reserved(word), "{word}");
    }
    assert!(CPP_WORDS.split(' ').all(is_reserved));
    for (word, _, _) in REJECTED_PLAIN {
        assert!(!is_reserved(word), "{word}");
    }
    assert!(rejected().iter().all(|(word, _, _)| !is_keyword(word)));
}

#[test]
fn verilator_reads_each_reserved_word_outside_the_tables() {
    let rejected = rejected();
    for place in PLACES {
        let words = KEYWORDS.split(' ').chain(FIRTOOL_WORDS.split(' '));
        let words: Vec<&str> = words
            .filter(|word| !is_keyword(word))
            .filter(|word| !rejected.iter().any(|(w, p, _)| w == word && *p == place))
            .collect();
        if let Err(message) = lint(&design(place, &words)) {
            panic!("{place:?}: {message}");
        }
    }
}

#[test]
fn verilator_rejects_each_name_of_the_tables() {
    for (word, place, text) in rejected() {
        match lint(&design(place, &[word])) {
            Ok(()) => panic!("`{word}` as {place:?} passes; remove its entry of #705"),
            Err(message) => assert!(message.contains(text), "`{word}` as {place:?}: {message}"),
        }
    }
}
