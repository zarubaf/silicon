// SPDX-License-Identifier: Apache-2.0
//! The mark of an item of a package in a type name, and the message form of a dependency type
//! (section 5.6 of the front-end spec). The cases are the guards of Lean `Test/Package.lean`.

use std::fmt::Write as _;

use package::{Aliases, Externs, PackageId, Pkg, Workspace, mark, unmark};

fn pkg_at(name: &str, version: &str, source: &str) -> Pkg<String> {
    Pkg {
        id: PackageId {
            name: name.to_owned(),
            version: version.to_owned(),
            source: source.to_owned(),
            digest: "0".to_owned(),
        },
        path: format!("{name}.si"),
        aliases: Aliases::new(),
        file: String::new(),
    }
}

fn two(a: Pkg<String>, b: Pkg<String>) -> Workspace<String> {
    Workspace {
        root: String::new(),
        aliases: Aliases::new(),
        packages: vec![a, b],
        externs: Externs::new(),
    }
}

#[test]
fn the_root_has_no_mark() {
    assert_eq!(mark(0, "S"), "S");
    assert_eq!(mark(2, "S"), "\u{1}2\u{2}S");
    assert_eq!(unmark(&mark(2, "S")), (2, "S"));
    assert_eq!(unmark("S"), (0, "S"));
    assert_eq!(unmark("\u{1}x\u{2}S"), (0, "\u{1}x\u{2}S"));
}

#[test]
fn a_message_takes_the_lowest_level_that_tells_the_packages_apart() {
    let both = format!("`{}` and `{}`", mark(1, "S"), mark(2, "T"));
    let w = two(pkg_at("a", "1", "s"), pkg_at("b", "1", "s"));
    assert_eq!(w.expand(&both), "`a::S` and `b::T`");
    let same = format!("`{}` and `{}`", mark(1, "S"), mark(2, "S"));
    let w = two(pkg_at("a", "1", "s"), pkg_at("a", "2", "s"));
    assert_eq!(w.expand(&same), "`a@1::S` and `a@2::S`");
    assert_eq!(w.expand(&format!("`{}`", mark(1, "S"))), "`a::S`");
    let w = two(pkg_at("a", "1", "s"), pkg_at("a", "1", "t"));
    assert_eq!(w.expand(&same), "`a@1(s)::S` and `a@1(t)::S`");
}

#[test]
fn a_message_without_a_mark_stays_and_a_cut_mark_prints_nothing() {
    let w = two(pkg_at("a", "1", "s"), pkg_at("b", "1", "s"));
    assert_eq!(w.expand("no mark"), "no mark");
    assert_eq!(w.expand("x \u{1}12"), "x ");
}

#[test]
fn a_message_with_many_marks_expands_each_one() {
    let packages: Vec<Pkg<String>> = (0..1000)
        .map(|i| pkg_at(&format!("p{i}"), "1", "s"))
        .collect();
    let w = Workspace {
        root: String::new(),
        aliases: Aliases::new(),
        packages,
        externs: Externs::new(),
    };
    let message: String = (1..=1000).map(|f| mark(f, "S").into_owned()).collect();
    let expected = (0..1000).fold(String::new(), |mut out, i| {
        let _ = write!(out, "p{i}::S");
        out
    });
    assert_eq!(w.expand(&message), expected);
}
