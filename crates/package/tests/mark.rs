// SPDX-License-Identifier: Apache-2.0
//! The mark of an item of a package in a type name, and the message form of a dependency type
//! (section 5.6 of the front-end spec). The cases are the guards of Lean `Test/Package.lean`.

use std::fmt::Write as _;

use package::{Aliases, Member, PackageId, Pkg, Workspace, expand_in, mark, stemmed, unmark};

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
        members: vec![Member::file(String::new())],
    }
}

/// `unmark` with an owned name.
fn plain(x: &str) -> (usize, String) {
    let (k, y) = unmark(x);
    (k, y.into_owned())
}

fn two(a: Pkg<String>, b: Pkg<String>) -> Workspace<String> {
    Workspace {
        packages: vec![a, b],
        ..Workspace::from(String::new())
    }
}

#[test]
fn the_root_has_no_mark() {
    assert_eq!(mark(0, "S"), "S");
    assert_eq!(mark(2, "S"), "\u{1}2\u{2}S");
    assert_eq!(plain(&mark(2, "S")), (2, "S".to_owned()));
    assert_eq!(plain("S"), (0, "S".to_owned()));
    assert_eq!(plain("\u{1}x\u{2}S"), (0, "\u{1}x\u{2}S".to_owned()));
}

#[test]
fn a_message_takes_the_lowest_level_that_tells_the_packages_apart() {
    let both = format!("`{}` and `{}`", mark(1, "S"), mark(2, "T"));
    let w = two(pkg_at("a", "1", "s"), pkg_at("b", "1", "s"));
    assert_eq!(w.expand(0, &both), "`a::S` and `b::T`");
    let same = format!("`{}` and `{}`", mark(1, "S"), mark(2, "S"));
    let w = two(pkg_at("a", "1", "s"), pkg_at("a", "2", "s"));
    assert_eq!(w.expand(0, &same), "`a@1::S` and `a@2::S`");
    assert_eq!(w.expand(0, &format!("`{}`", mark(1, "S"))), "`a::S`");
    let w = two(pkg_at("a", "1", "s"), pkg_at("a", "1", "t"));
    assert_eq!(w.expand(0, &same), "`a@1(s)::S` and `a@1(t)::S`");
}

#[test]
fn a_message_without_a_mark_stays_and_a_cut_mark_prints_nothing() {
    let w = two(pkg_at("a", "1", "s"), pkg_at("b", "1", "s"));
    assert_eq!(w.expand(0, "no mark"), "no mark");
    assert_eq!(w.expand(0, "x \u{1}12"), "x ");
}

#[test]
fn a_message_with_many_marks_expands_each_one() {
    let packages: Vec<Pkg<String>> = (0..1000)
        .map(|i| pkg_at(&format!("p{i}"), "1", "s"))
        .collect();
    let w = Workspace {
        packages,
        ..Workspace::from(String::new())
    };
    let message: String = (1..=1000).map(|f| mark(f, "S").into_owned()).collect();
    let expected = (0..1000).fold(String::new(), |mut out, i| {
        let _ = write!(out, "p{i}::S");
        out
    });
    assert_eq!(w.expand(0, &message), expected);
}

/// The message form of an item of a member (section 5.6, F83), as the Lean guards of
/// `expandIn`. `unmark` gives `s::` in place of the mark of a stem, so no serialization holds a
/// mark. An item of the own member with a prelude type name keeps its stem.
#[test]
fn a_message_prints_an_item_of_a_member_as_its_reader_writes_it() {
    let ids = [pkg_at("a", "1", "s").id, pkg_at("b", "1", "s").id];
    assert_eq!(stemmed("csr", "S").len(), "csr::S".len());
    assert_eq!(
        plain(&mark(2, &stemmed("csr", "S"))),
        (2, "csr::S".to_owned())
    );
    assert_eq!(plain(&stemmed("c", "S")), (0, "c::S".to_owned()));
    let e = |own: Option<&str>, s: &str| expand_in(&ids, own, s).into_owned();
    assert_eq!(
        e(Some("alu"), &format!("`{}`", stemmed("alu", "Op"))),
        "`Op`"
    );
    assert_eq!(
        e(Some("alu"), &format!("`{}`", stemmed("csr", "Operand"))),
        "`csr::Operand`"
    );
    assert_eq!(
        e(None, &format!("`{}[8]`", stemmed("alu", "Op"))),
        "`alu::Op[8]`"
    );
    let dep = |st: &str, x: &str| mark(1, &stemmed(st, x)).into_owned();
    assert_eq!(
        e(Some("alu"), &format!("`{}`", dep("csr", "Op"))),
        "`a::Op`"
    );
    let two_items = format!("{} and {}", dep("csr", "Op"), dep("alu", "Op"));
    assert_eq!(e(None, &two_items), "a::csr::Op and a::alu::Op");
    let one_item = format!("{} and {}", dep("csr", "Op"), dep("csr", "Op"));
    assert_eq!(e(None, &one_item), "a::Op and a::Op");
    let clash = format!("{} and {}", stemmed("a", "T"), mark(1, "T"));
    assert_eq!(e(None, &clash), "a::T and a@1::T");
    assert_eq!(e(Some("a"), &clash), "T and a::T");
    let nested = format!("x {}[{}]", mark(2, &stemmed("q", "R")), stemmed("q", "S"));
    assert_eq!(e(None, &nested), "x b::R[q::S]");
    assert_eq!(
        e(Some("a"), &format!("`{}`", stemmed("a", "PortKey"))),
        "`a::PortKey`"
    );
    assert_eq!(
        e(Some("a"), &format!("a Bool, not {}", stemmed("a", "Bool"))),
        "a Bool, not a::Bool"
    );
    assert_eq!(e(Some("a"), &dep("csr", "PortKey")), "a::PortKey");
    let w = two(pkg_at("a", "1", "s"), pkg_at("b", "1", "s"));
    assert_eq!(w.expand(0, &stemmed("c", "S")), "c::S");
}

/// The bound of a message can cut a mark of a stem inside the stem (section 5.6), as the Lean
/// guards of `cutAt`. The message drops the part of the stem before the cut and keeps the text
/// after the cut. The sweep cuts a mark of a stem of 1 to 8 letters at each byte before its
/// U+0004. It cuts in the root and in a dependency. A cut right after the mark of a package leaves
/// an empty name with its prefix.
#[test]
fn a_cut_mark_of_a_stem_keeps_the_text_after_the_cut() {
    let ids = [pkg_at("a", "1", "s").id, pkg_at("b", "1", "s").id];
    let e = |own: Option<&str>, s: &str| expand_in(&ids, own, s).into_owned();
    let cut = |t: &str, j: usize| format!("x {}... tail", &t[..j]);
    assert_eq!(e(None, "x \u{3}cs"), "x ");
    for n in 1..=8 {
        let stem = "s".repeat(n);
        let full = stemmed(&stem, "T");
        for j in 1..=n + 1 {
            for own in [None, Some(stem.as_str())] {
                assert_eq!(e(own, &cut(&full, j)), "x ... tail", "{n} {j} {own:?}");
            }
        }
        let dep = mark(1, &full);
        for j in 1..=n + 4 {
            let expected = if j == 3 {
                "x a::... tail"
            } else {
                "x ... tail"
            };
            assert_eq!(e(None, &cut(dep.as_ref(), j)), expected, "{n} {j}");
        }
    }
}
