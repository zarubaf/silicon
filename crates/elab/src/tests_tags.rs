// SPDX-License-Identifier: Apache-2.0
//! The tag check of section 7.5 (slice 6b), as the tests of Lean `Source.Test.Tags` check it: the
//! targets of "Crossing", the mix of "Mixed domains", their positions, the order of the walk,
//! the accepted cases, and the count of the core nodes that the check charges.

use crate::tags::{Deps, infer, node_count};
use crate::tests_elab::{load, load_with_map};
use crate::tests_flatten::{lowered, lowered_in, sil};
use crate::{Budget, Failure, check, elaborate};
use core_ir::ast::Item;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

/// A module `T` with the domains `a` and `b`, the declarations of `Two`, and the body `body`.
fn two(body: &str) -> String {
    format!(
        "module T() domains(a, b) {{\n    input x: UInt[8] in a;\n    input z: UInt[8] in b;\n    \
         output p: UInt[8] in a;\n    output q: UInt[8] in b;\n    reg r: UInt[8] in a = 0;\n    \
         reg s: UInt[8] in b = 1;\n{body}}}\n"
    )
}

/// The rest of the bindings of `Two`, after the lines `first`.
fn rest(first: &str) -> String {
    format!("{first}    s := s +% z;\n    p := r;\n    q := s;\n")
}

/// The code and the position of the error, or `ok`.
fn said(src: &str) -> String {
    let out = sil(src, "T()");
    if out.starts_with("(design") {
        "ok".to_owned()
    } else {
        out
    }
}

#[test]
fn the_example_two_passes() {
    assert_eq!(said(&two(&rest("    r := x;\n"))), "ok");
}

/// A module without a `domains` clause names its one formal `clock` (section 5.6): in an
/// annotation, in a local, in `reset`, and on the right side of a map entry.
#[test]
fn the_implicit_domain_clock_is_a_domain_value() {
    let src = "module C() domains(k) {\n    output q: Bool;\n    reg c: Bool in k = false;\n    \
               c := !c;\n    q := c;\n}\nmodule T() {\n    output y: Bool in clock;\n    \
               output z: Bool;\n    let d = clock;\n    reg r: Bool in d = false;\n    \
               instance u = C() with { k = clock };\n    r := u.q;\n    y := r;\n    \
               z := reset(clock);\n}\n";
    let out = sil(src, "T()");
    assert!(
        out.contains("(k$0clk clock$0clk) (k$0rst clock$0rst)"),
        "{out}"
    );
    assert!(out.contains("(assign z clock$0rst)"), "{out}");
    // A symbol of another name would make the reset input of that name.
    let first = "fn rst(d: Domain) -> Bool {\n    return reset(d);\n}\nmodule T() {\n    \
                 output y: Bool;\n    y := rst(clock);\n}\n";
    assert!(sil(first, "T()").contains("clock$0rst)"));
}

#[test]
fn a_crossing_is_at_its_statement() {
    assert_eq!(said(&two(&rest("    r := z;\n"))), "S024 8:5");
    assert_eq!(
        said(&two(
            "    r := x;\n    s := s +% z;\n    p := r;\n    q := r;\n"
        )),
        "S024 11:5"
    );
    let wire = "    r := x;\n    wire w: UInt[8] in b;\n    w := x;\n";
    assert_eq!(said(&two(&rest(wire))), "S024 10:5");
}

#[test]
fn a_mix_is_at_its_source_node() {
    assert_eq!(
        said(&two(
            "    r := x;\n    s := s +% z;\n    p := r +% s;\n    q := s;\n"
        )),
        "S024 10:10"
    );
    assert_eq!(
        said(&two(&rest("    r := x;\n    let t = r +% s;\n"))),
        "S024 9:13"
    );
    let reset = "    r := if (reset(b)) { x } else { r };\n";
    assert_eq!(said(&two(&rest(reset))), "S024 8:10");
}

#[test]
fn a_wire_without_a_domain_takes_the_tag_of_its_value() {
    let body = "    wire w: UInt[8];\n    w := z;\n    r := w;\n";
    assert_eq!(said(&two(&rest(body))), "S024 10:5");
}

#[test]
fn the_walk_takes_the_canonical_order() {
    // A `let` comes before a `next`, and a `next` before an `assign`.
    assert_eq!(
        said(&two(&rest("    r := z;\n    let t = r +% s;\n"))),
        "S024 9:13"
    );
    assert_eq!(
        said(&two(
            "    r := z;\n    s := s +% z;\n    p := r;\n    q := r;\n"
        )),
        "S024 8:5"
    );
}

#[test]
fn a_memory_checks_its_requests_at_the_calls() {
    let mem = |raddr: &str, data: &str| {
        two(&format!(
            "    r := x;\n    s := s +% z;\n    mem m: [UInt[8]; 256] in a;\n    let v = \
             m.read_port({raddr}, true);\n    m.write_port(x, {data}, true);\n    p := v.data;\n    \
             q := s;\n"
        ))
    };
    assert_eq!(said(&mem("x", "r")), "ok");
    assert_eq!(said(&mem("z", "r")), "S024 11:13");
    assert_eq!(said(&mem("x", "z")), "S024 12:5");
}

#[test]
fn constants_and_resets_pass() {
    let body =
        "    r := 7;\n    s := s +% z;\n    p := if (reset(a)) { r } else { 0 };\n    q := s;\n";
    assert_eq!(said(&two(body)), "ok");
}

#[test]
fn the_output_of_a_combinational_child_has_the_tag_of_its_dependencies() {
    let child = "module C() domains() {\n    input i: UInt[8];\n    output o: UInt[8];\n    \
                 o := i;\n}\n";
    let body = "    instance u = C();\n    u.i := z;\n    r := u.o;\n";
    assert_eq!(said(&format!("{child}{}", two(&rest(body)))), "S024 15:5");
}

/// A child `C` without a domain: `o` reads `i` and `j`, and `k` reads `i`. `T` starts on line 9.
const MIXER: &str = "module C() domains() {\n    input i: UInt[8];\n    input j: UInt[8];\n    \
                     output o: UInt[8];\n    output k: UInt[8];\n    o := i +% j;\n    \
                     k := i;\n}\n";

/// The code, the position, and the message of the error of the lowering, or `ok`.
fn report(src: &str) -> String {
    let file = load(src).unwrap();
    let design = elaborate(&file, "T()", parse::DEFAULT_SYNTAX_DEPTH, Budget::default())
        .unwrap()
        .unwrap();
    match design.lower().unwrap() {
        Ok(_) => "ok".to_owned(),
        Err(Failure::Source(e)) => format!("{} {}:{} {}", e.code, e.pos.line, e.pos.col, e.message),
        Err(Failure::Defect(m)) => format!("defect {m}"),
    }
}

#[test]
fn a_combinational_child_mixes_at_its_instance() {
    let first = |i: &str, j: &str| {
        format!(
            "{MIXER}{}",
            two(&rest(&format!(
                "    instance u = C();\n    u.i := {i};\n    u.j := {j};\n    r := x;\n"
            )))
        )
    };
    let text = |a: &str, b: &str| {
        format!(
            "S024 16:5 the output `o` of the combinational child `u` mixes the domain `{a}` and \
             the domain `{b}`; compute it in one domain, or cross through an extern input with a \
             `crossing` entry"
        )
    };
    assert_eq!(report(&first("x", "z")), text("a", "b"));
    // The domains of the message come in the port order of the inputs.
    assert_eq!(report(&first("z", "x")), text("b", "a"));
    // A child used in one domain passes.
    let one = "    instance u = C();\n    u.i := x;\n    u.j := x;\n    r := u.o +% u.k;\n";
    assert_eq!(said(&format!("{MIXER}{}", two(&rest(one)))), "ok");
}

#[test]
fn the_dependencies_are_by_output() {
    let split = "module D() domains() {\n    input i: UInt[8];\n    input j: UInt[8];\n    \
                 output o: UInt[8];\n    output k: UInt[8];\n    o := i;\n    k := j;\n}\n";
    let body = |r: &str, s: &str| {
        format!(
            "{split}{}",
            two(&format!(
                "    instance u = D();\n    u.i := x;\n    u.j := z;\n    r := {r};\n    \
                 s := s +% {s};\n    p := r;\n    q := s;\n"
            ))
        )
    };
    assert_eq!(said(&body("u.o", "u.k")), "ok");
    assert_eq!(said(&body("u.k", "z")), "S024 19:5");
}

#[test]
fn a_nested_child_carries_its_dependencies() {
    let nested = "module N() domains() {\n    input i: UInt[8];\n    output o: UInt[8];\n    \
                  o := i;\n}\nmodule W() domains() {\n    input i: UInt[8];\n    \
                  input j: UInt[8];\n    output o: UInt[8];\n    output k: UInt[8];\n    \
                  instance n = N();\n    n.i := i;\n    o := n.o;\n    k := j;\n}\n";
    let body = |r: &str, s: &str| {
        format!(
            "{nested}{}",
            two(&format!(
                "    instance w = W();\n    w.i := z;\n    w.j := x;\n    r := {r};\n    \
                 s := s +% {s};\n    p := r;\n    q := s;\n"
            ))
        )
    };
    assert_eq!(said(&body("w.o", "z")), "S024 26:5");
    assert_eq!(said(&body("w.k", "w.o")), "ok");
}

#[test]
fn a_mapped_child_checks_its_own_combinational_child() {
    let src = "module Inv() domains() {\n    input a: Bool;\n    output y: Bool;\n    \
               y := a;\n}\nmodule M() domains(c, d) {\n    input i: Bool in c;\n    \
               output o: Bool in d;\n    instance w = Inv();\n    w.a := i;\n    \
               o := w.y;\n}\nmodule T() domains(a, b) {\n    input x: Bool in a;\n    \
               output z: Bool in b;\n    instance m = M() with { c = a, d = b };\n    \
               m.i := x;\n    z := m.o;\n}\n";
    assert_eq!(said(src), "S024 11:5");
}

/// The child `Cnt` with the one formal `clock`: seven lines before the module `T`, whose body then
/// starts on line 15.
const CNT: &str = "module Cnt() {\n    input en: Bool;\n    output q: UInt[4];\n    \
                   reg c: UInt[4] = 0;\n    c := if (en) { c +% 1 } else { c };\n    q := c;\n}\n";

#[test]
fn a_map_gives_the_inputs_of_a_child_their_domains() {
    let body = |map: &str, value: &str| {
        let first = format!(
            "    instance u = Cnt() with {{ clock = {map} }};\n    u.en := {value} == 0;\n    \
             r := x;\n"
        );
        format!("{CNT}{}", two(&rest(&first)))
    };
    assert_eq!(said(&body("a", "x")), "ok");
    assert_eq!(said(&body("b", "z")), "ok");
    assert_eq!(said(&body("a", "z")), "S024 16:5");
    assert_eq!(said(&body("b", "r")), "S024 16:5");
}

#[test]
fn a_map_gives_the_outputs_of_a_child_their_domains() {
    let wire = |map: &str| {
        let first = format!(
            "    instance u = Cnt() with {{ clock = {map} }};\n    u.en := reset({map});\n    \
             r := x;\n    wire w: Bool in a;\n    w := u.q == 0;\n"
        );
        format!("{CNT}{}", two(&rest(&first)))
    };
    assert_eq!(said(&wire("a")), "ok");
    assert_eq!(said(&wire("b")), "S024 19:5");
    let mix = "    instance u = Cnt() with { clock = b };\n    u.en := reset(b);\n    \
               r := if (u.q == 0) { x } else { r };\n";
    assert_eq!(said(&format!("{CNT}{}", two(&rest(mix)))), "S024 17:10");
}

#[test]
fn the_charge_counts_each_core_node() {
    let (_, l) = lowered(&two(&rest("    r := x;\n")), "T()", u64::MAX / 2).unwrap();
    let Some(Item::Module(m)) = l.design.items.first() else {
        panic!("no module");
    };
    // The module, 8 ports, 2 registers with a reset, a reference, and a constant each, the
    // `next` of `r` and of `s`, and the two outputs.
    assert_eq!(node_count(m), 1 + 8 + 2 * 4 + 2 + 4 + 2 + 2);
}

/// The dependencies of the search of `tags::infer` and of `core_ir::deps::infer` (by the
/// checker) for each module of `design`, by leaf. The result is the number of modules compared.
fn agree(design: &core_ir::ast::Design, typed: &core_ir::typed::Design, file: &str) -> usize {
    let mut known: BTreeMap<String, Deps> = BTreeMap::new();
    let mut compared = 0;
    for item in &design.items {
        match item {
            Item::Extern(x) => {
                let deps = x
                    .deps
                    .iter()
                    .map(|d| {
                        let ins = d.ins.iter().map(|i| i.text.clone()).collect();
                        (d.out.text.clone(), ins)
                    })
                    .collect();
                known.insert(x.name.text.clone(), deps);
            }
            Item::Module(m) => {
                let mut fuel = u64::MAX;
                let ours = infer(m, &|k: &str| known.get(k), &mut fuel).unwrap();
                let core = typed
                    .modules()
                    .iter()
                    .find(|t| t.name() == m.name.text)
                    .unwrap();
                let theirs: BTreeMap<String, BTreeSet<String>> = core
                    .outputs()
                    .iter()
                    .zip(core.deps())
                    .map(|(o, ds)| {
                        let ins = ds
                            .iter()
                            .map(|i| core.inputs()[i.index()].name.clone())
                            .collect();
                        (o.name.clone(), ins)
                    })
                    .collect();
                let mine: BTreeMap<String, BTreeSet<String>> = ours
                    .iter()
                    .map(|(o, ins)| (o.clone(), ins.iter().cloned().collect()))
                    .collect();
                assert_eq!(mine, theirs, "{file}: module {}", m.name.text);
                known.insert(m.name.text.clone(), ours);
                compared += 1;
            }
        }
    }
    compared
}

/// The oracle of the search of the tag check: for each design of the `check`, `elab`, `run`, and
/// `corpus` suites that passes the core checker, the dependencies of `tags::infer` equal those
/// of the core IR on each module, by leaf.
#[test]
fn the_search_of_the_dependencies_equals_the_core_ir() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/source");
    let mut compared = 0;
    // The number of files skipped for each reason.
    let (mut no_top, mut error, mut package, mut lowering, mut core) = (0, 0, 0, 0, 0);
    for suite in ["check", "elab", "run", "corpus"] {
        let mut paths: Vec<PathBuf> = std::fs::read_dir(root.join(suite))
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|x| x == "si"))
            .collect();
        paths.sort();
        for path in paths {
            let src = std::fs::read_to_string(&path).unwrap();
            // A file with an expected error has no design to compare.
            let Some(top) = src.lines().find_map(|l| l.strip_prefix("// TOP ")) else {
                no_top += 1;
                continue;
            };
            if src.contains("expected-error") {
                error += 1;
                continue;
            }
            let dir = path.parent().unwrap();
            let map = src
                .lines()
                .find_map(|l| l.strip_prefix("// DEPS "))
                .map_or_else(String::new, |d| {
                    std::fs::read_to_string(dir.join(d.trim())).unwrap()
                });
            // A map with a package needs the files of the package, which this test does not load.
            if map.contains("(package") {
                package += 1;
                continue;
            }
            let file = load_with_map(&src, &map);
            let Ok((_, l)) = lowered_in(file, top.trim(), Budget::default().fuel) else {
                lowering += 1;
                continue;
            };
            let Ok(typed) = check(&l.design) else {
                core += 1;
                continue;
            };
            compared += agree(&l.design, &typed, &path.display().to_string());
        }
    }
    eprintln!("the search equals the core IR on {compared} modules");
    eprintln!(
        "skipped: {no_top} without a top, {error} with an expected error, {package} with a \
         package, {lowering} that do not lower, {core} that the core checker rejects"
    );
    // A file with an expected error has no design, so that count grows with the `check` suite. The
    // other reasons are rare, and a growth beyond these counts fails the test.
    assert!(no_top == 0, "{no_top} files without a top");
    assert!(package <= 27, "{package} files with a package");
    assert!(lowering <= 1, "{lowering} files that do not lower");
    assert!(core == 0, "{core} files that the core checker rejects");
    assert!(compared > 100, "only {compared} modules compared");
}
