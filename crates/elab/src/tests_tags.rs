// SPDX-License-Identifier: Apache-2.0
//! The tag check of section 7.5 (slice 6b), as the tests of Lean `Source.Test.Tags` check it: the
//! targets of "Crossing", the mix of "Mixed domains", their positions, the order of the walk,
//! the accepted cases, and the count of the core nodes that the check charges.

use crate::tags::node_count;
use crate::tests_elab::load;
use crate::tests_flatten::{lowered, sil};
use crate::{Budget, Failure, elaborate};
use core_ir::ast::Item;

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
