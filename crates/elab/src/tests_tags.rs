// SPDX-License-Identifier: Apache-2.0
//! The tag check of section 7.5 (slice 6b), as the tests of Lean `Source.Test.Tags` check it: the
//! targets of "Crossing", the mix of "Mixed domains", their positions, the order of the walk,
//! the accepted cases, and the count of the core nodes that the check charges.

use crate::tags::node_count;
use crate::tests_flatten::{lowered, sil};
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
fn constants_resets_and_combinational_children_pass() {
    let body =
        "    r := 7;\n    s := s +% z;\n    p := if (reset(a)) { r } else { 0 };\n    q := s;\n";
    assert_eq!(said(&two(body)), "ok");
    let child = "module C() domains() {\n    input i: UInt[8];\n    output o: UInt[8];\n    \
                 o := i;\n}\n";
    let body = "    instance u = C();\n    u.i := z;\n    r := u.o;\n";
    assert_eq!(said(&format!("{child}{}", two(&rest(body)))), "ok");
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
