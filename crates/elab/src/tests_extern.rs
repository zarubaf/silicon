// SPDX-License-Identifier: Apache-2.0
//! The cases of `Silicon.Source.Test.Extern` in Lean: the run of an extern module at each
//! `instance`, the checks of its entry in the order of section 5.6 with their positions, its
//! lowering to a core extern with `deps` (section 7.5), and its name map line. The map holds the
//! extern entries of each test.

use crate::{Abort, Budget, Failure, elaborate};
use core_ir::text::{canonicalize, print};
use parse::ast::Pos;
use resolve::Workspace;
use std::fmt::Write as _;

/// The extern entry of the key `k` with the external name `n`, the clock name, the reset name,
/// and the `deps` field.
fn entry(
    k: &str,
    n: &str,
    clock: Option<&str>,
    reset: Option<&str>,
    deps: &[(&str, &[&str])],
) -> package::Extern {
    let at = Pos::root(0, 0);
    package::Extern {
        key: k.to_owned(),
        key_pos: at,
        name: n.to_owned(),
        name_pos: at,
        clock: clock.map(|c| (c.to_owned(), at)),
        reset: reset.map(|r| (r.to_owned(), at)),
        deps: deps
            .iter()
            .map(|(o, is)| package::Dep {
                output: (*o).to_owned(),
                output_pos: at,
                inputs: is.iter().map(|i| ((*i).to_owned(), at)).collect(),
            })
            .collect(),
        domains: Vec::new(),
        crossings: Vec::new(),
    }
}

/// The checked file of `src` with the entries `es`.
fn file(src: &str, es: &[package::Extern]) -> resolve::Resolved {
    let mut w = Workspace::from(parse::parse(src).unwrap());
    for e in es {
        w.externs.insert(e.key.clone(), e.clone());
    }
    let resolved = resolve::resolve_files(w).ok().unwrap();
    typeck::check(resolved).ok().unwrap()
}

/// The elaboration of `src` with the top `top`, or `usage`, or the error as `CODE LINE:COL
/// MESSAGE`.
fn elaborated(src: &str, es: &[package::Extern], top: &str) -> Result<crate::Design, String> {
    let f = file(src, es);
    match elaborate(&f, top, parse::DEFAULT_SYNTAX_DEPTH, Budget::default()) {
        Ok(Ok(d)) => Ok(d),
        Ok(Err(e)) => Err(format!(
            "{} {}:{} {}",
            e.code, e.pos.line, e.pos.col, e.message
        )),
        Err(Abort::Usage(_)) => Err("usage".to_owned()),
        Err(e) => panic!("{e:?}"),
    }
}

/// The canonical core text of `src` with the top `Top`, or its first error.
fn core(src: &str, es: &[package::Extern]) -> String {
    let d = match elaborated(src, es, "Top") {
        Ok(d) => d,
        Err(e) => return e,
    };
    match d.lower().unwrap() {
        Ok(l) => match crate::check(&l.design) {
            Ok(_) => print(&canonicalize(&l.design)),
            Err(Failure::Source(e)) => format!("{} {}:{}", e.code, e.pos.line, e.pos.col),
            Err(Failure::Defect(m)) => format!("defect {m}"),
        },
        Err(Failure::Source(e)) => format!("{} {}:{} {}", e.code, e.pos.line, e.pos.col, e.message),
        Err(Failure::Defect(m)) => format!("defect {m}"),
    }
}

fn has(s: &str, sub: &str) -> bool {
    s.contains(sub)
}

/// A clocked SRAM macro, and a parent that connects it. The parent has the domain `clock`.
const SRAM: &str = "extern module S() domains(clk) = \"v::sram\" {\n  input addr: UInt[10];\n  \
    output rdata: UInt[32];\n}\n";
const TOP: &str = "module Top() {\n  input a: UInt[10];\n  output d: UInt[32];\n  \
    instance u = S();\n  u.addr := a;\n  d := u.rdata;\n}\n";

fn with_reset() -> package::Extern {
    entry(
        "v::sram",
        "sram",
        Some("CLK"),
        Some("RST"),
        &[("rdata", &[])],
    )
}

fn sram_top() -> String {
    format!("{SRAM}{TOP}")
}

#[test]
fn one_domain_with_a_reset_and_declared_deps() {
    let o = core(&sram_top(), &[with_reset()]);
    for part in [
        "(extern sram",
        "(input CLK clock)",
        "(input RST (bits 1))",
        "(input addr (bits 10))",
        "(output rdata (bits 32))",
        "(deps rdata ())",
        "(CLK clock$0clk)",
        "(RST clock$0rst)",
    ] {
        assert!(has(&o, part), "{part}\n{o}");
    }
}

#[test]
fn one_domain_without_a_reset_has_no_reset_connection() {
    let e = entry("v::sram", "sram", Some("CLK"), None, &[("rdata", &[])]);
    let o = core(&sram_top(), &[e]);
    assert!(has(&o, "(input CLK clock)") && !has(&o, "RST"), "{o}");
}

#[test]
fn missing_deps_depend_on_each_input_and_not_on_the_clock() {
    let e = entry("v::sram", "sram", Some("CLK"), Some("RST"), &[]);
    assert!(has(&core(&sram_top(), &[e]), "(deps rdata (addr))"));
}

#[test]
fn an_extern_without_a_domain_has_no_clock_port() {
    let src = "extern module A() domains() = \"k::a\" {\n  input a: UInt[4];\n  input b: Bool;\n  \
        output y: UInt[4];\n}\nmodule Top() domains() {\n  input p: UInt[4];\n  input q: Bool;\n  \
        output o: UInt[4];\n  instance u = A();\n  u.a := p;\n  u.b := q;\n  o := u.y;\n}\n";
    let o = core(src, &[entry("k::a", "xa", None, None, &[])]);
    assert!(
        has(&o, "(extern xa") && has(&o, "(deps y (a b))") && !has(&o, "clock"),
        "{o}"
    );
}

/// Two instances and two items with equal ports give one core extern.
const TWICE: &str = "extern module R() domains(c) = \"v::sram\" {\n  output rdata: UInt[32];\n  \
    input addr: UInt[10];\n}\nmodule Top() {\n  input a: UInt[10];\n  output d: UInt[32];\n  \
    output e: UInt[32];\n  instance u = S();\n  instance v = R();\n  u.addr := a;\n  \
    v.addr := a;\n  d := u.rdata;\n  e := v.rdata;\n}\n";

#[test]
fn a_shared_key_gives_one_core_extern() {
    let src = format!("{SRAM}{TWICE}");
    let o = core(&src, &[with_reset()]);
    assert_eq!(o.matches("(extern sram").count(), 1, "{o}");
    assert!(has(&o, "(inst u sram") && has(&o, "(inst v sram"), "{o}");
}

#[test]
fn the_name_map_has_one_extern_line_for_the_first_item() {
    let src = format!("{SRAM}{TWICE}");
    let d = elaborated(&src, &[with_reset()], "Top").unwrap();
    assert_eq!(
        d.name_map(&[]),
        "(module Top root Top () root 9 1)\n(extern sram root S \"v::sram\" root 1 1)\n"
    );
}

/// The file `extern_shared_key.si` of the `elab` suite. The suite compares the name maps of both
/// front ends, and this test pins its one extern line: the item `S` of the first instantiation.
#[test]
fn the_name_map_of_the_shared_key_file_has_one_extern_line() {
    let src = include_str!("../../../tests/source/elab/extern_shared_key.si");
    let map = include_str!("../../../tests/source/packages/extern_shared_key.deps");
    let f = crate::tests_elab::load_with_map(src, map).unwrap();
    let Ok(Ok(d)) = elaborate(&f, "M", parse::DEFAULT_SYNTAX_DEPTH, Budget::default()) else {
        panic!("the file does not elaborate");
    };
    let names = d.name_map(&[]);
    assert_eq!(names.matches("(extern ").count(), 1, "{names}");
    assert!(
        has(&names, "(extern sram root S \"v::sram\" root 15 1)\n"),
        "{names}"
    );
}

/// The first error of `src`, with its message.
fn error(src: &str, es: &[package::Extern]) -> String {
    core(src, es)
}

fn dep_entry(deps: &[(&str, &[&str])]) -> package::Extern {
    entry("v::sram", "sram", Some("CLK"), None, deps)
}

#[test]
fn the_checks_of_an_entry_run_in_the_order_of_the_spec() {
    let s = sram_top();
    let at = "S023 8:3 ";
    assert_eq!(
        error(&s, &[entry("v::sram", "sram", None, None, &[])]),
        format!(
            "{at}the extern module `S` has the domain `clk`, but the entry of `\"v::sram\"` has \
             no clock port; add `(clock NAME)` to the entry"
        )
    );
    let no_domain = "extern module S() domains() = \"v::sram\" {\n  input addr: UInt[10];\n  \
        output rdata: UInt[32];\n}\n";
    for e in [
        entry("v::sram", "sram", None, Some("RST"), &[]),
        entry("v::sram", "sram", Some("CLK"), None, &[]),
    ] {
        assert_eq!(
            error(&format!("{no_domain}{TOP}"), &[e]),
            format!(
                "{at}the extern module `S` has no domain, but the entry of `\"v::sram\"` names a \
                 clock or a reset port; empty `(clock)` and `(reset)`, or give the extern a domain"
            )
        );
    }
    let missing = |u: &str| {
        format!(
            "{at}the extern `\"v::sram\"` lists `{u}` in its dependencies, but `S` has no such \
             port; fix the map entry, or declare the port"
        )
    };
    assert_eq!(error(&s, &[dep_entry(&[("q", &[])])]), missing("q"));
    assert_eq!(
        error(&s, &[dep_entry(&[("rdata", &["zz"])])]),
        missing("zz")
    );
    assert_eq!(
        error(&s, &[dep_entry(&[("addr", &[])])]),
        format!(
            "{at}the extern `\"v::sram\"` lists the input `addr` of `S` as an output in its \
             dependencies; list each output once, with its inputs after it"
        )
    );
    assert_eq!(
        error(&s, &[dep_entry(&[("rdata", &["rdata"])])]),
        format!(
            "{at}the extern `\"v::sram\"` lists the output `rdata` of `S` as an input in its \
             dependencies; list only inputs in the inner list of an output"
        )
    );
    assert_eq!(
        error(&s, &[dep_entry(&[("rdata", &[]), ("rdata", &[])])]),
        format!(
            "{at}the extern `\"v::sram\"` lists the output `rdata` twice in its dependencies; \
             give each output one list"
        )
    );
    assert_eq!(
        error(&s, &[dep_entry(&[("rdata", &["addr", "addr"])])]),
        format!(
            "{at}the extern `\"v::sram\"` lists the input `addr` twice for one output; list each \
             input once"
        )
    );
    // The domain comes before `deps`, and `deps` before the port names.
    assert!(error(&s, &[entry("v::sram", "sram", None, None, &[("q", &[])])]).contains("no clock"));
    let named = entry("v::sram", "sram", Some("addr"), None, &[("q", &[])]);
    assert_eq!(error(&s, &[named]), missing("q"));
}

#[test]
fn a_clock_or_reset_name_that_equals_a_port_is_at_the_port() {
    let s = sram_top();
    let taken = |r: &str, n: &str| {
        format!(
            "the {r} name `{n}` in the entry of `\"v::sram\"` is also a port of `S`; rename the \
             port, or change the name in the map"
        )
    };
    let e = entry("v::sram", "sram", Some("addr"), None, &[]);
    assert_eq!(
        error(&s, &[e]),
        format!("S019 2:3 {}", taken("clock", "addr"))
    );
    let e = entry("v::sram", "sram", Some("CLK"), Some("rdata"), &[]);
    assert_eq!(
        error(&s, &[e]),
        format!("S019 3:3 {}", taken("reset", "rdata"))
    );
}

#[test]
fn other_ports_for_one_key_are_s019_at_the_second_instance() {
    let src = format!(
        "{SRAM}extern module R() domains(c) = \"v::sram\" {{\n  input addr: UInt[11];\n  \
         output rdata: UInt[32];\n}}\nmodule Top() {{\n  instance u = S();\n  instance v = R();\n}}\n"
    );
    assert_eq!(
        error(&src, &[with_reset()]),
        "S019 11:3 the extern `\"v::sram\"` has other ports here than at 10:3; declare one \
         interface for each key"
    );
}

#[test]
fn an_external_name_equal_to_an_emitted_name_is_s019_in_both_orders() {
    let clash = |first: bool| {
        let (a, b) = if first {
            ("  instance m = sram();\n", "  instance u = S();\n")
        } else {
            ("  instance u = S();\n", "  instance m = sram();\n")
        };
        format!(
            "{SRAM}module sram() {{\n}}\nmodule Top() {{\n  input a: UInt[10];\n  output d: UInt[32];\n\
             {a}{b}  u.addr := a;\n  d := u.rdata;\n}}\n"
        )
    };
    assert_eq!(
        error(&clash(true), &[with_reset()]),
        "S019 11:3 the external name `sram` of `\"v::sram\"` is also the emitted name of `sram` \
         at 10:3; give the extern another name in the map, or rename the module"
    );
    assert_eq!(
        error(&clash(false), &[with_reset()]),
        "S019 11:3 the emitted name `sram` of `sram` is also the external name of `\"v::sram\"` \
         at 10:3; rename the module, or give the extern another name in the map"
    );
}

#[test]
fn the_body_checks_the_port_types_the_port_names_and_the_helpers() {
    let r = [with_reset()];
    let top = "module Top() {\n  instance u = S();\n}\n";
    let e = error(
        &format!(
            "type W = [Bool; 2];\nextern module S() domains(clk) = \"v::sram\" {{\n  input addr: \
             W;\n}}\n{top}"
        ),
        &r,
    );
    assert!(
        e.starts_with("S010 3:15 the port `addr` of an extern module has the type `[Bool; 2]`"),
        "{e}"
    );
    let e = error(
        &format!("extern module S() domains(clk) = \"v::sram\" {{\n  input mux: Bool;\n}}\n{top}"),
        &r,
    );
    assert_eq!(
        e,
        "S022 2:9 the port `mux` of an extern module is a core keyword, so its core name \
         changes; choose a port name that is not a core keyword"
    );
    let e = error(
        &format!(
            "fn h() -> () {{\n  input z: Bool;\n  return ();\n}}\nextern module S() \
             domains(clk) = \"v::sram\" {{\n  h();\n}}\n{top}"
        ),
        &r,
    );
    assert_eq!(
        e,
        "S011 2:3 the extern module `S` makes no hardware, but its body reaches this input in \
         `h`; declare only ports and static values in an extern module"
    );
}

#[test]
fn a_top_that_names_an_extern_is_a_usage_error() {
    let e = elaborated(&sram_top(), &[with_reset()], "S").err();
    assert_eq!(e.as_deref(), Some("usage"));
}

/// The work of the checks and of the lowering of an extern with `n` input ports and a `deps` field
/// that lists all of them, at two instances: the counter `externed`.
fn extern_work(n: usize) -> u64 {
    let ports = (0..n).fold(String::new(), |mut out, i| {
        let _ = writeln!(out, "  input a{i}: Bool;");
        out
    });
    let binds = |u: &str| {
        (0..n).fold(String::new(), |mut out, i| {
            let _ = writeln!(out, "  {u}.a{i} := p;");
            out
        })
    };
    let src = format!(
        "extern module B() domains(clk) = \"k\" {{\n{ports}  output y: Bool;\n}}\n\
         module Top() {{\n  input p: Bool;\n  output o: Bool;\n  instance u = B();\n  \
         instance v = B();\n{}{}  o := u.y;\n}}\n",
        binds("u"),
        binds("v")
    );
    let names: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
    let listed: Vec<&str> = names.iter().map(String::as_str).collect();
    let e = entry("k", "xk", Some("CK"), None, &[("y", &listed)]);
    let d = elaborated(&src, &[e], "Top").unwrap();
    let before = crate::counters::last().externed;
    assert!(d.lower().unwrap().is_ok());
    let after = crate::counters::last().externed;
    assert!(after > before);
    after
}

/// The checks of the entry and the lowering of an extern visit each port and each name of `deps`
/// a constant number of times for each instance, so the work doubles with the ports.
#[test]
fn the_work_of_an_extern_is_linear_in_its_ports_and_deps() {
    let (small, large) = (extern_work(100), extern_work(200));
    assert!(small >= 100, "{small}");
    assert!(large <= 2 * small + 16, "{small} {large}");
}

/// The extern `Sync2` of the CDC example of section 7.5 with the domain of `d` and of `q`.
fn sync2(d: &str, q: &str) -> String {
    format!(
        "extern module Sync2() domains(src, dst) = \"vendor::sync2\" {{\n  input d: Bool in {d};\n  \
         output q: Bool in {q};\n}}\n"
    )
}

/// The parent of the CDC example, named `Top`.
const CDC: &str = "module Top() domains(a, b) {\n  input x: Bool in a;\n  output y: Bool in b;\n  \
    reg ra: Bool in a = false;\n  ra := x;\n  instance s = Sync2() with { src = a, dst = b };\n  \
    s.d := ra;\n  y := s.q;\n}\n";

fn dom(n: &str, c: Option<&str>, r: Option<&str>) -> package::DomainField {
    let at = Pos::root(0, 0);
    package::DomainField {
        name: n.to_owned(),
        name_pos: at,
        clock: c.map(|c| (c.to_owned(), at)),
        reset: r.map(|r| (r.to_owned(), at)),
    }
}

fn cross(u: &str, f: &str, t: &str) -> package::Crossing {
    let at = Pos::root(0, 0);
    package::Crossing {
        input: u.to_owned(),
        input_pos: at,
        src: f.to_owned(),
        src_pos: at,
        dst: t.to_owned(),
        dst_pos: at,
    }
}

/// The entry of `Sync2` with the crossings `cs`, the domain fields `ds`, and the `deps` field.
fn sync2_entry(
    cs: &[(&str, &str, &str)],
    ds: Option<Vec<package::DomainField>>,
    deps: &[(&str, &[&str])],
) -> package::Extern {
    let mut e = entry("vendor::sync2", "sync2", None, None, deps);
    e.domains = ds.unwrap_or_else(|| {
        vec![
            dom("src", Some("CLK_S"), None),
            dom("dst", Some("CLK_D"), Some("RST_D")),
        ]
    });
    e.crossings = cs.iter().map(|(u, f, t)| cross(u, f, t)).collect();
    e
}

const D: (&str, &str, &str) = ("d", "src", "dst");
const Q: &[(&str, &[&str])] = &[("q", &[])];

fn cdc(e: package::Extern) -> String {
    core(&format!("{}{CDC}", sync2("dst", "dst")), &[e])
}

#[test]
fn the_cdc_example_lowers_with_the_clocks_of_each_domain() {
    let o = cdc(sync2_entry(&[D], None, Q));
    for part in [
        "(inst s sync2 (CLK_S a$0clk) (CLK_D b$0clk) (RST_D b$0rst) (d ra))",
        "(input CLK_S clock)\n    (input CLK_D clock)\n    (input RST_D (bits 1))\n    (input d",
        "(deps q ())",
    ] {
        assert!(has(&o, part), "{part} in {o}");
    }
    // Without the crossing, the connection of `d` crosses from `a` to `b`.
    assert!(cdc(sync2_entry(&[], None, Q)).starts_with("S024 11:"));
}

#[test]
fn the_checks_of_a_crossing_entry_run_in_the_order_of_the_spec() {
    let k = "vendor::sync2";
    let cases: Vec<(package::Extern, String)> = vec![
        (
            entry(k, "sync2", Some("C"), None, Q),
            "S023 10:3 the extern module `Sync2` has 2 domains, but".to_owned(),
        ),
        (
            sync2_entry(
                &[],
                Some(vec![
                    dom("dst", Some("CLK_D"), None),
                    dom("src", Some("CLK_S"), None),
                ]),
                Q,
            ),
            "S023 10:3 the extern module `Sync2` has 2 domains, but".to_owned(),
        ),
        (
            sync2_entry(
                &[],
                Some(vec![dom("src", Some("CLK_S"), None), dom("dst", None, None)]),
                Q,
            ),
            "S023 10:3 the extern module `Sync2` has the domain `dst`, but".to_owned(),
        ),
        (
            sync2_entry(&[("d", "src", "src")], None, Q),
            "S023 10:3 the crossing of `d` in `\"vendor::sync2\"` goes from `src` to `src`".to_owned(),
        ),
        (
            sync2_entry(&[("d", "src", "zz")], None, Q),
            "S023 10:3 the crossing of `d` in `\"vendor::sync2\"` goes from `src` to `zz`".to_owned(),
        ),
        (
            sync2_entry(&[("d", "dst", "src")], None, Q),
            "S023 10:3 the crossing of `\"vendor::sync2\"` names `d`, but `Sync2` has no input `d` in the domain `src`".to_owned(),
        ),
        (
            sync2_entry(&[("q", "src", "dst")], None, Q),
            "S023 10:3 the crossing of `\"vendor::sync2\"` names `q`, but `Sync2` has no input `q` in the domain `dst`".to_owned(),
        ),
        (
            sync2_entry(&[D, D], None, Q),
            "S023 10:3 the entry of `\"vendor::sync2\"` has two crossings of the input `d`".to_owned(),
        ),
        (
            sync2_entry(&[D], None, &[("q", &["d"])]),
            "S024 10:3 the extern module `Sync2` lists the crossing input `d` in the dependencies of the output `q`".to_owned(),
        ),
        (
            sync2_entry(&[D], None, &[]),
            "S024 10:3 the extern module `Sync2` lists the crossing input `d` in the dependencies of the output `q`".to_owned(),
        ),
        (
            sync2_entry(
                &[],
                Some(vec![dom("src", Some("CLK_S"), None), dom("dst", Some("q"), None)]),
                Q,
            ),
            "S019 3:3 the clock name `q` in the entry of `\"vendor::sync2\"` is also a port".to_owned(),
        ),
    ];
    for (e, want) in cases {
        let got = cdc(e);
        assert!(got.starts_with(&want), "{got}");
    }
    // An input of `src` in the dependencies of an output of `dst`, with no crossing.
    let src = format!("{}{CDC}", sync2("src", "dst"));
    assert!(
        core(&src, &[sync2_entry(&[], None, &[("q", &["d"])])]).starts_with(
            "S024 10:3 the extern module `Sync2` lists the input `d` of the domain `src` in the \
             dependencies of the output `q` of the domain `dst`"
        )
    );
    // Without a path, an input of `src` takes a value of the parent domain of `src`.
    assert!(has(&core(&src, &[sync2_entry(&[], None, Q)]), "(d ra)"));
}

/// The work of the checks and of the lowering of an extern with two domains, `n` input ports, and
/// one `crossing` field for each input: the counter `externed`.
fn crossing_work(n: usize) -> u64 {
    let ports = (0..n).fold(String::new(), |mut out, i| {
        let _ = writeln!(out, "  input a{i}: Bool in dst;");
        out
    });
    let binds = (0..n).fold(String::new(), |mut out, i| {
        let _ = writeln!(out, "  s.a{i} := x;");
        out
    });
    let src = format!(
        "extern module B() domains(src, dst) = \"k\" {{\n{ports}  output q: Bool in dst;\n}}\n\
         module Top() domains(a, b) {{\n  input x: Bool in a;\n  output y: Bool in b;\n  \
         instance s = B() with {{ src = a, dst = b }};\n{binds}  y := s.q;\n}}\n"
    );
    let names: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
    let mut e = entry("k", "xk", None, None, Q);
    e.domains = vec![dom("src", Some("CS"), None), dom("dst", Some("CD"), None)];
    e.crossings = names.iter().map(|u| cross(u, "src", "dst")).collect();
    let d = elaborated(&src, &[e], "Top").unwrap();
    let before = crate::counters::last().externed;
    assert!(d.lower().unwrap().is_ok());
    let after = crate::counters::last().externed;
    assert!(after > before);
    after
}

/// The check of the `crossing` fields visits each port and each field a constant number of
/// times, so the work doubles with the inputs. A scan of the ports for each field makes four
/// times the work.
#[test]
fn the_work_of_the_crossings_of_an_extern_is_linear_in_its_inputs() {
    let (small, large) = (crossing_work(100), crossing_work(200));
    assert!(small >= 100, "{small}");
    assert!(large <= 2 * small + 16, "{small} {large}");
}

#[test]
fn both_domains_of_an_extern_under_one_parent_domain_keep_the_crossing_inside() {
    let src = format!(
        "{}module Top() domains(a, b) {{\n  input x: Bool in a;\n  output y: Bool in a;\n  \
         instance s = Sync2() with {{ src = a, dst = a }};\n  s.d := x;\n  y := s.q;\n}}\n",
        sync2("dst", "dst")
    );
    let o = core(&src, &[sync2_entry(&[D], None, Q)]);
    assert!(
        has(&o, "(CLK_S a$0clk) (CLK_D a$0clk) (RST_D a$0rst) (d x)"),
        "{o}"
    );
}
