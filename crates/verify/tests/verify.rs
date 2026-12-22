// SPDX-License-Identifier: Apache-2.0
//! Integration tests for `verify`: strict opacity, two-key hashing, caching,
//! Lean obligation emission, JSON-RPC codec, opaque native BV engine, simulation,
//! fuzzing, and span diagnostic rendering.

use std::collections::BTreeMap;
use std::fs;

use core_ir::Pred;
use core_ir::ast::{
    BinOp, Conn, Design, Dir, Expr, Item, Module, Name, Num, Port, Reset, Stmt, Ty, UnOp,
};
use core_ir::diag::Span;
use core_ir::interp::Event;
use elab::{ContractKind, LoweredContract};
use num_bigint::BigUint;
use parse::ast::Pos;
use verify::{
    CacheStatus, CachedCert, ContractSim, DEFAULT_SEED, EngineKind, EvidenceMode, ModuleStatus,
    NativeBvEngine, ProofCache, VerifyDiagnostic, VerifyOptions, compute_interface_hash,
    compute_proof_key, emit_lean_module, extract_units, fuzz_contracts,
    protocol::{VerifyRequest, decode_handshake, decode_verify, encode_handshake, encode_verify},
    render_diagnostic, target_names, verify_design,
};

fn nm(s: &str) -> Name {
    Name {
        text: s.to_owned(),
        span: Span::default(),
    }
}

fn num(v: u32) -> Num {
    Num {
        value: v,
        span: Span::default(),
    }
}

fn port(dir: Dir, name: &str, width: u32) -> Port {
    Port {
        dir,
        name: nm(name),
        ty: Ty::Bits(num(width)),
        span: Span::default(),
    }
}

fn clk_port(name: &str) -> Port {
    Port {
        dir: Dir::Input,
        name: nm(name),
        ty: Ty::Clock,
        span: Span::default(),
    }
}

fn r(name: &str) -> Expr {
    Expr::Ref(nm(name))
}

fn c(width: u32, val: u64) -> Expr {
    Expr::Const {
        width: num(width),
        value: BigUint::from(val),
        value_span: Span::default(),
        span: Span::default(),
    }
}

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        span: Span::default(),
    }
}

fn icmp(pred: Pred, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Icmp {
        pred,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        span: Span::default(),
    }
}

fn assign(out: &str, expr: Expr) -> Stmt {
    Stmt::Assign {
        out: nm(out),
        expr,
        span: Span::default(),
    }
}

fn let_stmt(name: &str, width: u32, expr: Expr) -> Stmt {
    Stmt::Let {
        name: nm(name),
        width: num(width),
        expr,
        span: Span::default(),
    }
}

fn lc(module: &str, kind: ContractKind, line: usize, col: usize, expr: Expr) -> LoweredContract {
    LoweredContract {
        module: module.to_owned(),
        kind,
        pos: Pos::root(line, col),
        lets: Vec::new(),
        expr,
    }
}

fn leaf_inc(width: u32, extra_body_const: u64, bug: bool) -> (Module, Vec<LoweredContract>) {
    let body = if bug {
        bin(BinOp::Add, r("x"), c(width, extra_body_const + 1))
    } else {
        bin(BinOp::Add, r("x"), c(width, extra_body_const))
    };
    let m = Module {
        name: nm("Inc"),
        ports: vec![port(Dir::Input, "x", width), port(Dir::Output, "y", width)],
        stmts: vec![
            let_stmt("secret_tmp", width, body),
            assign("y", r("secret_tmp")),
        ],
        span: Span::default(),
    };
    let cs = vec![
        lc(
            "Inc",
            ContractKind::Requires,
            2,
            3,
            icmp(Pred::Ult, r("x"), c(width, (1u64 << width) - 1)),
        ),
        lc(
            "Inc",
            ContractKind::Ensures,
            3,
            3,
            icmp(Pred::Eq, r("y"), bin(BinOp::Add, r("x"), c(width, 1))),
        ),
    ];
    (m, cs)
}

fn parent_using_inc(
    width: u32,
    child_bug: bool,
    parent_limit: u64,
) -> (Design, Vec<LoweredContract>) {
    let (child, mut cs) = leaf_inc(width, 1, child_bug);
    let parent = Module {
        name: nm("Top"),
        ports: vec![port(Dir::Input, "a", width), port(Dir::Output, "z", width)],
        stmts: vec![
            Stmt::Inst {
                name: nm("u0"),
                module: nm("Inc"),
                conns: vec![Conn {
                    port: nm("x"),
                    expr: r("a"),
                    span: Span::default(),
                }],
                span: Span::default(),
            },
            assign(
                "z",
                Expr::InstOut {
                    inst: nm("u0"),
                    port: nm("y"),
                    span: Span::default(),
                },
            ),
        ],
        span: Span::default(),
    };
    if parent_limit < (1u64 << width) {
        cs.push(lc(
            "Top",
            ContractKind::Requires,
            10,
            3,
            icmp(Pred::Ult, r("a"), c(width, parent_limit)),
        ));
    }
    cs.push(lc(
        "Top",
        ContractKind::Ensures,
        11,
        3,
        icmp(Pred::Ugt, r("z"), r("a")),
    ));
    let design = Design {
        top: nm("Top"),
        items: vec![Item::Module(child), Item::Module(parent)],
        span: Span::default(),
    };
    (design, cs)
}

#[test]
fn strict_opacity_rejects_output_in_requires_and_reg_instout_in_ensures() {
    let m = Module {
        name: nm("Bad"),
        ports: vec![
            clk_port("clk"),
            port(Dir::Input, "a", 4),
            port(Dir::Output, "y", 4),
        ],
        stmts: vec![
            Stmt::Reg {
                name: nm("cnt"),
                width: num(4),
                clk: nm("clk"),
                reset: None,
                span: Span::default(),
            },
            Stmt::Next {
                reg: nm("cnt"),
                expr: r("a"),
                span: Span::default(),
            },
            assign("y", r("cnt")),
        ],
        span: Span::default(),
    };
    let design = Design {
        top: nm("Bad"),
        items: vec![Item::Module(m)],
        span: Span::default(),
    };
    let cs = vec![
        lc(
            "Bad",
            ContractKind::Requires,
            4,
            5,
            icmp(Pred::Eq, r("y"), c(4, 0)),
        ),
        lc(
            "Bad",
            ContractKind::Ensures,
            5,
            5,
            icmp(Pred::Eq, r("cnt"), c(4, 0)),
        ),
        lc(
            "Bad",
            ContractKind::Ensures,
            6,
            5,
            icmp(
                Pred::Eq,
                Expr::InstOut {
                    inst: nm("u0"),
                    port: nm("q"),
                    span: Span::default(),
                },
                c(4, 0),
            ),
        ),
    ];
    let Err(diags) = extract_units(&design, &cs, "t1") else {
        panic!("expected opacity errors");
    };
    assert_eq!(diags.len(), 3);
    assert!(diags.iter().all(|d| d.code == "V002"));
    assert_eq!(diags[0].pos, Pos::root(4, 5));
    assert_eq!(diags[1].pos, Pos::root(5, 5));
    assert_eq!(diags[2].pos, Pos::root(6, 5));
}

#[test]
fn pure_module_let_in_ensures_is_inlined_and_preserved_in_child_view() {
    let m = Module {
        name: nm("M"),
        ports: vec![port(Dir::Input, "a", 4), port(Dir::Output, "y", 4)],
        stmts: vec![
            let_stmt("expected", 4, bin(BinOp::Add, r("a"), c(4, 1))),
            assign("y", r("expected")),
        ],
        span: Span::default(),
    };
    let design = Design {
        top: nm("M"),
        items: vec![Item::Module(m)],
        span: Span::default(),
    };
    let cs = vec![lc(
        "M",
        ContractKind::Ensures,
        2,
        3,
        icmp(Pred::Eq, r("y"), r("expected")),
    )];
    let Ok(units) = extract_units(&design, &cs, "t1") else {
        panic!("pure let should be allowed");
    };
    assert_eq!(units.len(), 1);
    assert_eq!(units[0].ensures[0].lets.len(), 1);
}

#[test]
fn hierarchy_cycle_is_rejected_with_v003() {
    let mk = |name: &str, target: &str| Module {
        name: nm(name),
        ports: vec![],
        stmts: vec![Stmt::Inst {
            name: nm("u"),
            module: nm(target),
            conns: vec![],
            span: Span::default(),
        }],
        span: Span::default(),
    };
    let design = Design {
        top: nm("A"),
        items: vec![Item::Module(mk("A", "B")), Item::Module(mk("B", "A"))],
        span: Span::default(),
    };
    let Err(diags) = extract_units(&design, &[], "t1") else {
        panic!("expected cycle error");
    };
    assert_eq!(diags[0].code, "V003");
}

#[test]
fn two_key_hashing_isolates_child_rtl_changes_from_parent_proof_key() {
    let (d1, c1) = parent_using_inc(4, false, 15);
    let mut d2 = d1.clone();
    // Change child internal RTL without changing its contract interface.
    if let Item::Module(ref mut child) = d2.items[0] {
        child.stmts[0] = let_stmt("renamed_secret", 4, bin(BinOp::Add, r("x"), c(4, 1)));
        child.stmts[1] = assign("y", r("renamed_secret"));
    }
    let Ok(u1) = extract_units(&d1, &c1, "tc1") else {
        panic!("u1");
    };
    let Ok(u2) = extract_units(&d2, &c1, "tc1") else {
        panic!("u2");
    };
    assert_eq!(u1[0].interface_hash, u2[0].interface_hash);
    assert_ne!(u1[0].proof_key, u2[0].proof_key);
    assert_eq!(u1[1].interface_hash, u2[1].interface_hash);
    assert_eq!(u1[1].proof_key, u2[1].proof_key);

    // Changing child ensures invalidates both child InterfaceHash and parent ProofKey.
    let mut c3 = c1.clone();
    c3[1].expr = icmp(Pred::Uge, r("y"), r("x"));
    let Ok(u3) = extract_units(&d1, &c3, "tc1") else {
        panic!("u3");
    };
    assert_ne!(u1[0].interface_hash, u3[0].interface_hash);
    assert_ne!(u1[1].proof_key, u3[1].proof_key);

    // Toolchain and script digest change ProofKey without changing InterfaceHash.
    let iface = compute_interface_hash(&u1[0].module, &u1[0].requires, &u1[0].ensures);
    let pk_a = compute_proof_key(&iface, &u1[0].module, &[], &[], "tc1", None);
    let pk_b = compute_proof_key(&iface, &u1[0].module, &[], &[], "tc2", None);
    let pk_c = compute_proof_key(&iface, &u1[0].module, &[], &[], "tc1", Some("script"));
    assert_ne!(pk_a, pk_b);
    assert_ne!(pk_a, pk_c);
}

#[test]
fn proof_cache_round_trips_and_rejects_mismatch_or_corruption() {
    let dir = std::env::temp_dir().join(format!("silicon-verify-cache-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let cache = ProofCache::new(dir.clone());
    let (design, cs) = parent_using_inc(4, false, 15);
    let Ok(units) = extract_units(&design, &cs, "tc1") else {
        panic!("units");
    };
    let leaf = &units[0];

    assert!(matches!(
        cache.lookup(leaf, "tc1"),
        CacheStatus::Miss { .. }
    ));

    let cert = CachedCert {
        module: leaf.module.name.text.clone(),
        interface_hash: leaf.interface_hash.as_str().to_owned(),
        proof_key: leaf.proof_key.as_str().to_owned(),
        evidence_mode: "native-exhaustive".to_owned(),
        tactic: "native-exhaustive".to_owned(),
        obligations_count: 1,
        children: vec![],
        toolchain: "tc1".to_owned(),
    };
    assert!(cache.store(&cert).is_ok());
    assert!(matches!(cache.lookup(leaf, "tc1"), CacheStatus::Hit(_)));
    assert!(matches!(
        cache.lookup(leaf, "tc2"),
        CacheStatus::Miss { .. }
    ));

    assert!(fs::write(cache.cert_path(&leaf.proof_key), "(corrupt").is_ok());
    assert!(matches!(
        cache.lookup(leaf, "tc1"),
        CacheStatus::Miss { .. }
    ));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lean_emitter_is_opaque_and_matches_target_names() {
    let (design, cs) = parent_using_inc(4, false, 15);
    let Ok(units) = extract_units(&design, &cs, "tc1") else {
        panic!("units");
    };
    let parent = &units[1];
    let src = emit_lean_module(parent, Some("top.si"));
    assert!(src.contains("import Silicon.Contract.Compositional"));
    assert!(src.contains("import Silicon.Contract.Transport"));
    assert!(src.contains("import Std.Tactic.BVDecide"));
    assert!(src.contains("-- @silicon-span top.si:"));
    // Child internal RTL must never leak into parent obligation file.
    assert!(!src.contains("secret_tmp"));
    for t in target_names(parent) {
        assert!(src.contains(&format!("theorem {t} ")), "missing {t}");
    }
}

#[test]
fn json_rpc_protocol_round_trips_cleanly() {
    let hs = encode_handshake(1);
    assert!(hs.contains("\"method\":\"handshake\""));
    let Ok(parsed_hs) =
        decode_handshake(r#"{"id":1,"protocol":1,"lean":"4.19.0","capabilities":["verify"]}"#)
    else {
        panic!("decode handshake");
    };
    assert_eq!(parsed_hs.protocol, 1);
    assert_eq!(parsed_hs.lean, "4.19.0");
    assert_eq!(parsed_hs.capabilities, vec!["verify"]);

    let req = VerifyRequest {
        module: "Top".to_owned(),
        source: "theorem t : True := by trivial\n-- \"quoted\"".to_owned(),
        targets: vec!["t".to_owned()],
    };
    let enc = encode_verify(2, &req);
    assert!(enc.contains("\\\"quoted\\\""));
    assert!(enc.contains("\\n"));

    let Ok(resp) = decode_verify(
        r#"{"id":2,"ok":false,"proved":false,"axioms":[],"error":"unsolved goals","line":7,"col":3}"#,
    ) else {
        panic!("decode verify");
    };
    assert!(!resp.ok);
    assert_eq!(resp.line, Some(7));
    assert_eq!(resp.col, Some(3));
    assert!(decode_verify("{bad").is_err());
}

#[test]
fn native_engine_proves_valid_and_enforces_strict_child_opacity() {
    // Even with a buggy child RTL, parent verification only sees child's `ensures`!
    let (design, cs) = parent_using_inc(4, true, 15);
    let opts = VerifyOptions {
        no_cache: true,
        engine: EngineKind::Native,
        ..VerifyOptions::default()
    };
    let Ok(report) = verify_design(&design, None, &cs, &opts) else {
        panic!("verify");
    };
    assert_eq!(report.reports[0].module, "Inc");
    assert_eq!(report.reports[0].status, ModuleStatus::Failed);
    assert_eq!(report.reports[0].evidence, EvidenceMode::NativeExhaustive);
    assert_eq!(report.reports[1].module, "Top");
    assert_eq!(
        report.reports[1].status,
        ModuleStatus::Verified,
        "parent must pass using only child contract"
    );
}

#[test]
fn native_engine_catches_child_requires_violation_and_vacuity() {
    // Parent allows a == 15, violating child's requires (x < 15).
    let (design, cs) = parent_using_inc(4, false, 16);
    let Ok(units) = extract_units(&design, &cs, "tc1") else {
        panic!("units");
    };
    let mut eng = NativeBvEngine::new();
    let res = verify_design_unit(&mut eng, &units[1]);
    let Some(diag) = res.failure else {
        panic!("expected child requires violation");
    };
    assert_eq!(diag.code, "V001");
    assert!(diag.counterexample.is_some());

    // Vacuous child contract (y == 0 && y == 1) triggers V003.
    let (mut d_vac, mut cs_vac) = parent_using_inc(3, false, 7);
    if let Item::Module(ref mut child) = d_vac.items[0] {
        child.stmts[0] = let_stmt("secret_tmp", 3, bin(BinOp::Add, r("x"), c(3, 1)));
    }
    cs_vac[1].expr = icmp(Pred::Eq, r("y"), c(3, 0));
    cs_vac.push(lc(
        "Inc",
        ContractKind::Ensures,
        4,
        3,
        icmp(Pred::Eq, r("y"), c(3, 1)),
    ));
    let Ok(units_vac) = extract_units(&d_vac, &cs_vac, "tc1") else {
        panic!("units vac");
    };
    let res_vac = verify_design_unit(&mut eng, &units_vac[1]);
    assert_eq!(res_vac.failure.map(|d| d.code), Some("V003"));
}

fn verify_design_unit(
    eng: &mut NativeBvEngine,
    unit: &verify::OpaqueModuleUnit,
) -> verify::UnitResult {
    use verify::VerificationEngine;
    match eng.verify_unit(unit, "") {
        Ok(res) => res,
        Err(e) => panic!("engine error: {e}"),
    }
}

#[test]
fn native_engine_checks_reset_and_preserve_invariants() {
    let mk = |rst_val: u64| {
        let m = Module {
            name: nm("Cnt"),
            ports: vec![
                clk_port("clk"),
                port(Dir::Input, "rst", 1),
                port(Dir::Output, "q", 3),
            ],
            stmts: vec![
                Stmt::Reg {
                    name: nm("r"),
                    width: num(3),
                    clk: nm("clk"),
                    reset: Some(Reset {
                        signal: r("rst"),
                        value: c(3, rst_val),
                        span: Span::default(),
                    }),
                    span: Span::default(),
                },
                Stmt::Next {
                    reg: nm("r"),
                    expr: Expr::Mux {
                        cond: Box::new(icmp(Pred::Ult, r("r"), c(3, 4))),
                        then: Box::new(bin(BinOp::Add, r("r"), c(3, 1))),
                        els: Box::new(r("r")),
                        span: Span::default(),
                    },
                    span: Span::default(),
                },
                assign("q", r("r")),
            ],
            span: Span::default(),
        };
        let cs = vec![lc(
            "Cnt",
            ContractKind::Invariant,
            5,
            3,
            icmp(Pred::Ule, r("r"), c(3, 4)),
        )];
        let d = Design {
            top: nm("Cnt"),
            items: vec![Item::Module(m)],
            span: Span::default(),
        };
        (d, cs)
    };
    let (ok_d, ok_cs) = mk(0);
    let opts = VerifyOptions {
        no_cache: true,
        engine: EngineKind::Native,
        ..VerifyOptions::default()
    };
    assert!(verify_design(&ok_d, None, &ok_cs, &opts).is_ok_and(|r| r.is_ok()));

    let (bad_d, bad_cs) = mk(6);
    let Ok(bad) = verify_design(&bad_d, None, &bad_cs, &opts) else {
        panic!("bad");
    };
    assert!(!bad.is_ok());
    assert_eq!(bad.diagnostics[0].code, "V001");
}

#[test]
fn native_engine_handles_wide_bus_via_bounded_derived_propagation() {
    let (design, cs) = parent_using_inc(32, false, (1u64 << 32) - 1);
    let opts = VerifyOptions {
        no_cache: true,
        engine: EngineKind::Native,
        ..VerifyOptions::default()
    };
    let Ok(report) = verify_design(&design, None, &cs, &opts) else {
        panic!("wide verify");
    };
    assert!(report.is_ok());
    assert_eq!(report.reports[0].evidence, EvidenceMode::NativeBounded);
}

#[test]
fn contract_sim_and_fuzzer_check_contracts_every_cycle() {
    let (mut design, cs) = parent_using_inc(4, false, 15);
    let Ok(typed) = core_ir::check::check(&design) else {
        panic!("check");
    };
    let top = &typed.modules()[typed.top().index()];
    let Ok(mut sim) = ContractSim::new(&typed, &design, &cs) else {
        panic!("csim");
    };
    let ev = Event::full(top);
    let Some(b3) = core_ir::Bits::new(4, BigUint::from(3u8)) else {
        panic!("b3");
    };
    let Some(ok_in) = core_ir::vectors::inputs(top, vec![b3]) else {
        panic!("ok_in");
    };
    assert!(sim.step(&ok_in, &ev).is_ok());
    let Some(b15) = core_ir::Bits::new(4, BigUint::from(15u8)) else {
        panic!("b15");
    };
    let Some(bad_req) = core_ir::vectors::inputs(top, vec![b15]) else {
        panic!("bad_req");
    };
    let Err(v) = sim.step(&bad_req, &ev) else {
        panic!("requires violation");
    };
    assert_eq!(v.kind, ContractKind::Requires);
    assert_eq!(v.cycle, 1);

    assert!(fuzz_contracts(&design, &typed, &cs, 32, DEFAULT_SEED).is_ok());

    // Break child RTL so fuzzing detects an ensures violation.
    if let Item::Module(ref mut child) = design.items[0] {
        child.stmts[0] = let_stmt(
            "secret_tmp",
            4,
            Expr::Unary {
                op: UnOp::Not,
                arg: Box::new(r("x")),
                span: Span::default(),
            },
        );
    }
    let Ok(typed_bad) = core_ir::check::check(&design) else {
        panic!("check bad");
    };
    let Err(err) = fuzz_contracts(&design, &typed_bad, &cs, 32, DEFAULT_SEED) else {
        panic!("fuzz catch");
    };
    assert_eq!(err.kind, ContractKind::Ensures);
}

#[test]
fn render_diagnostic_formats_gutter_caret_counterexample_and_hint() {
    let mut inputs = BTreeMap::new();
    inputs.insert("x".to_owned(), "0xf (4b)".to_owned());
    let diag = VerifyDiagnostic {
        code: "V001",
        pos: Pos::root(2, 3),
        file: Some("alu.si".to_owned()),
        message: "postcondition violated".to_owned(),
        clause: Some("ensures".to_owned()),
        counterexample: Some(verify::Counterexample {
            inputs,
            regs: BTreeMap::new(),
            child_outputs: BTreeMap::new(),
            outputs: BTreeMap::new(),
            note: "false".to_owned(),
        }),
        hint: Some("fix rtl".to_owned()),
    };
    let rendered = render_diagnostic(&diag, Some("module Alu() {\n  ensures y > x;\n}\n"));
    assert!(rendered.contains("error[V001]: alu.si:2:3: postcondition violated"));
    assert!(rendered.contains("2 |   ensures y > x;"));
    assert!(rendered.contains("^^^^^^^"));
    assert!(rendered.contains("input  x = 0xf (4b)"));
    assert!(rendered.contains("hint: fix rtl"));
}
