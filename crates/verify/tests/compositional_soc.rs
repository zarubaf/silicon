// SPDX-License-Identifier: Apache-2.0
//! End-to-end compositional `SoC` tests running real `.si` sources through
//! `parse -> resolve -> typeck -> elab -> core-ir -> backend-circt -> verify`.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use core_ir::Bits;
use core_ir::interp::Event;
use core_ir::text::print as print_core;
use core_ir::vectors::inputs as make_inputs;
use elab::{Budget, Lowered, check as check_core, observe};
use num_bigint::BigUint;
use package::Workspace;
use verify::{
    ContractSim, DEFAULT_SEED, EngineKind, EvidenceMode, LeanDaemonEngine, ModuleStatus,
    VerifyOptions, emit_lean_module, engine::VerificationEngine, extract_units, fuzz_contracts,
    render_diagnostic, verify_design,
};

static NEXT_TMP: AtomicU64 = AtomicU64::new(0);

fn temp_dir(label: &str) -> PathBuf {
    let id = NEXT_TMP.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "silicon-verify-soc-{label}-{}-{id}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).ok();
    dir
}

fn compile_si(src: &str, top: &str) -> (Lowered, core_ir::typed::Design) {
    let files = Workspace::from(src.to_owned());
    let parsed = files
        .borrowed()
        .try_map(|file, text| parse::parse_file(text, parse::DEFAULT_SYNTAX_DEPTH, file))
        .unwrap_or_else(|e| unreachable!("parse_file stack error: {e}"));
    for p in parsed.files() {
        assert!(
            p.errors().is_empty(),
            "unexpected parse errors: {:?}",
            p.errors()
        );
    }
    let resolved = resolve::resolve_files(parsed)
        .unwrap_or_else(|_| unreachable!("unexpected resolve failure"));
    let checked =
        typeck::check(resolved).unwrap_or_else(|_| unreachable!("unexpected typeck failure"));
    let observed = observe(
        &checked,
        top,
        parse::DEFAULT_SYNTAX_DEPTH,
        Budget::default(),
    )
    .unwrap_or_else(|e| unreachable!("unexpected elab abort: {e:?}"));
    let design = observed
        .outcome
        .unwrap_or_else(|e| unreachable!("unexpected elab error: {e:?}"));
    let lowered = design
        .lower()
        .unwrap_or_else(|e| unreachable!("unexpected lower stack error: {e}"))
        .unwrap_or_else(|e| unreachable!("unexpected lower error: {e:?}"));
    let typed = check_core(&lowered.design)
        .unwrap_or_else(|e| unreachable!("unexpected core check error: {e:?}"));
    (lowered, typed)
}

fn opts_with_source(src: &str, file: &str, cache_dir: Option<PathBuf>) -> VerifyOptions {
    let mut source_files = BTreeMap::new();
    source_files.insert(0, (file.to_owned(), src.to_owned()));
    VerifyOptions {
        no_cache: cache_dir.is_none(),
        cache_dir,
        engine: EngineKind::Native,
        source_files,
        ..VerifyOptions::default()
    }
}

const SOC_SRC: &str = r"
module Inc() {
    input x: UInt[3];
    output y: UInt[3];
    requires x < 7;
    ensures y == x +% 1;
    y := x +% 1;
}

module Top() {
    input a: UInt[3];
    output z: UInt[3];
    requires a < 6;
    ensures z == a +% 2;
    instance u1 = Inc();
    instance u2 = Inc();
    u1.x := a;
    u2.x := u1.y;
    z := u2.y;
}
";

#[test]
fn soc_verifies_bottom_up_compositionally() {
    let (lowered, typed) = compile_si(SOC_SRC, "Top()");
    let report = verify_design(
        &lowered.design,
        Some(&typed),
        lowered.contracts(),
        &opts_with_source(SOC_SRC, "soc.si", None),
    )
    .unwrap_or_else(|e| unreachable!("verify failed: {e}"));

    assert!(report.is_ok(), "expected SoC to verify:\n{report:?}");
    assert_eq!(report.reports.len(), 2);
    assert_eq!(report.reports[0].module, "Inc");
    assert_eq!(report.reports[1].module, "Top");
    assert_eq!(report.reports[0].status, ModuleStatus::Verified);
    assert_eq!(report.reports[1].status, ModuleStatus::Verified);
    assert_eq!(report.reports[0].evidence, EvidenceMode::NativeExhaustive);
    assert_eq!(report.reports[1].evidence, EvidenceMode::NativeExhaustive);
}

#[test]
fn clean_rtl_erasure_core_and_circt() {
    let with_contracts = r"
module Counter() {
    input en: Bool;
    output val: UInt[3];
    reg count: UInt[3] = 0;
    invariant count <= 7;
    ensures val <= 7;
    count := if (en) { count +% 1 } else { count };
    val := count;
}
";
    let without_contracts = r"
module Counter() {
    input en: Bool;
    output val: UInt[3];
    reg count: UInt[3] = 0;
    count := if (en) { count +% 1 } else { count };
    val := count;
}
";
    let (l_with, t_with) = compile_si(with_contracts, "Counter()");
    let (l_without, t_without) = compile_si(without_contracts, "Counter()");

    assert_ne!(l_with.contracts(), []);
    assert_eq!(l_without.contracts(), []);
    assert_eq!(print_core(&l_with.design), print_core(&l_without.design));
    assert_eq!(
        backend_circt::lower(&t_with),
        backend_circt::lower(&t_without)
    );
}

#[test]
fn strict_module_opacity_rejects_reg_in_ensures_and_uncontracted_child() {
    let leaky = r"
module Leaky() {
    input en: Bool;
    output y: UInt[2];
    reg state: UInt[2] = 0;
    ensures y == state;
    state := if (en) { state +% 1 } else { state };
    y := state;
}
";
    let (l_leaky, t_leaky) = compile_si(leaky, "Leaky()");
    let leaky_report = verify_design(
        &l_leaky.design,
        Some(&t_leaky),
        l_leaky.contracts(),
        &opts_with_source(leaky, "leaky.si", None),
    )
    .unwrap_or_else(|e| unreachable!("verify returned usage error: {e}"));
    assert!(!leaky_report.is_ok());
    assert_eq!(leaky_report.diagnostics.len(), 1);
    assert_eq!(leaky_report.diagnostics[0].code, "V002");
    assert_eq!(leaky_report.diagnostics[0].pos.line, 6);

    let weak_child = r"
module Inc() {
    input x: UInt[3];
    output y: UInt[3];
    ensures y != x;
    y := x +% 1;
}

module Top() {
    input a: UInt[3];
    output z: UInt[3];
    requires a < 6;
    ensures z == a +% 2;
    instance u1 = Inc();
    instance u2 = Inc();
    u1.x := a;
    u2.x := u1.y;
    z := u2.y;
}
";
    let (l_weak, t_weak) = compile_si(weak_child, "Top()");
    let weak_report = verify_design(
        &l_weak.design,
        Some(&t_weak),
        l_weak.contracts(),
        &opts_with_source(weak_child, "weak.si", None),
    )
    .unwrap_or_else(|e| unreachable!("verify returned usage error: {e}"));
    assert!(
        !weak_report.is_ok(),
        "parent must fail when relying on uncontracted child behavior"
    );
    assert_eq!(weak_report.reports[0].status, ModuleStatus::Verified);
    assert_eq!(weak_report.reports[1].status, ModuleStatus::Failed);
    assert!(weak_report.diagnostics[0].counterexample.is_some());
}

#[test]
fn two_key_cache_isolates_parent_on_child_rtl_edit() {
    let cache = temp_dir("cache");
    let opts = |s: &str| opts_with_source(s, "soc.si", Some(cache.clone()));

    // 1. Cold run: both modules miss and verify.
    let (l1, t1) = compile_si(SOC_SRC, "Top()");
    let r1 = verify_design(&l1.design, Some(&t1), l1.contracts(), &opts(SOC_SRC))
        .unwrap_or_else(|e| unreachable!("{e}"));
    assert!(r1.is_ok());
    assert_eq!(r1.reports[0].status, ModuleStatus::Verified);
    assert_eq!(r1.reports[1].status, ModuleStatus::Verified);

    // 2. Warm run: both hit cache.
    let r2 = verify_design(&l1.design, Some(&t1), l1.contracts(), &opts(SOC_SRC))
        .unwrap_or_else(|e| unreachable!("{e}"));
    assert!(r2.is_ok());
    assert_eq!(r2.reports[0].status, ModuleStatus::Cached);
    assert_eq!(r2.reports[1].status, ModuleStatus::Cached);

    // 3. Edit child internal RTL without changing its contract:
    //    child misses, parent stays a CACHE HIT.
    let child_rtl_edit = r"
module Inc() {
    input x: UInt[3];
    output y: UInt[3];
    requires x < 7;
    ensures y == x +% 1;
    let masked: UInt[3] = x ^ 0;
    y := masked +% 1;
}

module Top() {
    input a: UInt[3];
    output z: UInt[3];
    requires a < 6;
    ensures z == a +% 2;
    instance u1 = Inc();
    instance u2 = Inc();
    u1.x := a;
    u2.x := u1.y;
    z := u2.y;
}
";
    let (l3, t3) = compile_si(child_rtl_edit, "Top()");
    let r3 = verify_design(&l3.design, Some(&t3), l3.contracts(), &opts(child_rtl_edit))
        .unwrap_or_else(|e| unreachable!("{e}"));
    assert!(r3.is_ok());
    assert_eq!(r3.reports[0].status, ModuleStatus::Verified);
    assert_eq!(r3.reports[1].status, ModuleStatus::Cached);
    assert_eq!(r3.reports[0].interface_hash, r1.reports[0].interface_hash);
    assert_ne!(r3.reports[0].proof_key, r1.reports[0].proof_key);
    assert_eq!(r3.reports[1].proof_key, r1.reports[1].proof_key);

    // 4. Edit child contract: both child and parent invalidate and re-verify.
    let child_contract_edit = r"
module Inc() {
    input x: UInt[3];
    output y: UInt[3];
    requires x < 6;
    ensures y == x +% 1;
    let masked: UInt[3] = x ^ 0;
    y := masked +% 1;
}

module Top() {
    input a: UInt[3];
    output z: UInt[3];
    requires a < 6;
    ensures z == a +% 2;
    instance u1 = Inc();
    instance u2 = Inc();
    u1.x := a;
    u2.x := u1.y;
    z := u2.y;
}
";
    let (l4, t4) = compile_si(child_contract_edit, "Top()");
    let r4 = verify_design(
        &l4.design,
        Some(&t4),
        l4.contracts(),
        &opts(child_contract_edit),
    )
    .unwrap_or_else(|e| unreachable!("{e}"));
    assert!(!r4.is_ok(), "Top requires a < 6 so u2 violates x < 6");
    assert_eq!(r4.reports[0].status, ModuleStatus::Verified);
    assert_eq!(r4.reports[1].status, ModuleStatus::Failed);
    assert_ne!(r4.reports[0].interface_hash, r1.reports[0].interface_hash);
    assert_ne!(r4.reports[1].proof_key, r1.reports[1].proof_key);

    let _ = fs::remove_dir_all(&cache);
}

#[test]
fn span_diagnostics_and_contract_sim_fuzzing() {
    let buggy = r"
module BadAdd() {
    input a: UInt[3];
    output y: UInt[3];
    requires a < 7;
    ensures y == a +% 1;
    y := a +% 2;
}
";
    let (l, t) = compile_si(buggy, "BadAdd()");
    let report = verify_design(
        &l.design,
        Some(&t),
        l.contracts(),
        &opts_with_source(buggy, "bad.si", None),
    )
    .unwrap_or_else(|e| unreachable!("{e}"));
    assert!(!report.is_ok());
    let rendered = render_diagnostic(&report.diagnostics[0], Some(buggy));
    assert!(rendered.contains("error[V001]"), "{rendered}");
    assert!(rendered.contains("bad.si:6:"), "{rendered}");
    assert!(rendered.contains('^'), "{rendered}");

    let top = &t.modules()[t.top().index()];
    let mut sim = ContractSim::new(&t, &l.design, l.contracts())
        .unwrap_or_else(|e| unreachable!("ContractSim::new failed: {e}"));
    let rst_val =
        Bits::new(1, BigUint::from(0_u64)).unwrap_or_else(|| unreachable!("Bits::new failed"));
    let inp_val =
        Bits::new(3, BigUint::from(1_u64)).unwrap_or_else(|| unreachable!("Bits::new failed"));
    let inp = make_inputs(top, vec![rst_val, inp_val])
        .unwrap_or_else(|| unreachable!("inputs construction failed"));
    let err = sim.step(&inp, &Event::full(top));
    assert!(err.is_err());
    let violation = err.err().unwrap_or_else(|| unreachable!());
    assert_eq!(violation.cycle, 0);
    assert_eq!(violation.pos.line, 6);

    let fuzz = fuzz_contracts(&l.design, &t, l.contracts(), 16, DEFAULT_SEED)
        .unwrap_or_else(|e| unreachable!("fuzz error: {e}"));
    assert!(fuzz.is_err(), "fuzzer must catch BadAdd violation");
}

#[test]
fn emit_obligations_standalone_opaque_lean_modules() {
    let out_dir = temp_dir("lean-emit");
    let (lowered, typed) = compile_si(SOC_SRC, "Top()");
    let mut opts = opts_with_source(SOC_SRC, "soc.si", None);
    opts.emit_obligations = Some(out_dir.clone());
    opts.unproved = true;
    let report = verify_design(&lowered.design, Some(&typed), lowered.contracts(), &opts)
        .unwrap_or_else(|e| unreachable!("{e}"));
    assert!(report.is_ok());

    let child_lean = fs::read_to_string(out_dir.join("Inc.lean"))
        .unwrap_or_else(|e| unreachable!("read Inc.lean: {e}"));
    let parent_lean = fs::read_to_string(out_dir.join("Top.lean"))
        .unwrap_or_else(|e| unreachable!("read Top.lean: {e}"));
    assert!(child_lean.contains("bv_decide"), "{child_lean}");
    assert!(
        parent_lean.contains("import Silicon.Contract.Compositional"),
        "{parent_lean}"
    );
    assert!(
        parent_lean.contains("import Silicon.Contract.Transport"),
        "{parent_lean}"
    );
    assert!(
        parent_lean.contains("import Silicon.Contract.Proof.Opaque"),
        "{parent_lean}"
    );
    assert!(
        parent_lean.contains("def design : Silicon.Core.Design :="),
        "{parent_lean}"
    );
    assert!(
        parent_lean.contains("Silicon.Contract.Actual.checkOpaqueK_sound"),
        "{parent_lean}"
    );
    assert!(parent_lean.contains("bv_decide"), "{parent_lean}");
    assert!(
        parent_lean.contains("@silicon-span soc.si:"),
        "{parent_lean}"
    );
    assert!(
        parent_lean.contains("= __sv_out_u1_y") && parent_lean.contains("= __sv_out_u2_y"),
        "parent must generalize opaque child outputs:\n{parent_lean}"
    );
    assert!(
        parent_lean.contains("hchild_u1_ens_0") && parent_lean.contains("hchild_u2_ens_0"),
        "parent must assume only child ensures hypotheses:\n{parent_lean}"
    );
    assert!(
        !parent_lean.contains("secret_tmp"),
        "parent Lean module must never leak child internal RTL:\n{parent_lean}"
    );

    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn live_lean_kernel_soc_and_cache_isolation() {
    let Ok(bin) = std::env::var("SILICON_CHECK") else {
        return;
    };
    if !PathBuf::from(&bin).is_file() {
        return;
    }
    let cache = temp_dir("lean-live-cache");
    let opts = |s: &str| {
        let mut o = opts_with_source(s, "soc.si", Some(cache.clone()));
        o.engine = EngineKind::Lean;
        o
    };

    let (l1, t1) = compile_si(SOC_SRC, "Top()");
    let r1 = verify_design(&l1.design, Some(&t1), l1.contracts(), &opts(SOC_SRC))
        .unwrap_or_else(|e| unreachable!("live Lean verify failed: {e}"));
    assert!(r1.is_ok(), "expected Lean kernel to prove SoC:\n{r1:?}");
    assert_eq!(r1.reports[0].evidence, EvidenceMode::LeanKernel);
    assert_eq!(r1.reports[1].evidence, EvidenceMode::LeanKernel);
    assert_eq!(r1.reports[0].status, ModuleStatus::Verified);
    assert_eq!(r1.reports[1].status, ModuleStatus::Verified);

    let r2 = verify_design(&l1.design, Some(&t1), l1.contracts(), &opts(SOC_SRC))
        .unwrap_or_else(|e| unreachable!("warm Lean verify failed: {e}"));
    assert_eq!(r2.reports[0].status, ModuleStatus::Cached);
    assert_eq!(r2.reports[1].status, ModuleStatus::Cached);

    let child_rtl_edit = r"
module Inc() {
    input x: UInt[3];
    output y: UInt[3];
    requires x < 7;
    ensures y == x +% 1;
    let masked: UInt[3] = x ^ 0;
    y := masked +% 1;
}

module Top() {
    input a: UInt[3];
    output z: UInt[3];
    requires a < 6;
    ensures z == a +% 2;
    instance u1 = Inc();
    instance u2 = Inc();
    u1.x := a;
    u2.x := u1.y;
    z := u2.y;
}
";
    let (l3, t3) = compile_si(child_rtl_edit, "Top()");
    let r3 = verify_design(&l3.design, Some(&t3), l3.contracts(), &opts(child_rtl_edit))
        .unwrap_or_else(|e| unreachable!("incremental Lean verify failed: {e}"));
    assert!(r3.is_ok());
    assert_eq!(r3.reports[0].status, ModuleStatus::Verified);
    assert_eq!(r3.reports[0].evidence, EvidenceMode::LeanKernel);
    assert_eq!(r3.reports[1].status, ModuleStatus::Cached);
    assert_eq!(r3.reports[1].evidence, EvidenceMode::LeanKernel);

    let _ = fs::remove_dir_all(&cache);
}

#[test]
fn live_lean_kernel_stateful_counter_satisfies_contract() {
    let Ok(bin) = std::env::var("SILICON_CHECK") else {
        return;
    };
    if !PathBuf::from(&bin).is_file() {
        return;
    }
    let cnt_src = r"
module Counter() {
    input en: Bool;
    output val: UInt[4];
    reg count: UInt[4] = 0;
    invariant count <= 5;
    ensures val <= 5;
    count := if (en && count < 5) { count +% 1 } else { count };
    val := count;
}
";
    let out_dir = temp_dir("lean-cnt-obs");
    let (lowered, typed) = compile_si(cnt_src, "Counter()");
    let mut opts = opts_with_source(cnt_src, "counter.si", None);
    opts.engine = EngineKind::Lean;
    opts.emit_obligations = Some(out_dir.clone());
    let report = verify_design(&lowered.design, Some(&typed), lowered.contracts(), &opts)
        .unwrap_or_else(|e| unreachable!("live Counter verify failed: {e}"));
    assert!(
        report.is_ok(),
        "expected Lean kernel to prove Counter and SatisfiesContract:\n{report:?}"
    );
    assert_eq!(report.reports[0].evidence, EvidenceMode::LeanKernel);
    let lean_src = fs::read_to_string(out_dir.join("Counter.lean")).unwrap_or_default();
    assert!(
        lean_src
            .contains("Counter_satisfies : Silicon.Contract.SatisfiesContract machine contract"),
        "{lean_src}"
    );
    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn live_lean_kernel_rejects_tampered_kernel_rfl() {
    let Ok(bin) = std::env::var("SILICON_CHECK") else {
        return;
    };
    if !PathBuf::from(&bin).is_file() {
        return;
    }
    let inc_src = r"
module Inc() {
    input x: UInt[3];
    output y: UInt[3];
    requires x < 7;
    ensures y == x +% 1;
    y := x +% 1;
}
";
    let (lowered, _) = compile_si(inc_src, "Inc()");
    let units = extract_units(&lowered.design, lowered.contracts(), "test-tc")
        .unwrap_or_else(|e| unreachable!("{e:?}"));
    let clean = emit_lean_module(&units[0], Some("inc.si"));
    assert!(
        clean.contains("BitVec.ofNat 3 1"),
        "expected +1 constant in Inc_out_y:\n{clean}"
    );
    // Tamper with the RHS of the kernel_rfl reduction lemma; the Lean kernel must reject it.
    let tampered = clean.replacen(
        "let y := ((inVals \"x\" 3) + (BitVec.ofNat 3 1));",
        "let y := ((inVals \"x\" 3) + (BitVec.ofNat 3 2));",
        1,
    );
    assert_ne!(tampered, clean, "expected tamper replacement to apply");

    let mut engine = LeanDaemonEngine::spawn_bin(bin.as_ref())
        .unwrap_or_else(|e| unreachable!("spawn serve failed: {e}"));
    let res = engine
        .verify_unit(&units[0], &tampered)
        .unwrap_or_else(|e| unreachable!("verify_unit transport failed: {e}"));
    assert_eq!(res.evidence, EvidenceMode::Unproved);
    assert!(
        res.failure.is_some(),
        "Lean kernel must reject tampered silicon_kernel_rfl RHS"
    );
}

#[test]
fn live_lean_kernel_core_semantics_operators() {
    let Ok(bin) = std::env::var("SILICON_CHECK") else {
        return;
    };
    if !PathBuf::from(&bin).is_file() {
        return;
    }
    let op_src = r"
module Ops() {
    input a: UInt[4];
    input sel: Bool;
    output sh: UInt[4];
    output sr: UInt[4];
    output mx: UInt[4];
    output lo: UInt[2];
    output zx: UInt[8];
    ensures sh == a << 1;
    ensures sr == a >> 1;
    ensures mx == (if (sel) { a } else { 0 });
    ensures lo == resize(UInt[2], a);
    ensures zx == resize(UInt[8], a);
    sh := a << 1;
    sr := a >> 1;
    mx := if (sel) { a } else { 0 };
    lo := resize(UInt[2], a);
    zx := resize(UInt[8], a);
}
";
    let (lowered, typed) = compile_si(op_src, "Ops()");
    let mut opts = opts_with_source(op_src, "ops.si", None);
    opts.engine = EngineKind::Lean;
    let report = verify_design(&lowered.design, Some(&typed), lowered.contracts(), &opts)
        .unwrap_or_else(|e| unreachable!("live Ops verify failed: {e}"));
    assert!(
        report.is_ok(),
        "expected Lean kernel to prove shift/mux/extract/concat Ops:\n{report:?}"
    );
    assert_eq!(report.reports[0].evidence, EvidenceMode::LeanKernel);
}

fn compile_si_with_externs(
    src: &str,
    top: &str,
    externs: &[package::Extern],
) -> (elab::Lowered, core_ir::typed::Design) {
    let parsed = parse::parse(src).unwrap_or_else(|e| unreachable!("parse failed: {e:?}"));
    let mut ws = resolve::Workspace::from(parsed);
    for ext in externs {
        ws.externs.insert(ext.key.clone(), ext.clone());
    }
    let resolved = resolve::resolve_files(ws)
        .ok()
        .unwrap_or_else(|| unreachable!("resolve failed"));
    let checked = typeck::check(resolved)
        .ok()
        .unwrap_or_else(|| unreachable!("typeck failed"));
    let design = elab::elaborate(
        &checked,
        top,
        parse::DEFAULT_SYNTAX_DEPTH,
        elab::Budget::default(),
    )
    .unwrap_or_else(|e| unreachable!("elab abort: {e:?}"))
    .unwrap_or_else(|e| unreachable!("elab error: {e:?}"));
    let lowered = design
        .lower()
        .unwrap_or_else(|e| unreachable!("lower abort: {e:?}"))
        .unwrap_or_else(|e| unreachable!("lower error: {e:?}"));
    let typed = elab::check(&lowered.design).unwrap_or_else(|e| unreachable!("core check: {e:?}"));
    (lowered, typed)
}

fn vendor_inc_extern(clock: Option<&str>) -> package::Extern {
    let at = parse::ast::Pos::root(0, 0);
    package::Extern {
        key: "v::inc".to_owned(),
        key_pos: at,
        name: "vendor_inc".to_owned(),
        name_pos: at,
        clock: clock.map(|c| (c.to_owned(), at)),
        reset: None,
        deps: vec![package::Dep {
            output: "y".to_owned(),
            output_pos: at,
            inputs: vec![("x".to_owned(), at)],
        }],
        domains: Vec::new(),
        crossings: Vec::new(),
    }
}

#[test]
fn live_lean_kernel_rejects_circular_self_ensures_on_child_req() {
    let Ok(bin) = std::env::var("SILICON_CHECK") else {
        return;
    };
    if !PathBuf::from(&bin).is_file() {
        return;
    }
    let src = r"
module Child() {
    input x: UInt[3];
    output y: UInt[3];
    requires x < 5;
    ensures x < 5 && y == x;
    y := x;
}
module Parent() {
    output z: UInt[3];
    instance u = Child();
    u.x := 7;
    z := u.y;
}
";
    let (lowered, typed) = compile_si(src, "Parent()");
    let mut opts = opts_with_source(src, "circ.si", None);
    opts.engine = EngineKind::Lean;
    let report = verify_design(&lowered.design, Some(&typed), lowered.contracts(), &opts)
        .unwrap_or_else(|e| unreachable!("verify failed: {e}"));
    assert!(
        !report.is_ok(),
        "circular self-ensures must not prove Child.requires"
    );
    let parent = report
        .reports
        .iter()
        .find(|r| r.module == "Parent")
        .unwrap_or_else(|| unreachable!("missing Parent report"));
    assert_eq!(parent.status, ModuleStatus::Failed);
}

#[test]
fn live_lean_kernel_extern_module_contract_and_cache() {
    let Ok(bin) = std::env::var("SILICON_CHECK") else {
        return;
    };
    if !PathBuf::from(&bin).is_file() {
        return;
    }
    let ext = vendor_inc_extern(None);
    let make_src = |ens: &str, top_req: &str| {
        format!(
            r#"
extern module VendorInc() domains() = "v::inc" {{
    input x: UInt[3];
    output y: UInt[3];
    requires x < 7;
    ensures {ens};
}}
module Top() {{
    input a: UInt[3];
    output out: UInt[3];
    requires {top_req};
    ensures out == a +% 2;
    instance u1 = VendorInc();
    instance u2 = VendorInc();
    u1.x := a;
    u2.x := u1.y;
    out := u2.y;
}}
"#
        )
    };
    let cache_dir = temp_dir("extern-cache");

    let good_src = make_src("y == x +% 1", "a < 6");
    let (lowered, typed) = compile_si_with_externs(&good_src, "Top()", std::slice::from_ref(&ext));
    let mut opts = opts_with_source(&good_src, "top.si", Some(cache_dir.clone()));
    opts.engine = EngineKind::Lean;
    opts.no_cache = false;
    let first = verify_design(&lowered.design, Some(&typed), lowered.contracts(), &opts)
        .unwrap_or_else(|e| unreachable!("first extern verify failed: {e}"));
    assert!(
        first.is_ok(),
        "expected extern Top proof to succeed:\n{first:?}"
    );
    assert_eq!(first.reports[0].status, ModuleStatus::Verified);
    assert_eq!(first.reports[0].evidence, EvidenceMode::LeanKernel);

    let second = verify_design(&lowered.design, Some(&typed), lowered.contracts(), &opts)
        .unwrap_or_else(|e| unreachable!("second extern verify failed: {e}"));
    assert!(second.is_ok());
    assert_eq!(second.reports[0].status, ModuleStatus::Cached);

    // Changing the extern contract must invalidate Top's proof_key (cache miss) and fail.
    let changed_ext_src = make_src("y == x +% 2", "a < 6");
    let (changed_low, changed_typed) =
        compile_si_with_externs(&changed_ext_src, "Top()", std::slice::from_ref(&ext));
    let mut changed_opts = opts_with_source(&changed_ext_src, "top.si", Some(cache_dir.clone()));
    changed_opts.engine = EngineKind::Lean;
    changed_opts.no_cache = false;
    let third = verify_design(
        &changed_low.design,
        Some(&changed_typed),
        changed_low.contracts(),
        &changed_opts,
    )
    .unwrap_or_else(|e| unreachable!("changed extern verify failed: {e}"));
    assert_ne!(
        third.reports[0].proof_key, first.reports[0].proof_key,
        "extern contract change must invalidate parent proof_key"
    );
    assert!(
        !third.is_ok(),
        "changed extern ensures must break Top proof"
    );

    // Bad Top precondition lets u2.x reach 7, violating VendorInc's requires.
    let bad_top_src = make_src("y == x +% 1", "a < 7");
    let (bad_low, bad_typed) =
        compile_si_with_externs(&bad_top_src, "Top()", std::slice::from_ref(&ext));
    let mut bad_opts = opts_with_source(&bad_top_src, "bad_top.si", None);
    bad_opts.engine = EngineKind::Lean;
    let bad = verify_design(
        &bad_low.design,
        Some(&bad_typed),
        bad_low.contracts(),
        &bad_opts,
    )
    .unwrap_or_else(|e| unreachable!("bad top verify failed: {e}"));
    assert!(
        !bad.is_ok(),
        "bad Top precondition must fail in Lean kernel"
    );
    assert_eq!(bad.reports[0].status, ModuleStatus::Failed);
    assert!(
        bad.diagnostics[0].message.contains("counterexample")
            && bad.diagnostics[0].message.contains("a = 6#3")
            && bad.diagnostics[0].message.contains("__sv_out_u1_y = 7#3"),
        "expected SAT counterexample for violated extern precondition:\n{bad:?}"
    );
    let _ = fs::remove_dir_all(&cache_dir);
}

#[test]
fn sva_monitors_emit_for_module_and_extern_and_parse_with_circt() {
    let ext = vendor_inc_extern(Some("clk"));
    let src = r#"
extern module VendorInc() domains(clk) = "v::inc" {
    input x: UInt[4];
    output y: UInt[4];
    requires x < 10;
    ensures y == x +% 1;
}
module Top() {
    input a: UInt[4];
    output z: UInt[4];
    requires a < 10;
    ensures z == a +% 1;
    instance u = VendorInc();
    u.x := a;
    z := u.y;
}
"#;
    let (lowered, typed) = compile_si_with_externs(src, "Top()", &[ext]);
    let out_dir = temp_dir("sva-emit");
    let sva_path = out_dir.join("contracts_sva.sv");
    let mut opts = opts_with_source(src, "soc.si", None);
    opts.unproved = true;
    opts.emit_sva = Some(sva_path.clone());
    let report = verify_design(&lowered.design, Some(&typed), lowered.contracts(), &opts)
        .unwrap_or_else(|e| unreachable!("sva emit verify failed: {e}"));
    assert!(report.is_ok());

    let sva =
        fs::read_to_string(&sva_path).unwrap_or_else(|e| unreachable!("cannot read SVA file: {e}"));
    assert!(sva.contains("`ifndef SYNTHESIS"), "{sva}");
    assert!(sva.contains("assume property"), "{sva}");
    assert!(sva.contains("assert property"), "{sva}");
    assert!(sva.contains("|->"), "{sva}");
    assert!(
        sva.contains("bind vendor_inc vendor_inc_contract_sva"),
        "{sva}"
    );
    assert!(sva.contains("bind Top Top_contract_sva"), "{sva}");
    assert!(
        sva.contains("$error(\"Silicon contract violation:"),
        "{sva}"
    );

    if std::process::Command::new("circt-verilog")
        .arg("--version")
        .output()
        .is_ok()
    {
        let stubs_path = out_dir.join("stubs.sv");
        let stubs = r"
module vendor_inc (
  input logic clk,
  input logic [3:0] x,
  output logic [3:0] y
);
  assign y = x + 4'd1;
endmodule

module Top (
  input logic clock,
  input logic reset,
  input logic [3:0] a,
  output logic [3:0] z
);
  vendor_inc u (.clk(clock), .x(a), .y(z));
endmodule
";
        fs::write(&stubs_path, stubs)
            .unwrap_or_else(|e| unreachable!("cannot write stubs.sv: {e}"));
        let output = std::process::Command::new("circt-verilog")
            .arg("--parse-only")
            .arg(&stubs_path)
            .arg(&sva_path)
            .output()
            .unwrap_or_else(|e| unreachable!("failed to run circt-verilog: {e}"));
        assert!(
            output.status.success(),
            "circt-verilog rejected emitted SVA:\nstdout: {}\nstderr: {}\nsva:\n{sva}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let _ = fs::remove_dir_all(&out_dir);
}
