// SPDX-License-Identifier: Apache-2.0
//! Verification engine trait, persistent `silicon-check serve` Lean client,
//! and opaque native 2-state bitvector verification engine.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use core_ir::Pred;
use core_ir::ast::{Dir, Expr, Stmt, Ty};
use parse::ast::Pos;

use crate::bv::{
    Env, EvalError, bits_from_u128, data_ports, eval_clause_bool, eval_expr, format_bits, is_one,
    settle_module,
};
use crate::diag::VerifyDiagnostic;
use crate::hash::{InterfaceHash, ProofKey};
use crate::lean_emit::target_names;
use crate::opacity::{ContractClause, OpaqueChildInstance, OpaqueModuleUnit};
use crate::protocol::{
    PROTOCOL_VERSION, VerifyRequest, decode_handshake, decode_verify, encode_handshake,
    encode_shutdown, encode_verify,
};

/// Standard Lean kernel axioms permitted in verified proofs.
pub const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

/// Strength of verification evidence produced for a module unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvidenceMode {
    LeanKernel,
    NativeExhaustive,
    NativeBounded,
    Unproved,
}

impl EvidenceMode {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::LeanKernel => "lean-kernel",
            Self::NativeExhaustive => "native-exhaustive",
            Self::NativeBounded => "native-bounded",
            Self::Unproved => "unproved",
        }
    }
}

impl fmt::Display for EvidenceMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Engine selection policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EngineKind {
    Auto,
    Lean,
    Native,
}

/// Metadata returned by a verification engine handshake.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EngineInfo {
    pub kind: String,
    pub version: String,
    pub protocol: u32,
}

/// Category of verification obligation.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObligationKind {
    ChildRequires { inst: String, child: String },
    Ensures,
    InvariantReset,
    InvariantPreserve,
}

/// Unique identifier for a single obligation within a module.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObligationId {
    pub module: String,
    pub kind: ObligationKind,
    pub index: usize,
}

impl fmt::Display for ObligationId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            ObligationKind::ChildRequires { inst, child } => {
                write!(
                    f,
                    "{}.{inst}({child}).requires[{}]",
                    self.module, self.index
                )
            }
            ObligationKind::Ensures => write!(f, "{}.ensures[{}]", self.module, self.index),
            ObligationKind::InvariantReset => {
                write!(f, "{}.inv_reset[{}]", self.module, self.index)
            }
            ObligationKind::InvariantPreserve => {
                write!(f, "{}.inv_preserve[{}]", self.module, self.index)
            }
        }
    }
}

/// Minimal concrete counterexample witnessing a contract failure.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Counterexample {
    pub inputs: BTreeMap<String, String>,
    pub regs: BTreeMap<String, String>,
    pub child_outputs: BTreeMap<String, String>,
    pub outputs: BTreeMap<String, String>,
    pub note: String,
}

/// Result of verifying one `OpaqueModuleUnit`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitResult {
    pub module: String,
    pub interface_hash: InterfaceHash,
    pub proof_key: ProofKey,
    pub evidence: EvidenceMode,
    pub tactic: String,
    pub obligations_checked: usize,
    pub failure: Option<VerifyDiagnostic>,
    pub elapsed_ms: u64,
}

/// Backend capable of checking an `OpaqueModuleUnit`.
pub trait VerificationEngine {
    /// Performs initial handshake and returns engine metadata.
    ///
    /// # Errors
    /// Returns an error message when the engine cannot start or speaks an incompatible protocol.
    fn handshake(&mut self) -> Result<EngineInfo, String>;

    /// Verifies a single module unit using its emitted Lean 4 source text.
    ///
    /// # Errors
    /// Returns an error message on engine transport or protocol failure (not a contract failure,
    /// which is returned via `UnitResult::failure`).
    fn verify_unit(
        &mut self,
        unit: &OpaqueModuleUnit,
        lean_src: &str,
    ) -> Result<UnitResult, String>;
}

fn is_bv_decide_axiom(name: &str) -> bool {
    let parts: Vec<&str> = name.split('.').collect();
    parts
        .windows(3)
        .any(|w| w[0] == "_native" && w[1] == "bv_decide" && w[2].starts_with("ax"))
}

/// Validates that every axiom reported by the Lean kernel is in `ALLOWED_AXIOMS` or is a
/// `bv_decide` LRAT reflection axiom (`Serve.lean` verifies its `verifyBVExpr _ _ = true` type).
///
/// # Errors
/// Returns an error naming the first disallowed axiom (such as `sorryAx` or `Lean.ofReduceBool`).
pub fn validate_axioms(axioms: &[String]) -> Result<(), String> {
    for ax in axioms {
        if !ALLOWED_AXIOMS.contains(&ax.as_str()) && !is_bv_decide_axiom(ax) {
            return Err(format!("disallowed axiom `{ax}` used in proof"));
        }
    }
    Ok(())
}

/// Persistent JSON-RPC client talking to `silicon-check serve` without temp files.
pub struct LeanDaemonEngine {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_id: u64,
    info: Option<EngineInfo>,
}

impl LeanDaemonEngine {
    /// Spawns `silicon-check serve` (using `SILICON_CHECK` env var or `"silicon-check"` on PATH).
    ///
    /// # Errors
    /// Returns an error message if spawning fails or pipes cannot be attached.
    pub fn spawn() -> Result<Self, String> {
        let bin =
            std::env::var_os("SILICON_CHECK").unwrap_or_else(|| OsString::from("silicon-check"));
        Self::spawn_bin(&bin)
    }

    /// Spawns the specified executable with the `serve` subcommand.
    ///
    /// # Errors
    /// Returns an error message if spawning fails or pipes cannot be attached.
    pub fn spawn_bin(bin: &std::ffi::OsStr) -> Result<Self, String> {
        let mut child = Command::new(bin)
            .arg("serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("cannot start `{}` serve: {e}", bin.to_string_lossy()))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "cannot open stdin of silicon-check serve".to_owned())?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "cannot open stdout of silicon-check serve".to_owned())?;
        Ok(Self {
            child,
            stdin,
            stdout: BufReader::new(stdout),
            next_id: 1,
            info: None,
        })
    }

    fn send_line(&mut self, line: &str) -> Result<(), String> {
        self.stdin
            .write_all(line.as_bytes())
            .and_then(|()| self.stdin.write_all(b"\n"))
            .and_then(|()| self.stdin.flush())
            .map_err(|e| format!("failed to write to silicon-check serve: {e}"))
    }

    fn recv_line(&mut self) -> Result<String, String> {
        let mut buf = String::new();
        let n = self
            .stdout
            .read_line(&mut buf)
            .map_err(|e| format!("failed to read from silicon-check serve: {e}"))?;
        if n == 0 {
            return Err("silicon-check serve closed stdout unexpectedly".to_owned());
        }
        Ok(buf)
    }
}

impl Drop for LeanDaemonEngine {
    fn drop(&mut self) {
        let id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        let _ = self.send_line(&encode_shutdown(id));
        for _ in 0..50 {
            if matches!(self.child.try_wait(), Ok(Some(_)) | Err(_)) {
                return;
            }
            thread::sleep(Duration::from_millis(10));
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl VerificationEngine for LeanDaemonEngine {
    fn handshake(&mut self) -> Result<EngineInfo, String> {
        if let Some(info) = &self.info {
            return Ok(info.clone());
        }
        let id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        self.send_line(&encode_handshake(id))?;
        let line = self.recv_line()?;
        let resp = decode_handshake(&line, id)?;
        if resp.protocol != PROTOCOL_VERSION {
            return Err(format!(
                "incompatible silicon-check serve protocol: expected {PROTOCOL_VERSION}, got {}",
                resp.protocol
            ));
        }
        let info = EngineInfo {
            kind: "lean-daemon".to_owned(),
            version: resp.lean,
            protocol: resp.protocol,
        };
        self.info = Some(info.clone());
        Ok(info)
    }

    fn verify_unit(
        &mut self,
        unit: &OpaqueModuleUnit,
        lean_src: &str,
    ) -> Result<UnitResult, String> {
        let start = Instant::now();
        if self.info.is_none() {
            self.handshake()?;
        }
        let targets = target_names(unit);
        let req = VerifyRequest {
            module: unit.module.name.text.clone(),
            source: lean_src.to_owned(),
            targets: targets.clone(),
        };
        let id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        self.send_line(&encode_verify(id, &req))?;
        let line = self.recv_line()?;
        let resp = decode_verify(&line, id)?;
        let elapsed_ms = u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX);
        if resp.ok && resp.proved {
            if let Err(axiom_err) = validate_axioms(&resp.axioms) {
                return Ok(UnitResult {
                    module: unit.module.name.text.clone(),
                    interface_hash: unit.interface_hash.clone(),
                    proof_key: unit.proof_key.clone(),
                    evidence: EvidenceMode::Unproved,
                    tactic: "bv_decide".to_owned(),
                    obligations_checked: targets.len(),
                    failure: Some(VerifyDiagnostic {
                        code: "V001",
                        pos: Pos::root(1, 1),
                        file: None,
                        message: axiom_err,
                        clause: None,
                        counterexample: None,
                        hint: Some(
                            "remove `sorry`, `native_decide`, or custom axioms from the proof"
                                .to_owned(),
                        ),
                    }),
                    elapsed_ms,
                });
            }
            return Ok(UnitResult {
                module: unit.module.name.text.clone(),
                interface_hash: unit.interface_hash.clone(),
                proof_key: unit.proof_key.clone(),
                evidence: EvidenceMode::LeanKernel,
                tactic: "bv_decide".to_owned(),
                obligations_checked: targets.len(),
                failure: None,
                elapsed_ms,
            });
        }
        let msg = resp
            .error
            .unwrap_or_else(|| "Lean kernel rejected obligation".to_owned());
        let pos = Pos::root(resp.line.unwrap_or(1).max(1), resp.col.unwrap_or(1).max(1));
        Ok(UnitResult {
            module: unit.module.name.text.clone(),
            interface_hash: unit.interface_hash.clone(),
            proof_key: unit.proof_key.clone(),
            evidence: EvidenceMode::Unproved,
            tactic: "bv_decide".to_owned(),
            obligations_checked: targets.len(),
            failure: Some(VerifyDiagnostic {
                code: "V001",
                pos,
                file: None,
                message: msg,
                clause: None,
                counterexample: None,
                hint: Some(
                    "inspect the generated Lean obligation with `--emit-obligations`".to_owned(),
                ),
            }),
            elapsed_ms,
        })
    }
}

/// Exact opaque native 2-state bitvector verification engine.
///
/// Exhaustively checks all assignments when total free bits <= `EXHAUSTIVE_BIT_LIMIT`;
/// otherwise uses deterministic boundary vectors plus seeded PRNG sampling up to `MAX_SAMPLES`.
pub struct NativeBvEngine {
    pub seed: u64,
    pub max_samples: usize,
}

/// Maximum total free bits for exhaustive enumeration.
pub const EXHAUSTIVE_BIT_LIMIT: u32 = 14;

/// Default sample budget for bounded verification.
pub const DEFAULT_MAX_SAMPLES: usize = 4096;

/// Default deterministic PRNG seed for bounded verification.
pub const DEFAULT_SEED: u64 = 0x51C0_CAFE_BABE_1234;

impl Default for NativeBvEngine {
    fn default() -> Self {
        Self {
            seed: DEFAULT_SEED,
            max_samples: DEFAULT_MAX_SAMPLES,
        }
    }
}

impl NativeBvEngine {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
}

impl VerificationEngine for NativeBvEngine {
    fn handshake(&mut self) -> Result<EngineInfo, String> {
        Ok(EngineInfo {
            kind: "native-bv".to_owned(),
            version: "1".to_owned(),
            protocol: PROTOCOL_VERSION,
        })
    }

    fn verify_unit(
        &mut self,
        unit: &OpaqueModuleUnit,
        _lean_src: &str,
    ) -> Result<UnitResult, String> {
        let start = Instant::now();
        let inputs = data_ports(&unit.module.ports, Dir::Input);
        let regs: Vec<(&str, u32)> = unit
            .module
            .stmts
            .iter()
            .filter_map(|s| match s {
                Stmt::Reg { name, width, .. } => Some((name.text.as_str(), width.value)),
                _ => None,
            })
            .collect();
        let reset_sigs = collect_reset_signals(&unit.module.stmts);
        let derived_child_outs = find_derived_child_outputs(unit);
        let free_child_outs: Vec<(String, String, u32)> = collect_child_outputs(&unit.children)
            .into_iter()
            .filter(|(inst, port, _)| {
                !derived_child_outs.contains_key(&(inst.clone(), port.clone()))
            })
            .collect();
        let total_bits: u32 = inputs
            .iter()
            .map(|(_, w)| *w)
            .chain(regs.iter().map(|(_, w)| *w))
            .chain(free_child_outs.iter().map(|(_, _, w)| *w))
            .fold(0u32, u32::saturating_add);
        let exhaustive = total_bits <= EXHAUSTIVE_BIT_LIMIT;
        let evidence = if exhaustive {
            EvidenceMode::NativeExhaustive
        } else {
            EvidenceMode::NativeBounded
        };
        let obligations_checked = unit.invariants.len() * 2
            + unit.ensures.len()
            + unit
                .children
                .iter()
                .map(|c| c.view.requires.len())
                .sum::<usize>();
        if obligations_checked == 0 {
            return Ok(make_result(unit, evidence, 0, None, start));
        }

        let child_deps = compute_child_deps(unit);
        let mut child_valid_seen: BTreeMap<String, bool> = unit
            .children
            .iter()
            .filter(|c| !c.view.ensures.is_empty())
            .map(|c| (c.inst_name.clone(), false))
            .collect();
        let mut saw_valid_parent_state = false;
        let mut rng = XorShift64(self.seed);
        let boundary_vecs = if exhaustive {
            Vec::new()
        } else {
            build_boundary_vectors(inputs.len() + regs.len() + free_child_outs.len())
        };
        let total_iters = if exhaustive {
            1usize.checked_shl(total_bits).unwrap_or(usize::MAX)
        } else {
            self.max_samples.max(boundary_vecs.len())
        };
        let ctx = SampleCtx {
            unit,
            inputs: &inputs,
            regs: &regs,
            free_child_outs: &free_child_outs,
            reset_sigs: &reset_sigs,
            derived_child_outs: &derived_child_outs,
            child_deps: &child_deps,
            exhaustive,
        };
        for iter_idx in 0..total_iters {
            let sample = build_sample_env(&ctx, iter_idx, boundary_vecs.get(iter_idx), &mut rng)?;
            if let Some(diag) = check_sample(
                &ctx,
                sample,
                &mut saw_valid_parent_state,
                &mut child_valid_seen,
            )? {
                return Ok(make_result(
                    unit,
                    evidence,
                    obligations_checked,
                    Some(diag),
                    start,
                ));
            }
        }
        let failure = saw_valid_parent_state
            .then(|| check_vacuity(unit, &child_valid_seen))
            .flatten();
        Ok(make_result(
            unit,
            evidence,
            obligations_checked,
            failure,
            start,
        ))
    }
}

type DerivedMap = BTreeMap<(String, String), (OpaqueChildInstance, Vec<Stmt>, Expr)>;

struct SampleCtx<'a> {
    unit: &'a OpaqueModuleUnit,
    inputs: &'a [(&'a str, u32)],
    regs: &'a [(&'a str, u32)],
    free_child_outs: &'a [(String, String, u32)],
    reset_sigs: &'a [&'a Expr],
    derived_child_outs: &'a DerivedMap,
    child_deps: &'a BTreeMap<String, BTreeSet<String>>,
    exhaustive: bool,
}

struct SampleEnv {
    env: Env,
    input_map: BTreeMap<String, String>,
    reg_map: BTreeMap<String, String>,
    child_out_map: BTreeMap<String, String>,
}

fn make_result(
    unit: &OpaqueModuleUnit,
    evidence: EvidenceMode,
    obligations_checked: usize,
    failure: Option<VerifyDiagnostic>,
    start: Instant,
) -> UnitResult {
    UnitResult {
        module: unit.module.name.text.clone(),
        interface_hash: unit.interface_hash.clone(),
        proof_key: unit.proof_key.clone(),
        evidence,
        tactic: evidence.as_str().to_owned(),
        obligations_checked,
        failure,
        elapsed_ms: u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX),
    }
}

fn shift_bits(bits: &mut u128, w: u32) -> core_ir::Bits {
    let v = bits_from_u128(w, *bits);
    *bits = if w < 128 { *bits >> w } else { 0 };
    v
}

fn build_sample_env(
    ctx: &SampleCtx<'_>,
    iter_idx: usize,
    preset: Option<&Vec<u128>>,
    rng: &mut XorShift64,
) -> Result<SampleEnv, String> {
    let mut env = Env::default();
    let mut input_map = BTreeMap::new();
    let mut reg_map = BTreeMap::new();
    let mut child_out_map = BTreeMap::new();
    let mut bits = iter_idx as u128;
    let mut slot = 0usize;
    let mut next_val = |w: u32, rng: &mut XorShift64| {
        if ctx.exhaustive {
            shift_bits(&mut bits, w)
        } else {
            let raw = preset.map_or_else(|| rng.next_u128(), |p| p[slot]);
            slot += 1;
            bits_from_u128(w, raw)
        }
    };
    for &(name, w) in ctx.inputs {
        let v = next_val(w, rng);
        env.insert(name, v.clone());
        input_map.insert(name.to_owned(), format_bits(&v));
    }
    for &(name, w) in ctx.regs {
        let v = next_val(w, rng);
        env.insert(name, v.clone());
        reg_map.insert(name.to_owned(), format_bits(&v));
    }
    for (inst, port, w) in ctx.free_child_outs {
        let v = next_val(*w, rng);
        env.insert_inst_out(inst, port, v.clone());
        child_out_map.insert(format!("{inst}.{port}"), format_bits(&v));
    }
    if !ctx.derived_child_outs.is_empty() {
        solve_derived_outputs(
            ctx.unit,
            ctx.derived_child_outs,
            &mut env,
            &mut child_out_map,
        )?;
    }
    Ok(SampleEnv {
        env,
        input_map,
        reg_map,
        child_out_map,
    })
}

fn check_reset(
    ctx: &SampleCtx<'_>,
    sample: &SampleEnv,
) -> Result<Option<VerifyDiagnostic>, String> {
    let unit = ctx.unit;
    if ctx.reset_sigs.is_empty() || unit.invariants.is_empty() {
        return Ok(None);
    }
    let mut in_reset = false;
    for r in ctx.reset_sigs {
        if is_one(&eval_expr(r, &sample.env)?) {
            in_reset = true;
            break;
        }
    }
    if !in_reset {
        return Ok(None);
    }
    let (outs, next_regs) = settle_module(&unit.module, &mut sample.env.clone())?;
    let mut reset_env = sample.env.clone();
    for (k, v) in &next_regs {
        reset_env.insert(k.clone(), v.clone());
    }
    for (k, v) in &outs {
        reset_env.insert(k.clone(), v.clone());
    }
    Ok(check_clauses(
        &unit.invariants,
        &reset_env,
        "V001",
        &ObligationKind::InvariantReset,
        "reset invariant violated",
        &sample.input_map,
        &sample.reg_map,
        &sample.child_out_map,
        &outs,
    ))
}

fn check_sample(
    ctx: &SampleCtx<'_>,
    mut sample: SampleEnv,
    saw_valid_parent_state: &mut bool,
    child_valid_seen: &mut BTreeMap<String, bool>,
) -> Result<Option<VerifyDiagnostic>, String> {
    let unit = ctx.unit;
    if let Some(diag) = check_reset(ctx, &sample)? {
        return Ok(Some(diag));
    }
    if !clauses_all_hold(&unit.requires, &sample.env)?
        || !clauses_all_hold(&unit.invariants, &sample.env)?
    {
        return Ok(None);
    }
    *saw_valid_parent_state = true;

    let (outputs, next_regs) = settle_module(&unit.module, &mut sample.env)?;
    let mut child_ok: BTreeMap<String, bool> = BTreeMap::new();
    for child in &unit.children {
        let cenv = build_child_env(child, &sample.env);
        let ok = clauses_all_hold(&child.view.ensures, &cenv)?;
        child_ok.insert(child.inst_name.clone(), ok);
        if ok && let Some(flag) = child_valid_seen.get_mut(&child.inst_name) {
            *flag = true;
        }
    }

    // Check ChildRequires only when every sibling instance feeding its inputs satisfies `ensures`.
    for child in &unit.children {
        let deps_ok = ctx.child_deps.get(&child.inst_name).is_none_or(|deps| {
            deps.iter()
                .all(|d| child_ok.get(d).copied().unwrap_or(true))
        });
        if !deps_ok {
            continue;
        }
        let cenv = build_child_env(child, &sample.env);
        let kind = ObligationKind::ChildRequires {
            inst: child.inst_name.clone(),
            child: child.module_name.clone(),
        };
        if let Some(diag) = check_clauses(
            &child.view.requires,
            &cenv,
            "V001",
            &kind,
            &format!(
                "precondition of child instance `{}` (`{}`) violated",
                child.inst_name, child.module_name
            ),
            &sample.input_map,
            &sample.reg_map,
            &sample.child_out_map,
            &outputs,
        ) {
            return Ok(Some(diag));
        }
    }

    if !child_ok.values().all(|&ok| ok) {
        return Ok(None);
    }

    if let Some(diag) = check_clauses(
        &unit.ensures,
        &sample.env,
        "V001",
        &ObligationKind::Ensures,
        &format!(
            "postcondition (`ensures`) of module `{}` violated",
            unit.module.name.text
        ),
        &sample.input_map,
        &sample.reg_map,
        &sample.child_out_map,
        &outputs,
    ) {
        return Ok(Some(diag));
    }

    if !unit.invariants.is_empty() && !next_regs.is_empty() {
        let mut next_env = sample.env.clone();
        for (k, v) in &next_regs {
            next_env.insert(k.clone(), v.clone());
        }
        if let Some(diag) = check_clauses(
            &unit.invariants,
            &next_env,
            "V001",
            &ObligationKind::InvariantPreserve,
            &format!(
                "invariant of module `{}` is not preserved across step",
                unit.module.name.text
            ),
            &sample.input_map,
            &sample.reg_map,
            &sample.child_out_map,
            &outputs,
        ) {
            return Ok(Some(diag));
        }
    }

    Ok(None)
}

fn check_vacuity(
    unit: &OpaqueModuleUnit,
    child_valid_seen: &BTreeMap<String, bool>,
) -> Option<VerifyDiagnostic> {
    for (inst, seen) in child_valid_seen {
        if !seen {
            let pos = unit
                .children
                .iter()
                .find(|c| c.inst_name == *inst)
                .and_then(|c| c.view.ensures.first())
                .map_or_else(|| Pos::root(1, 1), |e| e.pos);
            return Some(VerifyDiagnostic {
                code: "V003",
                pos,
                file: None,
                message: format!(
                    "child instance `{inst}` has vacuous or unsampled `ensures` contract in `{}`",
                    unit.module.name.text
                ),
                clause: Some("ensures".to_owned()),
                counterexample: None,
                hint: Some("check that the child's `ensures` clauses are satisfiable".to_owned()),
            });
        }
    }
    None
}

fn collect_reset_signals(stmts: &[Stmt]) -> Vec<&Expr> {
    stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Reg {
                reset: Some(rst), ..
            } => Some(&rst.signal),
            _ => None,
        })
        .collect()
}

fn collect_child_outputs(children: &[OpaqueChildInstance]) -> Vec<(String, String, u32)> {
    let mut out = Vec::new();
    for c in children {
        for p in &c.view.ports {
            if p.dir == Dir::Output
                && let Ty::Bits(w) = p.ty
            {
                out.push((c.inst_name.clone(), p.name.text.clone(), w.value));
            }
        }
    }
    out
}

/// Computes the transitive sibling child instances whose outputs feed each child's inputs.
fn compute_child_deps(unit: &OpaqueModuleUnit) -> BTreeMap<String, BTreeSet<String>> {
    let let_map: BTreeMap<&str, &Expr> = unit
        .module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Let { name, expr, .. } => Some((name.text.as_str(), expr)),
            _ => None,
        })
        .collect();
    let mut direct: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for child in &unit.children {
        let mut deps = BTreeSet::new();
        let mut seen_lets = BTreeSet::new();
        for conn in &child.conns {
            collect_inst_deps(&conn.expr, &let_map, &mut seen_lets, &mut deps);
        }
        direct.insert(child.inst_name.clone(), deps);
    }
    let mut transitive = BTreeMap::new();
    for child in &unit.children {
        let mut all = BTreeSet::new();
        let mut stack: Vec<String> = direct
            .get(&child.inst_name)
            .into_iter()
            .flatten()
            .cloned()
            .collect();
        while let Some(d) = stack.pop() {
            if all.insert(d.clone())
                && let Some(next) = direct.get(&d)
            {
                stack.extend(next.iter().cloned());
            }
        }
        transitive.insert(child.inst_name.clone(), all);
    }
    transitive
}

fn collect_inst_deps<'a>(
    expr: &'a Expr,
    lets: &BTreeMap<&'a str, &'a Expr>,
    seen_lets: &mut BTreeSet<&'a str>,
    deps: &mut BTreeSet<String>,
) {
    match expr {
        Expr::InstOut { inst, .. } => {
            deps.insert(inst.text.clone());
        }
        Expr::Ref(n) => {
            if let Some(&body) = lets.get(n.text.as_str())
                && seen_lets.insert(n.text.as_str())
            {
                collect_inst_deps(body, lets, seen_lets, deps);
            }
        }
        Expr::Unary { arg, .. }
        | Expr::Extract { arg, .. }
        | Expr::Replicate { arg, .. }
        | Expr::Read { addr: arg, .. } => collect_inst_deps(arg, lets, seen_lets, deps),
        Expr::Binary { lhs, rhs, .. } | Expr::Icmp { lhs, rhs, .. } => {
            collect_inst_deps(lhs, lets, seen_lets, deps);
            collect_inst_deps(rhs, lets, seen_lets, deps);
        }
        Expr::Mux {
            cond, then, els, ..
        } => {
            collect_inst_deps(cond, lets, seen_lets, deps);
            collect_inst_deps(then, lets, seen_lets, deps);
            collect_inst_deps(els, lets, seen_lets, deps);
        }
        Expr::Const { .. } => {}
    }
}

/// Extracts acyclic `out == rhs` equality derivations from opaque child `ensures` clauses.
///
/// Rejects self-referencing, output-dependent, or cross-instance cyclic derivations so
/// unsound substitutions never enter `solve_derived_outputs`.
fn find_derived_child_outputs(unit: &OpaqueModuleUnit) -> DerivedMap {
    let deps = compute_child_deps(unit);
    let mut map: DerivedMap = BTreeMap::new();
    for child in &unit.children {
        // Skip deriving if the child's input connections transitively depend on itself.
        if deps
            .get(&child.inst_name)
            .is_some_and(|d| d.contains(&child.inst_name))
        {
            continue;
        }
        let in_names: BTreeSet<&str> = data_ports(&child.view.ports, Dir::Input)
            .into_iter()
            .map(|(n, _)| n)
            .collect();
        let out_names: BTreeSet<&str> = data_ports(&child.view.ports, Dir::Output)
            .into_iter()
            .map(|(n, _)| n)
            .collect();
        for ens in &child.view.ensures {
            if let Expr::Icmp {
                pred: Pred::Eq,
                lhs,
                rhs,
                ..
            } = &ens.expr
            {
                let pair = match (lhs.as_ref(), rhs.as_ref()) {
                    (Expr::Ref(n), other) if out_names.contains(n.text.as_str()) => {
                        Some((n.text.as_str(), other))
                    }
                    (other, Expr::Ref(n)) if out_names.contains(n.text.as_str()) => {
                        Some((n.text.as_str(), other))
                    }
                    _ => None,
                };
                if let Some((out_name, rhs_expr)) = pair {
                    let mut allowed: BTreeSet<&str> = in_names.clone();
                    let mut valid = true;
                    for s in &ens.lets {
                        if let Stmt::Let { name, expr, .. } = s {
                            if !expr_uses_only(expr, &allowed) {
                                valid = false;
                                break;
                            }
                            allowed.insert(name.text.as_str());
                        }
                    }
                    if valid && expr_uses_only(rhs_expr, &allowed) {
                        map.entry((child.inst_name.clone(), out_name.to_owned()))
                            .or_insert_with(|| (child.clone(), ens.lets.clone(), rhs_expr.clone()));
                    }
                }
            }
        }
    }
    map
}

fn expr_uses_only(expr: &Expr, allowed: &BTreeSet<&str>) -> bool {
    match expr {
        Expr::Ref(n) => allowed.contains(n.text.as_str()),
        Expr::Const { .. } => true,
        Expr::InstOut { .. } | Expr::Read { .. } => false,
        Expr::Unary { arg, .. } | Expr::Extract { arg, .. } | Expr::Replicate { arg, .. } => {
            expr_uses_only(arg, allowed)
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Icmp { lhs, rhs, .. } => {
            expr_uses_only(lhs, allowed) && expr_uses_only(rhs, allowed)
        }
        Expr::Mux {
            cond, then, els, ..
        } => {
            expr_uses_only(cond, allowed)
                && expr_uses_only(then, allowed)
                && expr_uses_only(els, allowed)
        }
    }
}

fn solve_derived_outputs(
    unit: &OpaqueModuleUnit,
    derived: &DerivedMap,
    env: &mut Env,
    child_out_map: &mut BTreeMap<String, String>,
) -> Result<(), String> {
    let max_rounds = derived.len() + unit.module.stmts.len() + 2;
    for _ in 0..max_rounds {
        let mut progressed = false;
        for s in &unit.module.stmts {
            if let Stmt::Let { name, expr, .. } = s
                && env.get(&name.text).is_none()
            {
                match eval_expr(expr, env) {
                    Ok(v) => {
                        env.insert(name.text.clone(), v);
                        progressed = true;
                    }
                    Err(EvalError::Unbound(_)) => {}
                    Err(EvalError::Fatal(msg)) => return Err(msg),
                }
            }
        }
        for ((inst, port), (child, lets, rhs)) in derived {
            if env.inst_outs.contains_key(&(inst.clone(), port.clone())) {
                continue;
            }
            let mut cenv = build_child_env(child, env);
            let mut ready = true;
            for s in lets {
                if let Stmt::Let { name, expr, .. } = s {
                    match eval_expr(expr, &cenv) {
                        Ok(v) => cenv.insert(name.text.clone(), v),
                        Err(EvalError::Unbound(_)) => {
                            ready = false;
                            break;
                        }
                        Err(EvalError::Fatal(msg)) => return Err(msg),
                    }
                }
            }
            if !ready {
                continue;
            }
            match eval_expr(rhs, &cenv) {
                Ok(v) => {
                    env.insert_inst_out(inst, port, v.clone());
                    child_out_map.insert(format!("{inst}.{port}"), format_bits(&v));
                    progressed = true;
                }
                Err(EvalError::Unbound(_)) => {}
                Err(EvalError::Fatal(msg)) => return Err(msg),
            }
        }
        if derived.keys().all(|k| env.inst_outs.contains_key(k)) {
            return Ok(());
        }
        if !progressed {
            break;
        }
    }
    let unresolved: Vec<String> = derived
        .keys()
        .filter(|k| !env.inst_outs.contains_key(*k))
        .map(|(i, p)| format!("{i}.{p}"))
        .collect();
    Err(format!(
        "failed to resolve derived child outputs in `{}`: {}",
        unit.module.name.text,
        unresolved.join(", ")
    ))
}

fn build_child_env(child: &OpaqueChildInstance, parent_env: &Env) -> Env {
    let mut cenv = Env::default();
    for conn in &child.conns {
        if let Ok(v) = eval_expr(&conn.expr, parent_env) {
            cenv.insert(conn.port.text.clone(), v);
        }
    }
    for p in &child.view.ports {
        if p.dir == Dir::Output
            && matches!(p.ty, Ty::Bits(_))
            && let Some(v) = parent_env
                .inst_outs
                .get(&(child.inst_name.clone(), p.name.text.clone()))
        {
            cenv.insert(p.name.text.clone(), v.clone());
        }
    }
    cenv
}

fn clauses_all_hold(clauses: &[ContractClause], env: &Env) -> Result<bool, String> {
    for c in clauses {
        if !eval_clause_bool(&c.lets, &c.expr, env)? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn check_clauses(
    clauses: &[ContractClause],
    env: &Env,
    code: &'static str,
    kind: &ObligationKind,
    message: &str,
    inputs: &BTreeMap<String, String>,
    regs: &BTreeMap<String, String>,
    child_outputs: &BTreeMap<String, String>,
    outputs: &BTreeMap<String, core_ir::Bits>,
) -> Option<VerifyDiagnostic> {
    for (idx, c) in clauses.iter().enumerate() {
        let ok = eval_clause_bool(&c.lets, &c.expr, env).unwrap_or(false);
        if !ok {
            let out_fmt = outputs
                .iter()
                .map(|(k, v)| (k.clone(), format_bits(v)))
                .collect();
            let obl_id = ObligationId {
                module: c.module.clone(),
                kind: kind.clone(),
                index: idx,
            };
            return Some(VerifyDiagnostic {
                code,
                pos: c.pos,
                file: None,
                message: format!("{message} ({obl_id})"),
                clause: Some(
                    match c.kind {
                        parse::ast::ContractKind::Requires => "requires",
                        parse::ast::ContractKind::Ensures => "ensures",
                        parse::ast::ContractKind::Invariant => "invariant",
                    }
                    .to_owned(),
                ),
                counterexample: Some(Counterexample {
                    inputs: inputs.clone(),
                    regs: regs.clone(),
                    child_outputs: child_outputs.clone(),
                    outputs: out_fmt,
                    note: format!("obligation {obl_id} evaluated to false"),
                }),
                hint: Some("strengthen preconditions or fix the module RTL".to_owned()),
            });
        }
    }
    None
}

fn build_boundary_vectors(len: usize) -> Vec<Vec<u128>> {
    if len == 0 {
        return vec![Vec::new()];
    }
    let patterns = [
        0u128,
        1u128,
        u128::MAX,
        u128::MAX - 1,
        0xAAAA_AAAA_AAAA_AAAA_AAAA_AAAA_AAAA_AAAA,
        0x5555_5555_5555_5555_5555_5555_5555_5555,
    ];
    patterns.iter().map(|&p| vec![p; len]).collect()
}

struct XorShift64(u64);

impl XorShift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_u128(&mut self) -> u128 {
        let hi = u128::from(self.next_u64());
        let lo = u128::from(self.next_u64());
        (hi << 64) | lo
    }
}
