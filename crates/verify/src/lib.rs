// SPDX-License-Identifier: Apache-2.0
//! Compositional contract verifier for Silicon.
//!
//! Enforces strict opacity on `requires`/`ensures`, computes two-key content-addressed
//! proof keys (`InterfaceHash` and `ProofKey`), caches certificates, emits standalone
//! Lean 4 obligation modules, communicates with persistent `silicon-check serve`,
//! provides an opaque native 2-state bitvector engine, and checks contracts during
//! simulation and fuzzing.

mod bv;
pub mod cache;
pub mod diag;
pub mod engine;
pub mod hash;
pub mod lean_emit;
pub mod opacity;
pub mod protocol;
pub mod sim;
pub mod sva_emit;

use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::path::PathBuf;

use core_ir::ast::Design as AstDesign;
use core_ir::typed::Design as TypedDesign;
use elab::LoweredContract;

pub use cache::{CacheStatus, CachedCert, ProofCache, mode_tag};
pub use diag::{VerifyDiagnostic, render as render_diagnostic};
pub use engine::{
    ALLOWED_AXIOMS, Counterexample, DEFAULT_SEED, EngineInfo, EngineKind, EvidenceMode,
    LeanDaemonEngine, NativeBvEngine, ObligationId, ObligationKind, UnitResult, VerificationEngine,
    validate_axioms,
};
pub use hash::{InterfaceHash, ProofKey, compute_interface_hash, compute_proof_key};
pub use lean_emit::{emit_lean_module, target_names};
pub use opacity::{
    ChildContractView, ContractClause, OpaqueChildInstance, OpaqueModuleUnit, extract_units,
};
pub use sim::{ContractSim, ContractViolation, fuzz_contracts};
pub use sva_emit::emit_sva_monitors;

/// Default toolchain identifier bound into every `ProofKey` and cache entry.
pub const DEFAULT_TOOLCHAIN: &str = "silicon-verify-v1";

/// Options controlling `verify_design`.
#[derive(Clone, Debug)]
pub struct VerifyOptions {
    pub cache_dir: Option<PathBuf>,
    pub no_cache: bool,
    pub explain_cache: bool,
    pub unproved: bool,
    pub engine: EngineKind,
    pub emit_obligations: Option<PathBuf>,
    pub emit_sva: Option<PathBuf>,
    pub fuzz_cycles: usize,
    pub toolchain: String,
    /// Optional map from `Pos::file` index to `(path, source_text)`.
    pub source_files: BTreeMap<usize, (String, String)>,
}

impl Default for VerifyOptions {
    fn default() -> Self {
        Self {
            cache_dir: None,
            no_cache: false,
            explain_cache: false,
            unproved: false,
            engine: EngineKind::Auto,
            emit_obligations: None,
            emit_sva: None,
            fuzz_cycles: 0,
            toolchain: DEFAULT_TOOLCHAIN.to_owned(),
            source_files: BTreeMap::new(),
        }
    }
}

/// High-level verification outcome for one module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModuleStatus {
    Verified,
    Cached,
    Failed,
    Unproved,
}

impl ModuleStatus {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Verified => "ok",
            Self::Cached => "cached",
            Self::Failed => "FAIL",
            Self::Unproved => "unproved",
        }
    }
}

/// Verification report row for one module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleReport {
    pub module: String,
    pub status: ModuleStatus,
    pub evidence: EvidenceMode,
    pub interface_hash: InterfaceHash,
    pub proof_key: ProofKey,
    pub elapsed_ms: u64,
    pub cache_reason: Option<String>,
    pub failure: Option<VerifyDiagnostic>,
}

/// Full report returned by `verify_design`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyReport {
    pub reports: Vec<ModuleReport>,
    pub fuzz_cycles_passed: usize,
    pub diagnostics: Vec<VerifyDiagnostic>,
}

impl VerifyReport {
    #[must_use]
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
            && self
                .reports
                .iter()
                .all(|r| r.status != ModuleStatus::Failed)
    }

    /// Formats a compact summary table (`MODULE | STATUS | EVIDENCE | IFACE | PROOF | MS`).
    #[must_use]
    pub fn format_table(&self, explain_cache: bool) -> String {
        let mut out = String::from("MODULE | STATUS | EVIDENCE | IFACE | PROOF | MS\n");
        for r in &self.reports {
            let _ = writeln!(
                out,
                "{} | {} | {} | {} | {} | {}",
                r.module,
                r.status.as_str(),
                r.evidence,
                r.interface_hash.short(),
                r.proof_key.short(),
                r.elapsed_ms
            );
            if explain_cache && let Some(reason) = &r.cache_reason {
                let _ = writeln!(out, "  cache: {reason}");
            }
        }
        if self.fuzz_cycles_passed > 0 {
            let _ = writeln!(out, "fuzz: {} cycles passed", self.fuzz_cycles_passed);
        }
        out
    }
}

/// Runs opacity extraction, optional fuzzing, cache lookup, bottom-up verification,
/// certificate storage, and optional Lean obligation emission.
///
/// # Errors
/// Returns an error string on engine transport/spawn failure or I/O failure when emitting
/// obligations. Opacity errors and contract failures are returned inside `VerifyReport`.
pub fn verify_design(
    design: &AstDesign,
    typed: Option<&TypedDesign>,
    contracts: &[LoweredContract],
    opts: &VerifyOptions,
) -> Result<VerifyReport, String> {
    let units = match extract_units(design, contracts, &opts.toolchain) {
        Ok(u) => u,
        Err(mut diagnostics) => {
            attach_files(&mut diagnostics, &opts.source_files);
            return Ok(VerifyReport {
                reports: Vec::new(),
                fuzz_cycles_passed: 0,
                diagnostics,
            });
        }
    };

    let mut fuzz_cycles_passed = 0usize;
    if opts.fuzz_cycles > 0
        && let Some(typed_design) = typed
    {
        match fuzz_contracts(
            design,
            typed_design,
            contracts,
            opts.fuzz_cycles,
            DEFAULT_SEED,
        )? {
            Ok(n) => fuzz_cycles_passed = n,
            Err(v) => {
                let mut diag = VerifyDiagnostic {
                    code: "V001",
                    pos: v.pos,
                    file: None,
                    message: format!(
                        "fuzzing detected `{:?}` violation in `{}` at cycle {}",
                        v.kind, v.module, v.cycle
                    ),
                    clause: Some(format!("{:?}", v.kind).to_lowercase()),
                    counterexample: Some(Counterexample {
                        inputs: v.assignments,
                        regs: BTreeMap::new(),
                        child_outputs: BTreeMap::new(),
                        outputs: BTreeMap::new(),
                        note: format!("cycle {}", v.cycle),
                    }),
                    hint: Some("fix the RTL or refine the module contract".to_owned()),
                };
                attach_file(&mut diag, &opts.source_files);
                return Ok(VerifyReport {
                    reports: Vec::new(),
                    fuzz_cycles_passed: 0,
                    diagnostics: vec![diag],
                });
            }
        }
    }

    let cache = ProofCache::new(
        opts.cache_dir
            .clone()
            .unwrap_or_else(ProofCache::default_dir),
    );

    if let Some(dir) = &opts.emit_obligations {
        fs::create_dir_all(dir)
            .map_err(|e| format!("cannot create obligation dir `{}`: {e}", dir.display()))?;
    }

    let root_file = opts.source_files.get(&0).map(|(p, _)| p.as_str());
    if let Some(sva_path) = &opts.emit_sva {
        if let Some(parent) = sva_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create SVA dir `{}`: {e}", parent.display()))?;
        }
        let sva = emit_sva_monitors(design, contracts, root_file);
        fs::write(sva_path, sva)
            .map_err(|e| format!("cannot write SVA file `{}`: {e}", sva_path.display()))?;
    }

    let mut engine: Box<dyn VerificationEngine> = select_engine(opts.engine)?;
    engine.handshake()?;

    let mut reports = Vec::with_capacity(units.len());
    let mut diagnostics = Vec::new();

    for unit in &units {
        let report = run_unit(unit, root_file, &cache, engine.as_mut(), opts)?;
        if let Some(diag) = &report.failure {
            diagnostics.push(diag.clone());
        }
        reports.push(report);
    }

    Ok(VerifyReport {
        reports,
        fuzz_cycles_passed,
        diagnostics,
    })
}

fn run_unit(
    unit: &OpaqueModuleUnit,
    root_file: Option<&str>,
    cache: &ProofCache,
    engine: &mut dyn VerificationEngine,
    opts: &VerifyOptions,
) -> Result<ModuleReport, String> {
    let lean_src = emit_lean_module(unit, root_file);
    if let Some(dir) = &opts.emit_obligations {
        let file_path = dir.join(format!("{}.lean", unit.module.name.text));
        fs::write(&file_path, &lean_src).map_err(|e| {
            format!(
                "cannot write obligation file `{}`: {e}",
                file_path.display()
            )
        })?;
    }

    if opts.unproved {
        return Ok(ModuleReport {
            module: unit.module.name.text.clone(),
            status: ModuleStatus::Unproved,
            evidence: EvidenceMode::Unproved,
            interface_hash: unit.interface_hash.clone(),
            proof_key: unit.proof_key.clone(),
            elapsed_ms: 0,
            cache_reason: Some("skipped via --unproved".to_owned()),
            failure: None,
        });
    }

    let cache_reason = if opts.no_cache {
        Some("cache disabled via --no-cache".to_owned())
    } else {
        match cache.lookup(unit, &opts.toolchain, opts.engine) {
            CacheStatus::Hit(cert) => {
                let ev = parse_evidence(&cert.evidence_mode);
                return Ok(ModuleReport {
                    module: unit.module.name.text.clone(),
                    status: ModuleStatus::Cached,
                    evidence: ev,
                    interface_hash: unit.interface_hash.clone(),
                    proof_key: unit.proof_key.clone(),
                    elapsed_ms: 0,
                    cache_reason: Some(format!(
                        "hit {}",
                        cache.cert_path(&unit.proof_key, ev).display()
                    )),
                    failure: None,
                });
            }
            CacheStatus::Miss { reason } => Some(reason),
        }
    };

    let mut res = engine.verify_unit(unit, &lean_src)?;
    if let Some(ref mut diag) = res.failure {
        attach_file(diag, &opts.source_files);
        let failure = diag.clone();
        return Ok(ModuleReport {
            module: res.module,
            status: ModuleStatus::Failed,
            evidence: res.evidence,
            interface_hash: res.interface_hash,
            proof_key: res.proof_key,
            elapsed_ms: res.elapsed_ms,
            cache_reason,
            failure: Some(failure),
        });
    }

    if !opts.no_cache && res.evidence != EvidenceMode::Unproved {
        let cert = CachedCert {
            module: unit.module.name.text.clone(),
            interface_hash: unit.interface_hash.as_str().to_owned(),
            proof_key: unit.proof_key.as_str().to_owned(),
            evidence_mode: res.evidence.as_str().to_owned(),
            tactic: res.tactic.clone(),
            obligations_count: res.obligations_checked,
            children: unit
                .children
                .iter()
                .map(|c| {
                    (
                        c.inst_name.clone(),
                        c.view.interface_hash.as_str().to_owned(),
                    )
                })
                .collect(),
            toolchain: opts.toolchain.clone(),
        };
        cache.store(&cert)?;
    }

    Ok(ModuleReport {
        module: res.module,
        status: ModuleStatus::Verified,
        evidence: res.evidence,
        interface_hash: res.interface_hash,
        proof_key: res.proof_key,
        elapsed_ms: res.elapsed_ms,
        cache_reason,
        failure: None,
    })
}

fn select_engine(kind: EngineKind) -> Result<Box<dyn VerificationEngine>, String> {
    match kind {
        EngineKind::Native => Ok(Box::new(NativeBvEngine::new())),
        EngineKind::Lean => Ok(Box::new(LeanDaemonEngine::spawn()?)),
        EngineKind::Auto => {
            if let Ok(mut daemon) = LeanDaemonEngine::spawn()
                && daemon.handshake().is_ok()
            {
                return Ok(Box::new(daemon));
            }
            Ok(Box::new(NativeBvEngine::new()))
        }
    }
}

fn parse_evidence(s: &str) -> EvidenceMode {
    match s {
        "lean-kernel" => EvidenceMode::LeanKernel,
        "native-exhaustive" => EvidenceMode::NativeExhaustive,
        "native-bounded" => EvidenceMode::NativeBounded,
        _ => EvidenceMode::Unproved,
    }
}

fn attach_file(diag: &mut VerifyDiagnostic, files: &BTreeMap<usize, (String, String)>) {
    if diag.file.is_none()
        && let Some((path, _)) = files.get(&diag.pos.file)
    {
        diag.file = Some(path.clone());
    }
}

fn attach_files(diags: &mut [VerifyDiagnostic], files: &BTreeMap<usize, (String, String)>) {
    for d in diags {
        attach_file(d, files);
    }
}
