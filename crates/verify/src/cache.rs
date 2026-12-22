// SPDX-License-Identifier: Apache-2.0
//! Two-key content-addressed proof certificate cache isolated by evidence mode.
//!
//! Certificates are stored at `<root>/v1/<proof_key>.<mode_tag>.cert` in a deterministic
//! S-expression format with no timestamps or host paths. `Unproved` is never cached,
//! and weaker evidence modes never satisfy stronger engine requests or overwrite
//! stronger certificates.

use std::fmt::Write;
use std::fs;
use std::io::Write as IoWrite;
use std::path::{Path, PathBuf};

use crate::engine::{EngineKind, EvidenceMode};
use crate::hash::ProofKey;
use crate::opacity::OpaqueModuleUnit;

/// A stored proof certificate for one module unit and evidence mode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CachedCert {
    pub module: String,
    pub interface_hash: String,
    pub proof_key: String,
    pub evidence_mode: String,
    pub tactic: String,
    pub obligations_count: usize,
    pub children: Vec<(String, String)>,
    pub toolchain: String,
}

/// Outcome of querying the proof cache.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CacheStatus {
    Hit(CachedCert),
    Miss { reason: String },
}

/// Content-addressed directory holding proof certificates keyed by `(proof_key, mode_tag)`.
#[derive(Clone, Debug)]
pub struct ProofCache {
    root: PathBuf,
}

/// Returns the filename tag for a cacheable evidence mode, or `None` for `Unproved`.
#[must_use]
pub fn mode_tag(evidence: EvidenceMode) -> Option<&'static str> {
    match evidence {
        EvidenceMode::LeanKernel => Some("lean"),
        EvidenceMode::NativeExhaustive => Some("native-ex"),
        EvidenceMode::NativeBounded => Some("native-bd"),
        EvidenceMode::Unproved => None,
    }
}

fn parse_evidence_str(s: &str) -> EvidenceMode {
    match s {
        "lean-kernel" => EvidenceMode::LeanKernel,
        "native-exhaustive" => EvidenceMode::NativeExhaustive,
        "native-bounded" => EvidenceMode::NativeBounded,
        _ => EvidenceMode::Unproved,
    }
}

impl ProofCache {
    #[must_use]
    pub fn new(root: PathBuf) -> Self {
        Self { root }
    }

    #[must_use]
    pub fn default_dir() -> PathBuf {
        std::env::var_os("SILICON_CACHE_DIR")
            .map_or_else(|| PathBuf::from(".silicon-cache"), PathBuf::from)
    }

    #[must_use]
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Returns the certificate path for `key` and a cacheable evidence mode tag.
    #[must_use]
    pub fn cert_path(&self, key: &ProofKey, evidence: EvidenceMode) -> PathBuf {
        let tag = mode_tag(evidence).unwrap_or("unproved");
        self.root
            .join("v1")
            .join(format!("{}.{tag}.cert", key.as_str()))
    }

    /// Looks up the strongest acceptable certificate for `unit` and requested `engine`.
    #[must_use]
    pub fn lookup(
        &self,
        unit: &OpaqueModuleUnit,
        toolchain: &str,
        engine: EngineKind,
    ) -> CacheStatus {
        let candidates: &[EvidenceMode] = match engine {
            EngineKind::Lean => &[EvidenceMode::LeanKernel],
            EngineKind::Auto | EngineKind::Native => &[
                EvidenceMode::LeanKernel,
                EvidenceMode::NativeExhaustive,
                EvidenceMode::NativeBounded,
            ],
        };
        let mut last_reason = format!("no certificate for proof key {}", unit.proof_key.short());
        for &mode in candidates {
            match self.lookup_mode(unit, toolchain, mode) {
                CacheStatus::Hit(cert) => return CacheStatus::Hit(cert),
                CacheStatus::Miss { reason } => {
                    if !reason.starts_with("no certificate") {
                        last_reason = reason;
                    }
                }
            }
        }
        CacheStatus::Miss {
            reason: last_reason,
        }
    }

    fn lookup_mode(
        &self,
        unit: &OpaqueModuleUnit,
        toolchain: &str,
        mode: EvidenceMode,
    ) -> CacheStatus {
        let path = self.cert_path(&unit.proof_key, mode);
        let text = match fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return CacheStatus::Miss {
                    reason: format!("no certificate for proof key {}", unit.proof_key.short()),
                };
            }
            Err(e) => {
                return CacheStatus::Miss {
                    reason: format!("cannot read cache entry: {e}"),
                };
            }
        };
        let cert = match parse_cert(&text) {
            Ok(c) => c,
            Err(e) => {
                return CacheStatus::Miss {
                    reason: format!("corrupt cache entry: {e}"),
                };
            }
        };
        if cert.proof_key != unit.proof_key.as_str() {
            return CacheStatus::Miss {
                reason: "proof key mismatch in cache entry".to_owned(),
            };
        }
        if cert.interface_hash != unit.interface_hash.as_str() {
            return CacheStatus::Miss {
                reason: "interface hash mismatch in cache entry".to_owned(),
            };
        }
        if parse_evidence_str(&cert.evidence_mode) != mode {
            return CacheStatus::Miss {
                reason: format!(
                    "evidence mode mismatch in cache entry (expected {}, got `{}`)",
                    mode.as_str(),
                    cert.evidence_mode
                ),
            };
        }
        if cert.toolchain != toolchain {
            return CacheStatus::Miss {
                reason: format!(
                    "toolchain changed (cached `{}`, current `{toolchain}`)",
                    cert.toolchain
                ),
            };
        }
        CacheStatus::Hit(cert)
    }

    /// Atomically writes `cert` to `<root>/v1/<proof_key>.<mode_tag>.cert`.
    ///
    /// # Errors
    /// Returns an error if `evidence_mode` is `unproved` or if directory creation, write, or rename fails.
    pub fn store(&self, cert: &CachedCert) -> Result<(), String> {
        let mode = parse_evidence_str(&cert.evidence_mode);
        let Some(tag) = mode_tag(mode) else {
            return Err("refusing to cache unproved certificate".to_owned());
        };
        let key = ProofKey(cert.proof_key.clone());
        let path = self.cert_path(&key, mode);
        let dir = path
            .parent()
            .ok_or_else(|| "certificate path has no parent directory".to_owned())?;
        fs::create_dir_all(dir)
            .map_err(|e| format!("cannot create cache dir `{}`: {e}", dir.display()))?;
        let tmp = dir.join(format!(
            "{}.{tag}.cert.tmp.{}",
            cert.proof_key,
            std::process::id()
        ));
        let _ = fs::remove_file(&tmp);
        let body = format_cert(cert);
        let write_res = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp)
            .and_then(|mut f| f.write_all(body.as_bytes()))
            .and_then(|()| fs::rename(&tmp, &path));
        write_res.map_err(|e| {
            let _ = fs::remove_file(&tmp);
            format!("cannot store certificate `{}`: {e}", path.display())
        })
    }
}

fn quote(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Formats a certificate in canonical deterministic S-expression syntax.
#[must_use]
pub fn format_cert(cert: &CachedCert) -> String {
    let mut out = String::from("(silicon-cert-v1\n");
    out.push_str("  (module ");
    quote(&mut out, &cert.module);
    out.push_str(")\n");
    out.push_str("  (interface-hash ");
    quote(&mut out, &cert.interface_hash);
    out.push_str(")\n");
    out.push_str("  (proof-key ");
    quote(&mut out, &cert.proof_key);
    out.push_str(")\n");
    out.push_str("  (evidence ");
    quote(&mut out, &cert.evidence_mode);
    out.push_str(")\n");
    out.push_str("  (tactic ");
    quote(&mut out, &cert.tactic);
    out.push_str(")\n");
    let _ = writeln!(out, "  (obligations {})", cert.obligations_count);
    let mut sorted_children = cert.children.clone();
    sorted_children.sort();
    out.push_str("  (children");
    for (inst, hash) in &sorted_children {
        out.push_str(" (");
        quote(&mut out, inst);
        out.push(' ');
        quote(&mut out, hash);
        out.push(')');
    }
    out.push_str(")\n");
    out.push_str("  (toolchain ");
    quote(&mut out, &cert.toolchain);
    out.push_str("))\n");
    out
}

/// Parses a canonical certificate S-expression.
///
/// # Errors
/// Returns an error message when syntax is invalid or required fields are missing.
pub fn parse_cert(text: &str) -> Result<CachedCert, String> {
    let mut s = Sexp {
        bytes: text.as_bytes(),
        pos: 0,
    };
    s.expect(b'(')?;
    if s.atom()? != "silicon-cert-v1" {
        return Err("expected `silicon-cert-v1` header".to_owned());
    }
    let mut module = None;
    let mut interface_hash = None;
    let mut proof_key = None;
    let mut evidence_mode = None;
    let mut tactic = None;
    let mut obligations_count = None;
    let mut children = Vec::new();
    let mut toolchain = None;

    loop {
        s.ws();
        if s.peek() == Some(b')') {
            s.pos += 1;
            break;
        }
        s.expect(b'(')?;
        let key = s.atom()?;
        match key.as_str() {
            "module" => module = Some(s.quoted()?),
            "interface-hash" => interface_hash = Some(s.quoted()?),
            "proof-key" => proof_key = Some(s.quoted()?),
            "evidence" => evidence_mode = Some(s.quoted()?),
            "tactic" => tactic = Some(s.quoted()?),
            "obligations" => {
                let n = s.atom()?;
                obligations_count = Some(
                    n.parse::<usize>()
                        .map_err(|_| format!("invalid obligations count `{n}`"))?,
                );
            }
            "children" => loop {
                s.ws();
                if s.peek() == Some(b')') {
                    break;
                }
                s.expect(b'(')?;
                let inst = s.quoted()?;
                let hash = s.quoted()?;
                s.ws();
                s.expect(b')')?;
                children.push((inst, hash));
            },
            "toolchain" => toolchain = Some(s.quoted()?),
            other => return Err(format!("unknown cert field `{other}`")),
        }
        s.ws();
        s.expect(b')')?;
    }
    s.ws();
    if s.pos != s.bytes.len() {
        return Err("trailing characters after certificate".to_owned());
    }
    Ok(CachedCert {
        module: module.ok_or_else(|| "missing `module`".to_owned())?,
        interface_hash: interface_hash.ok_or_else(|| "missing `interface-hash`".to_owned())?,
        proof_key: proof_key.ok_or_else(|| "missing `proof-key`".to_owned())?,
        evidence_mode: evidence_mode.ok_or_else(|| "missing `evidence`".to_owned())?,
        tactic: tactic.ok_or_else(|| "missing `tactic`".to_owned())?,
        obligations_count: obligations_count.ok_or_else(|| "missing `obligations`".to_owned())?,
        children,
        toolchain: toolchain.ok_or_else(|| "missing `toolchain`".to_owned())?,
    })
}

struct Sexp<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Sexp<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }

    fn expect(&mut self, b: u8) -> Result<(), String> {
        self.ws();
        if self.peek() == Some(b) {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!("expected `{}` at byte {}", b as char, self.pos))
        }
    }

    fn atom(&mut self) -> Result<String, String> {
        self.ws();
        let start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_whitespace() || b == b'(' || b == b')' || b == b'"' {
                break;
            }
            self.pos += 1;
        }
        if start == self.pos {
            return Err(format!("expected atom at byte {}", self.pos));
        }
        std::str::from_utf8(&self.bytes[start..self.pos])
            .map(str::to_owned)
            .map_err(|_| "invalid UTF-8 atom".to_owned())
    }

    fn quoted(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        while let Some(b) = self.peek() {
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let esc = self.peek().ok_or_else(|| "truncated escape".to_owned())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        other => return Err(format!("invalid escape `\\{}`", other as char)),
                    }
                }
                _ if b < 0x80 => {
                    self.pos += 1;
                    out.push(b as char);
                }
                _ => {
                    let start = self.pos;
                    while let Some(nb) = self.peek() {
                        if nb == b'"' || nb == b'\\' || nb < 0x80 {
                            break;
                        }
                        self.pos += 1;
                    }
                    let slice = std::str::from_utf8(&self.bytes[start..self.pos])
                        .map_err(|_| "invalid UTF-8 in quoted string".to_owned())?;
                    out.push_str(slice);
                }
            }
        }
        Err("unterminated quoted string".to_owned())
    }
}
