// SPDX-License-Identifier: Apache-2.0
//! Span-mapped diagnostics for contract verification and simulation.

use std::fmt::Write;

use parse::ast::Pos;

use crate::engine::Counterexample;

/// A structured verification diagnostic mapped back to a `.si` source span.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyDiagnostic {
    pub code: &'static str,
    pub pos: Pos,
    pub file: Option<String>,
    pub message: String,
    pub clause: Option<String>,
    pub counterexample: Option<Counterexample>,
    pub hint: Option<String>,
}

/// Renders a diagnostic with source line gutter, caret underline, counterexample, and hint.
#[must_use]
pub fn render(diag: &VerifyDiagnostic, source: Option<&str>) -> String {
    let mut out = String::new();
    let file_prefix = diag
        .file
        .as_deref()
        .map_or_else(String::new, |f| format!("{f}:"));
    let _ = writeln!(
        out,
        "error[{}]: {file_prefix}{}:{}: {}",
        diag.code, diag.pos.line, diag.pos.col, diag.message
    );
    if let Some(src) = source
        && diag.pos.line >= 1
        && let Some(line_text) = src.lines().nth(diag.pos.line - 1)
    {
        let line_no = diag.pos.line.to_string();
        let pad = " ".repeat(line_no.len());
        let caret_col = diag.pos.col.saturating_sub(1);
        let caret_pad = " ".repeat(caret_col.min(line_text.len()));
        let caret_len = if let Some(clause) = &diag.clause {
            clause.len().clamp(1, 40)
        } else {
            line_text.len().saturating_sub(caret_col).clamp(1, 24)
        };
        let carets = "^".repeat(caret_len);
        let _ = writeln!(out, " {pad} |");
        let _ = writeln!(out, " {line_no} | {line_text}");
        let _ = writeln!(out, " {pad} | {caret_pad}{carets}");
    }
    if let Some(cx) = &diag.counterexample {
        let _ = writeln!(out, "  counterexample:");
        for (k, v) in &cx.inputs {
            let _ = writeln!(out, "    input  {k} = {v}");
        }
        for (k, v) in &cx.regs {
            let _ = writeln!(out, "    reg    {k} = {v}");
        }
        for (k, v) in &cx.child_outputs {
            let _ = writeln!(out, "    child  {k} = {v}");
        }
        for (k, v) in &cx.outputs {
            let _ = writeln!(out, "    output {k} = {v}");
        }
        if !cx.note.is_empty() {
            let _ = writeln!(out, "    note: {}", cx.note);
        }
    }
    if let Some(hint) = &diag.hint {
        let _ = writeln!(out, "  hint: {hint}");
    }
    out
}
