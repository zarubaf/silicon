// SPDX-License-Identifier: Apache-2.0
//! Standalone, context-minimal Lean 4 obligation emitter.
//!
//! Emits one `.lean` module per `OpaqueModuleUnit` using pure `BitVec` expressions
//! and universal quantification over child outputs against child `ensures`. Zero
//! child RTL ever appears in a parent obligation file.

use std::fmt::Write;

use core_ir::Pred;
use core_ir::ast::{BinOp, Dir, Expr, Port, Stmt, Ty, UnOp};

use crate::opacity::{ContractClause, OpaqueChildInstance, OpaqueModuleUnit};

/// Returns the deterministic theorem names emitted for `unit`.
#[must_use]
pub fn target_names(unit: &OpaqueModuleUnit) -> Vec<String> {
    let mod_id = sanitize_ident(&unit.module.name.text);
    let mut out = Vec::new();
    for (i, _) in unit.invariants.iter().enumerate() {
        out.push(format!("{mod_id}_inv_reset_{i}"));
    }
    for child in &unit.children {
        let inst_id = sanitize_ident(&child.inst_name);
        for (i, _) in child.view.requires.iter().enumerate() {
            out.push(format!("{mod_id}_child_{inst_id}_req_{i}"));
        }
    }
    for (i, _) in unit.ensures.iter().enumerate() {
        out.push(format!("{mod_id}_ensures_{i}"));
    }
    for (i, _) in unit.invariants.iter().enumerate() {
        out.push(format!("{mod_id}_inv_preserve_{i}"));
    }
    out
}

/// Emits one standalone Lean 4 obligation module for `unit`.
#[must_use]
pub fn emit_lean_module(unit: &OpaqueModuleUnit, source_file: Option<&str>) -> String {
    let mut out = String::new();
    let mod_name = &unit.module.name.text;
    let mod_id = sanitize_ident(mod_name);
    let file_label = source_file.unwrap_or("<root>");

    let _ = writeln!(out, "-- SPDX-License-Identifier: Apache-2.0");
    let _ = writeln!(
        out,
        "-- Auto-generated compositional obligations for `{mod_name}`"
    );
    let _ = writeln!(out, "-- interface-hash: {}", unit.interface_hash.as_str());
    let _ = writeln!(out, "-- proof-key: {}", unit.proof_key.as_str());
    let _ = writeln!(out, "import Silicon.Contract.Compositional");
    let _ = writeln!(out, "import Silicon.Contract.Transport");
    let _ = writeln!(out, "import Std.Tactic.BVDecide");
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace Silicon.Obligations.{mod_id}");
    let _ = writeln!(out);

    let data_inputs = data_ports(&unit.module.ports, Dir::Input);
    let data_outputs = data_ports(&unit.module.ports, Dir::Output);
    let regs = collect_regs(&unit.module.stmts);

    emit_child_contract_decls(&mut out, &unit.children);
    emit_binders_comment(&mut out, &data_inputs, &data_outputs, &regs);

    let binders = build_universal_binders(&data_inputs, &regs, &unit.children);
    let body_lets = build_body_lets(&unit.module.stmts);

    // 1. InvariantReset
    for (i, inv) in unit.invariants.iter().enumerate() {
        emit_theorem(
            &mut out,
            &format!("{mod_id}_inv_reset_{i}"),
            &format!(
                "{file_label}:{}:{} {mod_name}.inv_reset.{i}",
                inv.pos.line, inv.pos.col
            ),
            &binders,
            &unit.requires,
            &[],
            &unit.children,
            &body_lets,
            &emit_clause_expr(inv),
            true,
        );
    }

    // 2. ChildRequires (opaque to child RTL)
    for child in &unit.children {
        let inst_id = sanitize_ident(&child.inst_name);
        for (i, creq) in child.view.requires.iter().enumerate() {
            emit_theorem(
                &mut out,
                &format!("{mod_id}_child_{inst_id}_req_{i}"),
                &format!(
                    "{file_label}:{}:{} {mod_name}.{}.requires.{i}",
                    creq.pos.line, creq.pos.col, child.inst_name
                ),
                &binders,
                &unit.requires,
                &unit.invariants,
                &unit.children,
                &body_lets,
                &emit_child_expr_subst(child, creq),
                false,
            );
        }
    }

    // 3. Ensures
    for (i, ens) in unit.ensures.iter().enumerate() {
        emit_theorem(
            &mut out,
            &format!("{mod_id}_ensures_{i}"),
            &format!(
                "{file_label}:{}:{} {mod_name}.ensures.{i}",
                ens.pos.line, ens.pos.col
            ),
            &binders,
            &unit.requires,
            &unit.invariants,
            &unit.children,
            &body_lets,
            &emit_clause_expr(ens),
            false,
        );
    }

    // 4. InvariantPreserve
    for (i, inv) in unit.invariants.iter().enumerate() {
        emit_theorem(
            &mut out,
            &format!("{mod_id}_inv_preserve_{i}"),
            &format!(
                "{file_label}:{}:{} {mod_name}.inv_preserve.{i}",
                inv.pos.line, inv.pos.col
            ),
            &binders,
            &unit.requires,
            &unit.invariants,
            &unit.children,
            &body_lets,
            &emit_clause_expr(inv),
            false,
        );
    }

    let _ = writeln!(out, "end Silicon.Obligations.{mod_id}");
    out
}

#[allow(clippy::too_many_arguments)]
fn emit_theorem(
    out: &mut String,
    thm: &str,
    span_tag: &str,
    binders: &str,
    requires: &[ContractClause],
    invariants: &[ContractClause],
    children: &[OpaqueChildInstance],
    body_lets: &[String],
    goal: &str,
    hint_omega: bool,
) {
    let _ = writeln!(out, "-- @silicon-span {span_tag}");
    let _ = writeln!(out, "theorem {thm} {binders} :");
    if invariants.is_empty() {
        emit_hyps(out, requires, children, body_lets, true);
    } else {
        emit_parent_hyps(out, requires, invariants, children, body_lets);
    }
    let _ = writeln!(out, "    {goal} = 1#1 := by");
    if hint_omega {
        let _ = writeln!(
            out,
            "  -- Use `omega` or `decide` if a goal falls outside `bv_decide`."
        );
    }
    let _ = writeln!(out, "  intros");
    let _ = writeln!(out, "  bv_decide");
    let _ = writeln!(out);
}

fn sanitize_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        out.insert(0, 'm');
    }
    out
}

fn data_ports(ports: &[Port], dir: Dir) -> Vec<(String, u32)> {
    ports
        .iter()
        .filter(|p| p.dir == dir)
        .filter_map(|p| match p.ty {
            Ty::Clock => None,
            Ty::Bits(n) => Some((p.name.text.clone(), n.value)),
        })
        .collect()
}

fn collect_regs(stmts: &[Stmt]) -> Vec<(String, u32)> {
    stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Reg { name, width, .. } => Some((name.text.clone(), width.value)),
            _ => None,
        })
        .collect()
}

fn emit_child_contract_decls(out: &mut String, children: &[OpaqueChildInstance]) {
    if children.is_empty() {
        return;
    }
    let _ = writeln!(
        out,
        "-- Opaque child contract interfaces (zero child RTL emitted)"
    );
    for child in children {
        let _ = writeln!(
            out,
            "-- instance `{}` : `{}` (iface {})",
            child.inst_name,
            child.module_name,
            child.view.interface_hash.short()
        );
    }
    let _ = writeln!(out);
}

fn emit_binders_comment(
    out: &mut String,
    inputs: &[(String, u32)],
    outputs: &[(String, u32)],
    regs: &[(String, u32)],
) {
    let _ = writeln!(
        out,
        "-- ports: {} inputs, {} outputs, {} regs",
        inputs.len(),
        outputs.len(),
        regs.len()
    );
    let _ = writeln!(out);
}

fn build_universal_binders(
    inputs: &[(String, u32)],
    regs: &[(String, u32)],
    children: &[OpaqueChildInstance],
) -> String {
    let mut parts = Vec::new();
    for (name, w) in inputs {
        parts.push(format!("({} : BitVec {w})", sanitize_ident(name)));
    }
    for (name, w) in regs {
        parts.push(format!("({} : BitVec {w})", sanitize_ident(name)));
    }
    for child in children {
        for (out_name, w) in data_ports(&child.view.ports, Dir::Output) {
            parts.push(format!(
                "({}_{} : BitVec {w})",
                sanitize_ident(&child.inst_name),
                sanitize_ident(&out_name)
            ));
        }
    }
    parts.join(" ")
}

fn build_body_lets(stmts: &[Stmt]) -> Vec<String> {
    let mut out = Vec::new();
    for s in stmts {
        match s {
            Stmt::Let { name, expr, .. } => {
                out.push(format!(
                    "let {} := {};",
                    sanitize_ident(&name.text),
                    emit_expr(expr)
                ));
            }
            Stmt::Assign { out: o, expr, .. } => {
                out.push(format!(
                    "let {} := {};",
                    sanitize_ident(&o.text),
                    emit_expr(expr)
                ));
            }
            _ => {}
        }
    }
    out
}

fn emit_hyps(
    out: &mut String,
    requires: &[ContractClause],
    children: &[OpaqueChildInstance],
    body_lets: &[String],
    _reset_only: bool,
) {
    for l in body_lets {
        let _ = writeln!(out, "    {l}");
    }
    for (i, req) in requires.iter().enumerate() {
        let _ = writeln!(out, "    (hreq_{i} : {} = 1#1) →", emit_clause_expr(req));
    }
    for child in children {
        let inst_id = sanitize_ident(&child.inst_name);
        for (i, ens) in child.view.ensures.iter().enumerate() {
            let _ = writeln!(
                out,
                "    (hchild_{inst_id}_ens_{i} : {} = 1#1) →",
                emit_child_expr_subst(child, ens)
            );
        }
    }
}

fn emit_parent_hyps(
    out: &mut String,
    requires: &[ContractClause],
    invariants: &[ContractClause],
    children: &[OpaqueChildInstance],
    body_lets: &[String],
) {
    for l in body_lets {
        let _ = writeln!(out, "    {l}");
    }
    for (i, req) in requires.iter().enumerate() {
        let _ = writeln!(out, "    (hreq_{i} : {} = 1#1) →", emit_clause_expr(req));
    }
    for (i, inv) in invariants.iter().enumerate() {
        let _ = writeln!(out, "    (hinv_{i} : {} = 1#1) →", emit_clause_expr(inv));
    }
    for child in children {
        let inst_id = sanitize_ident(&child.inst_name);
        for (i, ens) in child.view.ensures.iter().enumerate() {
            let _ = writeln!(
                out,
                "    (hchild_{inst_id}_ens_{i} : {} = 1#1) →",
                emit_child_expr_subst(child, ens)
            );
        }
    }
}

fn emit_clause_expr(clause: &ContractClause) -> String {
    let mut out = String::new();
    for s in &clause.lets {
        if let Stmt::Let { name, expr, .. } = s {
            let _ = write!(
                out,
                "let {} := {}; ",
                sanitize_ident(&name.text),
                emit_expr(expr)
            );
        }
    }
    out.push_str(&emit_expr(&clause.expr));
    out
}

fn emit_child_expr_subst(child: &OpaqueChildInstance, clause: &ContractClause) -> String {
    let inst_id = sanitize_ident(&child.inst_name);
    let mut out = String::new();
    for conn in &child.conns {
        let _ = write!(
            out,
            "let {} := {}; ",
            sanitize_ident(&conn.port.text),
            emit_expr(&conn.expr)
        );
    }
    for (p, _) in data_ports(&child.view.ports, Dir::Output) {
        let pid = sanitize_ident(&p);
        let _ = write!(out, "let {pid} := {inst_id}_{pid}; ");
    }
    out.push_str(&emit_clause_expr(clause));
    out
}

fn emit_expr(expr: &Expr) -> String {
    match expr {
        Expr::Ref(n) => sanitize_ident(&n.text),
        Expr::InstOut { inst, port, .. } => {
            format!(
                "{}_{}",
                sanitize_ident(&inst.text),
                sanitize_ident(&port.text)
            )
        }
        Expr::Const { width, value, .. } => {
            format!("(BitVec.ofNat {} {value})", width.value)
        }
        Expr::Unary {
            op: UnOp::Not, arg, ..
        } => format!("(~~~ {})", emit_expr(arg)),
        Expr::Binary { op, lhs, rhs, .. } => {
            let (l, r) = (emit_expr(lhs), emit_expr(rhs));
            match op {
                BinOp::Add => format!("({l} + {r})"),
                BinOp::Sub => format!("({l} - {r})"),
                BinOp::Mul => format!("({l} * {r})"),
                BinOp::And => format!("({l} &&& {r})"),
                BinOp::Or => format!("({l} ||| {r})"),
                BinOp::Xor => format!("({l} ^^^ {r})"),
                BinOp::Shl => format!("(BitVec.shiftLeft {l} ({r}).toNat)"),
                BinOp::Shru => format!("(BitVec.ushiftRight {l} ({r}).toNat)"),
                BinOp::Shrs => format!("(BitVec.sshiftRight {l} ({r}).toNat)"),
                BinOp::Concat => format!("(BitVec.append {l} {r})"),
            }
        }
        Expr::Icmp { pred, lhs, rhs, .. } => {
            let (l, r) = (emit_expr(lhs), emit_expr(rhs));
            let cmp = match pred {
                Pred::Eq => format!("({l} == {r})"),
                Pred::Ne => format!("({l} != {r})"),
                Pred::Ult => format!("BitVec.ult {l} {r}"),
                Pred::Ule => format!("BitVec.ule {l} {r}"),
                Pred::Ugt => format!("BitVec.ult {r} {l}"),
                Pred::Uge => format!("BitVec.ule {r} {l}"),
                Pred::Slt => format!("BitVec.slt {l} {r}"),
                Pred::Sle => format!("BitVec.sle {l} {r}"),
                Pred::Sgt => format!("BitVec.slt {r} {l}"),
                Pred::Sge => format!("BitVec.sle {r} {l}"),
            };
            format!("(if {cmp} then 1#1 else 0#1)")
        }
        Expr::Mux {
            cond, then, els, ..
        } => format!(
            "(if {} == 1#1 then {} else {})",
            emit_expr(cond),
            emit_expr(then),
            emit_expr(els)
        ),
        Expr::Extract { arg, lo, width, .. } => {
            format!(
                "(BitVec.extractLsb' {lo} {} {})",
                width.value,
                emit_expr(arg)
            )
        }
        Expr::Replicate { arg, count, .. } => {
            format!("(BitVec.replicate {} {})", count.value, emit_expr(arg))
        }
        Expr::Read { mem, addr, .. } => {
            format!(
                "(mem_read_{} {})",
                sanitize_ident(&mem.text),
                emit_expr(addr)
            )
        }
    }
}
