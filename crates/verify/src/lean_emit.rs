// SPDX-License-Identifier: Apache-2.0
//! Standalone, context-minimal Lean 4 obligation emitter.
//!
//! Emits one `.lean` module per `OpaqueModuleUnit` using pure `BitVec` expressions
//! and universal quantification over child outputs against child `ensures`. Zero
//! child RTL ever appears in a parent obligation file.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use core_ir::Pred;
use core_ir::ast::{BinOp, Dir, Expr, Port, Reset, Stmt, Ty, UnOp};

use crate::opacity::{ContractClause, OpaqueChildInstance, OpaqueModuleUnit};

/// Returns the deterministic theorem names emitted for `unit`.
#[must_use]
pub fn target_names(unit: &OpaqueModuleUnit) -> Vec<String> {
    let mod_id = sanitize_ident(&unit.module.name.text);
    let ns = format!("Silicon.Obligations.{mod_id}");
    let mut out = Vec::new();
    for (i, _) in unit.invariants.iter().enumerate() {
        out.push(format!("{ns}.{mod_id}_inv_reset_{i}"));
    }
    for child in &unit.children {
        let inst_id = sanitize_ident(&child.inst_name);
        for (i, _) in child.view.requires.iter().enumerate() {
            out.push(format!("{ns}.{mod_id}_child_{inst_id}_req_{i}"));
        }
    }
    for (i, _) in unit.ensures.iter().enumerate() {
        out.push(format!("{ns}.{mod_id}_ensures_{i}"));
    }
    for (i, _) in unit.invariants.iter().enumerate() {
        out.push(format!("{ns}.{mod_id}_inv_preserve_{i}"));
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
    let child_out_names = build_child_out_names(unit);
    let binders = build_universal_binders(&data_inputs, &regs, &unit.children, &child_out_names);
    let body_lets = build_body_lets(&unit.module.stmts, &child_out_names);
    let ctx = EmitCtx {
        requires: &unit.requires,
        invariants: &unit.invariants,
        children: &unit.children,
        body_lets: &body_lets,
        child_out_names: &child_out_names,
    };

    emit_child_contract_decls(&mut out, &unit.children);
    let _ = writeln!(
        out,
        "-- ports: {} inputs, {} outputs, {} regs\n",
        data_inputs.len(),
        data_outputs.len(),
        regs.len()
    );

    emit_reset_theorems(&mut out, unit, &mod_id, file_label, &binders, &ctx);
    emit_child_req_theorems(&mut out, unit, &mod_id, file_label, &binders, &ctx);
    emit_ensures_theorems(&mut out, unit, &mod_id, file_label, &binders, &ctx);
    emit_preserve_theorems(&mut out, unit, &mod_id, file_label, &binders, &ctx);

    let _ = writeln!(out, "end Silicon.Obligations.{mod_id}");
    out
}

struct EmitCtx<'a> {
    requires: &'a [ContractClause],
    invariants: &'a [ContractClause],
    children: &'a [OpaqueChildInstance],
    body_lets: &'a [String],
    child_out_names: &'a BTreeMap<(String, String), String>,
}

fn emit_reset_theorems(
    out: &mut String,
    unit: &OpaqueModuleUnit,
    mod_id: &str,
    file_label: &str,
    binders: &str,
    ctx: &EmitCtx<'_>,
) {
    let reset_regs: Vec<(&str, &Reset)> = unit
        .module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Reg {
                name,
                reset: Some(rst),
                ..
            } => Some((name.text.as_str(), rst)),
            _ => None,
        })
        .collect();
    let mut reset_hyps = Vec::new();
    let mut seen_rst = BTreeSet::new();
    for (_, rst) in &reset_regs {
        let sig = emit_expr(&rst.signal, ctx.child_out_names);
        if seen_rst.insert(sig.clone()) {
            reset_hyps.push(format!("(hrst_{} : {sig} = 1#1) →", reset_hyps.len()));
        }
    }
    let mut post_reset_lets = Vec::new();
    for (reg, rst) in &reset_regs {
        let r_id = sanitize_ident(reg);
        let sig = emit_expr(&rst.signal, ctx.child_out_names);
        let val = emit_expr(&rst.value, ctx.child_out_names);
        post_reset_lets.push(format!(
            "let __rst_{r_id} := (if {sig} == 1#1 then {val} else {r_id});"
        ));
    }
    for (reg, _) in &reset_regs {
        let r_id = sanitize_ident(reg);
        post_reset_lets.push(format!("let {r_id} := __rst_{r_id};"));
    }

    for (i, inv) in unit.invariants.iter().enumerate() {
        let span_tag = format!(
            "{file_label}:{}:{} {}.inv_reset.{i}",
            inv.pos.line, inv.pos.col, unit.module.name.text
        );
        emit_theorem_header(out, &format!("{mod_id}_inv_reset_{i}"), &span_tag, binders);
        for l in ctx.body_lets {
            let _ = writeln!(out, "    {l}");
        }
        emit_child_ensures_hyps(out, ctx.children, ctx.child_out_names);
        for h in &reset_hyps {
            let _ = writeln!(out, "    {h}");
        }
        for l in &post_reset_lets {
            let _ = writeln!(out, "    {l}");
        }
        let goal = emit_clause_expr(inv, ctx.child_out_names);
        let _ = writeln!(out, "    {goal} = 1#1 := by");
        let _ = writeln!(
            out,
            "  -- Use `omega` or `decide` if a goal falls outside `bv_decide`."
        );
        let _ = writeln!(out, "  intros\n  bv_decide\n");
    }
}

fn emit_child_req_theorems(
    out: &mut String,
    unit: &OpaqueModuleUnit,
    mod_id: &str,
    file_label: &str,
    binders: &str,
    ctx: &EmitCtx<'_>,
) {
    for child in ctx.children {
        let inst_id = sanitize_ident(&child.inst_name);
        for (i, creq) in child.view.requires.iter().enumerate() {
            let span_tag = format!(
                "{file_label}:{}:{} {}.{}.requires.{i}",
                creq.pos.line, creq.pos.col, unit.module.name.text, child.inst_name
            );
            emit_theorem_header(
                out,
                &format!("{mod_id}_child_{inst_id}_req_{i}"),
                &span_tag,
                binders,
            );
            emit_parent_hyps(out, ctx);
            let goal = emit_child_expr_subst(child, creq, ctx.child_out_names);
            let _ = writeln!(out, "    {goal} = 1#1 := by\n  intros\n  bv_decide\n");
        }
    }
}

fn emit_ensures_theorems(
    out: &mut String,
    unit: &OpaqueModuleUnit,
    mod_id: &str,
    file_label: &str,
    binders: &str,
    ctx: &EmitCtx<'_>,
) {
    for (i, ens) in unit.ensures.iter().enumerate() {
        let span_tag = format!(
            "{file_label}:{}:{} {}.ensures.{i}",
            ens.pos.line, ens.pos.col, unit.module.name.text
        );
        emit_theorem_header(out, &format!("{mod_id}_ensures_{i}"), &span_tag, binders);
        emit_parent_hyps(out, ctx);
        let goal = emit_clause_expr(ens, ctx.child_out_names);
        let _ = writeln!(out, "    {goal} = 1#1 := by\n  intros\n  bv_decide\n");
    }
}

fn emit_preserve_theorems(
    out: &mut String,
    unit: &OpaqueModuleUnit,
    mod_id: &str,
    file_label: &str,
    binders: &str,
    ctx: &EmitCtx<'_>,
) {
    let reset_map: BTreeMap<&str, &Reset> = unit
        .module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Reg {
                name,
                reset: Some(rst),
                ..
            } => Some((name.text.as_str(), rst)),
            _ => None,
        })
        .collect();
    let next_stmts: Vec<(&str, &Expr)> = unit
        .module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Next { reg, expr, .. } => Some((reg.text.as_str(), expr)),
            _ => None,
        })
        .collect();
    let mut next_lets = Vec::new();
    for (reg, next_expr) in &next_stmts {
        let r_id = sanitize_ident(reg);
        let next_s = emit_expr(next_expr, ctx.child_out_names);
        let val = if let Some(rst) = reset_map.get(reg) {
            let sig = emit_expr(&rst.signal, ctx.child_out_names);
            let rval = emit_expr(&rst.value, ctx.child_out_names);
            format!("(if {sig} == 1#1 then {rval} else {next_s})")
        } else {
            next_s
        };
        // Compute all next-state values into fresh temporaries before shadowing any reg name.
        next_lets.push(format!("let __next_{r_id} := {val};"));
    }
    for (reg, _) in &next_stmts {
        let r_id = sanitize_ident(reg);
        next_lets.push(format!("let {r_id} := __next_{r_id};"));
    }

    for (i, inv) in unit.invariants.iter().enumerate() {
        let span_tag = format!(
            "{file_label}:{}:{} {}.inv_preserve.{i}",
            inv.pos.line, inv.pos.col, unit.module.name.text
        );
        emit_theorem_header(
            out,
            &format!("{mod_id}_inv_preserve_{i}"),
            &span_tag,
            binders,
        );
        emit_parent_hyps(out, ctx);
        for l in &next_lets {
            let _ = writeln!(out, "    {l}");
        }
        let goal = emit_clause_expr(inv, ctx.child_out_names);
        let _ = writeln!(out, "    {goal} = 1#1 := by\n  intros\n  bv_decide\n");
    }
}

fn emit_theorem_header(out: &mut String, thm: &str, span_tag: &str, binders: &str) {
    let _ = writeln!(out, "-- @silicon-span {span_tag}");
    let _ = writeln!(out, "theorem {thm} {binders} :");
}

fn emit_parent_hyps(out: &mut String, ctx: &EmitCtx<'_>) {
    for l in ctx.body_lets {
        let _ = writeln!(out, "    {l}");
    }
    for (i, req) in ctx.requires.iter().enumerate() {
        let _ = writeln!(
            out,
            "    (hreq_{i} : {} = 1#1) →",
            emit_clause_expr(req, ctx.child_out_names)
        );
    }
    for (i, inv) in ctx.invariants.iter().enumerate() {
        let _ = writeln!(
            out,
            "    (hinv_{i} : {} = 1#1) →",
            emit_clause_expr(inv, ctx.child_out_names)
        );
    }
    emit_child_ensures_hyps(out, ctx.children, ctx.child_out_names);
}

fn emit_child_ensures_hyps(
    out: &mut String,
    children: &[OpaqueChildInstance],
    child_out_names: &BTreeMap<(String, String), String>,
) {
    for child in children {
        let inst_id = sanitize_ident(&child.inst_name);
        for (i, ens) in child.view.ensures.iter().enumerate() {
            let _ = writeln!(
                out,
                "    (hchild_{inst_id}_ens_{i} : {} = 1#1) →",
                emit_child_expr_subst(child, ens, child_out_names)
            );
        }
    }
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

fn build_child_out_names(unit: &OpaqueModuleUnit) -> BTreeMap<(String, String), String> {
    let mut used: BTreeSet<String> = BTreeSet::new();
    for p in &unit.module.ports {
        used.insert(sanitize_ident(&p.name.text));
    }
    for s in &unit.module.stmts {
        match s {
            Stmt::Let { name, .. } | Stmt::Reg { name, .. } => {
                used.insert(sanitize_ident(&name.text));
            }
            _ => {}
        }
    }
    let mut map = BTreeMap::new();
    for child in &unit.children {
        for (out_name, _) in data_ports(&child.view.ports, Dir::Output) {
            let base = format!(
                "__sv_out_{}_{}",
                sanitize_ident(&child.inst_name),
                sanitize_ident(&out_name)
            );
            let mut candidate = base.clone();
            let mut suffix = 0usize;
            while used.contains(&candidate) {
                candidate = format!("{base}_{suffix}");
                suffix += 1;
            }
            used.insert(candidate.clone());
            map.insert((child.inst_name.clone(), out_name), candidate);
        }
    }
    map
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

fn build_universal_binders(
    inputs: &[(String, u32)],
    regs: &[(String, u32)],
    children: &[OpaqueChildInstance],
    child_out_names: &BTreeMap<(String, String), String>,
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
            let ident = child_out_names
                .get(&(child.inst_name.clone(), out_name.clone()))
                .cloned()
                .unwrap_or_else(|| {
                    format!(
                        "__sv_out_{}_{}",
                        sanitize_ident(&child.inst_name),
                        sanitize_ident(&out_name)
                    )
                });
            parts.push(format!("({ident} : BitVec {w})"));
        }
    }
    parts.join(" ")
}

fn build_body_lets(
    stmts: &[Stmt],
    child_out_names: &BTreeMap<(String, String), String>,
) -> Vec<String> {
    let mut defs: Vec<(String, &Expr)> = Vec::new();
    for s in stmts {
        match s {
            Stmt::Let { name, expr, .. } => defs.push((name.text.clone(), expr)),
            Stmt::Assign { out, expr, .. } => defs.push((out.text.clone(), expr)),
            _ => {}
        }
    }
    let by_name: BTreeMap<&str, usize> = defs
        .iter()
        .enumerate()
        .map(|(i, (n, _))| (n.as_str(), i))
        .collect();
    let mut state = vec![0u8; defs.len()];
    let mut order = Vec::with_capacity(defs.len());
    for i in 0..defs.len() {
        topo_visit_def(i, &defs, &by_name, &mut state, &mut order);
    }
    order
        .into_iter()
        .map(|i| {
            let (name, expr) = &defs[i];
            format!(
                "let {} := {};",
                sanitize_ident(name),
                emit_expr(expr, child_out_names)
            )
        })
        .collect()
}

fn topo_visit_def(
    idx: usize,
    defs: &[(String, &Expr)],
    by_name: &BTreeMap<&str, usize>,
    state: &mut [u8],
    order: &mut Vec<usize>,
) {
    if state[idx] != 0 {
        return;
    }
    state[idx] = 1;
    let mut refs = Vec::new();
    collect_expr_refs(defs[idx].1, &mut refs);
    for dep in refs {
        if let Some(&dep_idx) = by_name.get(dep) {
            topo_visit_def(dep_idx, defs, by_name, state, order);
        }
    }
    state[idx] = 2;
    order.push(idx);
}

fn collect_expr_refs<'a>(expr: &'a Expr, out: &mut Vec<&'a str>) {
    match expr {
        Expr::Ref(n) => out.push(n.text.as_str()),
        Expr::Unary { arg, .. }
        | Expr::Extract { arg, .. }
        | Expr::Replicate { arg, .. }
        | Expr::Read { addr: arg, .. } => collect_expr_refs(arg, out),
        Expr::Binary { lhs, rhs, .. } | Expr::Icmp { lhs, rhs, .. } => {
            collect_expr_refs(lhs, out);
            collect_expr_refs(rhs, out);
        }
        Expr::Mux {
            cond, then, els, ..
        } => {
            collect_expr_refs(cond, out);
            collect_expr_refs(then, out);
            collect_expr_refs(els, out);
        }
        Expr::InstOut { .. } | Expr::Const { .. } => {}
    }
}

fn emit_clause_expr(
    clause: &ContractClause,
    child_out_names: &BTreeMap<(String, String), String>,
) -> String {
    let mut out = String::new();
    for s in &clause.lets {
        if let Stmt::Let { name, expr, .. } = s {
            let _ = write!(
                out,
                "let {} := {}; ",
                sanitize_ident(&name.text),
                emit_expr(expr, child_out_names)
            );
        }
    }
    out.push_str(&emit_expr(&clause.expr, child_out_names));
    out
}

fn emit_child_expr_subst(
    child: &OpaqueChildInstance,
    clause: &ContractClause,
    child_out_names: &BTreeMap<(String, String), String>,
) -> String {
    let inst_id = sanitize_ident(&child.inst_name);
    let data_ins: Vec<String> = data_ports(&child.view.ports, Dir::Input)
        .into_iter()
        .map(|(p, _)| p)
        .collect();
    let conns: Vec<_> = child
        .conns
        .iter()
        .filter(|c| data_ins.iter().any(|p| p == &c.port.text))
        .collect();
    let mut out = String::new();
    // Evaluate all connection RHS expressions into fresh temporaries first to prevent capture.
    for (idx, conn) in conns.iter().enumerate() {
        let _ = write!(
            out,
            "let __c_{inst_id}_{idx} := {}; ",
            emit_expr(&conn.expr, child_out_names)
        );
    }
    for (idx, conn) in conns.iter().enumerate() {
        let _ = write!(
            out,
            "let {} := __c_{inst_id}_{idx}; ",
            sanitize_ident(&conn.port.text)
        );
    }
    for (p, _) in data_ports(&child.view.ports, Dir::Output) {
        let pid = sanitize_ident(&p);
        let mapped = child_out_names
            .get(&(child.inst_name.clone(), p))
            .map_or_else(|| format!("__sv_out_{inst_id}_{pid}"), String::clone);
        let _ = write!(out, "let {pid} := {mapped}; ");
    }
    out.push_str(&emit_clause_expr(clause, child_out_names));
    out
}

fn emit_expr(expr: &Expr, child_out_names: &BTreeMap<(String, String), String>) -> String {
    match expr {
        Expr::Ref(n) => sanitize_ident(&n.text),
        Expr::InstOut { inst, port, .. } => child_out_names
            .get(&(inst.text.clone(), port.text.clone()))
            .cloned()
            .unwrap_or_else(|| {
                format!(
                    "__sv_out_{}_{}",
                    sanitize_ident(&inst.text),
                    sanitize_ident(&port.text)
                )
            }),
        Expr::Const { width, value, .. } => {
            format!("(BitVec.ofNat {} {value})", width.value)
        }
        Expr::Unary {
            op: UnOp::Not, arg, ..
        } => format!("(~~~ {})", emit_expr(arg, child_out_names)),
        Expr::Binary { op, lhs, rhs, .. } => {
            let (l, r) = (
                emit_expr(lhs, child_out_names),
                emit_expr(rhs, child_out_names),
            );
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
            let (l, r) = (
                emit_expr(lhs, child_out_names),
                emit_expr(rhs, child_out_names),
            );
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
            emit_expr(cond, child_out_names),
            emit_expr(then, child_out_names),
            emit_expr(els, child_out_names)
        ),
        Expr::Extract { arg, lo, width, .. } => {
            format!(
                "(BitVec.extractLsb' {lo} {} {})",
                width.value,
                emit_expr(arg, child_out_names)
            )
        }
        Expr::Replicate { arg, count, .. } => {
            format!(
                "(BitVec.replicate {} {})",
                count.value,
                emit_expr(arg, child_out_names)
            )
        }
        Expr::Read { mem, addr, .. } => {
            format!(
                "(mem_read_{} {})",
                sanitize_ident(&mem.text),
                emit_expr(addr, child_out_names)
            )
        }
    }
}
