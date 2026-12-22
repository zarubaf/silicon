// SPDX-License-Identifier: Apache-2.0
//! `SystemVerilog` Assertion (SVA) monitor emission for Silicon module and extern contracts.
//!
//! Emits non-synthesizable checker modules guarded by `` `ifndef SYNTHESIS `` and `bind`
//! directives attaching each checker to its corresponding module or extern IP.

use std::collections::BTreeMap;
use std::fmt::Write;

use core_ir::Pred;
use core_ir::ast::{BinOp, Design, Dir, Expr, Item, Port, Stmt, Ty, UnOp};
use elab::LoweredContract;
use parse::ast::ContractKind;

/// Emits SVA contract monitors and `bind` directives for every module and extern in `design`
/// that declares `requires` or `ensures` clauses.
#[must_use]
pub fn emit_sva_monitors(
    design: &Design,
    contracts: &[LoweredContract],
    source_file: Option<&str>,
) -> String {
    let mut by_module: BTreeMap<&str, Vec<&LoweredContract>> = BTreeMap::new();
    for c in contracts {
        if matches!(c.kind, ContractKind::Requires | ContractKind::Ensures) {
            by_module.entry(c.module.as_str()).or_default().push(c);
        }
    }
    if by_module.is_empty() {
        return String::new();
    }

    let file_label = source_file.unwrap_or("<root>");
    let mut out = String::new();
    let _ = writeln!(out, "// SPDX-License-Identifier: Apache-2.0");
    let _ = writeln!(
        out,
        "// Auto-generated Silicon contract SVA monitors (simulation / formal)."
    );
    let _ = writeln!(out, "`ifndef SYNTHESIS\n");

    let mut emitted_any = false;
    for item in &design.items {
        let (mod_name, ports, is_extern) = match item {
            Item::Module(m) => (m.name.text.as_str(), m.ports.as_slice(), false),
            Item::Extern(e) => (e.name.text.as_str(), e.ports.as_slice(), true),
        };
        let Some(clauses) = by_module.get(mod_name) else {
            continue;
        };
        emitted_any = true;
        emit_item_monitor(&mut out, mod_name, ports, is_extern, clauses, file_label);
    }

    let _ = writeln!(out, "`endif");
    if emitted_any { out } else { String::new() }
}

fn emit_item_monitor(
    out: &mut String,
    mod_name: &str,
    ports: &[Port],
    is_extern: bool,
    clauses: &[&LoweredContract],
    file_label: &str,
) {
    let checker_name = format!("{mod_name}_contract_sva");
    let _ = writeln!(out, "module {checker_name} (");
    for (idx, p) in ports.iter().enumerate() {
        let sep = if idx + 1 == ports.len() { "" } else { "," };
        match p.ty {
            Ty::Clock => {
                let _ = writeln!(out, "  input logic {}{sep}", p.name.text);
            }
            Ty::Bits(w) if w.value <= 1 => {
                let _ = writeln!(out, "  input logic {}{sep}", p.name.text);
            }
            Ty::Bits(w) => {
                let _ = writeln!(
                    out,
                    "  input logic [{}:0] {}{sep}",
                    w.value - 1,
                    p.name.text
                );
            }
        }
    }
    let _ = writeln!(out, ");");

    let mut req_conds = Vec::new();
    let mut ens_conds = Vec::new();
    for (idx, c) in clauses.iter().enumerate() {
        let prefix = format!("__sva_c{idx}_");
        let mut rename = BTreeMap::new();
        for s in &c.lets {
            if let Stmt::Let {
                name, width, expr, ..
            } = s
            {
                let sv_name = format!("{prefix}{}", name.text);
                let sv_expr = emit_sv_expr(expr, &rename);
                if width.value <= 1 {
                    let _ = writeln!(out, "  logic {sv_name};");
                } else {
                    let _ = writeln!(out, "  logic [{}:0] {sv_name};", width.value - 1);
                }
                let _ = writeln!(out, "  assign {sv_name} = {sv_expr};");
                rename.insert(name.text.as_str(), sv_name);
            }
        }
        let cond = emit_sv_expr(&c.expr, &rename);
        let loc = format!("{file_label}:{}:{}", c.pos.line, c.pos.col);
        match c.kind {
            ContractKind::Requires => req_conds.push((cond, loc)),
            ContractKind::Ensures => ens_conds.push((cond, loc)),
            ContractKind::Invariant => {}
        }
    }

    let primary_clk = ports
        .iter()
        .find(|p| p.dir == Dir::Input && matches!(p.ty, Ty::Clock))
        .map(|p| p.name.text.as_str());
    emit_sva_checks(
        out,
        mod_name,
        is_extern,
        primary_clk,
        &req_conds,
        &ens_conds,
    );

    let _ = writeln!(out, "endmodule\n");

    let port_conns: Vec<String> = ports
        .iter()
        .map(|p| format!(".{}({})", p.name.text, p.name.text))
        .collect();
    let _ = writeln!(
        out,
        "bind {mod_name} {checker_name} u_{checker_name} ({});\n",
        port_conns.join(", ")
    );
}

fn emit_sva_checks(
    out: &mut String,
    mod_name: &str,
    is_extern: bool,
    primary_clk: Option<&str>,
    req_conds: &[(String, String)],
    ens_conds: &[(String, String)],
) {
    let req_guard = if req_conds.is_empty() {
        "1'b1".to_owned()
    } else {
        req_conds
            .iter()
            .map(|(c, _)| format!("({c})"))
            .collect::<Vec<_>>()
            .join(" && ")
    };

    if let Some(clk) = primary_clk {
        for (cond, loc) in req_conds {
            if is_extern {
                let _ = writeln!(
                    out,
                    "  assert property (@(posedge {clk}) ({cond})) else $error(\"Silicon contract violation: {mod_name} requires ({loc})\");"
                );
            } else {
                let _ = writeln!(out, "  assume property (@(posedge {clk}) ({cond}));");
            }
        }
        for (cond, loc) in ens_conds {
            let _ = writeln!(
                out,
                "  assert property (@(posedge {clk}) ({req_guard}) |-> ({cond})) else $error(\"Silicon contract violation: {mod_name} ensures ({loc})\");"
            );
        }
    } else {
        let _ = writeln!(out, "  always_comb begin");
        for (cond, loc) in req_conds {
            if is_extern {
                let _ = writeln!(
                    out,
                    "    assert ({cond}) else $error(\"Silicon contract violation: {mod_name} requires ({loc})\");"
                );
            } else {
                let _ = writeln!(out, "    assume ({cond});");
            }
        }
        for (cond, loc) in ens_conds {
            let _ = writeln!(
                out,
                "    if ({req_guard}) assert ({cond}) else $error(\"Silicon contract violation: {mod_name} ensures ({loc})\");"
            );
        }
        let _ = writeln!(out, "  end");
    }
}

fn emit_sv_expr(expr: &Expr, rename: &BTreeMap<&str, String>) -> String {
    match expr {
        Expr::Ref(n) => rename
            .get(n.text.as_str())
            .cloned()
            .unwrap_or_else(|| n.text.clone()),
        Expr::InstOut { inst, port, .. } => format!("{}__{}", inst.text, port.text),
        Expr::Const { width, value, .. } => format!("{}'d{value}", width.value),
        Expr::Unary {
            op: UnOp::Not, arg, ..
        } => format!("(~({}))", emit_sv_expr(arg, rename)),
        Expr::Binary { op, lhs, rhs, .. } => {
            let l = emit_sv_expr(lhs, rename);
            let r = emit_sv_expr(rhs, rename);
            match op {
                BinOp::Add => format!("(({l}) + ({r}))"),
                BinOp::Sub => format!("(({l}) - ({r}))"),
                BinOp::Mul => format!("(({l}) * ({r}))"),
                BinOp::And => format!("(({l}) & ({r}))"),
                BinOp::Or => format!("(({l}) | ({r}))"),
                BinOp::Xor => format!("(({l}) ^ ({r}))"),
                BinOp::Shl => format!("(({l}) << ({r}))"),
                BinOp::Shru => format!("(({l}) >> ({r}))"),
                BinOp::Shrs => format!("($signed({l}) >>> ({r}))"),
                BinOp::Concat => format!("{{{l}, {r}}}"),
            }
        }
        Expr::Icmp { pred, lhs, rhs, .. } => {
            let l = emit_sv_expr(lhs, rename);
            let r = emit_sv_expr(rhs, rename);
            match pred {
                Pred::Eq => format!("(({l}) == ({r}))"),
                Pred::Ne => format!("(({l}) != ({r}))"),
                Pred::Ult => format!("(({l}) < ({r}))"),
                Pred::Ule => format!("(({l}) <= ({r}))"),
                Pred::Ugt => format!("(({l}) > ({r}))"),
                Pred::Uge => format!("(({l}) >= ({r}))"),
                Pred::Slt => format!("($signed({l}) < $signed({r}))"),
                Pred::Sle => format!("($signed({l}) <= $signed({r}))"),
                Pred::Sgt => format!("($signed({l}) > $signed({r}))"),
                Pred::Sge => format!("($signed({l}) >= $signed({r}))"),
            }
        }
        Expr::Mux {
            cond, then, els, ..
        } => {
            let c = emit_sv_expr(cond, rename);
            let t = emit_sv_expr(then, rename);
            let e = emit_sv_expr(els, rename);
            format!("(({c}) ? ({t}) : ({e}))")
        }
        Expr::Extract { arg, lo, width, .. } => {
            let a = emit_sv_expr(arg, rename);
            let hi = lo + width.value - 1;
            format!("(({a})[{hi}:{lo}])")
        }
        Expr::Replicate { arg, count, .. } => {
            let a = emit_sv_expr(arg, rename);
            format!("{{{}{{{a}}}}}", count.value)
        }
        Expr::Read { mem, addr, .. } => {
            format!("{}[{}]", mem.text, emit_sv_expr(addr, rename))
        }
    }
}
