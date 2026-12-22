// SPDX-License-Identifier: Apache-2.0
//! Context-minimal Lean 4 obligation emitter grounded in `Silicon.Core.Semantics`.
//!
//! Emits one `.lean` module per `OpaqueModuleUnit`:
//! - A canonical opaque `Silicon.Core.Design` holding child modules as `extern` items (zero child RTL).
//! - Kernel-checked `design_checked` (`checkOpaqueK_sound`) and `design_no_mem`.
//! - Pure kernel `Eq.refl` reduction lemmas (`silicon_kernel_rfl`) checked by the Lean kernel.
//! - Compositional theorems stated directly over `Silicon.Core.Semantics.step`.
//! - For flat modules (no children) that fit a `Silicon.Contract.Schema`, a `SatisfiesContract`
//!   witness over `Silicon.Contract.Actual.machine`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use core_ir::Pred;
use core_ir::ast::{BinOp, Dir, Expr, Port, Reset, Stmt, Ty, UnOp};

use crate::opacity::{ContractClause, OpaqueChildInstance, OpaqueModuleUnit};

/// Returns the deterministic theorem/definition target names emitted for `unit`.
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
    if emits_satisfies_contract(unit) {
        out.push(format!("{ns}.{mod_id}_satisfies"));
    }
    out
}

/// Emits one standalone `Core.Semantics`-grounded Lean 4 obligation module for `unit`.
#[must_use]
pub fn emit_lean_module(unit: &OpaqueModuleUnit, source_file: Option<&str>) -> String {
    let mut out = String::new();
    let mod_name = &unit.module.name.text;
    let mod_id = sanitize_ident(mod_name);
    let file_label = source_file.unwrap_or("<root>");

    let _ = writeln!(out, "-- SPDX-License-Identifier: Apache-2.0");
    let _ = writeln!(
        out,
        "-- Auto-generated Core.Semantics compositional obligations for `{mod_name}`"
    );
    let _ = writeln!(out, "-- interface-hash: {}", unit.interface_hash.as_str());
    let _ = writeln!(out, "-- proof-key: {}", unit.proof_key.as_str());
    let _ = writeln!(out, "import Silicon.Contract.Compositional");
    let _ = writeln!(out, "import Silicon.Contract.Transport");
    let _ = writeln!(out, "import Silicon.Contract.Proof.Opaque");
    let _ = writeln!(out, "import Std.Tactic.BVDecide");
    let _ = writeln!(out);
    let _ = writeln!(out, "namespace Silicon.Obligations.{mod_id}");
    let _ = writeln!(out);

    if module_has_mem(&unit.module.stmts) {
        let _ = writeln!(
            out,
            "#error \"Core.Semantics kernel verification does not yet support memories in `{mod_name}`\""
        );
        let _ = writeln!(out, "end Silicon.Obligations.{mod_id}");
        return out;
    }

    let data_inputs = data_ports(&unit.module.ports, Dir::Input);
    let data_outputs = data_ports(&unit.module.ports, Dir::Output);
    let regs = collect_regs(&unit.module.stmts);
    let clocks = clock_ports(&unit.module.ports);
    let widths = WidthMap::build(unit);
    let child_out_names = build_child_out_names(unit);
    let body_lets_set = collect_body_let_names(&unit.module.stmts);
    let referenced_lets = collect_referenced_body_lets(unit, &body_lets_set);
    let body_order = topo_order_defs(&unit.module.stmts);
    let body_defs = collect_defs(&unit.module.stmts);

    emit_child_contract_comments(&mut out, &unit.children);
    let _ = writeln!(
        out,
        "-- ports: {} inputs, {} outputs, {} regs\n",
        data_inputs.len(),
        data_outputs.len(),
        regs.len()
    );

    emit_core_design(&mut out, unit);

    let ctx = EmitCtx {
        unit,
        mod_id: &mod_id,
        file_label,
        data_inputs: &data_inputs,
        data_outputs: &data_outputs,
        regs: &regs,
        clocks: &clocks,
        widths: &widths,
        child_out_names: &child_out_names,
        body_lets_set: &body_lets_set,
        body_defs: &body_defs,
        body_order: &body_order,
        referenced_lets: &referenced_lets,
    };

    let rfl_lemmas = emit_kernel_rfl_lemmas(&mut out, &ctx);
    emit_reset_theorems(&mut out, &ctx, &rfl_lemmas);
    emit_child_req_theorems(&mut out, &ctx, &rfl_lemmas);
    emit_ensures_theorems(&mut out, &ctx, &rfl_lemmas);
    emit_preserve_theorems(&mut out, &ctx, &rfl_lemmas);

    if emits_satisfies_contract(unit) {
        emit_satisfies_contract(&mut out, &ctx);
    }

    let _ = writeln!(out, "end Silicon.Obligations.{mod_id}");
    out
}

fn module_has_mem(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| matches!(s, Stmt::Mem { .. }))
}

fn emits_satisfies_contract(unit: &OpaqueModuleUnit) -> bool {
    if !unit.children.is_empty() || module_has_mem(&unit.module.stmts) {
        return false;
    }
    let domains = clock_ports(&unit.module.ports).len();
    let inputs = data_ports(&unit.module.ports, Dir::Input);
    if inputs.len() < domains || !inputs.iter().take(domains).all(|(_, w)| *w == 1) {
        return false;
    }
    let reset_sigs: BTreeSet<&str> = unit
        .module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Reg {
                reset: Some(rst), ..
            } => match &rst.signal {
                Expr::Ref(n) => Some(n.text.as_str()),
                _ => None,
            },
            _ => None,
        })
        .collect();
    if reset_sigs.is_empty() {
        return domains == 0 || domains == 1;
    }
    reset_sigs
        .iter()
        .all(|sig| inputs.iter().take(domains).any(|(p, _)| p == sig))
}

struct EmitCtx<'a> {
    unit: &'a OpaqueModuleUnit,
    mod_id: &'a str,
    file_label: &'a str,
    data_inputs: &'a [(String, u32)],
    data_outputs: &'a [(String, u32)],
    regs: &'a [(String, u32, String)],
    clocks: &'a [String],
    widths: &'a WidthMap,
    child_out_names: &'a BTreeMap<(String, String), String>,
    body_lets_set: &'a BTreeSet<String>,
    body_defs: &'a [(String, &'a Expr)],
    body_order: &'a [usize],
    referenced_lets: &'a Vec<(String, u32)>,
}

struct RflLemmas {
    outs: BTreeMap<String, String>,
    nodes: BTreeMap<String, String>,
    conns: BTreeMap<(String, String), String>,
    nexts: BTreeMap<String, String>,
}

impl RflLemmas {
    fn all_names(&self) -> Vec<&str> {
        self.outs
            .values()
            .chain(self.nodes.values())
            .chain(self.conns.values())
            .chain(self.nexts.values())
            .map(String::as_str)
            .collect()
    }
}

struct WidthMap {
    local: BTreeMap<String, u32>,
    child_ports: BTreeMap<(String, String), u32>,
}

impl WidthMap {
    fn build(unit: &OpaqueModuleUnit) -> Self {
        let mut local = BTreeMap::new();
        for p in &unit.module.ports {
            if let Ty::Bits(w) = p.ty {
                local.insert(p.name.text.clone(), w.value);
            }
        }
        for s in &unit.module.stmts {
            match s {
                Stmt::Let { name, width, .. } | Stmt::Reg { name, width, .. } => {
                    local.insert(name.text.clone(), width.value);
                }
                _ => {}
            }
        }
        let mut child_ports = BTreeMap::new();
        for child in &unit.children {
            for p in &child.view.ports {
                if let Ty::Bits(w) = p.ty {
                    child_ports.insert((child.inst_name.clone(), p.name.text.clone()), w.value);
                }
            }
        }
        Self { local, child_ports }
    }

    fn local(&self, name: &str) -> u32 {
        self.local.get(name).copied().unwrap_or(1)
    }

    fn child_port(&self, inst: &str, port: &str) -> u32 {
        self.child_ports
            .get(&(inst.to_owned(), port.to_owned()))
            .copied()
            .unwrap_or(1)
    }
}

fn emit_child_contract_comments(out: &mut String, children: &[OpaqueChildInstance]) {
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

fn emit_core_design(out: &mut String, unit: &OpaqueModuleUnit) {
    let mut externs: BTreeMap<&str, &OpaqueChildInstance> = BTreeMap::new();
    for child in &unit.children {
        externs.entry(child.module_name.as_str()).or_insert(child);
    }
    let mut items = Vec::new();
    for child in externs.values() {
        items.push(emit_core_extern(child));
    }
    items.push(emit_core_module(&unit.module));

    let _ = writeln!(out, "def design : Silicon.Core.Design :=");
    let _ = writeln!(
        out,
        "  ⟨{}, {}, default⟩",
        quote_str(&unit.module.name.text),
        lean_list(4, &items)
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem design_checked : Silicon.Contract.Actual.acceptsOpaque design = true :="
    );
    let _ = writeln!(
        out,
        "  Silicon.Contract.Actual.checkOpaqueK_sound (by decide +kernel)"
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "theorem design_no_mem : Silicon.Contract.Actual.designNoMemories design = true := by"
    );
    let _ = writeln!(out, "  decide +kernel");
    let _ = writeln!(out);
}

fn emit_core_extern(child: &OpaqueChildInstance) -> String {
    let ports: Vec<String> = child.view.ports.iter().map(emit_core_port).collect();
    let deps: Vec<String> = child
        .view
        .deps
        .iter()
        .map(|(out_p, ins)| {
            let ins_s: Vec<String> = ins.iter().map(|i| quote_str(i)).collect();
            format!("⟨default, {}, [{}]⟩", quote_str(out_p), ins_s.join(", "))
        })
        .collect();
    format!(
        ".extern ⟨default, {}, {}, {}⟩",
        quote_str(&child.module_name),
        lean_list(6, &ports),
        lean_list(6, &deps)
    )
}

fn emit_core_module(m: &core_ir::ast::Module) -> String {
    let ports: Vec<String> = m.ports.iter().map(emit_core_port).collect();
    let stmts: Vec<String> = m.stmts.iter().map(emit_core_stmt).collect();
    format!(
        ".module ⟨default, {}, {}, {}⟩",
        quote_str(&m.name.text),
        lean_list(6, &ports),
        lean_list(6, &stmts)
    )
}

fn emit_core_port(p: &Port) -> String {
    let dir = match p.dir {
        Dir::Input => ".input",
        Dir::Output => ".output",
    };
    let ty = match p.ty {
        Ty::Clock => ".clock".to_owned(),
        Ty::Bits(w) => format!("(.bits {})", w.value),
    };
    format!("⟨default, {dir}, {}, {ty}⟩", quote_str(&p.name.text))
}

fn emit_core_stmt(s: &Stmt) -> String {
    match s {
        Stmt::Let {
            name, width, expr, ..
        } => {
            format!(
                ".let_ default {} {} {}",
                quote_str(&name.text),
                width.value,
                emit_core_expr(expr)
            )
        }
        Stmt::Reg {
            name,
            width,
            clk,
            reset,
            ..
        } => {
            let rst = match reset {
                None => "none".to_owned(),
                Some(r) => format!(
                    "(some ⟨.sync, {}, {}⟩)",
                    emit_core_expr(&r.signal),
                    emit_core_expr(&r.value)
                ),
            };
            format!(
                ".reg default {} {} {} {rst}",
                quote_str(&name.text),
                width.value,
                quote_str(&clk.text)
            )
        }
        Stmt::Next { reg, expr, .. } => {
            format!(
                ".next default {} {}",
                quote_str(&reg.text),
                emit_core_expr(expr)
            )
        }
        Stmt::Mem {
            name,
            width,
            depth,
            clk,
            ..
        } => {
            format!(
                ".mem default {} {} {} {}",
                quote_str(&name.text),
                width.value,
                depth.value,
                quote_str(&clk.text)
            )
        }
        Stmt::Write {
            mem,
            port,
            addr,
            data,
            en,
            ..
        } => {
            format!(
                ".write default {} {port} {} {} {}",
                quote_str(&mem.text),
                emit_core_expr(addr),
                emit_core_expr(data),
                emit_core_expr(en)
            )
        }
        Stmt::Inst {
            name,
            module,
            conns,
            ..
        } => {
            let cs: Vec<String> = conns
                .iter()
                .map(|c| format!("({}, {})", quote_str(&c.port.text), emit_core_expr(&c.expr)))
                .collect();
            format!(
                ".inst default {} {} [{}]",
                quote_str(&name.text),
                quote_str(&module.text),
                cs.join(", ")
            )
        }
        Stmt::Assign { out, expr, .. } => {
            format!(
                ".assign default {} {}",
                quote_str(&out.text),
                emit_core_expr(expr)
            )
        }
    }
}

fn emit_core_expr(e: &Expr) -> String {
    match e {
        Expr::Ref(n) => format!("(.ref default {})", quote_str(&n.text)),
        Expr::InstOut { inst, port, .. } => {
            format!(
                "(.port default {} {})",
                quote_str(&inst.text),
                quote_str(&port.text)
            )
        }
        Expr::Const { width, value, .. } => {
            format!("(.const default {} {value})", width.value)
        }
        Expr::Unary {
            op: UnOp::Not, arg, ..
        } => format!("(.un default .not {})", emit_core_expr(arg)),
        Expr::Binary { op, lhs, rhs, .. } => {
            let op_name = match op {
                BinOp::Add => "add",
                BinOp::Sub => "sub",
                BinOp::Mul => "mul",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Xor => "xor",
                BinOp::Shl => "shl",
                BinOp::Shru => "shru",
                BinOp::Shrs => "shrs",
                BinOp::Concat => "concat",
            };
            format!(
                "(.bin default .{op_name} {} {})",
                emit_core_expr(lhs),
                emit_core_expr(rhs)
            )
        }
        Expr::Icmp { pred, lhs, rhs, .. } => {
            format!(
                "(.icmp default .{} {} {})",
                pred_name(*pred),
                emit_core_expr(lhs),
                emit_core_expr(rhs)
            )
        }
        Expr::Mux {
            cond, then, els, ..
        } => {
            format!(
                "(.mux default {} {} {})",
                emit_core_expr(cond),
                emit_core_expr(then),
                emit_core_expr(els)
            )
        }
        Expr::Extract { arg, lo, width, .. } => {
            format!(
                "(.extract default {} {lo} {})",
                emit_core_expr(arg),
                width.value
            )
        }
        Expr::Replicate { arg, count, .. } => {
            format!(
                "(.replicate default {} {})",
                emit_core_expr(arg),
                count.value
            )
        }
        Expr::Read { mem, addr, .. } => {
            format!(
                "(.read default {} {})",
                quote_str(&mem.text),
                emit_core_expr(addr)
            )
        }
    }
}

fn pred_name(pred: Pred) -> &'static str {
    match pred {
        Pred::Eq => "eq",
        Pred::Ne => "ne",
        Pred::Ult => "ult",
        Pred::Ule => "ule",
        Pred::Ugt => "ugt",
        Pred::Uge => "uge",
        Pred::Slt => "slt",
        Pred::Sle => "sle",
        Pred::Sgt => "sgt",
        Pred::Sge => "sge",
    }
}

fn emit_kernel_rfl_lemmas(out: &mut String, ctx: &EmitCtx<'_>) -> RflLemmas {
    let mut rfl = RflLemmas {
        outs: BTreeMap::new(),
        nodes: BTreeMap::new(),
        conns: BTreeMap::new(),
        nexts: BTreeMap::new(),
    };
    let inputs_set: BTreeSet<&str> = ctx.data_inputs.iter().map(|(n, _)| n.as_str()).collect();
    let regs_set: BTreeSet<&str> = ctx.regs.iter().map(|(n, _, _)| n.as_str()).collect();
    let body_lets: Vec<String> = ctx
        .body_order
        .iter()
        .map(|&idx| {
            let (name, expr) = &ctx.body_defs[idx];
            format!(
                "let {} := {};",
                sanitize_ident(name),
                emit_rfl_expr(expr, &inputs_set, &regs_set, ctx.widths)
            )
        })
        .collect();
    let bound_set: BTreeSet<&str> = ctx.body_defs.iter().map(|(n, _)| n.as_str()).collect();

    for (p, w) in ctx.data_outputs {
        let p_id = sanitize_ident(p);
        let name = format!("{}_out_{p_id}", ctx.mod_id);
        let _ = writeln!(
            out,
            "silicon_kernel_rfl {name} :\n  ∀ (childOut : String → String → (w : Nat) → BitVec w)\n    (inVals regVals : String → (w : Nat) → BitVec w),\n  Silicon.Contract.Actual.evalOpaqueOut design childOut inVals regVals {} {w} =",
            quote_str(p)
        );
        emit_rfl_body(out, &body_lets, &p_id, bound_set.contains(p.as_str()), "0");
        rfl.outs.insert(p.clone(), name);
    }

    for (l, w) in ctx.referenced_lets {
        let l_id = sanitize_ident(l);
        let name = format!("{}_node_{l_id}", ctx.mod_id);
        let _ = writeln!(
            out,
            "silicon_kernel_rfl {name} :\n  ∀ (childOut : String → String → (w : Nat) → BitVec w)\n    (inVals regVals : String → (w : Nat) → BitVec w),\n  Silicon.Contract.Actual.evalOpaqueNode design childOut inVals regVals {} {w} =",
            quote_str(l)
        );
        emit_rfl_body(out, &body_lets, &l_id, bound_set.contains(l.as_str()), "0");
        rfl.nodes.insert(l.clone(), name);
    }

    for child in &ctx.unit.children {
        let u_id = sanitize_ident(&child.inst_name);
        let child_data_ins = data_ports(&child.view.ports, Dir::Input);
        for (p, w) in &child_data_ins {
            let Some(conn) = child.conns.iter().find(|c| &c.port.text == p) else {
                continue;
            };
            let p_id = sanitize_ident(p);
            let name = format!("{}_conn_{u_id}_{p_id}", ctx.mod_id);
            let rhs = emit_rfl_expr(&conn.expr, &inputs_set, &regs_set, ctx.widths);
            let _ = writeln!(
                out,
                "silicon_kernel_rfl {name} :\n  ∀ (childOut : String → String → (w : Nat) → BitVec w)\n    (inVals regVals : String → (w : Nat) → BitVec w),\n  Silicon.Contract.Actual.evalOpaqueConn design childOut inVals regVals {} {} {w} =",
                quote_str(&child.inst_name),
                quote_str(p)
            );
            for bl in &body_lets {
                let _ = writeln!(out, "    {bl}");
            }
            let _ = writeln!(out, "    {rhs}\n");
            rfl.conns.insert((child.inst_name.clone(), p.clone()), name);
        }
    }

    emit_next_reg_rfl_lemmas(out, ctx, &inputs_set, &regs_set, &body_lets, &mut rfl);
    rfl
}

fn emit_next_reg_rfl_lemmas(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inputs_set: &BTreeSet<&str>,
    regs_set: &BTreeSet<&str>,
    body_lets: &[String],
    rfl: &mut RflLemmas,
) {
    let reset_map: BTreeMap<&str, &Reset> = ctx
        .unit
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
    let next_map: BTreeMap<&str, &Expr> = ctx
        .unit
        .module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Next { reg, expr, .. } => Some((reg.text.as_str(), expr)),
            _ => None,
        })
        .collect();

    for (r, w, clk) in ctx.regs {
        let r_id = sanitize_ident(r);
        let name = format!("{}_next_{r_id}", ctx.mod_id);
        let next_expr = next_map.get(r.as_str()).map_or_else(
            || format!("(regVals {} {w})", quote_str(r)),
            |e| emit_rfl_expr(e, inputs_set, regs_set, ctx.widths),
        );
        let upd = if let Some(rst) = reset_map.get(r.as_str()) {
            let sig = emit_rfl_expr(&rst.signal, inputs_set, regs_set, ctx.widths);
            let val = emit_rfl_expr(&rst.value, inputs_set, regs_set, ctx.widths);
            format!("(if {sig} = 1 then {val} else {next_expr})")
        } else {
            next_expr
        };
        let _ = writeln!(
            out,
            "silicon_kernel_rfl {name} :\n  ∀ (childOut : String → String → (w : Nat) → BitVec w)\n    (inVals regVals : String → (w : Nat) → BitVec w)\n    (ev : Silicon.Core.Semantics.Event),\n  Silicon.Contract.Actual.evalOpaqueNextReg design childOut inVals regVals ev {} {w} =",
            quote_str(r)
        );
        for bl in body_lets {
            let _ = writeln!(out, "    {bl}");
        }
        let _ = writeln!(
            out,
            "    bif ev {} then {upd} else regVals {} {w}\n",
            quote_str(clk),
            quote_str(r)
        );
        rfl.nexts.insert(r.clone(), name);
    }
}

fn emit_rfl_body(
    out: &mut String,
    body_lets: &[String],
    ident: &str,
    present: bool,
    fallback: &str,
) {
    for bl in body_lets {
        let _ = writeln!(out, "    {bl}");
    }
    if present {
        let _ = writeln!(out, "    {ident}\n");
    } else {
        let _ = writeln!(out, "    {fallback}\n");
    }
}

fn emit_rfl_expr(
    expr: &Expr,
    inputs: &BTreeSet<&str>,
    regs: &BTreeSet<&str>,
    widths: &WidthMap,
) -> String {
    match expr {
        Expr::Ref(n) => {
            if inputs.contains(n.text.as_str()) {
                format!("(inVals {} {})", quote_str(&n.text), widths.local(&n.text))
            } else if regs.contains(n.text.as_str()) {
                format!("(regVals {} {})", quote_str(&n.text), widths.local(&n.text))
            } else {
                sanitize_ident(&n.text)
            }
        }
        Expr::InstOut { inst, port, .. } => format!(
            "(childOut {} {} {})",
            quote_str(&inst.text),
            quote_str(&port.text),
            widths.child_port(&inst.text, &port.text)
        ),
        Expr::Const { width, value, .. } => format!("(BitVec.ofNat {} {value})", width.value),
        Expr::Unary {
            op: UnOp::Not, arg, ..
        } => format!("(~~~ {})", emit_rfl_expr(arg, inputs, regs, widths)),
        Expr::Binary { op, lhs, rhs, .. } => {
            let l = emit_rfl_expr(lhs, inputs, regs, widths);
            let r = emit_rfl_expr(rhs, inputs, regs, widths);
            emit_core_sem_binop(*op, &l, &r)
        }
        Expr::Icmp { pred, lhs, rhs, .. } => {
            let l = emit_rfl_expr(lhs, inputs, regs, widths);
            let r = emit_rfl_expr(rhs, inputs, regs, widths);
            format!(
                "(Silicon.Core.Semantics.evalPred .{} {l} {r})",
                pred_name(*pred)
            )
        }
        Expr::Mux {
            cond, then, els, ..
        } => format!(
            "(Silicon.Core.Semantics.evalMux {} {} {})",
            emit_rfl_expr(cond, inputs, regs, widths),
            emit_rfl_expr(then, inputs, regs, widths),
            emit_rfl_expr(els, inputs, regs, widths)
        ),
        Expr::Extract { arg, lo, width, .. } => format!(
            "(Silicon.Core.Semantics.evalExtract {} {lo} {})",
            emit_rfl_expr(arg, inputs, regs, widths),
            width.value
        ),
        Expr::Replicate { arg, count, .. } => format!(
            "(Silicon.Core.Semantics.evalReplicate {} {})",
            emit_rfl_expr(arg, inputs, regs, widths),
            count.value
        ),
        Expr::Read { mem, addr, .. } => format!(
            "(mem_read_{} {})",
            sanitize_ident(&mem.text),
            emit_rfl_expr(addr, inputs, regs, widths)
        ),
    }
}

fn emit_core_sem_binop(op: BinOp, l: &str, r: &str) -> String {
    match op {
        BinOp::Add => format!("({l} + {r})"),
        BinOp::Sub => format!("({l} - {r})"),
        BinOp::Mul => format!("({l} * {r})"),
        BinOp::And => format!("({l} &&& {r})"),
        BinOp::Or => format!("({l} ||| {r})"),
        BinOp::Xor => format!("({l} ^^^ {r})"),
        BinOp::Shl => format!("({l} <<< Silicon.Core.Semantics.shiftAmount {r})"),
        BinOp::Shru => format!("({l} >>> Silicon.Core.Semantics.shiftAmount {r})"),
        BinOp::Shrs => {
            format!("(({l}).sshiftRight (Silicon.Core.Semantics.shiftAmount {r}))")
        }
        BinOp::Concat => format!("(Silicon.Core.Semantics.evalConcat {l} {r})"),
    }
}

fn theorem_binders() -> &'static str {
    concat!(
        "(t : Silicon.Contract.Actual.Top) ",
        "(ht : Silicon.Contract.Actual.top design = some t) ",
        "(env : Silicon.Core.Semantics.Env t.design.design) ",
        "(s : Silicon.Core.Semantics.State t.design env t.module t.member) ",
        "(inp : Silicon.Core.Semantics.Input t.module) ",
        "(ev : Silicon.Core.Semantics.Event)"
    )
}

fn emit_reset_theorems(out: &mut String, ctx: &EmitCtx<'_>, rfl: &RflLemmas) {
    let reset_regs: Vec<(&str, &Reset, &str)> = ctx
        .unit
        .module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Reg {
                name,
                clk,
                reset: Some(rst),
                ..
            } => Some((name.text.as_str(), rst, clk.text.as_str())),
            _ => None,
        })
        .collect();

    let mut reset_hyps = Vec::new();
    let mut seen_rst = BTreeSet::new();
    for (_, rst, _) in &reset_regs {
        let sig = emit_sem_expr(&rst.signal, ctx, SemState::Pre, None);
        if seen_rst.insert(sig.clone()) {
            reset_hyps.push(format!("(hrst_{} : {sig} = 1#1) →", reset_hyps.len()));
        }
    }
    let mut clk_hyps = Vec::new();
    let mut seen_clk = BTreeSet::new();
    for (_, _, clk) in &reset_regs {
        if seen_clk.insert(*clk) {
            clk_hyps.push(format!(
                "(hevk_{} : ev {} = true) →",
                clk_hyps.len(),
                quote_str(clk)
            ));
        }
    }

    for (i, inv) in ctx.unit.invariants.iter().enumerate() {
        let span_tag = format!(
            "{}:{}:{} {}.inv_reset.{i}",
            ctx.file_label, inv.pos.line, inv.pos.col, ctx.unit.module.name.text
        );
        emit_theorem_header(out, &format!("{}_inv_reset_{i}", ctx.mod_id), &span_tag);
        for h in &reset_hyps {
            let _ = writeln!(out, "    {h}");
        }
        for h in &clk_hyps {
            let _ = writeln!(out, "    {h}");
        }
        let goal = emit_sem_clause_expr(inv, ctx, SemState::Post, None);
        let _ = writeln!(out, "    {goal} = 1#1 := by");
        emit_bv_proof(out, ctx, rfl, true);
    }
}

fn collect_inst_outs_expr(
    expr: &Expr,
    defs: &BTreeMap<&str, &Expr>,
    inst_index: &BTreeMap<&str, usize>,
    seen_lets: &mut BTreeSet<String>,
    out: &mut BTreeSet<usize>,
) {
    match expr {
        Expr::Ref(n) => {
            if let Some(def) = defs.get(n.text.as_str())
                && seen_lets.insert(n.text.clone())
            {
                collect_inst_outs_expr(def, defs, inst_index, seen_lets, out);
            }
        }
        Expr::InstOut { inst, .. } => {
            if let Some(&idx) = inst_index.get(inst.text.as_str()) {
                out.insert(idx);
            }
        }
        Expr::Unary { arg, .. }
        | Expr::Extract { arg, .. }
        | Expr::Replicate { arg, .. }
        | Expr::Read { addr: arg, .. } => {
            collect_inst_outs_expr(arg, defs, inst_index, seen_lets, out);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Icmp { lhs, rhs, .. } => {
            collect_inst_outs_expr(lhs, defs, inst_index, seen_lets, out);
            collect_inst_outs_expr(rhs, defs, inst_index, seen_lets, out);
        }
        Expr::Mux {
            cond, then, els, ..
        } => {
            collect_inst_outs_expr(cond, defs, inst_index, seen_lets, out);
            collect_inst_outs_expr(then, defs, inst_index, seen_lets, out);
            collect_inst_outs_expr(els, defs, inst_index, seen_lets, out);
        }
        Expr::Const { .. } => {}
    }
}

fn topo_order_children(unit: &OpaqueModuleUnit) -> Vec<usize> {
    let n = unit.children.len();
    if n <= 1 {
        return (0..n).collect();
    }
    let inst_index: BTreeMap<&str, usize> = unit
        .children
        .iter()
        .enumerate()
        .map(|(i, c)| (c.inst_name.as_str(), i))
        .collect();
    let defs: BTreeMap<&str, &Expr> = unit
        .module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Let { name, expr, .. } => Some((name.text.as_str(), expr)),
            _ => None,
        })
        .collect();
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    let mut indeg: Vec<usize> = vec![0; n];
    for (j, child) in unit.children.iter().enumerate() {
        let mut inst_deps = BTreeSet::new();
        let mut seen_lets = BTreeSet::new();
        for conn in &child.conns {
            collect_inst_outs_expr(
                &conn.expr,
                &defs,
                &inst_index,
                &mut seen_lets,
                &mut inst_deps,
            );
        }
        for i in inst_deps {
            if i != j && adj[i].insert(j) {
                indeg[j] += 1;
            }
        }
    }
    let mut ready: BTreeSet<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while let Some(u) = ready.pop_first() {
        order.push(u);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                ready.insert(v);
            }
        }
    }
    if order.len() < n {
        // Fallback for combinational cross-port cycles: preserve deterministic source order
        // while still only exposing strictly earlier instances.
        return (0..n).collect();
    }
    order
}

fn emit_child_req_theorems(out: &mut String, ctx: &EmitCtx<'_>, rfl: &RflLemmas) {
    let order = topo_order_children(ctx.unit);
    let mut earlier: Vec<&OpaqueChildInstance> = Vec::with_capacity(order.len());
    for child_idx in order {
        let child = &ctx.unit.children[child_idx];
        let inst_id = sanitize_ident(&child.inst_name);
        for (i, creq) in child.view.requires.iter().enumerate() {
            let span_tag = format!(
                "{}:{}:{} {}.{}.requires.{i}",
                ctx.file_label,
                creq.pos.line,
                creq.pos.col,
                ctx.unit.module.name.text,
                child.inst_name
            );
            emit_theorem_header(
                out,
                &format!("{}_child_{inst_id}_req_{i}", ctx.mod_id),
                &span_tag,
            );
            emit_parent_hyps_with_children(out, ctx, &earlier);
            let goal = emit_sem_clause_expr(creq, ctx, SemState::Pre, Some(child));
            let _ = writeln!(out, "    {goal} = 1#1 := by");
            emit_bv_proof(out, ctx, rfl, false);
        }
        earlier.push(child);
    }
}

fn emit_ensures_theorems(out: &mut String, ctx: &EmitCtx<'_>, rfl: &RflLemmas) {
    for (i, ens) in ctx.unit.ensures.iter().enumerate() {
        let span_tag = format!(
            "{}:{}:{} {}.ensures.{i}",
            ctx.file_label, ens.pos.line, ens.pos.col, ctx.unit.module.name.text
        );
        emit_theorem_header(out, &format!("{}_ensures_{i}", ctx.mod_id), &span_tag);
        emit_parent_hyps(out, ctx);
        let goal = emit_sem_clause_expr(ens, ctx, SemState::Post, None);
        let _ = writeln!(out, "    {goal} = 1#1 := by");
        emit_bv_proof(out, ctx, rfl, false);
    }
}

fn emit_preserve_theorems(out: &mut String, ctx: &EmitCtx<'_>, rfl: &RflLemmas) {
    for (i, inv) in ctx.unit.invariants.iter().enumerate() {
        let span_tag = format!(
            "{}:{}:{} {}.inv_preserve.{i}",
            ctx.file_label, inv.pos.line, inv.pos.col, ctx.unit.module.name.text
        );
        emit_theorem_header(out, &format!("{}_inv_preserve_{i}", ctx.mod_id), &span_tag);
        emit_parent_hyps(out, ctx);
        let goal = emit_sem_clause_expr(inv, ctx, SemState::Post, None);
        let _ = writeln!(out, "    {goal} = 1#1 := by");
        emit_bv_proof(out, ctx, rfl, false);
    }
}

fn emit_theorem_header(out: &mut String, thm: &str, span_tag: &str) {
    let _ = writeln!(out, "-- @silicon-span {span_tag}");
    let _ = writeln!(out, "theorem {thm} {} :", theorem_binders());
}

fn emit_parent_hyps(out: &mut String, ctx: &EmitCtx<'_>) {
    let all: Vec<&OpaqueChildInstance> = ctx.unit.children.iter().collect();
    emit_parent_hyps_with_children(out, ctx, &all);
}

fn emit_parent_hyps_with_children(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    children: &[&OpaqueChildInstance],
) {
    for (i, req) in ctx.unit.requires.iter().enumerate() {
        let _ = writeln!(
            out,
            "    (hreq_{i} : {} = 1#1) →",
            emit_sem_clause_expr(req, ctx, SemState::Pre, None)
        );
    }
    for (i, inv) in ctx.unit.invariants.iter().enumerate() {
        let _ = writeln!(
            out,
            "    (hinv_{i} : {} = 1#1) →",
            emit_sem_clause_expr(inv, ctx, SemState::Pre, None)
        );
    }
    for child in children {
        let inst_id = sanitize_ident(&child.inst_name);
        for (i, ens) in child.view.ensures.iter().enumerate() {
            let _ = writeln!(
                out,
                "    (hchild_{inst_id}_ens_{i} : {} = 1#1) →",
                emit_sem_clause_expr(ens, ctx, SemState::Pre, Some(child))
            );
        }
    }
}

fn emit_bv_proof(out: &mut String, ctx: &EmitCtx<'_>, rfl: &RflLemmas, is_reset: bool) {
    let _ = writeln!(
        out,
        "  have hnomem := Silicon.Contract.Actual.noMemories_of_designNoMemories design_no_mem ht"
    );
    let _ = writeln!(out, "  intros");
    let mut simp_items = vec![
        "Silicon.Contract.Actual.step_outVal_eq ht hnomem",
        "Silicon.Contract.Actual.step_nextReg_eq ht hnomem",
        "Silicon.Contract.Actual.step_connVal_eq ht hnomem",
        "Silicon.Contract.Actual.step_nodeVal_eq ht hnomem",
    ];
    for name in rfl.all_names() {
        simp_items.push(name);
    }
    let _ = writeln!(out, "  simp only [{}] at *", simp_items.join(", "));
    if is_reset {
        let _ = writeln!(out, "  simp only [*, Bool.cond_true, Bool.cond_false] at *");
    }

    let mut used = BTreeSet::new();
    for (p, w) in ctx.data_inputs {
        let id = fresh_ident(&sanitize_ident(p), &mut used);
        let _ = writeln!(
            out,
            "  try generalize Silicon.Contract.Actual.inVal t.module inp {} {w} = {id} at *",
            quote_str(p)
        );
    }
    for (r, w, _) in ctx.regs {
        let id = fresh_ident(&sanitize_ident(r), &mut used);
        let _ = writeln!(
            out,
            "  try generalize Silicon.Contract.Actual.regVal t.module (Silicon.Core.Semantics.designChildren t.design env t.module t.member) s {} {w} = {id} at *",
            quote_str(r)
        );
    }
    for child in &ctx.unit.children {
        for (q, w) in data_ports(&child.view.ports, Dir::Output) {
            let base = ctx
                .child_out_names
                .get(&(child.inst_name.clone(), q.clone()))
                .cloned()
                .unwrap_or_else(|| {
                    format!(
                        "__sv_out_{}_{}",
                        sanitize_ident(&child.inst_name),
                        sanitize_ident(&q)
                    )
                });
            let id = fresh_ident(&base, &mut used);
            let _ = writeln!(
                out,
                "  try generalize Silicon.Contract.Actual.instOutVal t.design t.module t.member (Silicon.Core.Semantics.designChildren t.design env t.module t.member) s inp {} {} {w} = {id} at *",
                quote_str(&child.inst_name),
                quote_str(&q)
            );
        }
    }
    for clk in ctx.clocks {
        let id = fresh_ident(&format!("__ev_{}", sanitize_ident(clk)), &mut used);
        let _ = writeln!(out, "  try generalize ev {} = {id} at *", quote_str(clk));
    }
    let _ = writeln!(
        out,
        "  simp only [Silicon.Core.Semantics.evalPred, Silicon.Core.Semantics.evalMux, Silicon.Core.Semantics.evalConcat, Silicon.Core.Semantics.evalExtract, Silicon.Core.Semantics.evalReplicate, Silicon.Contract.Actual.shiftAmount_shl, Silicon.Contract.Actual.shiftAmount_shru, Silicon.Contract.Actual.shiftAmount_shrs, BitVec.ofBool, Bool.cond_true, Bool.cond_false] at *"
    );
    let _ = writeln!(out, "  clear hnomem");
    let _ = writeln!(out, "  bv_decide\n");
}

fn fresh_ident(base: &str, used: &mut BTreeSet<String>) -> String {
    let mut candidate = base.to_owned();
    let mut n = 0usize;
    while !used.insert(candidate.clone()) {
        candidate = format!("{base}_{n}");
        n += 1;
    }
    candidate
}

#[derive(Clone, Copy)]
enum SemState {
    Pre,
    Post,
}

fn emit_sem_clause_expr(
    clause: &ContractClause,
    ctx: &EmitCtx<'_>,
    state: SemState,
    child: Option<&OpaqueChildInstance>,
) -> String {
    let mut local_lets = BTreeSet::new();
    let mut prefix = String::new();
    for s in &clause.lets {
        if let Stmt::Let { name, expr, .. } = s {
            if child.is_none() && ctx.body_lets_set.contains(&name.text) {
                continue;
            }
            let val = emit_sem_expr_inner(expr, ctx, state, child, &local_lets);
            let _ = write!(prefix, "let {} := {val}; ", sanitize_ident(&name.text));
            local_lets.insert(name.text.as_str());
        }
    }
    let body = emit_sem_expr_inner(&clause.expr, ctx, state, child, &local_lets);
    format!("{prefix}{body}")
}

fn emit_sem_expr(
    expr: &Expr,
    ctx: &EmitCtx<'_>,
    state: SemState,
    child: Option<&OpaqueChildInstance>,
) -> String {
    emit_sem_expr_inner(expr, ctx, state, child, &BTreeSet::new())
}

fn emit_sem_ref(
    name: &str,
    ctx: &EmitCtx<'_>,
    state: SemState,
    child: Option<&OpaqueChildInstance>,
    local_lets: &BTreeSet<&str>,
) -> String {
    if local_lets.contains(name) {
        return sanitize_ident(name);
    }
    if let Some(ch) = child {
        let is_in = ch
            .view
            .ports
            .iter()
            .any(|p| p.dir == Dir::Input && p.name.text == name);
        let w = ctx.widths.child_port(&ch.inst_name, name);
        if is_in {
            return format!(
                "(Silicon.Contract.Actual.connVal t.design t.module t.member (Silicon.Core.Semantics.designChildren t.design env t.module t.member) s inp {} {} {w})",
                quote_str(&ch.inst_name),
                quote_str(name)
            );
        }
        return format!(
            "(Silicon.Contract.Actual.instOutVal t.design t.module t.member (Silicon.Core.Semantics.designChildren t.design env t.module t.member) s inp {} {} {w})",
            quote_str(&ch.inst_name),
            quote_str(name)
        );
    }
    if ctx.data_inputs.iter().any(|(p, _)| p == name) {
        let w = ctx.widths.local(name);
        return format!(
            "(Silicon.Contract.Actual.inVal t.module inp {} {w})",
            quote_str(name)
        );
    }
    if ctx.data_outputs.iter().any(|(p, _)| p == name) {
        let w = ctx.widths.local(name);
        return format!(
            "(Silicon.Contract.Actual.outVal t.module (Silicon.Core.Semantics.step t.design env t.module t.member s inp ev).2 {} {w})",
            quote_str(name)
        );
    }
    if ctx.regs.iter().any(|(r, _, _)| r == name) {
        let w = ctx.widths.local(name);
        return match state {
            SemState::Pre => format!(
                "(Silicon.Contract.Actual.regVal t.module (Silicon.Core.Semantics.designChildren t.design env t.module t.member) s {} {w})",
                quote_str(name)
            ),
            SemState::Post => format!(
                "(Silicon.Contract.Actual.regVal t.module (Silicon.Core.Semantics.designChildren t.design env t.module t.member) (Silicon.Core.Semantics.step t.design env t.module t.member s inp ev).1 {} {w})",
                quote_str(name)
            ),
        };
    }
    if ctx.body_lets_set.contains(name) {
        let w = ctx.widths.local(name);
        return format!(
            "(Silicon.Contract.Actual.nodeVal t.module (Silicon.Core.Semantics.solution t.design env t.module t.member s inp) {} {w})",
            quote_str(name)
        );
    }
    sanitize_ident(name)
}

fn emit_sem_expr_inner(
    expr: &Expr,
    ctx: &EmitCtx<'_>,
    state: SemState,
    child: Option<&OpaqueChildInstance>,
    local_lets: &BTreeSet<&str>,
) -> String {
    match expr {
        Expr::Ref(n) => emit_sem_ref(n.text.as_str(), ctx, state, child, local_lets),
        Expr::InstOut { inst, port, .. } => {
            let w = ctx.widths.child_port(&inst.text, &port.text);
            format!(
                "(Silicon.Contract.Actual.instOutVal t.design t.module t.member (Silicon.Core.Semantics.designChildren t.design env t.module t.member) s inp {} {} {w})",
                quote_str(&inst.text),
                quote_str(&port.text)
            )
        }
        Expr::Const { width, value, .. } => format!("(BitVec.ofNat {} {value})", width.value),
        Expr::Unary {
            op: UnOp::Not, arg, ..
        } => format!(
            "(~~~ {})",
            emit_sem_expr_inner(arg, ctx, state, child, local_lets)
        ),
        Expr::Binary { op, lhs, rhs, .. } => {
            let l = emit_sem_expr_inner(lhs, ctx, state, child, local_lets);
            let r = emit_sem_expr_inner(rhs, ctx, state, child, local_lets);
            emit_core_sem_binop(*op, &l, &r)
        }
        Expr::Icmp { pred, lhs, rhs, .. } => {
            let l = emit_sem_expr_inner(lhs, ctx, state, child, local_lets);
            let r = emit_sem_expr_inner(rhs, ctx, state, child, local_lets);
            format!(
                "(Silicon.Core.Semantics.evalPred .{} {l} {r})",
                pred_name(*pred)
            )
        }
        Expr::Mux {
            cond, then, els, ..
        } => format!(
            "(Silicon.Core.Semantics.evalMux {} {} {})",
            emit_sem_expr_inner(cond, ctx, state, child, local_lets),
            emit_sem_expr_inner(then, ctx, state, child, local_lets),
            emit_sem_expr_inner(els, ctx, state, child, local_lets)
        ),
        Expr::Extract { arg, lo, width, .. } => format!(
            "(Silicon.Core.Semantics.evalExtract {} {lo} {})",
            emit_sem_expr_inner(arg, ctx, state, child, local_lets),
            width.value
        ),
        Expr::Replicate { arg, count, .. } => format!(
            "(Silicon.Core.Semantics.evalReplicate {} {})",
            emit_sem_expr_inner(arg, ctx, state, child, local_lets),
            count.value
        ),
        Expr::Read { mem, addr, .. } => format!(
            "(mem_read_{} {})",
            sanitize_ident(&mem.text),
            emit_sem_expr_inner(addr, ctx, state, child, local_lets)
        ),
    }
}

fn emit_schema_contract_decl(out: &mut String, ctx: &EmitCtx<'_>, domains: usize, events: usize) {
    let raw_in = schema_input_projections(domains, events, ctx.data_inputs);
    let raw_out = schema_output_projections(ctx.data_outputs);
    let mut in_bindings = String::new();
    let mut in_names = BTreeMap::new();
    for (name, w) in ctx.data_inputs {
        let var = format!("__sin_{}", sanitize_ident(name));
        let proj = &raw_in[name];
        let _ = write!(in_bindings, "let {var} : BitVec {w} := {proj}; ");
        in_names.insert(name.clone(), var);
    }
    let mut out_bindings = String::new();
    let mut out_names = BTreeMap::new();
    for (name, w) in ctx.data_outputs {
        let var = format!("__sout_{}", sanitize_ident(name));
        let proj = &raw_out[name];
        let _ = write!(out_bindings, "let {var} : BitVec {w} := {proj}; ");
        out_names.insert(name.clone(), var);
    }
    let req_terms: Vec<String> = ctx
        .unit
        .requires
        .iter()
        .map(|c| {
            format!(
                "({} = 1#1)",
                emit_schema_clause_expr(c, &in_names, &out_names, ctx)
            )
        })
        .collect();
    let ens_terms: Vec<String> = ctx
        .unit
        .ensures
        .iter()
        .map(|c| {
            format!(
                "({} = 1#1)",
                emit_schema_clause_expr(c, &in_names, &out_names, ctx)
            )
        })
        .collect();
    let req_prop = if req_terms.is_empty() {
        "True".to_owned()
    } else {
        format!("{in_bindings}{}", req_terms.join(" ∧ "))
    };
    let ens_prop = if ens_terms.is_empty() {
        "True".to_owned()
    } else {
        format!("{in_bindings}{out_bindings}{}", ens_terms.join(" ∧ "))
    };
    let _ = writeln!(
        out,
        "def contract : Silicon.Contract.ModuleContract schema where"
    );
    let _ = writeln!(out, "  requires i := {req_prop}");
    let _ = writeln!(out, "  ensures i o := {ens_prop}\n");
}

fn emit_schema_rfl_lemmas(out: &mut String, ctx: &EmitCtx<'_>, domains: usize, events: usize) {
    for (idx, (p, w)) in ctx.data_inputs.iter().enumerate() {
        let pos = if idx < domains {
            idx
        } else {
            domains + events + (idx - domains)
        };
        let mut proj = "i".to_owned();
        for _ in 0..pos {
            proj.push_str(".2");
        }
        proj.push_str(".1");
        let p_id = sanitize_ident(p);
        let raw_name = format!("{}_sin_{p_id}_raw", ctx.mod_id);
        let wrap_name = format!("{}_sin_{p_id}", ctx.mod_id);
        if idx < domains {
            let _ = writeln!(
                out,
                "silicon_kernel_rfl {raw_name} :\n  ∀ (i : schema.Input),\n  Silicon.Contract.Actual.schemaInVal design schema i {} 1 = BitVec.ofNat 1 (cond {proj} 1 0)\n",
                quote_str(p)
            );
            let _ = writeln!(
                out,
                "theorem {wrap_name} (i : schema.Input) :\n  Silicon.Contract.Actual.schemaInVal design schema i {} 1 = BitVec.ofBool {proj} :=\n  ({raw_name} i).trans (Silicon.Contract.Actual.ofNat_cond_bool {proj})\n",
                quote_str(p)
            );
        } else {
            let _ = writeln!(
                out,
                "silicon_kernel_rfl {raw_name} :\n  ∀ (i : schema.Input),\n  Silicon.Contract.Actual.schemaInVal design schema i {} {w} = BitVec.ofNat {w} ({proj} : BitVec {w}).toNat\n",
                quote_str(p)
            );
            let _ = writeln!(
                out,
                "theorem {wrap_name} (i : schema.Input) :\n  Silicon.Contract.Actual.schemaInVal design schema i {} {w} = ({proj} : BitVec {w}) :=\n  ({raw_name} i).trans (Silicon.Contract.Actual.ofNat_toNat_bv {w} {proj})\n",
                quote_str(p)
            );
        }
    }
    for (cidx, clk) in ctx.clocks.iter().enumerate() {
        let rhs = if events == 0 {
            "true".to_owned()
        } else {
            let mut proj = "i".to_owned();
            for _ in 0..(domains + cidx) {
                proj.push_str(".2");
            }
            proj.push_str(".1");
            proj
        };
        let clk_id = sanitize_ident(clk);
        let _ = writeln!(
            out,
            "silicon_kernel_rfl {}_sev_{clk_id} :\n  ∀ (i : schema.Input),\n  Silicon.Contract.Actual.schemaEvent design schema i {} = {rhs}\n",
            ctx.mod_id,
            quote_str(clk)
        );
    }
    let mut raw_tuple = "()".to_owned();
    let mut clean_tuple = "()".to_owned();
    for (p, w) in ctx.data_outputs.iter().rev() {
        raw_tuple = format!(
            "(BitVec.ofNat {w} (outVals {} {w}).toNat, {raw_tuple})",
            quote_str(p)
        );
        clean_tuple = format!("(outVals {} {w}, {clean_tuple})", quote_str(p));
    }
    let _ = writeln!(
        out,
        "silicon_kernel_rfl {}_sout_raw :\n  ∀ (outVals : String → (w : Nat) → BitVec w),\n  Silicon.Contract.Actual.schemaOutTuple design schema outVals = {raw_tuple}\n",
        ctx.mod_id
    );
    let _ = writeln!(
        out,
        "theorem {}_sout (outVals : String → (w : Nat) → BitVec w) :\n  Silicon.Contract.Actual.schemaOutTuple design schema outVals = {clean_tuple} := by\n  rw [{}_sout_raw]\n  simp only [Silicon.Contract.Actual.ofNat_toNat_bv]\n  rfl\n",
        ctx.mod_id, ctx.mod_id
    );
}

fn emit_satisfies_contract(out: &mut String, ctx: &EmitCtx<'_>) {
    let domains = ctx.clocks.len();
    let events = if domains >= 2 { domains } else { 0 };
    let schema_inputs: Vec<String> = ctx.data_inputs[domains..]
        .iter()
        .map(|(_, w)| format!("⟨.uint {w}, .comb⟩"))
        .collect();
    let schema_outputs: Vec<String> = ctx
        .data_outputs
        .iter()
        .map(|(_, w)| format!("⟨.uint {w}, .comb⟩"))
        .collect();

    let _ = writeln!(out, "abbrev schema : Silicon.Contract.Schema :=");
    let _ = writeln!(
        out,
        "  ⟨{domains}, {events}, [{}], [{}]⟩\n",
        schema_inputs.join(", "),
        schema_outputs.join(", ")
    );
    let _ = writeln!(
        out,
        "theorem schema_checked : Silicon.Contract.Actual.accepts design schema = true :="
    );
    let _ = writeln!(
        out,
        "  Silicon.Contract.Actual.checkK_sound (by decide +kernel)\n"
    );
    let _ = writeln!(
        out,
        "noncomputable def machine : Silicon.Contract.Machine schema :="
    );
    let _ = writeln!(
        out,
        "  Silicon.Contract.Actual.machine design schema schema_checked\n"
    );
    emit_schema_contract_decl(out, ctx, domains, events);
    emit_schema_rfl_lemmas(out, ctx, domains, events);

    let inv_terms: Vec<String> = ctx
        .unit
        .invariants
        .iter()
        .map(|inv| {
            format!(
                "({} = 1#1)",
                emit_sem_clause_expr(inv, ctx, SemState::Pre, None)
            )
        })
        .collect();
    let _ = writeln!(out, "private def invPred (t : Silicon.Contract.Actual.Top)");
    let _ = writeln!(
        out,
        "    (_ht : Silicon.Contract.Actual.top design = some t)"
    );
    let _ = writeln!(
        out,
        "    (s : Silicon.Core.Semantics.State t.design (Silicon.Contract.Actual.zeroEnv t.design.design) t.module t.member) : Prop :="
    );
    if inv_terms.is_empty() {
        let _ = writeln!(out, "  True\n");
    } else {
        let _ = writeln!(
            out,
            "  let env := Silicon.Contract.Actual.zeroEnv t.design.design"
        );
        let _ = writeln!(out, "  {}\n", inv_terms.join(" ∧ "));
    }

    let _ = writeln!(
        out,
        "noncomputable def {}_satisfies : Silicon.Contract.SatisfiesContract machine contract :=",
        ctx.mod_id
    );
    let _ = writeln!(
        out,
        "  Silicon.Contract.Actual.satisfiesContract_of_step schema_checked contract invPred"
    );
    let _ = writeln!(out, "    (by");
    emit_flat_bridge_proof(out, ctx, BridgeKind::InvReset);
    let _ = writeln!(out, "    )");
    let _ = writeln!(out, "    (by");
    emit_flat_bridge_proof(out, ctx, BridgeKind::InvPreserve);
    let _ = writeln!(out, "    )");
    let _ = writeln!(out, "    (by");
    emit_flat_bridge_proof(out, ctx, BridgeKind::Ensures);
    let _ = writeln!(out, "    )\n");
}

#[derive(Clone, Copy)]
enum BridgeKind {
    InvReset,
    InvPreserve,
    Ensures,
}

fn schema_simp_list(ctx: &EmitCtx<'_>) -> String {
    let mut items = vec![
        "Silicon.Contract.Actual.inVal_top_input_eq ht schema".to_owned(),
        "Silicon.Contract.Actual.inputEvent_eq_schemaEvent ht schema".to_owned(),
        "Silicon.Contract.Actual.outputNats_eq_schemaOutTuple ht schema".to_owned(),
        format!("{}_sout", ctx.mod_id),
    ];
    for (p, _) in ctx.data_inputs {
        items.push(format!("{}_sin_{}", ctx.mod_id, sanitize_ident(p)));
    }
    for clk in ctx.clocks {
        items.push(format!("{}_sev_{}", ctx.mod_id, sanitize_ident(clk)));
    }
    items.join(", ")
}

fn emit_flat_bridge_proof(out: &mut String, ctx: &EmitCtx<'_>, kind: BridgeKind) {
    let _ = writeln!(out, "      intro t ht s i");
    let simp_schema = schema_simp_list(ctx);
    let rfl_names = collect_rfl_names(ctx);
    let rfl_extra = if rfl_names.is_empty() {
        String::new()
    } else {
        format!(", {}", rfl_names.join(", "))
    };
    match kind {
        BridgeKind::InvReset => {
            let _ = writeln!(out, "      intro hreset");
            if ctx.unit.invariants.is_empty() {
                let _ = writeln!(out, "      trivial");
                return;
            }
            let _ = writeln!(out, "      unfold invPred Silicon.Contract.Actual.Top.step");
            let _ = writeln!(
                out,
                "      simp only [Silicon.Contract.Schema.Reset, Silicon.Contract.allTrue, Silicon.Contract.Schema.inputTypes, Silicon.Contract.bools, List.replicate, List.append, List.map] at hreset"
            );
            emit_conj_intro_apply(out, ctx, BridgeKind::InvReset, &simp_schema, &rfl_extra);
        }
        BridgeKind::InvPreserve => {
            let _ = writeln!(out, "      intro hinv hreq");
            if ctx.unit.invariants.is_empty() {
                let _ = writeln!(out, "      trivial");
                return;
            }
            let _ = writeln!(
                out,
                "      unfold invPred contract Silicon.Contract.Actual.Top.step at *"
            );
            emit_conj_intro_apply(out, ctx, BridgeKind::InvPreserve, &simp_schema, &rfl_extra);
        }
        BridgeKind::Ensures => {
            let _ = writeln!(out, "      intro hinv hreq");
            if ctx.unit.ensures.is_empty() {
                let _ = writeln!(out, "      trivial");
                return;
            }
            let _ = writeln!(
                out,
                "      unfold invPred contract Silicon.Contract.Actual.Top.step at *"
            );
            let _ = writeln!(out, "      simp only [{simp_schema}] at *");
            emit_conj_intro_apply(out, ctx, BridgeKind::Ensures, &simp_schema, &rfl_extra);
        }
    }
}

fn conj_proj(name: &str, idx: usize, total: usize) -> String {
    let mut expr = name.to_owned();
    for _ in 0..idx {
        expr.push_str(".2");
    }
    if idx + 1 < total {
        expr.push_str(".1");
    }
    expr
}

fn emit_conj_intro_apply(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    kind: BridgeKind,
    simp_schema: &str,
    rfl_extra: &str,
) {
    let count = match kind {
        BridgeKind::InvReset | BridgeKind::InvPreserve => ctx.unit.invariants.len(),
        BridgeKind::Ensures => ctx.unit.ensures.len(),
    };
    let prefix = match kind {
        BridgeKind::InvReset => "inv_reset",
        BridgeKind::InvPreserve => "inv_preserve",
        BridgeKind::Ensures => "ensures",
    };
    let _ = writeln!(
        out,
        "      have hnomem := Silicon.Contract.Actual.noMemories_of_designNoMemories design_no_mem ht"
    );
    if count > 1 {
        let pat = (0..count - 1).fold("?_".to_owned(), |acc, _| format!("⟨?_, {acc}⟩"));
        let _ = writeln!(out, "      refine {pat}");
    }
    let pad = if count > 1 { "        " } else { "      " };
    for k in 0..count {
        let thm = format!("{}_{prefix}_{k}", ctx.mod_id);
        if count > 1 {
            let _ = writeln!(out, "      ·");
        }
        let mut args = vec![
            "t".to_owned(),
            "ht".to_owned(),
            "(Silicon.Contract.Actual.zeroEnv t.design.design)".to_owned(),
            "s".to_owned(),
            "(t.input schema i)".to_owned(),
            "(Silicon.Contract.Actual.inputEvent t.module.ports schema i)".to_owned(),
        ];
        match kind {
            BridgeKind::InvReset => {
                let mut seen_rst = BTreeSet::new();
                for stmt in &ctx.unit.module.stmts {
                    if let Stmt::Reg {
                        reset: Some(rst), ..
                    } = stmt
                    {
                        let sig = emit_sem_expr(&rst.signal, ctx, SemState::Pre, None);
                        if seen_rst.insert(sig) {
                            args.push(format!("(by simp only [{simp_schema}, hreset]; rfl)"));
                        }
                    }
                }
                let mut seen_clk = BTreeSet::new();
                for stmt in &ctx.unit.module.stmts {
                    if let Stmt::Reg {
                        clk,
                        reset: Some(_),
                        ..
                    } = stmt
                        && seen_clk.insert(clk.text.as_str())
                    {
                        args.push(format!("(by simp only [{simp_schema}, hreset])"));
                    }
                }
                let _ = writeln!(out, "{pad}exact {thm} {}", args.join(" "));
            }
            BridgeKind::InvPreserve | BridgeKind::Ensures => {
                for r in 0..ctx.unit.requires.len() {
                    let hp = conj_proj("hreq", r, ctx.unit.requires.len());
                    args.push(format!(
                        "(by simp only [Silicon.Contract.Actual.step_nodeVal_eq ht hnomem, {simp_schema}{rfl_extra}]; exact {hp})"
                    ));
                }
                for iv in 0..ctx.unit.invariants.len() {
                    let hp = conj_proj("hinv", iv, ctx.unit.invariants.len());
                    args.push(hp);
                }
                if matches!(kind, BridgeKind::Ensures) {
                    let _ = writeln!(out, "{pad}have h_ens := {thm} {}", args.join(" "));
                    let _ = writeln!(
                        out,
                        "{pad}simp only [Silicon.Contract.Actual.step_outVal_eq ht hnomem, Silicon.Contract.Actual.step_nodeVal_eq ht hnomem, {simp_schema}{rfl_extra}] at h_ens ⊢"
                    );
                    let _ = writeln!(out, "{pad}exact h_ens");
                } else {
                    let _ = writeln!(out, "{pad}exact {thm} {}", args.join(" "));
                }
            }
        }
    }
}

fn collect_rfl_names(ctx: &EmitCtx<'_>) -> Vec<String> {
    let mut out = Vec::new();
    for (p, _) in ctx.data_outputs {
        out.push(format!("{}_out_{}", ctx.mod_id, sanitize_ident(p)));
    }
    for (l, _) in ctx.referenced_lets {
        out.push(format!("{}_node_{}", ctx.mod_id, sanitize_ident(l)));
    }
    for (r, _, _) in ctx.regs {
        out.push(format!("{}_next_{}", ctx.mod_id, sanitize_ident(r)));
    }
    out
}

fn schema_input_projections(
    domains: usize,
    events: usize,
    data_inputs: &[(String, u32)],
) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for (idx, (name, w)) in data_inputs.iter().enumerate() {
        let pos = if idx < domains {
            idx
        } else {
            domains + events + (idx - domains)
        };
        let mut expr = "i".to_owned();
        for _ in 0..pos {
            expr.push_str(".2");
        }
        expr.push_str(".1");
        if idx < domains {
            expr = format!("(BitVec.ofBool {expr})");
        } else {
            expr = format!("({expr} : BitVec {w})");
        }
        map.insert(name.clone(), expr);
    }
    map
}

fn schema_output_projections(data_outputs: &[(String, u32)]) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for (idx, (name, w)) in data_outputs.iter().enumerate() {
        let mut expr = "o".to_owned();
        for _ in 0..idx {
            expr.push_str(".2");
        }
        expr.push_str(".1");
        map.insert(name.clone(), format!("({expr} : BitVec {w})"));
    }
    map
}

fn emit_schema_clause_expr(
    clause: &ContractClause,
    in_projs: &BTreeMap<String, String>,
    out_projs: &BTreeMap<String, String>,
    ctx: &EmitCtx<'_>,
) -> String {
    let mut let_map: BTreeMap<String, String> = BTreeMap::new();
    for idx in ctx.body_order {
        let (name, expr) = &ctx.body_defs[*idx];
        let val = emit_schema_expr(expr, in_projs, out_projs, &let_map);
        let_map.insert(name.clone(), val);
    }
    let mut prefix = String::new();
    for s in &clause.lets {
        if let Stmt::Let { name, expr, .. } = s {
            let val = emit_schema_expr(expr, in_projs, out_projs, &let_map);
            let id = sanitize_ident(&name.text);
            let _ = write!(prefix, "let {id} := {val}; ");
            let_map.insert(name.text.clone(), id);
        }
    }
    let body = emit_schema_expr(&clause.expr, in_projs, out_projs, &let_map);
    format!("{prefix}{body}")
}

fn emit_schema_expr(
    expr: &Expr,
    in_projs: &BTreeMap<String, String>,
    out_projs: &BTreeMap<String, String>,
    let_map: &BTreeMap<String, String>,
) -> String {
    match expr {
        Expr::Ref(n) => {
            if let Some(p) = in_projs.get(&n.text) {
                p.clone()
            } else if let Some(p) = out_projs.get(&n.text) {
                p.clone()
            } else if let Some(l) = let_map.get(&n.text) {
                l.clone()
            } else {
                sanitize_ident(&n.text)
            }
        }
        Expr::Const { width, value, .. } => format!("(BitVec.ofNat {} {value})", width.value),
        Expr::Unary {
            op: UnOp::Not, arg, ..
        } => format!(
            "(~~~ {})",
            emit_schema_expr(arg, in_projs, out_projs, let_map)
        ),
        Expr::Binary { op, lhs, rhs, .. } => emit_core_sem_binop(
            *op,
            &emit_schema_expr(lhs, in_projs, out_projs, let_map),
            &emit_schema_expr(rhs, in_projs, out_projs, let_map),
        ),
        Expr::Icmp { pred, lhs, rhs, .. } => format!(
            "(Silicon.Core.Semantics.evalPred .{} {} {})",
            pred_name(*pred),
            emit_schema_expr(lhs, in_projs, out_projs, let_map),
            emit_schema_expr(rhs, in_projs, out_projs, let_map)
        ),
        Expr::Mux {
            cond, then, els, ..
        } => format!(
            "(Silicon.Core.Semantics.evalMux {} {} {})",
            emit_schema_expr(cond, in_projs, out_projs, let_map),
            emit_schema_expr(then, in_projs, out_projs, let_map),
            emit_schema_expr(els, in_projs, out_projs, let_map)
        ),
        Expr::Extract { arg, lo, width, .. } => format!(
            "(Silicon.Core.Semantics.evalExtract {} {lo} {})",
            emit_schema_expr(arg, in_projs, out_projs, let_map),
            width.value
        ),
        Expr::Replicate { arg, count, .. } => format!(
            "(Silicon.Core.Semantics.evalReplicate {} {})",
            emit_schema_expr(arg, in_projs, out_projs, let_map),
            count.value
        ),
        Expr::InstOut { inst, port, .. } => format!(
            "__sv_out_{}_{}",
            sanitize_ident(&inst.text),
            sanitize_ident(&port.text)
        ),
        Expr::Read { mem, addr, .. } => format!(
            "(mem_read_{} {})",
            sanitize_ident(&mem.text),
            emit_schema_expr(addr, in_projs, out_projs, let_map)
        ),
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

fn quote_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn lean_list(indent: usize, items: &[String]) -> String {
    if items.is_empty() {
        return "[]".to_owned();
    }
    let pad = " ".repeat(indent);
    format!(
        "[\n{pad}{}\n{}]",
        items.join(&format!(",\n{pad}")),
        " ".repeat(indent.saturating_sub(2))
    )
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

fn clock_ports(ports: &[Port]) -> Vec<String> {
    ports
        .iter()
        .filter(|p| p.dir == Dir::Input && matches!(p.ty, Ty::Clock))
        .map(|p| p.name.text.clone())
        .collect()
}

fn collect_regs(stmts: &[Stmt]) -> Vec<(String, u32, String)> {
    stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Reg {
                name, width, clk, ..
            } => Some((name.text.clone(), width.value, clk.text.clone())),
            _ => None,
        })
        .collect()
}

fn collect_body_let_names(stmts: &[Stmt]) -> BTreeSet<String> {
    stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Let { name, .. } => Some(name.text.clone()),
            _ => None,
        })
        .collect()
}

fn collect_referenced_body_lets(
    unit: &OpaqueModuleUnit,
    body_lets: &BTreeSet<String>,
) -> Vec<(String, u32)> {
    let widths = WidthMap::build(unit);
    let mut seen = BTreeSet::new();
    let all_clauses = unit
        .requires
        .iter()
        .chain(unit.ensures.iter())
        .chain(unit.invariants.iter());
    for clause in all_clauses {
        for s in &clause.lets {
            if let Stmt::Let { name, .. } = s
                && body_lets.contains(&name.text)
            {
                seen.insert(name.text.clone());
            }
        }
        let mut refs = Vec::new();
        collect_expr_refs(&clause.expr, &mut refs);
        for r in refs {
            if body_lets.contains(r) {
                seen.insert(r.to_owned());
            }
        }
    }
    seen.into_iter()
        .map(|name| {
            let w = widths.local(&name);
            (name, w)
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

fn collect_defs(stmts: &[Stmt]) -> Vec<(String, &Expr)> {
    let mut defs = Vec::new();
    for s in stmts {
        match s {
            Stmt::Let { name, expr, .. } => defs.push((name.text.clone(), expr)),
            Stmt::Assign { out, expr, .. } => defs.push((out.text.clone(), expr)),
            _ => {}
        }
    }
    defs
}

fn topo_order_defs(stmts: &[Stmt]) -> Vec<usize> {
    let defs = collect_defs(stmts);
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
