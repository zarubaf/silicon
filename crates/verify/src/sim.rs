// SPDX-License-Identifier: Apache-2.0
//! Hierarchical contract-checked simulation (`ContractSim`) and deterministic fuzzing.

use std::collections::{BTreeMap, BTreeSet};

use core_ir::Bits;
use core_ir::ast::{Design as AstDesign, Dir, Expr, Item, Module as AstModule, Stmt, Ty};
use core_ir::interp::{Event, Inputs, Outputs, Sim};
use core_ir::typed::{Design as TypedDesign, Module as TypedModule};
use elab::LoweredContract;
use parse::ast::{ContractKind, Pos};

use crate::bv::{
    Env, EvalError, bits_from_u128, data_ports, eval_clause_bool, eval_expr, format_bits, is_one,
    zero_bits,
};

/// A runtime contract violation detected during simulation or fuzzing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractViolation {
    pub cycle: usize,
    pub module: String,
    pub kind: ContractKind,
    pub pos: Pos,
    pub assignments: BTreeMap<String, String>,
}

struct SimFrame {
    module: AstModule,
    requires: Vec<LoweredContract>,
    ensures: Vec<LoweredContract>,
    invariants: Vec<LoweredContract>,
    regs: BTreeMap<String, Bits>,
    children: Vec<(String, usize)>,
}

/// Simulation wrapper tracking hierarchical register state and asserting every
/// module instance's inline contracts (`requires`, `invariant`, `ensures`) each cycle.
pub struct ContractSim<'d> {
    sim: Sim<'d>,
    typed_top: &'d TypedModule,
    frames: Vec<SimFrame>,
    cycle: usize,
}

impl<'d> ContractSim<'d> {
    /// Creates a contract-checking simulator starting from the all-zero state.
    ///
    /// # Errors
    /// Returns an error string if the design has externs or lacks a matching top module.
    pub fn new(
        typed: &'d TypedDesign,
        ast_design: &AstDesign,
        contracts: &[LoweredContract],
    ) -> Result<Self, String> {
        let sim = Sim::new(typed).map_err(|d| d.to_string())?;
        let typed_top = typed
            .modules()
            .get(typed.top().index())
            .ok_or_else(|| "typed design has no top module".to_owned())?;
        let modules: BTreeMap<&str, &AstModule> = ast_design
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Module(m) => Some((m.name.text.as_str(), m)),
                Item::Extern(_) => None,
            })
            .collect();
        let mut by_mod: BTreeMap<&str, Vec<LoweredContract>> = BTreeMap::new();
        for c in contracts {
            by_mod.entry(c.module.as_str()).or_default().push(c.clone());
        }
        let mut frames = Vec::new();
        build_frame(typed_top.name(), &modules, &by_mod, &mut frames)?;
        Ok(Self {
            sim,
            typed_top,
            frames,
            cycle: 0,
        })
    }

    /// Runs one simulation cycle, asserting `requires`, `invariant`, and `ensures`
    /// across the entire module hierarchy.
    ///
    /// # Errors
    /// Returns a `ContractViolation` on the first failing contract clause.
    pub fn step(&mut self, inputs: &Inputs, event: &Event) -> Result<Outputs, ContractViolation> {
        let mut envs = vec![Env::default(); self.frames.len()];
        for (port, val) in self.typed_top.inputs().iter().zip(inputs.values()) {
            envs[0].insert(port.name.clone(), val.clone());
        }
        let mut clock_edges = vec![BTreeMap::new(); self.frames.len()];
        for (clk, &edge) in self.typed_top.clocks().iter().zip(event.edges()) {
            clock_edges[0].insert(clk.name.clone(), edge);
        }

        // Propagate clock edges top-down along instance connections.
        for f in 0..self.frames.len() {
            let children = self.frames[f].children.clone();
            let inst_conns = collect_inst_conns(&self.frames[f].module);
            for (inst_name, child_idx) in children {
                if let Some(conns) = inst_conns.get(inst_name.as_str()) {
                    for conn in *conns {
                        if let Expr::Ref(src) = &conn.expr
                            && let Some(&edge) = clock_edges[f].get(&src.text)
                        {
                            clock_edges[child_idx].insert(conn.port.text.clone(), edge);
                        }
                    }
                }
            }
        }

        // Settle the hierarchy so every instance gets inputs, lets, outputs, and inst_outs.
        let _ = settle_hierarchy(&self.frames, 0, &mut envs);

        // Check requires, invariant, and ensures on every module instance.
        for (f, frame) in self.frames.iter().enumerate() {
            let assignments: BTreeMap<String, String> = envs[f]
                .values
                .iter()
                .map(|(k, v)| (k.clone(), format_bits(v)))
                .collect();
            for list in [&frame.requires, &frame.invariants, &frame.ensures] {
                if let Some(v) = check_list(
                    self.cycle,
                    &frame.module.name.text,
                    list,
                    &envs[f],
                    &assignments,
                ) {
                    return Err(v);
                }
            }
        }

        let outputs = self.sim.step(inputs, event);

        // Advance register state for every instance according to its clock edges.
        for f in 0..self.frames.len() {
            let next_regs = eval_next_regs(&self.frames[f].module, &envs[f]);
            let reg_clocks: BTreeMap<String, String> = self.frames[f]
                .module
                .stmts
                .iter()
                .filter_map(|s| match s {
                    Stmt::Reg { name, clk, .. } => Some((name.text.clone(), clk.text.clone())),
                    _ => None,
                })
                .collect();
            for (name, next_val) in next_regs {
                let has_edge = reg_clocks
                    .get(&name)
                    .and_then(|c| clock_edges[f].get(c))
                    .copied()
                    .unwrap_or(true);
                if has_edge {
                    self.frames[f].regs.insert(name, next_val);
                }
            }
        }

        self.cycle += 1;
        Ok(outputs)
    }
}

/// Fuzzes the design hierarchy with deterministic reset cycles followed by `cycles` seeded
/// random/boundary input vectors satisfying top-level `requires`.
///
/// # Errors
/// Returns `Err(String)` on setup errors (e.g. externs or missing top), and `Ok(Err(violation))`
/// on the first runtime contract violation.
pub fn fuzz_contracts(
    ast_design: &AstDesign,
    typed: &TypedDesign,
    contracts: &[LoweredContract],
    cycles: usize,
    seed: u64,
) -> Result<Result<usize, ContractViolation>, String> {
    let mut sim = ContractSim::new(typed, ast_design, contracts)?;
    let Some(typed_top) = typed.modules().get(typed.top().index()) else {
        return Ok(Ok(0));
    };
    let event = Event::full(typed_top);
    let in_ports: Vec<(String, u32)> = data_ports(&sim.frames[0].module.ports, Dir::Input)
        .into_iter()
        .map(|(n, w)| (n.to_owned(), w))
        .collect();
    let reset_names = collect_reset_input_names(&sim.frames[0].module);
    let mut passed = 0usize;

    // Two deterministic reset cycles derived directly from Stmt::Reg::reset signals.
    if !reset_names.is_empty() {
        for _ in 0..2 {
            let vals: Vec<Bits> = in_ports
                .iter()
                .map(|(n, w)| {
                    if reset_names.contains(n) {
                        bits_from_u128(*w, 1)
                    } else {
                        zero_bits(*w)
                    }
                })
                .collect();
            if let Some(inp) = core_ir::vectors::inputs(typed_top, vals)
                && top_requires_hold(&sim.frames[0], typed_top, &inp)
            {
                if let Err(v) = sim.step(&inp, &event) {
                    return Ok(Err(v));
                }
                passed += 1;
            }
        }
    }

    let mut state = seed.max(1);
    let mut next_u128 = || {
        let mut step = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        (u128::from(step()) << 64) | u128::from(step())
    };

    for i in 0..cycles {
        let mut chosen = None;
        for attempt in 0..64 {
            let vals: Vec<Bits> = in_ports
                .iter()
                .map(|(n, w)| {
                    if (reset_names.contains(n) && attempt == 0 && i > 0) || i == 0 {
                        zero_bits(*w)
                    } else if i == 1 {
                        bits_from_u128(*w, u128::MAX)
                    } else {
                        bits_from_u128(*w, next_u128())
                    }
                })
                .collect();
            let Some(inp) = core_ir::vectors::inputs(typed_top, vals) else {
                break;
            };
            if top_requires_hold(&sim.frames[0], typed_top, &inp) {
                chosen = Some(inp);
                break;
            }
        }
        if let Some(inp) = chosen {
            if let Err(v) = sim.step(&inp, &event) {
                return Ok(Err(v));
            }
            passed += 1;
        }
    }

    Ok(Ok(passed))
}

fn build_frame(
    mod_name: &str,
    modules: &BTreeMap<&str, &AstModule>,
    by_mod: &BTreeMap<&str, Vec<LoweredContract>>,
    frames: &mut Vec<SimFrame>,
) -> Result<usize, String> {
    let Some(&module) = modules.get(mod_name) else {
        return Err(format!("AST design missing module `{mod_name}`"));
    };
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut invariants = Vec::new();
    if let Some(cs) = by_mod.get(mod_name) {
        for c in cs {
            match c.kind {
                ContractKind::Requires => requires.push(c.clone()),
                ContractKind::Ensures => ensures.push(c.clone()),
                ContractKind::Invariant => invariants.push(c.clone()),
            }
        }
    }
    let mut regs = BTreeMap::new();
    for s in &module.stmts {
        if let Stmt::Reg { name, width, .. } = s {
            regs.insert(name.text.clone(), zero_bits(width.value));
        }
    }
    let idx = frames.len();
    frames.push(SimFrame {
        module: module.clone(),
        requires,
        ensures,
        invariants,
        regs,
        children: Vec::new(),
    });
    let insts: Vec<(String, String)> = module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Inst { name, module, .. } => Some((name.text.clone(), module.text.clone())),
            _ => None,
        })
        .collect();
    for (inst_name, child_mod) in insts {
        let child_idx = build_frame(&child_mod, modules, by_mod, frames)?;
        frames[idx].children.push((inst_name, child_idx));
    }
    Ok(idx)
}

fn collect_inst_conns(module: &AstModule) -> BTreeMap<&str, &[core_ir::ast::Conn]> {
    module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Inst { name, conns, .. } => Some((name.text.as_str(), conns.as_slice())),
            _ => None,
        })
        .collect()
}

fn settle_hierarchy(frames: &[SimFrame], root: usize, envs: &mut [Env]) -> Result<(), String> {
    let mut stack = vec![root];
    let mut order = Vec::new();
    while let Some(f) = stack.pop() {
        order.push(f);
        for (k, v) in &frames[f].regs {
            envs[f].insert(k.clone(), v.clone());
        }
        for &(_, c) in &frames[f].children {
            stack.push(c);
        }
    }
    let max_rounds = order.len() * 4 + 4;
    for _ in 0..max_rounds {
        let mut progressed = false;
        for &f in &order {
            let m = &frames[f].module;
            for s in &m.stmts {
                match s {
                    Stmt::Let { name, expr, .. } if envs[f].get(&name.text).is_none() => {
                        match eval_expr(expr, &envs[f]) {
                            Ok(v) => {
                                envs[f].insert(name.text.clone(), v);
                                progressed = true;
                            }
                            Err(EvalError::Unbound(_)) => {}
                            Err(EvalError::Fatal(msg)) => return Err(msg),
                        }
                    }
                    Stmt::Assign { out, expr, .. } if envs[f].get(&out.text).is_none() => {
                        match eval_expr(expr, &envs[f]) {
                            Ok(v) => {
                                envs[f].insert(out.text.clone(), v);
                                progressed = true;
                            }
                            Err(EvalError::Unbound(_)) => {}
                            Err(EvalError::Fatal(msg)) => return Err(msg),
                        }
                    }
                    _ => {}
                }
            }
            let inst_conns = collect_inst_conns(m);
            for (inst_name, child_idx) in &frames[f].children {
                if let Some(conns) = inst_conns.get(inst_name.as_str()) {
                    for conn in *conns {
                        if envs[*child_idx].get(&conn.port.text).is_none()
                            && let Ok(v) = eval_expr(&conn.expr, &envs[f])
                        {
                            envs[*child_idx].insert(conn.port.text.clone(), v);
                            progressed = true;
                        }
                    }
                }
                for p in &frames[*child_idx].module.ports {
                    if p.dir == Dir::Output
                        && matches!(p.ty, Ty::Bits(_))
                        && !envs[f]
                            .inst_outs
                            .contains_key(&(inst_name.clone(), p.name.text.clone()))
                        && let Some(v) = envs[*child_idx].get(&p.name.text).cloned()
                    {
                        envs[f].insert_inst_out(inst_name, &p.name.text, v);
                        progressed = true;
                    }
                }
            }
        }
        if !progressed {
            break;
        }
    }
    Ok(())
}

fn eval_next_regs(module: &AstModule, env: &Env) -> BTreeMap<String, Bits> {
    let reset_info: BTreeMap<&str, (&Expr, &Expr)> = module
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Reg {
                name,
                reset: Some(rst),
                ..
            } => Some((name.text.as_str(), (&rst.signal, &rst.value))),
            _ => None,
        })
        .collect();
    let mut next_regs = BTreeMap::new();
    for s in &module.stmts {
        if let Stmt::Next { reg, expr, .. } = s {
            let val = if let Some((sig, rst_val)) = reset_info.get(reg.text.as_str()) {
                if eval_expr(sig, env).is_ok_and(|v| is_one(&v)) {
                    eval_expr(rst_val, env).ok()
                } else {
                    eval_expr(expr, env).ok()
                }
            } else {
                eval_expr(expr, env).ok()
            };
            if let Some(v) = val {
                next_regs.insert(reg.text.clone(), v);
            }
        }
    }
    next_regs
}

fn collect_reset_input_names(module: &AstModule) -> BTreeSet<String> {
    let input_names: BTreeSet<&str> = data_ports(&module.ports, Dir::Input)
        .into_iter()
        .map(|(n, _)| n)
        .collect();
    let mut out = BTreeSet::new();
    for s in &module.stmts {
        if let Stmt::Reg {
            reset: Some(rst), ..
        } = s
        {
            collect_refs_in_inputs(&rst.signal, &input_names, &mut out);
        }
    }
    out
}

fn collect_refs_in_inputs(expr: &Expr, input_names: &BTreeSet<&str>, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ref(n) if input_names.contains(n.text.as_str()) => {
            out.insert(n.text.clone());
        }
        Expr::Unary { arg, .. }
        | Expr::Extract { arg, .. }
        | Expr::Replicate { arg, .. }
        | Expr::Read { addr: arg, .. } => collect_refs_in_inputs(arg, input_names, out),
        Expr::Binary { lhs, rhs, .. } | Expr::Icmp { lhs, rhs, .. } => {
            collect_refs_in_inputs(lhs, input_names, out);
            collect_refs_in_inputs(rhs, input_names, out);
        }
        Expr::Mux {
            cond, then, els, ..
        } => {
            collect_refs_in_inputs(cond, input_names, out);
            collect_refs_in_inputs(then, input_names, out);
            collect_refs_in_inputs(els, input_names, out);
        }
        _ => {}
    }
}

fn top_requires_hold(frame: &SimFrame, typed_top: &TypedModule, inp: &Inputs) -> bool {
    let mut env = Env::default();
    for (p, v) in typed_top.inputs().iter().zip(inp.values()) {
        env.insert(p.name.clone(), v.clone());
    }
    frame
        .requires
        .iter()
        .all(|r| eval_clause_bool(&r.lets, &r.expr, &env).unwrap_or(false))
}

fn check_list(
    cycle: usize,
    module: &str,
    clauses: &[LoweredContract],
    env: &Env,
    assignments: &BTreeMap<String, String>,
) -> Option<ContractViolation> {
    for c in clauses {
        let ok = eval_clause_bool(&c.lets, &c.expr, env).unwrap_or(false);
        if !ok {
            return Some(ContractViolation {
                cycle,
                module: module.to_owned(),
                kind: c.kind,
                pos: c.pos,
                assignments: assignments.clone(),
            });
        }
    }
    None
}
