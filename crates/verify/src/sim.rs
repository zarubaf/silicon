// SPDX-License-Identifier: Apache-2.0
//! Contract-checked simulation (`ContractSim`) and deterministic contract fuzzing.

use std::collections::BTreeMap;

use core_ir::Bits;
use core_ir::ast::{Design as AstDesign, Dir, Item, Module as AstModule, Stmt};
use core_ir::interp::{Event, Inputs, Outputs, Sim};
use core_ir::typed::{Design as TypedDesign, Module as TypedModule};
use elab::LoweredContract;
use parse::ast::{ContractKind, Pos};

use crate::bv::{
    Env, bits_from_u128, data_ports, eval_clause_bool, format_bits, settle_module, zero_bits,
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

/// Simulation wrapper asserting top-module inline contracts every cycle.
pub struct ContractSim<'d> {
    sim: Sim<'d>,
    typed_top: &'d TypedModule,
    ast_top: AstModule,
    requires: Vec<LoweredContract>,
    ensures: Vec<LoweredContract>,
    invariants: Vec<LoweredContract>,
    regs: BTreeMap<String, Bits>,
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
        let ast_top = ast_design
            .items
            .iter()
            .find_map(|item| match item {
                Item::Module(m) if m.name.text == typed_top.name() => Some(m.clone()),
                _ => None,
            })
            .ok_or_else(|| format!("AST design missing top module `{}`", typed_top.name()))?;

        let top_name = ast_top.name.text.as_str();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut invariants = Vec::new();
        for c in contracts {
            if c.module == top_name {
                match c.kind {
                    ContractKind::Requires => requires.push(c.clone()),
                    ContractKind::Ensures => ensures.push(c.clone()),
                    ContractKind::Invariant => invariants.push(c.clone()),
                }
            }
        }

        let mut regs = BTreeMap::new();
        for s in &ast_top.stmts {
            if let Stmt::Reg { name, width, .. } = s {
                regs.insert(name.text.clone(), zero_bits(width.value));
            }
        }

        Ok(Self {
            sim,
            typed_top,
            ast_top,
            requires,
            ensures,
            invariants,
            regs,
            cycle: 0,
        })
    }

    /// Runs one simulation cycle, asserting `requires`, `invariant`, and `ensures`.
    ///
    /// # Errors
    /// Returns a `ContractViolation` on the first failing contract clause.
    pub fn step(&mut self, inputs: &Inputs, event: &Event) -> Result<Outputs, ContractViolation> {
        let mut env = Env::default();
        let mut assignments = BTreeMap::new();

        for (port, val) in self.typed_top.inputs().iter().zip(inputs.values()) {
            env.insert(port.name.clone(), val.clone());
            assignments.insert(port.name.clone(), format_bits(val));
        }
        for (name, val) in &self.regs {
            env.insert(name.clone(), val.clone());
            assignments.insert(name.clone(), format_bits(val));
        }

        if let Some(v) = check_list(
            self.cycle,
            &self.ast_top.name.text,
            &self.requires,
            &env,
            &assignments,
        ) {
            return Err(v);
        }

        let outputs = self.sim.step(inputs, event);
        for (port, val) in self.typed_top.outputs().iter().zip(outputs.values()) {
            env.insert(port.name.clone(), val.clone());
            assignments.insert(port.name.clone(), format_bits(val));
        }

        if let Some(v) = check_list(
            self.cycle,
            &self.ast_top.name.text,
            &self.invariants,
            &env,
            &assignments,
        ) {
            return Err(v);
        }

        if let Some(v) = check_list(
            self.cycle,
            &self.ast_top.name.text,
            &self.ensures,
            &env,
            &assignments,
        ) {
            return Err(v);
        }

        // Advance tracked top-level register state for the next cycle.
        let mut clock_edges = BTreeMap::new();
        for (clk, &edge) in self.typed_top.clocks().iter().zip(event.edges()) {
            clock_edges.insert(clk.name.as_str(), edge);
        }
        let reg_clocks: BTreeMap<&str, &str> = self
            .ast_top
            .stmts
            .iter()
            .filter_map(|s| match s {
                Stmt::Reg { name, clk, .. } => Some((name.text.as_str(), clk.text.as_str())),
                _ => None,
            })
            .collect();

        if let Ok((_, next_regs)) = settle_module(&self.ast_top, &mut env) {
            for (name, next_val) in next_regs {
                let has_edge = reg_clocks
                    .get(name.as_str())
                    .and_then(|c| clock_edges.get(c))
                    .copied()
                    .unwrap_or(true);
                if has_edge {
                    self.regs.insert(name, next_val);
                }
            }
        }

        self.cycle += 1;
        Ok(outputs)
    }
}

/// Fuzzes the top module with deterministic reset cycles followed by `cycles` seeded
/// random/boundary input vectors satisfying `requires`, checking `invariant` and `ensures`.
///
/// # Errors
/// Returns `ContractViolation` on the first failing contract clause (or empty-design error mapped
/// to a cycle-0 violation).
pub fn fuzz_contracts(
    ast_design: &AstDesign,
    typed: &TypedDesign,
    contracts: &[LoweredContract],
    cycles: usize,
    seed: u64,
) -> Result<usize, ContractViolation> {
    let Ok(mut sim) = ContractSim::new(typed, ast_design, contracts) else {
        return Err(ContractViolation {
            cycle: 0,
            module: ast_design.top.text.clone(),
            kind: ContractKind::Invariant,
            pos: Pos::root(1, 1),
            assignments: BTreeMap::new(),
        });
    };
    let Some(typed_top) = typed.modules().get(typed.top().index()) else {
        return Ok(0);
    };
    let event = Event::full(typed_top);
    let in_ports: Vec<(String, u32)> = data_ports(&sim.ast_top.ports, Dir::Input)
        .into_iter()
        .map(|(n, w)| (n.to_owned(), w))
        .collect();
    let reset_names: Vec<String> = in_ports
        .iter()
        .filter(|(n, _)| n.ends_with("$0rst") || n == "rst" || n == "reset")
        .map(|(n, _)| n.clone())
        .collect();

    let mut passed = 0usize;

    // 1. Two deterministic reset cycles if reset ports exist.
    if !reset_names.is_empty() {
        for _ in 0..2 {
            let vals: Vec<Bits> = in_ports
                .iter()
                .map(|(n, w)| {
                    if reset_names.iter().any(|r| r == n) {
                        bits_from_u128(*w, 1)
                    } else {
                        zero_bits(*w)
                    }
                })
                .collect();
            if let Some(inp) = core_ir::vectors::inputs(typed_top, vals) {
                // Skip if reset violates a user `requires`; otherwise check step.
                let mut env = Env::default();
                for (p, v) in typed_top.inputs().iter().zip(inp.values()) {
                    env.insert(p.name.clone(), v.clone());
                }
                let req_ok = sim
                    .requires
                    .iter()
                    .all(|r| eval_clause_bool(&r.lets, &r.expr, &env).unwrap_or(false));
                if req_ok {
                    sim.step(&inp, &event)?;
                    passed += 1;
                }
            }
        }
    }

    // 2. Seeded random + boundary cycles satisfying `requires`.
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
                    if (reset_names.iter().any(|r| r == n) && attempt == 0 && i > 0) || i == 0 {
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
            let mut env = Env::default();
            for (p, v) in typed_top.inputs().iter().zip(inp.values()) {
                env.insert(p.name.clone(), v.clone());
            }
            let req_ok = sim
                .requires
                .iter()
                .all(|r| eval_clause_bool(&r.lets, &r.expr, &env).unwrap_or(false));
            if req_ok {
                chosen = Some(inp);
                break;
            }
        }
        if let Some(inp) = chosen {
            sim.step(&inp, &event)?;
            passed += 1;
        }
    }

    Ok(passed)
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
