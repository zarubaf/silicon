// SPDX-License-Identifier: Apache-2.0
//! Exact 2-state bitvector evaluator matching core IR semantics.

use std::collections::BTreeMap;
use std::num::NonZeroU32;

use core_ir::ast::{BinOp, Dir, Expr, Module, Port, Stmt, Ty, UnOp};
use core_ir::{Bits, Pred};
use num_bigint::BigUint;

/// Evaluation error distinguishing unsettled signals from hard semantic errors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum EvalError {
    Unbound(String),
    Fatal(String),
}

impl From<EvalError> for String {
    fn from(err: EvalError) -> Self {
        match err {
            EvalError::Unbound(msg) | EvalError::Fatal(msg) => msg,
        }
    }
}

/// Returns `true` when a 1-bit value equals `1`.
pub(crate) fn is_one(b: &Bits) -> bool {
    b.value() == &BigUint::from(1u8)
}

/// Converts a `u128` to a `Bits` of exact `width`, masking high bits.
pub(crate) fn bits_from_u128(width: u32, val: u128) -> Bits {
    let w = width.max(1);
    let big = if w >= 128 {
        BigUint::from(val)
    } else {
        BigUint::from(val & ((1u128 << w) - 1))
    };
    let Some(nz) = NonZeroU32::new(w) else {
        return Bits::zero(NonZeroU32::MIN);
    };
    Bits::new(w, big).unwrap_or_else(|| Bits::zero(nz))
}

/// Formats a `Bits` value as a concise hex string (or binary for 1-bit booleans).
pub(crate) fn format_bits(b: &Bits) -> String {
    if b.width() == 1 {
        if is_one(b) {
            "1".to_owned()
        } else {
            "0".to_owned()
        }
    } else {
        format!("0x{:x} ({}b)", b.value(), b.width())
    }
}

/// Constructs a zero `Bits` of `width` (clamped to >= 1).
pub(crate) fn zero_bits(width: u32) -> Bits {
    Bits::zero(NonZeroU32::new(width.max(1)).unwrap_or(NonZeroU32::MIN))
}

/// Maps data port widths (excluding clocks) for a module.
pub(crate) fn data_ports(ports: &[Port], dir: Dir) -> Vec<(&str, u32)> {
    ports
        .iter()
        .filter(|p| p.dir == dir)
        .filter_map(|p| match p.ty {
            Ty::Clock => None,
            Ty::Bits(n) => Some((p.name.text.as_str(), n.value)),
        })
        .collect()
}

/// Settled outputs and next-cycle register values produced by evaluating a module.
pub(crate) type Settled = (BTreeMap<String, Bits>, BTreeMap<String, Bits>);

/// Evaluation environment holding named signals and opaque instance outputs.
#[derive(Clone, Debug, Default)]
pub(crate) struct Env {
    pub(crate) values: BTreeMap<String, Bits>,
    pub(crate) inst_outs: BTreeMap<(String, String), Bits>,
}

impl Env {
    pub(crate) fn get(&self, name: &str) -> Option<&Bits> {
        self.values.get(name)
    }

    pub(crate) fn insert(&mut self, name: impl Into<String>, val: Bits) {
        self.values.insert(name.into(), val);
    }

    pub(crate) fn insert_inst_out(&mut self, inst: &str, port: &str, val: Bits) {
        self.inst_outs
            .insert((inst.to_owned(), port.to_owned()), val);
    }
}

/// Evaluates `expr` against `env`, distinguishing unbound signals from fatal errors.
pub(crate) fn eval_expr(expr: &Expr, env: &Env) -> Result<Bits, EvalError> {
    match expr {
        Expr::Ref(n) => env
            .get(&n.text)
            .cloned()
            .ok_or_else(|| EvalError::Unbound(format!("unbound signal `{}`", n.text))),
        Expr::InstOut { inst, port, .. } => env
            .inst_outs
            .get(&(inst.text.clone(), port.text.clone()))
            .cloned()
            .ok_or_else(|| {
                EvalError::Unbound(format!(
                    "unbound instance output `{}.{}`",
                    inst.text, port.text
                ))
            }),
        Expr::Const { width, value, .. } => {
            let w = width.value.max(1);
            let mask = (BigUint::from(1u8) << w) - 1u8;
            Bits::new(w, value & mask)
                .ok_or_else(|| EvalError::Fatal("invalid constant width".to_owned()))
        }
        Expr::Unary {
            op: UnOp::Not, arg, ..
        } => Ok(eval_expr(arg, env)?.not()),
        Expr::Binary { op, lhs, rhs, .. } => {
            let a = eval_expr(lhs, env)?;
            let b = eval_expr(rhs, env)?;
            if *op != BinOp::Concat && a.width() != b.width() {
                return Err(EvalError::Fatal(format!(
                    "width mismatch in {op:?}: {} vs {}",
                    a.width(),
                    b.width()
                )));
            }
            Ok(match op {
                BinOp::Add => a.add(&b),
                BinOp::Sub => a.sub(&b),
                BinOp::Mul => a.mul(&b),
                BinOp::And => a.and(&b),
                BinOp::Or => a.or(&b),
                BinOp::Xor => a.xor(&b),
                BinOp::Shl => a.shl(&b),
                BinOp::Shru => a.shru(&b),
                BinOp::Shrs => a.shrs(&b),
                BinOp::Concat => a.concat(&b),
            })
        }
        Expr::Icmp { pred, lhs, rhs, .. } => {
            let a = eval_expr(lhs, env)?;
            let b = eval_expr(rhs, env)?;
            if a.width() != b.width() {
                return Err(EvalError::Fatal(format!(
                    "width mismatch in icmp {pred:?}: {} vs {}",
                    a.width(),
                    b.width()
                )));
            }
            Ok(a.icmp(*pred, &b))
        }
        Expr::Mux {
            cond, then, els, ..
        } => {
            let c = eval_expr(cond, env)?;
            if is_one(&c) {
                eval_expr(then, env)
            } else {
                eval_expr(els, env)
            }
        }
        Expr::Extract { arg, lo, width, .. } => {
            let a = eval_expr(arg, env)?;
            if width.value == 0 || lo.saturating_add(width.value) > a.width() {
                return Err(EvalError::Fatal("extract out of range".to_owned()));
            }
            Ok(a.extract(*lo, width.value))
        }
        Expr::Replicate { arg, count, .. } => {
            let a = eval_expr(arg, env)?;
            if count.value == 0 {
                return Err(EvalError::Fatal("replicate count is zero".to_owned()));
            }
            Ok(a.replicate(count.value))
        }
        Expr::Read { mem, .. } => Err(EvalError::Fatal(format!(
            "memory read `{}` not supported in BV evaluator",
            mem.text
        ))),
    }
}

/// Evaluates a contract clause (`lets` + boolean `expr`) inside a cloned local scope.
pub(crate) fn eval_clause_bool(lets: &[Stmt], expr: &Expr, base: &Env) -> Result<bool, String> {
    let mut env = base.clone();
    for s in lets {
        if let Stmt::Let { name, expr, .. } = s {
            let v = eval_expr(expr, &env)?;
            env.insert(name.text.clone(), v);
        }
    }
    let val = eval_expr(expr, &env)?;
    Ok(is_one(&val))
}

/// Evaluates a module's `let`s, `assign`s, and `next` register values by fixed-point iteration.
///
/// Retries only on `EvalError::Unbound`; hard errors (`EvalError::Fatal`) propagate immediately.
pub(crate) fn settle_module(module: &Module, env: &mut Env) -> Result<Settled, String> {
    let mut pending_lets: Vec<(&str, &Expr)> = Vec::new();
    let mut pending_assigns: Vec<(&str, &Expr)> = Vec::new();
    let mut next_exprs: Vec<(&str, &Expr)> = Vec::new();
    let mut reset_info: BTreeMap<&str, (&Expr, &Expr)> = BTreeMap::new();

    for s in &module.stmts {
        match s {
            Stmt::Let { name, expr, .. } => pending_lets.push((&name.text, expr)),
            Stmt::Assign { out, expr, .. } => pending_assigns.push((&out.text, expr)),
            Stmt::Next { reg, expr, .. } => next_exprs.push((&reg.text, expr)),
            Stmt::Reg {
                name,
                reset: Some(rst),
                ..
            } => {
                reset_info.insert(&name.text, (&rst.signal, &rst.value));
            }
            _ => {}
        }
    }

    let max_rounds = pending_lets.len() + pending_assigns.len() + 2;
    for _ in 0..max_rounds {
        let mut progressed = false;
        let mut remaining_lets = Vec::new();
        for (name, expr) in pending_lets {
            match eval_expr(expr, env) {
                Ok(v) => {
                    env.insert(name, v);
                    progressed = true;
                }
                Err(EvalError::Unbound(_)) => remaining_lets.push((name, expr)),
                Err(EvalError::Fatal(msg)) => return Err(msg),
            }
        }
        pending_lets = remaining_lets;

        let mut remaining_assigns = Vec::new();
        for (name, expr) in pending_assigns {
            match eval_expr(expr, env) {
                Ok(v) => {
                    env.insert(name, v);
                    progressed = true;
                }
                Err(EvalError::Unbound(_)) => remaining_assigns.push((name, expr)),
                Err(EvalError::Fatal(msg)) => return Err(msg),
            }
        }
        pending_assigns = remaining_assigns;

        if pending_lets.is_empty() && pending_assigns.is_empty() {
            break;
        }
        if !progressed {
            let names: Vec<&str> = pending_lets
                .iter()
                .chain(pending_assigns.iter())
                .map(|(n, _)| *n)
                .collect();
            return Err(format!(
                "module `{}` has unresolved signals: {}",
                module.name.text,
                names.join(", ")
            ));
        }
    }

    let mut outputs = BTreeMap::new();
    for p in &module.ports {
        if p.dir == Dir::Output
            && matches!(p.ty, Ty::Bits(_))
            && let Some(v) = env.get(&p.name.text)
        {
            outputs.insert(p.name.text.clone(), v.clone());
        }
    }

    let mut next_regs = BTreeMap::new();
    for (reg, expr) in next_exprs {
        let val = if let Some((sig, rst_val)) = reset_info.get(reg) {
            let s = eval_expr(sig, env)?;
            if is_one(&s) {
                eval_expr(rst_val, env)?
            } else {
                eval_expr(expr, env)?
            }
        } else {
            eval_expr(expr, env)?
        };
        next_regs.insert(reg.to_owned(), val);
    }

    Ok((outputs, next_regs))
}

/// Evaluates a predicate comparison helper for readability (unused helper guard kept lean).
#[allow(dead_code)]
pub(crate) fn pred_name(p: Pred) -> &'static str {
    match p {
        Pred::Eq => "==",
        Pred::Ne => "!=",
        Pred::Ult => "<u",
        Pred::Ule => "<=u",
        Pred::Ugt => ">u",
        Pred::Uge => ">=u",
        Pred::Slt => "<s",
        Pred::Sle => "<=s",
        Pred::Sgt => ">s",
        Pred::Sge => ">=s",
    }
}
