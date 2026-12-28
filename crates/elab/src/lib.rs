// SPDX-License-Identifier: Apache-2.0
//! The elaborator of the Silicon front end: the static values, the evaluator with the budgets
//! and the cost model, the instantiations, and the names. See [the front end
//! design](../../doc/design/2026-10-09-frontend.md), sections 4.4, 4.5, 5, and 7.

mod actual;
mod agg;
mod cover;
mod eval;
mod flatten;
mod hw;
pub mod int;
mod layout;
mod limit;
pub mod names;
mod ops;
mod scan;
mod schema;
mod serial;
mod tags;
mod text;
mod types;
mod unpack;
pub mod value;
pub mod vectors;

pub use eval::Design;
pub use flatten::{Failure, Lowered, check};

use eval::Literal;
use parse::StackError;
use parse::ast::{Expr, Item, Pos};
use resolve::{Resolved, ResolvedExpr};
use std::fmt;
use value::Evaluated;

/// The codes of elaboration that the evaluator can report (design section 6.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    /// A `return` outside of a function.
    S006,
    /// A wrong number of arguments that only elaboration finds.
    S007,
    /// A `mut` actual or a list place that is not a place.
    S008,
    /// A type error.
    S010,
    /// A static position has a value that is not static.
    S011,
    /// A value does not fit its type.
    S012,
    /// A static fault: a division by zero, or a negative shift count.
    S013,
    /// A failed `static_assert`, or `error`.
    S014,
    /// The fuel or the nesting depth is exhausted.
    S015,
    /// A hardware arm changes a binding from before the arm.
    S016,
    /// A resource rule: a bad `:=` target, a read of a child input, or a register or a
    /// clocked child in a combinational module.
    S017,
    /// A binding rule: a resource or a child input without exactly one binding.
    S018,
    /// An identity rule: a constant or an instantiation that depends on itself, or two
    /// identities with one core name.
    S019,
    /// A combinational cycle in the lowered design.
    S020,
    /// A `match` that does not cover its scrutinee, or an arm that no value reaches, or a tag
    /// value that two variants of an enum share.
    S021,
    /// A computed port name that breaks the name rule, or a scalar key with an index.
    S022,
    /// An extern entry of the dependency map that does not fit its extern module.
    S023,
    /// The domain rule: a declaration without a domain, a value that is not a domain, or a
    /// child formal without a domain of the parent (slice 6b).
    S024,
    /// The top module has no attachment (contracts spec, section 8.6). Only the checker reports
    /// the codes `C001` and `C003` to `C008`; `silicon certify` prints them (slice 6a).
    C001,
    /// The top has no actual module: its design reaches an extern, or it has two or more
    /// domains (until phase 16 of slice 6b).
    C002,
    /// A Lean module of the build does not build, or fails the kernel replay.
    C003,
    /// The actual module does not have the values of the checker.
    C004,
    /// The contract is not a `Spec` of the schema of the run.
    C005,
    /// The proof is not a `Cycle` of the contract and the actual machine.
    C006,
    /// The import closure of the contract module breaks the import rule.
    C007,
    /// The proof uses an axiom outside the evidence policy.
    C008,
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Code::S006 => "S006",
            Code::S007 => "S007",
            Code::S008 => "S008",
            Code::S010 => "S010",
            Code::S011 => "S011",
            Code::S012 => "S012",
            Code::S013 => "S013",
            Code::S014 => "S014",
            Code::S015 => "S015",
            Code::S016 => "S016",
            Code::S017 => "S017",
            Code::S018 => "S018",
            Code::S019 => "S019",
            Code::S020 => "S020",
            Code::S021 => "S021",
            Code::S022 => "S022",
            Code::S023 => "S023",
            Code::S024 => "S024",
            Code::C001 => "C001",
            Code::C002 => "C002",
            Code::C003 => "C003",
            Code::C004 => "C004",
            Code::C005 => "C005",
            Code::C006 => "C006",
            Code::C007 => "C007",
            Code::C008 => "C008",
        })
    }
}

/// The first error of an elaboration. Elaboration stops at it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub code: Code,
    pub pos: Pos,
    pub message: String,
}

/// The budgets of design section 5.4 with their normative defaults.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
    /// The cost units that the elaboration can use.
    pub fuel: u64,
    /// The most active calls, constants in progress, and instantiations in progress.
    pub depth: u64,
}

impl Default for Budget {
    fn default() -> Budget {
        Budget {
            fuel: 100_000_000,
            depth: 1000,
        }
    }
}

/// The value of a static expression in the file scope of `file`, and the used fuel, as Lean
/// `Eval.evalExpr` gives them. The expression and the file passed the pre-check.
///
/// The evaluator recurses, so it runs on threads with a stack for the syntax depth. A group
/// of nesting levels runs on each thread.
///
/// # Errors
/// Returns `Abort::Stack` if the machine cannot give a stack, and `Abort::Defect` for a defect
/// of the evaluator.
pub fn eval(
    file: &Resolved,
    expr: &ResolvedExpr,
    budget: Budget,
) -> Result<Result<(Evaluated, u64), Error>, Abort> {
    let scan = parse::on_stack(expr.depth_with(file), || scan::of(file, Some(expr)))
        .map_err(Abort::Stack)?;
    let stack = scan.stack;
    finish(run_on(&stack, || eval::run(file, expr, budget, scan)).map_err(Abort::Stack)?)
}

/// Why an evaluation or an elaboration does not start or does not end: a top selection that is
/// not a module name with literal arguments, a stack that the machine cannot give, or a defect
/// of the evaluator. A defect is a bug of this crate, never an input of the user: the run found
/// that its output can differ from Lean, so it gives no output.
#[derive(Debug)]
pub enum Abort {
    Usage(String),
    Stack(StackError),
    Defect(String),
}

/// What an elaboration made: the records of `diagnostic` in evaluation order, and its outcome.
/// An error keeps the records before it (section 8.2).
pub struct Observed {
    pub records: Vec<String>,
    pub outcome: Result<Design, Error>,
}

/// The elaboration of the top selection `top` in `file`, as Lean `Elab.observe` gives it, with
/// the records of both outcomes. `top` is a module name, then literal arguments in
/// parentheses. Its positions are in its own text, parsed with the syntax depth
/// `syntax_depth`. The file passed the pre-check.
///
/// # Errors
/// Returns `Abort::Usage` for a bad top selection, `Abort::Stack` if the machine cannot give a
/// stack, and `Abort::Defect` for a defect of the evaluator.
pub fn observe(
    file: &Resolved,
    top: &str,
    syntax_depth: usize,
    budget: Budget,
) -> Result<Observed, Abort> {
    observe_with(file, top, syntax_depth, budget, names::sha16)
}

/// The elaboration of the top selection `top` in `file`, as Lean `Elab.elaborate` and the
/// top selection of `silicon-check` give it: the outcome of `observe`.
///
/// # Errors
/// Returns `Abort::Usage` for a bad top selection, `Abort::Stack` if the machine cannot give a
/// stack, and `Abort::Defect` for a defect of the evaluator.
pub fn elaborate(
    file: &Resolved,
    top: &str,
    syntax_depth: usize,
    budget: Budget,
) -> Result<Result<Design, Error>, Abort> {
    observe(file, top, syntax_depth, budget).map(|o| o.outcome)
}

/// `elaborate` with the digest function `digest` of the emitted names.
#[cfg(test)]
fn elaborate_with(
    file: &Resolved,
    top: &str,
    syntax_depth: usize,
    budget: Budget,
    digest: fn(&str) -> String,
) -> Result<Result<Design, Error>, Abort> {
    observe_with(file, top, syntax_depth, budget, digest).map(|o| o.outcome)
}

/// `observe` with the digest function `digest` of the emitted names.
fn observe_with(
    file: &Resolved,
    top: &str,
    syntax_depth: usize,
    budget: Budget,
    digest: fn(&str) -> String,
) -> Result<Observed, Abort> {
    let (pos, item, params, xs) = top_selection(file, top, syntax_depth)?;
    if params != xs.len() {
        return Ok(Observed {
            records: Vec::new(),
            outcome: Err(Error {
                code: Code::S007,
                pos,
                message: format!(
                    "the top takes {params} argument(s), but it has {}",
                    xs.len()
                ),
            }),
        });
    }
    let scan = parse::on_stack(file.depth(), || scan::of(file, None)).map_err(Abort::Stack)?;
    let stack = scan.stack;
    let (records, run) = run_on(&stack, || {
        eval::elaborate(file, budget, scan, digest, pos, item, xs)
    })
    .map_err(Abort::Stack)?;
    let outcome = finish(run)?;
    Ok(Observed { records, outcome })
}

/// Runs `f` on a thread with the stack `stack`. A test then counts into the run that `f`
/// started, also from the thread that calls this and that lowers the result.
fn run_on<T: Send>(
    stack: &parse::NestedStack,
    f: impl FnOnce() -> T + Send,
) -> Result<T, StackError> {
    #[cfg(test)]
    {
        let started = counters::Handoff::new(None);
        let done = stack.run(|| {
            let done = f();
            counters::report(&started);
            done
        })?;
        counters::adopt(&started);
        Ok(done)
    }
    #[cfg(not(test))]
    stack.run(f)
}

/// The result of an evaluation, or the stack error or the defect that stopped it.
fn finish<T>(r: Result<T, eval::Stop>) -> Result<Result<T, Error>, Abort> {
    match r {
        Ok(done) => Ok(Ok(done)),
        Err(eval::Stop::Error(e)) => Ok(Err(e)),
        Err(eval::Stop::Stack(e)) => Err(Abort::Stack(e)),
        Err(eval::Stop::Defect(m)) => Err(Abort::Defect(m)),
    }
}

/// The top selection `top`: the position of the selection, the index of the first module
/// item with its name, its number of parameters, and the literal arguments.
fn top_selection(
    file: &Resolved,
    top: &str,
    depth: usize,
) -> Result<(Pos, usize, usize, Vec<Literal>), Abort> {
    let bad = || {
        Abort::Usage(format!(
            "the top selection `{top}` is not a module name with literal arguments"
        ))
    };
    let parsed = match parse::parse_expr(top, depth, file.command_file()) {
        Ok(Ok(parsed)) => parsed,
        Ok(Err(_)) | Err(parse::DepthError::Range(_)) => return Err(bad()),
        Err(parse::DepthError::Stack(e)) => return Err(Abort::Stack(e)),
    };
    let (pos, m, args): (Pos, &str, &[Expr]) = match parsed.expr() {
        Expr::Call {
            pos, callee, args, ..
        } => match &**callee {
            Expr::Name { name, .. } => (*pos, name, args),
            _ => return Err(bad()),
        },
        Expr::Name { pos, name, .. } => (*pos, name, &[]),
        _ => return Err(bad()),
    };
    let mut xs = Vec::with_capacity(args.len());
    for a in args {
        xs.push(Literal::of(a).ok_or_else(bad)?);
    }
    // The top is a module of the root file, which comes first in the items.
    for (i, item) in file.root_items().iter().enumerate() {
        // An extern module is no top: it has no module body to elaborate.
        if let Item::Module {
            name,
            params,
            ext: None,
            ..
        } = item
            && name.name == m
        {
            return Ok((pos, i, params.len(), xs));
        }
    }
    // A member of a root directory has a stem, and a one-file root has none (F83).
    let root = if file.stem(0).is_some() {
        "the root directory"
    } else {
        "the file"
    };
    Err(Abort::Usage(format!("`{m}` is not a module of {root}")))
}

#[cfg(test)]
mod counters;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod tests_containers;

#[cfg(test)]
mod tests_elab;

#[cfg(test)]
mod tests_enum;

#[cfg(test)]
mod tests_actual;
#[cfg(test)]
mod tests_extern;

#[cfg(test)]
mod tests_fn;

#[cfg(test)]
mod tests_fn_call;

#[cfg(test)]
mod tests_flatten;
#[cfg(test)]
mod tests_flatten_match;

#[cfg(test)]
mod tests_info;

#[cfg(test)]
mod tests_leaves;

#[cfg(test)]
mod tests_match;
#[cfg(test)]
mod tests_memory;

#[cfg(test)]
mod tests_ports;

#[cfg(test)]
mod tests_records;

#[cfg(test)]
mod tests_resources;

#[cfg(test)]
mod tests_strings;

#[cfg(test)]
mod tests_structural;

#[cfg(test)]
mod tests_types;

#[cfg(test)]
mod tests_vectors;

#[cfg(test)]
mod tests_scaling;

#[cfg(test)]
mod tests_tags;

#[cfg(test)]
mod tests_work;

#[cfg(test)]
mod tests_work_enum;

#[cfg(test)]
mod tests_work_handles;

#[cfg(test)]
mod tests_work_families;

#[cfg(test)]
mod tests_work_helpers;

#[cfg(test)]
mod tests_work_keys;

#[cfg(test)]
mod tests_work_match;

#[cfg(test)]
mod tests_work_ports;

#[cfg(test)]
mod tests_work_query;

#[cfg(test)]
mod tests_work_reflect;

#[cfg(test)]
mod tests_work_records;

#[cfg(test)]
mod tests_work_words;

#[cfg(test)]
mod tests_work_types;
