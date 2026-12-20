// SPDX-License-Identifier: Apache-2.0
//! The text of the actual module (contracts spec, section 5.1): the output of
//! `silicon schema --lean`, with the bytes of Lean `Source.Actual`. The text holds the Lean
//! schema of the top (`schema`), the canonical core design as a literal with each position
//! `default`, the proof `checked`, the machine, and the projections of the registers and the
//! memories. `checked` applies `checkK_sound` to a kernel check of `checkK` (#585). A design that
//! reaches an extern has no actual module: it is `C002`.

use crate::schema::lean_list;
use crate::{Code, Design, Error};
use core_ir::Pred;
use core_ir::ast::{BinOp, Design as CDesign, Dir, Expr, Item, Module, Port, Stmt, Ty, UnOp};
use std::collections::{BTreeMap, BTreeSet};

/// The Lean form of a core name: the name in double quotes. A core name needs no escape.
fn str_form(s: &str) -> String {
    format!("\"{s}\"")
}

/// The name of a binary operation in the core text.
fn bin_op(op: BinOp) -> &'static str {
    match op {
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
    }
}

/// The name of a comparison in the core text.
fn pred(p: Pred) -> &'static str {
    match p {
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

/// A step of the walk of `expr`: an expression to print, or a text.
enum Step<'a> {
    Expr(&'a Expr),
    Text(String),
}

/// The Lean form of a core expression, in parentheses, as Lean `Actual.expr`. The walk keeps
/// its own stack, so an expression of any height is safe.
fn expr(root: &Expr) -> String {
    let mut out = String::new();
    let mut stack = vec![Step::Expr(root)];
    while let Some(step) = stack.pop() {
        let e = match step {
            Step::Text(text) => {
                out.push_str(&text);
                continue;
            }
            Step::Expr(e) => e,
        };
        // The operands follow their head, each after a space, and `)` ends the form.
        let (head, operands, tail): (String, Vec<&Expr>, String) = match e {
            Expr::Ref(n) => (
                format!("(.ref default {}", str_form(&n.text)),
                vec![],
                String::new(),
            ),
            Expr::InstOut { inst, port, .. } => (
                format!(
                    "(.port default {} {}",
                    str_form(&inst.text),
                    str_form(&port.text)
                ),
                vec![],
                String::new(),
            ),
            Expr::Const { width, value, .. } => (
                format!("(.const default {} {value}", width.value),
                vec![],
                String::new(),
            ),
            Expr::Unary {
                op: UnOp::Not, arg, ..
            } => ("(.un default .not".to_owned(), vec![&**arg], String::new()),
            Expr::Binary { op, lhs, rhs, .. } => (
                format!("(.bin default .{}", bin_op(*op)),
                vec![&**lhs, &**rhs],
                String::new(),
            ),
            Expr::Icmp {
                pred: p, lhs, rhs, ..
            } => (
                format!("(.icmp default .{}", pred(*p)),
                vec![&**lhs, &**rhs],
                String::new(),
            ),
            Expr::Mux {
                cond, then, els, ..
            } => (
                "(.mux default".to_owned(),
                vec![&**cond, &**then, &**els],
                String::new(),
            ),
            Expr::Extract { arg, lo, width, .. } => (
                "(.extract default".to_owned(),
                vec![&**arg],
                format!(" {lo} {}", width.value),
            ),
            Expr::Replicate { arg, count, .. } => (
                "(.replicate default".to_owned(),
                vec![&**arg],
                format!(" {}", count.value),
            ),
            Expr::Read { mem, addr, .. } => (
                format!("(.read default {}", str_form(&mem.text)),
                vec![&**addr],
                String::new(),
            ),
        };
        out.push_str(&head);
        stack.push(Step::Text(tail + ")"));
        for a in operands.into_iter().rev() {
            stack.push(Step::Expr(a));
            stack.push(Step::Text(" ".to_owned()));
        }
    }
    out
}

/// The Lean form of a core statement, as Lean `Actual.stmt`.
fn stmt(s: &Stmt) -> String {
    match s {
        Stmt::Let {
            name,
            width,
            expr: e,
            ..
        } => format!(
            ".let_ default {} {} {}",
            str_form(&name.text),
            width.value,
            expr(e)
        ),
        Stmt::Reg {
            name,
            width,
            clk,
            reset,
            ..
        } => {
            let reset = match reset {
                Some(r) => format!("(some ⟨.sync, {}, {}⟩)", expr(&r.signal), expr(&r.value)),
                None => "none".to_owned(),
            };
            format!(
                ".reg default {} {} {} {reset}",
                str_form(&name.text),
                width.value,
                str_form(&clk.text)
            )
        }
        Stmt::Next { reg, expr: e, .. } => {
            format!(".next default {} {}", str_form(&reg.text), expr(e))
        }
        Stmt::Mem {
            name,
            width,
            depth,
            clk,
            ..
        } => format!(
            ".mem default {} {} {} {}",
            str_form(&name.text),
            width.value,
            depth.value,
            str_form(&clk.text)
        ),
        Stmt::Write {
            mem,
            port,
            addr,
            data,
            en,
            ..
        } => format!(
            ".write default {} {port} {} {} {}",
            str_form(&mem.text),
            expr(addr),
            expr(data),
            expr(en)
        ),
        Stmt::Inst {
            name,
            module,
            conns,
            ..
        } => {
            let cs: Vec<String> = conns
                .iter()
                .map(|c| format!("({}, {})", str_form(&c.port.text), expr(&c.expr)))
                .collect();
            format!(
                ".inst default {} {} [{}]",
                str_form(&name.text),
                str_form(&module.text),
                cs.join(", ")
            )
        }
        Stmt::Assign { out, expr: e, .. } => {
            format!(".assign default {} {}", str_form(&out.text), expr(e))
        }
    }
}

/// The Lean form of a core port, as Lean `Actual.port`.
fn port(p: &Port) -> String {
    let dir = match p.dir {
        Dir::Input => ".input",
        Dir::Output => ".output",
    };
    let ty = match p.ty {
        Ty::Clock => ".clock".to_owned(),
        Ty::Bits(w) => format!("(.bits {})", w.value),
    };
    format!("⟨default, {dir}, {}, {ty}⟩", str_form(&p.name.text))
}

/// The Lean form of a core module, at the indent 4, as Lean `Actual.module`.
fn module(m: &Module) -> String {
    let ports: Vec<String> = m.ports.iter().map(port).collect();
    let stmts: Vec<String> = m.stmts.iter().map(stmt).collect();
    format!(
        ".module ⟨default, {}, {}, {}⟩",
        str_form(&m.name.text),
        lean_list(6, &ports),
        lean_list(6, &stmts)
    )
}

/// The two lines of the projection of a register or a memory with the name `last` in the
/// instance at the path `path`.
fn projection(path: &[String], last: &str, rest: &str, kind: &str, ty: &str) -> String {
    #[cfg(test)]
    crate::counters::add(crate::counters::Count::Actual, path.len() as u64 + 1);
    let names: Vec<&str> = path.iter().map(String::as_str).chain([last]).collect();
    let parts: Vec<String> = names.iter().map(|p| str_form(p)).collect();
    format!(
        "noncomputable def {kind}.«{}» : machine.State → {ty} :=\n  \
         Silicon.Contract.Actual.{kind} design schema checked [{}] {rest}",
        names.join("."),
        parts.join(", ")
    )
}

/// The modules of the core items `items` by name, as Lean `Actual.modules`. The first module of
/// a name wins.
fn modules(items: &[Item]) -> BTreeMap<&str, &Module> {
    let mut out = BTreeMap::new();
    for i in items {
        if let Item::Module(m) = i {
            out.entry(m.name.text.as_str()).or_insert(m);
        }
    }
    out
}

/// The names of the modules with state, as Lean `Actual.stateful`: a module with a `reg` or a
/// `mem`, or with an instance of a module with state. The walk starts at each module with a
/// `reg` or a `mem` and goes up to each module with an instance of a module that it found. It
/// enters each module once, so its work follows the number of statements.
fn stateful(items: &[Item]) -> BTreeSet<&str> {
    let mut parents: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut todo: Vec<&str> = Vec::new();
    for i in items {
        let Item::Module(m) = i else { continue };
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Actual, m.stmts.len() as u64 + 1);
        let name = m.name.text.as_str();
        for s in &m.stmts {
            match s {
                Stmt::Reg { .. } | Stmt::Mem { .. } => todo.push(name),
                Stmt::Inst { module, .. } => {
                    parents.entry(module.text.as_str()).or_default().push(name);
                }
                _ => {}
            }
        }
    }
    let mut known = BTreeSet::new();
    while let Some(n) = todo.pop() {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Actual, 1);
        if known.insert(n)
            && let Some(ps) = parents.get(n)
        {
            todo.extend(ps);
        }
    }
    known
}

/// The projections of the module `top` and of each module that its instances reach, in the
/// order of the walk of section 5.1, as Lean `Actual.projections`. The walk keeps its own
/// stack of the statements that remain in each module, and `path` holds the name of the
/// instance of each frame below the top. The hierarchy has no cycle, so the depth of the stack
/// is at most the number of modules. The walk enters only an instance of a module with state,
/// and only a projection copies the path, so its work follows the length of its output.
fn projections(items: &[Item], top: &Module) -> Vec<String> {
    let st = stateful(items);
    let mods = modules(items);
    let mut out = Vec::new();
    let mut path: Vec<String> = Vec::new();
    let mut stack: Vec<std::slice::Iter<'_, Stmt>> = vec![top.stmts.iter()];
    while let Some(rest) = stack.last_mut() {
        let Some(s) = rest.next() else {
            stack.pop();
            path.pop();
            continue;
        };
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Actual, 1);
        match s {
            Stmt::Reg { name, width, .. } => out.push(projection(
                &path,
                &name.text,
                &width.value.to_string(),
                "reg",
                &format!("BitVec {}", width.value),
            )),
            Stmt::Mem {
                name, width, depth, ..
            } => out.push(projection(
                &path,
                &name.text,
                &format!("{} {}", width.value, depth.value),
                "mem",
                &format!("Fin {} → BitVec {}", depth.value, width.value),
            )),
            Stmt::Inst {
                name, module: m, ..
            } => {
                let child = m.text.as_str();
                if st.contains(child)
                    && let Some(c) = mods.get(child)
                {
                    path.push(name.text.clone());
                    stack.push(c.stmts.iter());
                }
            }
            _ => {}
        }
    }
    out
}

/// The message of `C002`: the top `m` reaches the extern `x` (contracts spec, section 8.6).
fn no_model_text(m: &str, x: &str) -> String {
    format!(
        "the design of `{m}` reaches the extern `{x}`, which has no model; certify a module \
         without an extern"
    )
}

/// The `C002` text "Top with more domains": the top `m` has `n` domains (contracts spec, section
/// 8.6).
fn domains_text(m: &str, n: usize) -> String {
    format!(
        "the module `{m}` has {n} domains, and a contract on more domains comes in a later phase \
         (#602); certify a module with one domain or none"
    )
}

impl Design {
    /// The `C002` error of a top with two or more domains, as Lean `Actual.moreDomains` (front-end
    /// spec, section 12.7). Until phase 16 of section 14.6, such a top has no actual machine. The
    /// error is at the `conforms` of the top, or at its `module` keyword without an attachment.
    pub(crate) fn more_domains(&self) -> Option<Error> {
        let top = self.insts.get(self.top)?;
        let n = top.body.domains.len();
        (n >= 2).then(|| Error {
            code: Code::C002,
            pos: top.attach.as_ref().map_or(top.pos, |(p, _)| *p),
            message: domains_text(&top.id.module, n),
        })
    }

    /// The text of the actual module of the top (contracts spec, section 5.1), with its final
    /// LF, as Lean `Actual.text`. `core` is the canonical core design of the lowering. A design
    /// that reaches an extern is `C002` at the `conforms` of the top, or at its `module` keyword
    /// without an attachment. `None` when the top is not a done instantiation.
    #[must_use]
    pub fn actual(&self, core: &CDesign) -> Option<Result<String, Error>> {
        let top = self.insts.get(self.top)?;
        if let Some(e) = self.more_domains() {
            return Some(Err(e));
        }
        let schema = self.lean_schema()?;
        let extern_name = core.items.iter().find_map(|i| match i {
            Item::Extern(e) => Some(e.name.text.as_str()),
            Item::Module(_) => None,
        });
        if let Some(x) = extern_name {
            let pos = top.attach.as_ref().map_or(top.pos, |(p, _)| *p);
            return Some(Err(Error {
                code: Code::C002,
                pos,
                message: no_model_text(&top.id.module, x),
            }));
        }
        let mods: Vec<&Module> = core
            .items
            .iter()
            .filter_map(|i| match i {
                Item::Module(m) => Some(m),
                Item::Extern(_) => None,
            })
            .collect();
        let name = crate::names::encode(&top.iface.name);
        let parts = mods
            .iter()
            .find(|m| m.name.text == core.top.text)
            .map(|m| projections(&core.items, m))
            .unwrap_or_default();
        let forms: Vec<String> = mods.iter().map(|m| module(m)).collect();
        let mut sections = vec![
            "import Silicon.Contract.Actual.Proof.Kernel".to_owned(),
            format!("namespace SiliconActual.«{name}»"),
            format!("def schema : Silicon.Contract.Schema :=\n{schema}"),
            format!(
                "def design : Silicon.Core.Design :=\n  ⟨{}, {}, default⟩",
                str_form(&core.top.text),
                lean_list(4, &forms)
            ),
            "theorem checked : Silicon.Contract.Actual.accepts design schema = true :=\n  \
             Silicon.Contract.Actual.checkK_sound (by decide +kernel)"
                .to_owned(),
            "noncomputable def machine : Silicon.Contract.Machine schema :=\n  \
             Silicon.Contract.Actual.machine design schema checked"
                .to_owned(),
        ];
        sections.extend(parts);
        sections.push(format!("end SiliconActual.«{name}»"));
        Some(Ok(sections.join("\n\n") + "\n"))
    }
}
