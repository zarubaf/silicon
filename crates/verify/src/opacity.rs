// SPDX-License-Identifier: Apache-2.0
//! Strict opacity validation and opaque module unit extraction.
//!
//! Ensures `requires` reads only input ports (including resets) and `ensures`
//! reads only input/output ports, plus pure local `let` definitions whose
//! transitive dependencies stay within those allowed ports. Parent views
//! (`ChildContractView`) omit all child RTL, registers, and invariants.

use std::collections::{BTreeMap, BTreeSet};

use core_ir::ast::{Conn, Design, Dir, Expr, Item, Module, Port, Stmt};
use core_ir::diag::Span;
use elab::LoweredContract;
use parse::ast::ContractKind;

use crate::diag::VerifyDiagnostic;
use crate::engine::{ObligationId, ObligationKind};
use crate::hash::{InterfaceHash, ProofKey, compute_interface_hash, compute_proof_key};

/// A validated contract clause attached to a module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractClause {
    pub id: ObligationId,
    pub module: String,
    pub kind: ContractKind,
    pub pos: SpanPos,
    pub lets: Vec<Stmt>,
    pub expr: Expr,
}

/// Alias matching `parse::ast::Pos` for concise signatures.
pub type SpanPos = parse::ast::Pos;

/// The opaque interface view of a child module exposed to its parents.
///
/// Intentionally holds NO `stmts`, NO `regs`, and NO `invariants`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChildContractView {
    pub module_name: String,
    pub ports: Vec<Port>,
    pub deps: Vec<(String, Vec<String>)>,
    pub requires: Vec<ContractClause>,
    pub ensures: Vec<ContractClause>,
    pub interface_hash: InterfaceHash,
}

/// An instantiated child module bound to its opaque contract view.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpaqueChildInstance {
    pub inst_name: String,
    pub module_name: String,
    pub conns: Vec<Conn>,
    pub view: ChildContractView,
}

/// A self-contained, topologically ordered verification unit for one module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpaqueModuleUnit {
    pub module: Module,
    pub requires: Vec<ContractClause>,
    pub ensures: Vec<ContractClause>,
    pub invariants: Vec<ContractClause>,
    pub children: Vec<OpaqueChildInstance>,
    pub interface_hash: InterfaceHash,
    pub proof_key: ProofKey,
}

/// Extracts topologically sorted (leaves-first) opaque verification units and validates
/// strict contract opacity for every `requires`, `ensures`, and `invariant` clause.
///
/// # Errors
/// Returns `VerifyDiagnostic` entries on opacity violations (`V002`) or hierarchy cycles (`V003`).
pub fn extract_units(
    design: &Design,
    contracts: &[LoweredContract],
    toolchain: &str,
) -> Result<Vec<OpaqueModuleUnit>, Vec<VerifyDiagnostic>> {
    type PortDeps = Vec<(String, Vec<String>)>;
    type ExternInfo = (Vec<Port>, PortDeps);
    let mut modules: BTreeMap<String, &Module> = BTreeMap::new();
    let mut extern_info: BTreeMap<String, ExternInfo> = BTreeMap::new();
    for item in &design.items {
        match item {
            Item::Module(m) => {
                modules.insert(m.name.text.clone(), m);
            }
            Item::Extern(e) => {
                let mut deps: Vec<(String, Vec<String>)> = e
                    .deps
                    .iter()
                    .map(|d| {
                        let mut ins: Vec<String> = d.ins.iter().map(|i| i.text.clone()).collect();
                        ins.sort();
                        ins.dedup();
                        (d.out.text.clone(), ins)
                    })
                    .collect();
                deps.sort_by(|a, b| a.0.cmp(&b.0));
                extern_info.insert(e.name.text.clone(), (e.ports.clone(), deps));
            }
        }
    }

    let order = topo_sort(&modules)?;

    let mut by_module: BTreeMap<&str, Vec<&LoweredContract>> = BTreeMap::new();
    for c in contracts {
        by_module.entry(c.module.as_str()).or_default().push(c);
    }

    let mut views: BTreeMap<String, ChildContractView> = BTreeMap::new();
    let mut diagnostics = Vec::new();
    for (ext_name, (ports, deps)) in &extern_info {
        let ext_contracts = by_module
            .get(ext_name.as_str())
            .map_or(&[][..], Vec::as_slice);
        let view = extract_extern_view(ext_name, ports, deps, ext_contracts, &mut diagnostics);
        views.insert(ext_name.clone(), view);
    }

    let mut units = Vec::with_capacity(order.len());

    for name in order {
        let Some(&module) = modules.get(&name) else {
            continue;
        };
        let mod_contracts = by_module.get(name.as_str()).map_or(&[][..], Vec::as_slice);
        let unit = extract_module_unit(module, mod_contracts, &views, toolchain, &mut diagnostics);
        let deps = compute_module_deps(&unit.module, &unit.children);
        views.insert(
            name.clone(),
            ChildContractView {
                module_name: name,
                ports: unit.module.ports.clone(),
                deps,
                requires: unit.requires.clone(),
                ensures: unit.ensures.clone(),
                interface_hash: unit.interface_hash.clone(),
            },
        );
        units.push(unit);
    }

    if diagnostics.is_empty() {
        Ok(units)
    } else {
        Err(diagnostics)
    }
}

fn extract_extern_view(
    ext_name: &str,
    ports: &[Port],
    deps: &[(String, Vec<String>)],
    ext_contracts: &[&LoweredContract],
    diagnostics: &mut Vec<VerifyDiagnostic>,
) -> ChildContractView {
    let synthetic = Module {
        name: core_ir::ast::Name {
            text: ext_name.to_owned(),
            span: Span::default(),
        },
        ports: ports.to_vec(),
        stmts: Vec::new(),
        span: Span::default(),
    };
    let scope = ModuleScope::from_module(&synthetic);
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    for lc in ext_contracts {
        match lc.kind {
            ContractKind::Requires => {
                let obl_kind = ObligationKind::ChildRequires {
                    inst: String::new(),
                    child: ext_name.to_owned(),
                };
                match validate_clause(&synthetic, &scope, lc, obl_kind, requires.len()) {
                    Ok(clause) => requires.push(clause),
                    Err(mut errs) => diagnostics.append(&mut errs),
                }
            }
            ContractKind::Ensures => {
                match validate_clause(
                    &synthetic,
                    &scope,
                    lc,
                    ObligationKind::Ensures,
                    ensures.len(),
                ) {
                    Ok(clause) => ensures.push(clause),
                    Err(mut errs) => diagnostics.append(&mut errs),
                }
            }
            ContractKind::Invariant => diagnostics.push(VerifyDiagnostic {
                code: "V002",
                pos: lc.pos,
                file: None,
                message: format!("extern module `{ext_name}` cannot declare an `invariant` clause"),
                clause: Some("invariant".to_owned()),
                counterexample: None,
                hint: Some("declare only `requires` and `ensures` on an extern module".to_owned()),
            }),
        }
    }
    let interface_hash = compute_interface_hash(&synthetic, &requires, &ensures);
    ChildContractView {
        module_name: ext_name.to_owned(),
        ports: ports.to_vec(),
        deps: deps.to_vec(),
        requires,
        ensures,
        interface_hash,
    }
}

fn extract_module_unit(
    module: &Module,
    mod_contracts: &[&LoweredContract],
    views: &BTreeMap<String, ChildContractView>,
    toolchain: &str,
    diagnostics: &mut Vec<VerifyDiagnostic>,
) -> OpaqueModuleUnit {
    let name = &module.name.text;
    let scope = ModuleScope::from_module(module);
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut invariants = Vec::new();

    for lc in mod_contracts {
        let (kind_idx, obl_kind) = match lc.kind {
            ContractKind::Requires => (
                requires.len(),
                ObligationKind::ChildRequires {
                    inst: String::new(),
                    child: name.clone(),
                },
            ),
            ContractKind::Ensures => (ensures.len(), ObligationKind::Ensures),
            ContractKind::Invariant => (invariants.len(), ObligationKind::InvariantPreserve),
        };
        match validate_clause(module, &scope, lc, obl_kind, kind_idx) {
            Ok(clause) => match lc.kind {
                ContractKind::Requires => requires.push(clause),
                ContractKind::Ensures => ensures.push(clause),
                ContractKind::Invariant => invariants.push(clause),
            },
            Err(mut errs) => diagnostics.append(&mut errs),
        }
    }

    let mut children = Vec::new();
    for stmt in &module.stmts {
        if let Stmt::Inst {
            name: inst_name,
            module: child_mod,
            conns,
            ..
        } = stmt
        {
            if let Some(view) = views.get(&child_mod.text) {
                children.push(OpaqueChildInstance {
                    inst_name: inst_name.text.clone(),
                    module_name: child_mod.text.clone(),
                    conns: conns.clone(),
                    view: view.clone(),
                });
            } else {
                diagnostics.push(VerifyDiagnostic {
                    code: "V003",
                    pos: SpanPos {
                        file: inst_name.span.file as usize,
                        line: inst_name.span.line.max(1) as usize,
                        col: inst_name.span.col.max(1) as usize,
                    },
                    file: None,
                    message: format!(
                        "module `{name}` instantiates unknown module `{}`",
                        child_mod.text
                    ),
                    clause: None,
                    counterexample: None,
                    hint: None,
                });
            }
        }
    }

    let interface_hash = compute_interface_hash(module, &requires, &ensures);
    let proof_key = compute_proof_key(
        &interface_hash,
        module,
        &invariants,
        &children,
        toolchain,
        None,
    );

    OpaqueModuleUnit {
        module: module.clone(),
        requires,
        ensures,
        invariants,
        children,
        interface_hash,
        proof_key,
    }
}

struct ModuleScope<'m> {
    inputs: BTreeSet<&'m str>,
    outputs: BTreeSet<&'m str>,
    regs: BTreeSet<&'m str>,
    mems: BTreeSet<&'m str>,
    lets: BTreeMap<&'m str, &'m Stmt>,
}

impl<'m> ModuleScope<'m> {
    fn from_module(module: &'m Module) -> Self {
        let mut inputs = BTreeSet::new();
        let mut outputs = BTreeSet::new();
        for p in &module.ports {
            match p.dir {
                Dir::Input => {
                    inputs.insert(p.name.text.as_str());
                }
                Dir::Output => {
                    outputs.insert(p.name.text.as_str());
                }
            }
        }
        let mut regs = BTreeSet::new();
        let mut mems = BTreeSet::new();
        let mut lets = BTreeMap::new();
        for s in &module.stmts {
            match s {
                Stmt::Reg { name, .. } => {
                    regs.insert(name.text.as_str());
                }
                Stmt::Mem { name, .. } => {
                    mems.insert(name.text.as_str());
                }
                Stmt::Let { name, .. } => {
                    lets.insert(name.text.as_str(), s);
                }
                _ => {}
            }
        }
        Self {
            inputs,
            outputs,
            regs,
            mems,
            lets,
        }
    }
}

struct OpacityCtx<'a, 'm> {
    module: &'m Module,
    scope: &'a ModuleScope<'m>,
    kind: ContractKind,
    pos: SpanPos,
    local_lets: BTreeSet<String>,
    inlined_order: Vec<String>,
    inlined_seen: BTreeSet<String>,
    visiting_lets: BTreeSet<String>,
    errors: Vec<VerifyDiagnostic>,
}

impl OpacityCtx<'_, '_> {
    fn label(&self) -> &'static str {
        match self.kind {
            ContractKind::Requires => "requires",
            ContractKind::Ensures => "ensures",
            ContractKind::Invariant => "invariant",
        }
    }

    fn reject(&mut self, span: Span, message: String, hint: Option<String>) {
        let pos = if span.line > 0 {
            SpanPos {
                file: self.pos.file,
                line: span.line as usize,
                col: span.col.max(1) as usize,
            }
        } else {
            self.pos
        };
        self.errors.push(VerifyDiagnostic {
            code: "V002",
            pos,
            file: None,
            message,
            clause: Some(self.label().to_owned()),
            counterexample: None,
            hint,
        });
    }

    fn check_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Ref(n) => self.check_ref(&n.text, n.span),
            Expr::InstOut {
                inst, port, span, ..
            } => {
                self.reject(
                    *span,
                    format!(
                        "`{}` in module `{}` references child instance output `{}.{}`; contracts must remain opaque to child internals",
                        self.label(),
                        self.module.name.text,
                        inst.text,
                        port.text
                    ),
                    Some("reference only module ports (or registers in `invariant`)".to_owned()),
                );
            }
            Expr::Read { mem, span, .. } => {
                self.reject(
                    *span,
                    format!(
                        "`{}` in module `{}` references memory `{}`; contracts cannot read internal memories directly",
                        self.label(),
                        self.module.name.text,
                        mem.text
                    ),
                    Some("expose the relevant value on a port or register".to_owned()),
                );
            }
            Expr::Const { .. } => {}
            Expr::Unary { arg, .. } | Expr::Extract { arg, .. } | Expr::Replicate { arg, .. } => {
                self.check_expr(arg);
            }
            Expr::Binary { lhs, rhs, .. } | Expr::Icmp { lhs, rhs, .. } => {
                self.check_expr(lhs);
                self.check_expr(rhs);
            }
            Expr::Mux {
                cond, then, els, ..
            } => {
                self.check_expr(cond);
                self.check_expr(then);
                self.check_expr(els);
            }
        }
    }

    fn check_ref(&mut self, name: &str, span: Span) {
        if self.local_lets.contains(name) || self.inlined_seen.contains(name) {
            return;
        }
        if self.scope.inputs.contains(name) {
            return;
        }
        if self.scope.outputs.contains(name) {
            if self.kind == ContractKind::Requires {
                self.reject(
                    span,
                    format!(
                        "`requires` in module `{}` references output port `{name}`",
                        self.module.name.text
                    ),
                    Some("`requires` may only reference input ports (including resets)".to_owned()),
                );
            }
            return;
        }
        if self.scope.regs.contains(name) {
            if matches!(self.kind, ContractKind::Requires | ContractKind::Ensures) {
                self.reject(
                    span,
                    format!(
                        "`{}` in module `{}` references internal register `{name}`",
                        self.label(),
                        self.module.name.text
                    ),
                    Some("use `invariant` for register properties, or expose the value via an output port".to_owned()),
                );
            }
            return;
        }
        if self.scope.mems.contains(name) {
            self.reject(
                span,
                format!(
                    "`{}` in module `{}` references internal memory `{name}`",
                    self.label(),
                    self.module.name.text
                ),
                Some("contracts cannot reference internal memories".to_owned()),
            );
            return;
        }
        if let Some(&stmt) = self.scope.lets.get(name) {
            if self.visiting_lets.contains(name) {
                self.reject(
                    span,
                    format!(
                        "cyclic `let` reference `{name}` in `{}` of module `{}`",
                        self.label(),
                        self.module.name.text
                    ),
                    None,
                );
                return;
            }
            self.visiting_lets.insert(name.to_owned());
            if let Stmt::Let { expr, .. } = stmt {
                self.check_expr(expr);
            }
            self.visiting_lets.remove(name);
            if self.inlined_seen.insert(name.to_owned()) {
                self.inlined_order.push(name.to_owned());
            }
            return;
        }
        self.reject(
            span,
            format!(
                "`{}` in module `{}` references non-interface signal `{name}`",
                self.label(),
                self.module.name.text
            ),
            Some("reference only allowed ports or local `let` bindings".to_owned()),
        );
    }
}

fn validate_clause(
    module: &Module,
    scope: &ModuleScope<'_>,
    lc: &LoweredContract,
    kind: ObligationKind,
    index: usize,
) -> Result<ContractClause, Vec<VerifyDiagnostic>> {
    let mut ctx = OpacityCtx {
        module,
        scope,
        kind: lc.kind,
        pos: lc.pos,
        local_lets: BTreeSet::new(),
        inlined_order: Vec::new(),
        inlined_seen: BTreeSet::new(),
        visiting_lets: BTreeSet::new(),
        errors: Vec::new(),
    };
    for s in &lc.lets {
        if let Stmt::Let { name, expr, .. } = s {
            ctx.check_expr(expr);
            ctx.local_lets.insert(name.text.clone());
        }
    }
    ctx.check_expr(&lc.expr);

    if !ctx.errors.is_empty() {
        return Err(ctx.errors);
    }

    let mut lets = Vec::with_capacity(ctx.inlined_order.len() + lc.lets.len());
    for name in &ctx.inlined_order {
        if let Some(&stmt) = scope.lets.get(name.as_str()) {
            lets.push(stmt.clone());
        }
    }
    lets.extend(lc.lets.iter().cloned());

    Ok(ContractClause {
        id: ObligationId {
            module: module.name.text.clone(),
            kind,
            index,
        },
        module: module.name.text.clone(),
        kind: lc.kind,
        pos: lc.pos,
        lets,
        expr: lc.expr.clone(),
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Color {
    Visiting,
    Done,
}

fn topo_sort(modules: &BTreeMap<String, &Module>) -> Result<Vec<String>, Vec<VerifyDiagnostic>> {
    let mut color: BTreeMap<String, Color> = BTreeMap::new();
    let mut order = Vec::with_capacity(modules.len());
    for name in modules.keys() {
        if !color.contains_key(name) {
            visit(name, modules, &mut color, &mut order)?;
        }
    }
    Ok(order)
}

fn visit(
    name: &str,
    modules: &BTreeMap<String, &Module>,
    color: &mut BTreeMap<String, Color>,
    order: &mut Vec<String>,
) -> Result<(), Vec<VerifyDiagnostic>> {
    if let Some(&c) = color.get(name) {
        return match c {
            Color::Done => Ok(()),
            Color::Visiting => Err(vec![VerifyDiagnostic {
                code: "V003",
                pos: SpanPos::root(1, 1),
                file: None,
                message: format!("cyclic module instantiation involving `{name}`"),
                clause: None,
                counterexample: None,
                hint: None,
            }]),
        };
    }
    color.insert(name.to_owned(), Color::Visiting);
    if let Some(&m) = modules.get(name) {
        for stmt in &m.stmts {
            if let Stmt::Inst { module: child, .. } = stmt
                && modules.contains_key(&child.text)
            {
                visit(&child.text, modules, color, order)?;
            }
        }
    }
    color.insert(name.to_owned(), Color::Done);
    order.push(name.to_owned());
    Ok(())
}

fn compute_module_deps(
    module: &Module,
    children: &[OpaqueChildInstance],
) -> Vec<(String, Vec<String>)> {
    let inputs: BTreeSet<&str> = module
        .ports
        .iter()
        .filter(|p| p.dir == Dir::Input && !matches!(p.ty, core_ir::ast::Ty::Clock))
        .map(|p| p.name.text.as_str())
        .collect();
    let mut defs: BTreeMap<&str, &Expr> = BTreeMap::new();
    for stmt in &module.stmts {
        match stmt {
            Stmt::Let { name, expr, .. } => {
                defs.insert(name.text.as_str(), expr);
            }
            Stmt::Assign { out, expr, .. } => {
                defs.insert(out.text.as_str(), expr);
            }
            _ => {}
        }
    }
    let child_by_inst: BTreeMap<&str, &OpaqueChildInstance> =
        children.iter().map(|c| (c.inst_name.as_str(), c)).collect();

    let mut out_deps = Vec::new();
    for port in &module.ports {
        if port.dir != Dir::Output || matches!(port.ty, core_ir::ast::Ty::Clock) {
            continue;
        }
        let mut reachable = BTreeSet::new();
        let mut seen_nodes = BTreeSet::new();
        let mut seen_inst_ports = BTreeSet::new();
        collect_comb_inputs(
            port.name.text.as_str(),
            &inputs,
            &defs,
            &child_by_inst,
            &mut seen_nodes,
            &mut seen_inst_ports,
            &mut reachable,
        );
        if !reachable.is_empty() {
            out_deps.push((
                port.name.text.clone(),
                reachable.into_iter().map(str::to_owned).collect(),
            ));
        }
    }
    out_deps.sort_by(|a, b| a.0.cmp(&b.0));
    out_deps
}

fn collect_comb_inputs<'a>(
    node: &'a str,
    inputs: &BTreeSet<&'a str>,
    defs: &BTreeMap<&'a str, &'a Expr>,
    child_by_inst: &BTreeMap<&'a str, &'a OpaqueChildInstance>,
    seen_nodes: &mut BTreeSet<&'a str>,
    seen_inst_ports: &mut BTreeSet<(&'a str, &'a str)>,
    reachable: &mut BTreeSet<&'a str>,
) {
    if inputs.contains(node) {
        reachable.insert(node);
        return;
    }
    if !seen_nodes.insert(node) {
        return;
    }
    if let Some(&expr) = defs.get(node) {
        collect_comb_inputs_expr(
            expr,
            inputs,
            defs,
            child_by_inst,
            seen_nodes,
            seen_inst_ports,
            reachable,
        );
    }
}

fn collect_comb_inputs_expr<'a>(
    expr: &'a Expr,
    inputs: &BTreeSet<&'a str>,
    defs: &BTreeMap<&'a str, &'a Expr>,
    child_by_inst: &BTreeMap<&'a str, &'a OpaqueChildInstance>,
    seen_nodes: &mut BTreeSet<&'a str>,
    seen_inst_ports: &mut BTreeSet<(&'a str, &'a str)>,
    reachable: &mut BTreeSet<&'a str>,
) {
    match expr {
        Expr::Ref(n) => collect_comb_inputs(
            n.text.as_str(),
            inputs,
            defs,
            child_by_inst,
            seen_nodes,
            seen_inst_ports,
            reachable,
        ),
        Expr::InstOut { inst, port, .. } => {
            if !seen_inst_ports.insert((inst.text.as_str(), port.text.as_str())) {
                return;
            }
            if let Some(&child) = child_by_inst.get(inst.text.as_str())
                && let Some((_, dep_ins)) =
                    child.view.deps.iter().find(|(out, _)| out == &port.text)
            {
                for inp_name in dep_ins {
                    if let Some(conn) = child.conns.iter().find(|c| &c.port.text == inp_name) {
                        collect_comb_inputs_expr(
                            &conn.expr,
                            inputs,
                            defs,
                            child_by_inst,
                            seen_nodes,
                            seen_inst_ports,
                            reachable,
                        );
                    }
                }
            }
        }
        Expr::Unary { arg, .. }
        | Expr::Extract { arg, .. }
        | Expr::Replicate { arg, .. }
        | Expr::Read { addr: arg, .. } => collect_comb_inputs_expr(
            arg,
            inputs,
            defs,
            child_by_inst,
            seen_nodes,
            seen_inst_ports,
            reachable,
        ),
        Expr::Binary { lhs, rhs, .. } | Expr::Icmp { lhs, rhs, .. } => {
            collect_comb_inputs_expr(
                lhs,
                inputs,
                defs,
                child_by_inst,
                seen_nodes,
                seen_inst_ports,
                reachable,
            );
            collect_comb_inputs_expr(
                rhs,
                inputs,
                defs,
                child_by_inst,
                seen_nodes,
                seen_inst_ports,
                reachable,
            );
        }
        Expr::Mux {
            cond, then, els, ..
        } => {
            collect_comb_inputs_expr(
                cond,
                inputs,
                defs,
                child_by_inst,
                seen_nodes,
                seen_inst_ports,
                reachable,
            );
            collect_comb_inputs_expr(
                then,
                inputs,
                defs,
                child_by_inst,
                seen_nodes,
                seen_inst_ports,
                reachable,
            );
            collect_comb_inputs_expr(
                els,
                inputs,
                defs,
                child_by_inst,
                seen_nodes,
                seen_inst_ports,
                reachable,
            );
        }
        Expr::Const { .. } => {}
    }
}
