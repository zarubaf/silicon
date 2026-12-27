// SPDX-License-Identifier: Apache-2.0
//! The design, the module, and the statements of the lift, and the map from
//! core vectors to source vectors.

use super::expr::Env;
use super::memory;
use super::shape::{self, Group, Home, Shape};
use core_ir::ast::{Conn, Design, Dir, Expr, Item, Module, Port, Reset, Stmt, Ty};
use core_ir::r#gen::RESET;
use core_ir::interp;
use std::collections::{HashMap, HashSet};
use std::fmt;
use syntax::SyntaxKind;

/// A core form that the lift cannot write as source, so the design is no
/// input of the lift mode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unsupported {
    Extern(String),
    Memory(String),
    /// A register without the module reset or with a value that is not a
    /// constant, a clocked module without the input `rst`, or a connection
    /// of the reset that is not `rst`.
    Reset(String),
    /// A name with a `$` or a keyword, or a name that nothing declares.
    Name(String),
    /// A module with more clocks that does more than connect its ports to
    /// instances of one clock each, or a port of it that no instance has.
    Clocks(String),
}

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Unsupported::Extern(n) => write!(f, "the design has an extern {n}"),
            Unsupported::Memory(n) => write!(f, "the design has a memory {n}"),
            Unsupported::Reset(n) => write!(f, "{n} has a reset that source cannot express"),
            Unsupported::Name(n) => write!(f, "the name {n} is not a source name"),
            Unsupported::Clocks(n) => write!(f, "{n} has more clocks and no one domain"),
        }
    }
}

impl std::error::Error for Unsupported {}

/// A lifted design: its source text and the map from core vectors to source
/// vectors.
pub struct Lifted {
    pub text: String,
    /// The memories of the design.
    pub memories: usize,
    /// The aggregate ports of the design.
    pub aggregates: usize,
    /// The aggregate registers of the design.
    pub aggregate_regs: usize,
    /// The aggregate wires of the design.
    pub aggregate_wires: usize,
    /// The domains of the top module.
    pub domains: usize,
    top: Layout,
}

impl Lifted {
    /// The `in=` line of a source run for the core inputs `inputs` of the
    /// top module: the reset first, then one entry for each leaf in the
    /// port layout. No LF.
    ///
    /// # Errors
    /// Returns [`VectorLen`] if `inputs` has not one value for each data
    /// input of the top module.
    pub fn vector_in(&self, inputs: &interp::Inputs) -> Result<String, VectorLen> {
        self.top.vector_in(inputs)
    }

    /// The `out=` line for the core outputs `outputs` of the top module,
    /// with one entry for each leaf in the port layout. No LF.
    ///
    /// # Errors
    /// Returns [`VectorLen`] if `outputs` has not one value for each output
    /// of the top module.
    pub fn vector_out(&self, outputs: &interp::Outputs) -> Result<String, VectorLen> {
        self.top.vector_out(outputs)
    }

    /// The event field of a source line for the core event `event`, with
    /// the space before it. A top with one domain or none gets no field,
    /// so its line is right only for the full event.
    #[must_use]
    pub fn event_field(&self, event: &interp::Event) -> String {
        let domains = &self.top.domains;
        if domains.len() < 2 {
            return String::new();
        }
        let edges = domains.iter().zip(event.edges()).filter(|(_, edge)| **edge);
        super::event_field(edges.map(|(d, _)| d))
    }
}

/// A vector with another number of values than the top module has ports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VectorLen {
    pub expected: usize,
    pub found: usize,
}

impl fmt::Display for VectorLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "the top module has {} ports in this direction, the vector has {}",
            self.expected, self.found
        )
    }
}

impl std::error::Error for VectorLen {}

/// The ports of the top module in vector order, and their groups.
struct Layout {
    shape: Shape,
    /// The source name of each domain.
    domains: Vec<String>,
    /// The data inputs. The reset of a domain has the index of its domain.
    inputs: Vec<(String, Option<usize>)>,
    outputs: Vec<String>,
}

impl Layout {
    fn of(top: &Module, shape: Shape) -> Self {
        let domains = domains(top);
        let data = |dir| {
            top.ports
                .iter()
                .filter(move |p| p.dir == dir && width(p).is_some())
        };
        Layout {
            shape,
            inputs: data(Dir::Input)
                .map(|p| {
                    let name = p.name.text.clone();
                    let reset = domains.iter().position(|(_, r)| *r == name);
                    (name, reset)
                })
                .collect(),
            domains: domains.iter().map(|(d, _)| (*d).to_owned()).collect(),
            outputs: data(Dir::Output).map(|p| p.name.text.clone()).collect(),
        }
    }

    fn vector_in(&self, inputs: &interp::Inputs) -> Result<String, VectorLen> {
        let values = checked(self.inputs.len(), inputs.values())?;
        let mut resets = Vec::new();
        let mut others = Vec::new();
        for ((name, reset), value) in self.inputs.iter().zip(values) {
            match reset.and_then(|k| self.domains.get(k)) {
                Some(d) => resets.push((d.as_str(), value.to_biguint().bits() != 0)),
                None => others.push((name.as_str(), value.to_biguint().to_string())),
            }
        }
        Ok(super::in_line(&resets, self.shape.layout(others)))
    }

    fn vector_out(&self, outputs: &interp::Outputs) -> Result<String, VectorLen> {
        let values = checked(self.outputs.len(), outputs.values())?;
        let pairs = self
            .outputs
            .iter()
            .zip(values)
            .map(|(name, value)| (name.as_str(), value.to_biguint().to_string()));
        let entries: Vec<String> = self
            .shape
            .layout(pairs)
            .into_iter()
            .map(|(n, v)| format!("{n} {v}"))
            .collect();
        Ok(format!("out=({})", entries.join(" ")))
    }
}

fn checked<T>(expected: usize, values: &[T]) -> Result<&[T], VectorLen> {
    if values.len() == expected {
        Ok(values)
    } else {
        Err(VectorLen {
            expected,
            found: values.len(),
        })
    }
}

/// Renders the design as source text: the struct items of the record ports,
/// then one source module per core module, in item order. The numbers of
/// `tape` choose which adjacent ports of a module become one tuple, array,
/// or record port. An empty tape or zeros give scalar ports only. The number
/// after the groups chooses the spelling of an `extract` and a `concat`: an odd
/// number gives the bit range `x[hi:lo]` and `a ## b`, else the lift writes a
/// `resize` and a shift with an `or`.
/// The third number after the groups, when it is odd, binds each leaf of a
/// group with a part binding (ADR 0052), else the group has one `:=`.
/// The fourth number after the groups spells a record value (`Shape::literals`).
///
/// # Errors
/// Returns the first core form that source cannot express.
pub fn lift(design: &Design, tape: &[u32]) -> Result<Lifted, Unsupported> {
    let mut numbers = tape.iter().copied();
    let mut ids = 0;
    let modules = modules_of(design)?;
    let mut shapes = HashMap::new();
    for item in &design.items {
        if let Item::Module(m) = item {
            let domains = domains(m);
            let ports: Vec<_> = m
                .ports
                .iter()
                .filter(|p| !is_reset(&domains, &p.name.text))
                .filter_map(|p| Some((p.name.text.clone(), Home::Port(p.dir), width(p)?)))
                .collect();
            // A group of ports stays in one domain.
            let tags = tags(m, &modules).unwrap_or_default();
            let mut shape = Shape::default();
            for run in ports.chunk_by(|a, b| tags.get(a.0.as_str()) == tags.get(b.0.as_str())) {
                let groups = shape::draw(run, &mut numbers, &mut ids).groups;
                shape.groups.extend(groups);
            }
            let state = state_names(m, &modules);
            shape
                .groups
                .extend(shape::draw(&state, &mut numbers, &mut ids).groups);
            shapes.insert(m.name.text.as_str(), shape);
        }
    }
    let ranges = numbers.next().is_some_and(|n| n % 2 == 1);
    let width_calls = numbers.next().is_some_and(|n| n % 2 == 1);
    let parts = numbers.next().is_some_and(|n| n % 2 == 1);
    let literals = numbers.next().unwrap_or(0);
    for shape in shapes.values_mut() {
        shape.ranges = ranges;
        shape.width_calls = width_calls;
        shape.parts = parts;
        shape.literals = literals;
    }
    lift_shaped(design, &shapes)
}

/// The modules of `design` by name.
fn modules_of(design: &Design) -> Result<HashMap<&str, &Module>, Unsupported> {
    let mut modules = HashMap::new();
    for item in &design.items {
        match item {
            Item::Module(m) => {
                modules.insert(m.name.text.as_str(), m);
            }
            Item::Extern(e) => return Err(Unsupported::Extern(e.name.text.clone())),
        }
    }
    Ok(modules)
}

/// The registers and then the `let` values of `m` that a group can hold,
/// as `(name, home, width)`. The one `next` of a register becomes the `:=`
/// of its group. A register of a memory block stays with its block. A module that the lift rejects has no state names.
fn state_names(m: &Module, modules: &HashMap<&str, &Module>) -> Vec<(String, Home, u32)> {
    let shapes = HashMap::new();
    let Ok(env) = env_of(m, modules, &shapes) else {
        return Vec::new();
    };
    let Ok(memories) = memory::find(m, &env) else {
        return Vec::new();
    };
    let regs = m.stmts.iter().filter_map(|s| match s {
        Stmt::Reg {
            name, width, reset, ..
        } if !memories.iter().any(|mem| mem.owns(s)) => {
            let home = if reset.is_some() {
                Home::Reg
            } else {
                Home::RegNoReset
            };
            Some((name.text.clone(), home, width.value))
        }
        _ => None,
    });
    let lets = m.stmts.iter().filter_map(|s| match s {
        Stmt::Let { name, width, .. } => Some((name.text.clone(), Home::Wire, width.value)),
        _ => None,
    });
    regs.chain(lets).collect()
}

/// Like [`lift`], with the groups of each module given.
pub(super) fn lift_shaped(
    design: &Design,
    shapes: &HashMap<&str, Shape>,
) -> Result<Lifted, Unsupported> {
    let modules = modules_of(design)?;
    // Modules and struct items share one namespace.
    let mut items = Names::default();
    for m in modules.keys() {
        items.claim(m)?;
    }
    let mut text = String::new();
    for item in &design.items {
        if let Item::Module(m) = item
            && let Some(shape) = shapes.get(m.name.text.as_str())
        {
            for group in &shape.groups {
                if let Some(n) = group.struct_name() {
                    items.claim(&n)?;
                }
                text.extend(group.struct_item());
            }
        }
    }
    for item in &design.items {
        if let Item::Module(m) = item {
            text.push_str(&module(m, &modules, shapes)?);
        }
    }
    let memories = design
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Module(m) => Some(m),
            Item::Extern(_) => None,
        })
        .flat_map(|m| &m.stmts)
        .filter(|s| matches!(s, Stmt::Mem { .. }))
        .count();
    let top = Layout::of(
        modules
            .get(design.top.text.as_str())
            .ok_or_else(|| Unsupported::Name(design.top.text.clone()))?,
        shapes
            .get(design.top.text.as_str())
            .cloned()
            .unwrap_or_default(),
    );
    Ok(Lifted {
        text,
        memories,
        aggregates: count_homes(shapes, |h| matches!(h, Home::Port(_))),
        aggregate_regs: count_homes(shapes, |h| matches!(h, Home::Reg | Home::RegNoReset)),
        aggregate_wires: count_homes(shapes, |h| h == Home::Wire),
        domains: top.domains.len(),
        top,
    })
}

fn count_homes(shapes: &HashMap<&str, Shape>, home: impl Fn(Home) -> bool) -> usize {
    shapes
        .values()
        .flat_map(|s| &s.groups)
        .filter(|g| home(g.home))
        .count()
}

/// The names of one scope. The lift makes names for aggregate ports and for
/// the wires of memories, and each one must differ from every other name
/// of its scope.
#[derive(Default)]
struct Names(HashSet<String>);

impl Names {
    /// The names that the core module `m` declares in source.
    fn declared(m: &Module, env: &Env<'_>) -> Self {
        let mut names = Self::default();
        names.0.extend(env.widths.keys().map(|n| (*n).to_owned()));
        names.0.extend(env.insts.keys().map(|n| (*n).to_owned()));
        names.0.extend(m.stmts.iter().filter_map(|s| match s {
            Stmt::Mem { name, .. } => Some(name.text.clone()),
            _ => None,
        }));
        names
    }

    fn claim(&mut self, n: &str) -> Result<(), Unsupported> {
        if self.0.insert(n.to_owned()) {
            Ok(())
        } else {
            Err(Unsupported::Name(n.to_owned()))
        }
    }
}

fn name(text: &str) -> Result<&str, Unsupported> {
    if text.contains('$') || SyntaxKind::keyword(text).is_some() {
        return Err(Unsupported::Name(text.to_owned()));
    }
    Ok(text)
}

fn width(port: &Port) -> Option<u32> {
    match port.ty {
        Ty::Bits(n) => Some(n.value),
        Ty::Clock => None,
    }
}

/// The lines of the body of a module, by section. Source needs a
/// declaration before every use, so the sections print in this order.
#[derive(Default)]
struct Sections {
    ports: Vec<String>,
    regs: Vec<String>,
    wires: Vec<String>,
    mems: Vec<String>,
    insts: Vec<String>,
    assigns: Vec<String>,
}

fn env_of<'a>(
    m: &'a Module,
    modules: &HashMap<&str, &'a Module>,
    shapes: &'a HashMap<&'a str, Shape>,
) -> Result<Env<'a>, Unsupported> {
    let mut env = Env {
        domains: domains(m),
        tags: tags(m, modules)?,
        widths: HashMap::new(),
        insts: HashMap::new(),
        alias: HashMap::new(),
        shapes,
        ranges: shapes.get(m.name.text.as_str()).is_some_and(|s| s.ranges),
        width_calls: shapes
            .get(m.name.text.as_str())
            .is_some_and(|s| s.width_calls),
        parts: shapes.get(m.name.text.as_str()).is_some_and(|s| s.parts),
        literals: shapes.get(m.name.text.as_str()).map_or(0, |s| s.literals),
    };
    for p in &m.ports {
        // The reset of a clocked module is its domain, not a value.
        if let (Some(w), false) = (width(p), is_reset(&env.domains, &p.name.text)) {
            env.widths.insert(p.name.text.as_str(), w);
        }
    }
    for s in &m.stmts {
        match s {
            Stmt::Let { name, width, .. } | Stmt::Reg { name, width, .. } => {
                env.widths.insert(name.text.as_str(), width.value);
            }
            Stmt::Inst { name, module, .. } => {
                let child = modules
                    .get(module.text.as_str())
                    .ok_or_else(|| Unsupported::Name(module.text.clone()))?;
                env.insts.insert(name.text.as_str(), child);
            }
            _ => {}
        }
    }
    Ok(env)
}

fn module<'a>(
    m: &'a Module,
    modules: &HashMap<&str, &'a Module>,
    shapes: &'a HashMap<&'a str, Shape>,
) -> Result<String, Unsupported> {
    let is_bit = |name: &str| {
        let mut inputs = m.ports.iter().filter(|p| p.dir == Dir::Input);
        inputs.any(|p| p.name.text == name && width(p) == Some(1))
    };
    if !domains(m).iter().all(|(_, reset)| is_bit(reset)) {
        return Err(Unsupported::Reset(m.name.text.clone()));
    }
    let shape = shapes
        .get(m.name.text.as_str())
        .cloned()
        .unwrap_or_default();
    let mut env = env_of(m, modules, shapes)?;
    let named = m.stmts.iter().filter_map(|s| match s {
        Stmt::Reg { name, .. } | Stmt::Let { name, .. } => Some(name),
        _ => None,
    });
    for n in m.ports.iter().map(|p| &p.name).chain(named) {
        if let Some(path) = shape.read(&n.text, None) {
            env.alias.insert(n.text.as_str(), path);
        }
    }
    let memories = memory::find(m, &env)?;
    let mut scope = Names::declared(m, &env);
    for g in &shape.groups {
        scope.claim(&g.name)?;
    }
    for mem in &memories {
        for n in mem.names() {
            scope.claim(&n)?;
        }
    }
    for mem in &memories {
        for s in &m.stmts {
            if let Stmt::Reg { name, .. } = s
                && let Some(text) = mem.alias(&name.text)
            {
                env.alias.insert(name.text.as_str(), text);
            }
        }
    }
    let mut sections = Sections::default();
    for dir in [Dir::Input, Dir::Output] {
        for p in m.ports.iter().filter(|p| p.dir == dir) {
            // The clock and the reset are the domain of the module.
            let (Some(w), false) = (width(p), is_reset(&env.domains, &p.name.text)) else {
                continue;
            };
            let kw = if dir == Dir::Input { "input" } else { "output" };
            let tag = annotation(&env, &p.name.text)?;
            let line = match shape.group_of(&p.name.text) {
                None => format!("    {kw} {}: UInt[{w}]{tag};", name(&p.name.text)?),
                Some((g, 0)) => format!("    {kw} {}: {}{tag};", name(&g.name)?, g.ty()),
                Some(_) => continue,
            };
            sections.ports.push(line);
        }
    }
    for mem in &memories {
        let lines = mem.lines(&env)?;
        sections.wires.extend(lines.wires);
        sections.mems.extend(lines.mems);
        sections.assigns.extend(lines.assigns);
    }
    for s in &m.stmts {
        let grouped = match s {
            Stmt::Assign { out: n, .. }
            | Stmt::Next { reg: n, .. }
            | Stmt::Reg { name: n, .. }
            | Stmt::Let { name: n, .. } => shape.group_of(&n.text).is_some(),
            _ => false,
        };
        if !grouped && !memories.iter().any(|mem| mem.owns(s)) {
            statement(s, &env, &mut sections)?;
        }
    }
    for g in &shape.groups {
        group_lines(g, m, &env, &mut sections)?;
    }
    let clause = clause(&env.domains)?;
    let mut text = format!("module {}(){clause} {{\n", name(&m.name.text)?);
    for line in [
        &sections.ports,
        &sections.regs,
        &sections.wires,
        &sections.mems,
        &sections.insts,
        &sections.assigns,
    ]
    .into_iter()
    .flatten()
    {
        text.push_str(line);
        text.push('\n');
    }
    text.push_str("}\n");
    Ok(text)
}

/// The `domains` clause of a module, with the space before it. A module with
/// one domain has no clause.
fn clause(domains: &[(&str, &str)]) -> Result<String, Unsupported> {
    if let [_] = domains {
        return Ok(String::new());
    }
    let formals: Result<Vec<&str>, _> = domains.iter().map(|d| name(d.0)).collect();
    Ok(format!(" domains({})", formals?.join(", ")))
}

/// The annotation `in d` of the port `port`, with the space before it. A
/// module with one domain or none has no annotation.
fn annotation(env: &Env<'_>, port: &str) -> Result<String, Unsupported> {
    match env.tags.get(port).and_then(|k| env.domains.get(*k)) {
        Some(d) => Ok(format!(" in {}", d.0)),
        None if env.domains.len() > 1 => Err(Unsupported::Clocks(port.to_owned())),
        None => Ok(String::new()),
    }
}

/// The lines of the aggregate `g` of `m`: its declaration and its one `:=`.
fn group_lines(
    g: &Group,
    m: &Module,
    env: &Env<'_>,
    sections: &mut Sections,
) -> Result<(), Unsupported> {
    let gname = name(&g.name)?;
    match g.home {
        Home::Port(Dir::Input) => {}
        Home::Port(Dir::Output) => {
            let parts = leaves(g, m, env, |s| match s {
                Stmt::Assign { out, expr, .. } => Some((out.text.as_str(), expr)),
                _ => None,
            })?;
            sections
                .assigns
                .extend(g.binds(gname, &parts, env.parts, env.literals));
        }
        Home::Wire => {
            let parts = leaves(g, m, env, |s| match s {
                Stmt::Let { name, expr, .. } => Some((name.text.as_str(), expr)),
                _ => None,
            })?;
            sections
                .wires
                .push(format!("    wire {gname}: {};", g.ty()));
            sections
                .assigns
                .extend(g.binds(gname, &parts, env.parts, env.literals));
        }
        Home::Reg | Home::RegNoReset => {
            let value = if g.home == Home::RegNoReset {
                "_".to_owned()
            } else {
                let resets = g
                    .members
                    .iter()
                    .enumerate()
                    .map(|(i, (reg, _))| {
                        let reset = m.stmts.iter().find_map(|s| match s {
                            Stmt::Reg { name, reset, .. } if name.text == *reg => {
                                Some(reset.as_ref())
                            }
                            _ => None,
                        });
                        let reset = reset.ok_or_else(|| Unsupported::Name(reg.clone()))?;
                        match reset_value(reg, reset)? {
                            Expr::Const { value, .. } => {
                                Ok(format!("UInt[{}]({value})", g.leaf_width(i)))
                            }
                            _ => Err(Unsupported::Reset(reg.clone())),
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                g.value(None, &resets, env.literals)
            };
            sections
                .regs
                .push(format!("    reg {gname}: {} = {value};", g.ty()));
            let parts = leaves(g, m, env, |s| match s {
                Stmt::Next { reg, expr, .. } => Some((reg.text.as_str(), expr)),
                _ => None,
            })?;
            sections
                .assigns
                .extend(g.binds(gname, &parts, env.parts, env.literals));
        }
    }
    Ok(())
}

/// The source of each leaf of the group `g` as an element of its literal.
/// `bound` gives the name and the expression that a statement of `m` binds.
fn leaves<'a>(
    g: &Group,
    m: &'a Module,
    env: &Env<'_>,
    bound: impl Fn(&'a Stmt) -> Option<(&'a str, &'a Expr)>,
) -> Result<Vec<String>, Unsupported> {
    g.members
        .iter()
        .enumerate()
        .map(|(i, (member, _))| {
            let expr = m
                .stmts
                .iter()
                .filter_map(&bound)
                .find_map(|(n, e)| (n == member).then_some(e));
            element(
                env,
                expr.ok_or_else(|| Unsupported::Name(member.clone()))?,
                g.leaf_width(i),
            )
        })
        .collect()
}

/// The constant that a register resets to on the module reset. Source
/// expresses no other reset. A register without a reset lifts to `= _`.
fn reset_value<'a>(name: &str, reset: Option<&'a Reset>) -> Result<&'a Expr, Unsupported> {
    match reset {
        Some(r)
            if matches!(&r.signal, Expr::Ref(s) if s.text == RESET)
                && matches!(r.value, Expr::Const { .. }) =>
        {
            Ok(&r.value)
        }
        _ => Err(Unsupported::Reset(name.to_owned())),
    }
}

/// The source of `e` as an element of an aggregate literal with the leaf
/// width `leaf`. A bare name can be a register, which is no element before
/// slice 3, and a value of another width is no element of the type, so
/// `resize` makes a value of the leaf width of it.
fn element(env: &Env<'_>, e: &Expr, leaf: u32) -> Result<String, Unsupported> {
    let text = env.source(e)?;
    Ok(if matches!(e, Expr::Ref(_)) || env.width(e)? != leaf {
        format!("resize(UInt[{leaf}], {text})")
    } else {
        text
    })
}

fn assign(target: &str, e: &Expr, env: &Env<'_>) -> Result<String, Unsupported> {
    Ok(format!("    {target} := {};", env.source(e)?))
}

fn statement(s: &Stmt, env: &Env<'_>, out: &mut Sections) -> Result<(), Unsupported> {
    match s {
        Stmt::Let {
            name: n,
            width,
            expr,
            ..
        } => {
            let n = name(&n.text)?;
            out.wires
                .push(format!("    wire {n}: UInt[{}];", width.value));
            out.assigns.push(assign(n, expr, env)?);
        }
        Stmt::Reg {
            name: n,
            width,
            reset,
            ..
        } => {
            let n = name(&n.text)?;
            let value = match reset {
                None => "_".to_owned(),
                Some(_) => env.source(reset_value(n, reset.as_ref())?)?,
            };
            out.regs
                .push(format!("    reg {n}: UInt[{}] = {value};", width.value));
        }
        Stmt::Next {
            reg: target, expr, ..
        }
        | Stmt::Assign {
            out: target, expr, ..
        } => {
            out.assigns.push(assign(name(&target.text)?, expr, env)?);
        }
        Stmt::Inst {
            name: n,
            module,
            conns,
            ..
        } => {
            let n = name(&n.text)?;
            let child = env.insts.get(n);
            // A child with a clock needs a map in a parent with more domains.
            let map = match env.tags.get(n).and_then(|k| env.domains.get(*k)) {
                Some(d) if child.is_some_and(|c| !domains(c).is_empty()) => {
                    format!(" with {{ {CLOCK} = {} }}", d.0)
                }
                _ => String::new(),
            };
            out.insts.push(format!(
                "    instance {n} = {}(){map};",
                name(&module.text)?
            ));
            let child_shape = child.and_then(|child| env.shapes.get(child.name.text.as_str()));
            let grouped = |port: &str| child_shape.is_some_and(|s| s.group_of(port).is_some());
            for c in conns.iter().filter(|c| !grouped(&c.port.text)) {
                if let Some(line) = connection(n, c, env)? {
                    out.assigns.push(line);
                }
            }
            for g in child_shape
                .iter()
                .flat_map(|s| &s.groups)
                .filter(|g| g.home == Home::Port(Dir::Input))
            {
                let parts = g
                    .members
                    .iter()
                    .enumerate()
                    .map(|(i, (port, _))| {
                        let conn = conns.iter().find(|c| c.port.text == *port);
                        let conn = conn.ok_or_else(|| Unsupported::Name(format!("{n}.{port}")))?;
                        element(env, &conn.expr, g.leaf_width(i))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let target = format!("{n}.{}", name(&g.name)?);
                out.assigns
                    .extend(g.binds(&target, &parts, env.parts, env.literals));
            }
        }
        Stmt::Mem { name, .. } | Stmt::Write { mem: name, .. } => {
            return Err(Unsupported::Memory(name.text.clone()));
        }
    }
    Ok(())
}

/// The statement for one connection. The clock and the reset of the parent
/// are the domain of the child, so they have no source form.
fn connection(inst: &str, c: &Conn, env: &Env<'_>) -> Result<Option<String>, Unsupported> {
    let port = c.port.text.as_str();
    let child = env
        .insts
        .get(inst)
        .ok_or_else(|| Unsupported::Name(inst.to_owned()))?;
    let child_domains = domains(child);
    let domain = env.tags.get(inst).copied().unwrap_or(0);
    let reset = env.domains.get(domain).map(|(_, reset)| *reset);
    let reads_reset = matches!(&c.expr, Expr::Ref(n) if Some(n.text.as_str()) == reset);
    if reads_reset && child_domains.is_empty() {
        return Err(Unsupported::Reset(inst.to_owned()));
    }
    let child_port = child.ports.iter().find(|p| p.name.text == port);
    if child_port.is_some_and(|p| p.ty == Ty::Clock) {
        return Ok(None);
    }
    if is_reset(&child_domains, port) {
        return if reads_reset {
            Ok(None)
        } else {
            Err(Unsupported::Reset(inst.to_owned()))
        };
    }
    Ok(Some(format!(
        "    {inst}.{} := {};",
        name(port)?,
        env.source(&c.expr)?
    )))
}

/// The name of the domain of a module with one clock.
const CLOCK: &str = "clock";

/// The domains of `m`: the source name and the reset input of each. A
/// module with one clock has the domain `clock` and the reset [`RESET`].
/// With more clocks, a domain has the name of its clock, and its reset is
/// the port after the clock, as in the port layout of section 7.5.
fn domains(m: &Module) -> Vec<(&str, &str)> {
    let clocks = m
        .ports
        .iter()
        .enumerate()
        .filter(|(_, p)| p.ty == Ty::Clock);
    let pairs: Vec<(&str, &str)> = clocks
        .map(|(i, clock)| {
            let reset = m.ports.get(i + 1).map_or("", |p| p.name.text.as_str());
            (clock.name.text.as_str(), reset)
        })
        .collect();
    if pairs.len() == 1 {
        vec![(CLOCK, RESET)]
    } else {
        pairs
    }
}

/// The domain of each instance and of each data port of a module with more
/// clocks, as an index of its domains. Such a module only connects its
/// ports to instances. An instance takes the domain of its clock, or the
/// first domain if it has no clock. A port takes the domain of its instance.
fn tags<'a>(
    m: &'a Module,
    modules: &HashMap<&str, &'a Module>,
) -> Result<HashMap<&'a str, usize>, Unsupported> {
    let own = domains(m);
    let mut tags = HashMap::new();
    if own.len() < 2 {
        return Ok(tags);
    }
    let unplaced = || Unsupported::Clocks(m.name.text.clone());
    // A name with two domains is a crossing.
    let mut place = |name: &'a str, domain: usize| match tags.insert(name, domain) {
        Some(old) if old != domain => Err(unplaced()),
        _ => Ok(()),
    };
    let mut insts = HashMap::new();
    for s in &m.stmts {
        match s {
            Stmt::Inst {
                name,
                module,
                conns,
                ..
            } => {
                let child = modules
                    .get(module.text.as_str())
                    .ok_or_else(|| Unsupported::Name(module.text.clone()))?;
                let is_clock = |c: &&Conn| {
                    let mut ports = child.ports.iter().filter(|p| p.ty == Ty::Clock);
                    ports.any(|p| p.name.text == c.port.text)
                };
                let domain = match conns.iter().find(is_clock).map(|c| &c.expr) {
                    None => 0,
                    Some(Expr::Ref(clock)) => own
                        .iter()
                        .position(|(d, _)| *d == clock.text)
                        .ok_or_else(unplaced)?,
                    Some(_) => return Err(unplaced()),
                };
                let child_domains = domains(child);
                if child_domains.len() > 1 {
                    return Err(unplaced());
                }
                insts.insert(name.text.as_str(), domain);
                let data = |c: &&Conn| !is_clock(c) && !is_reset(&child_domains, &c.port.text);
                for c in conns.iter().filter(data) {
                    let Expr::Ref(input) = &c.expr else {
                        return Err(unplaced());
                    };
                    place(&input.text, domain)?;
                }
            }
            Stmt::Assign { .. } => {}
            _ => return Err(unplaced()),
        }
    }
    for s in &m.stmts {
        if let Stmt::Assign { out, expr, .. } = s {
            let Expr::InstOut { inst, .. } = expr else {
                return Err(unplaced());
            };
            let domain = insts.get(inst.text.as_str()).copied();
            place(&out.text, domain.ok_or_else(unplaced)?)?;
        }
    }
    tags.extend(insts);
    Ok(tags)
}

/// Whether the input `name` is the reset of a domain of `domains`: the
/// source has no declaration for it.
fn is_reset(domains: &[(&str, &str)], name: &str) -> bool {
    domains.iter().any(|(_, reset)| *reset == name)
}

#[cfg(test)]
mod tests {
    use super::super::shape::{Group, Home, Kind};
    use super::*;
    use core_ir::r#gen::{Config, design_with};
    use core_ir::{Bits, check::check, text::parse, typed, vectors};
    use proptest::collection::vec;
    use proptest::prelude::*;
    use proptest::strategy::ValueTree;
    use proptest::test_runner::TestRunner;
    use syntax::lex;

    fn lifted(core: &str) -> Result<String, Unsupported> {
        lift(&parse(core).unwrap(), &[]).map(|l| l.text)
    }

    /// The source of `expr` as the body of `o0`, over `i0: bits 8` and `i1: bits 2`.
    fn spelled(width: u32, expr: &str) -> String {
        let core = format!(
            "(design m0 (module m0 (input i0 (bits 8)) (input i1 (bits 2)) \
             (output o0 (bits {width})) (assign o0 {expr})))"
        );
        let text = lifted(&core).unwrap();
        let line = text.lines().find(|l| l.contains("o0 :=")).unwrap();
        line.trim()
            .strip_prefix("o0 := ")
            .unwrap()
            .strip_suffix(';')
            .unwrap()
            .to_owned()
    }

    /// The checked top module of `core`, and its layout under `shape`.
    fn top_of(core: &str, shape: Shape) -> (typed::Module, Layout) {
        let ast = parse(core).unwrap();
        let design = check(&ast).unwrap();
        let top = design.modules()[design.top().index()].clone();
        let Some(Item::Module(m)) = ast
            .items
            .iter()
            .find(|i| matches!(i, Item::Module(m) if m.name.text == ast.top.text))
        else {
            unreachable!()
        };
        (top, Layout::of(m, shape))
    }

    #[test]
    fn a_combinational_module_gets_no_domain() {
        let core = "(design m0 (module m0 (input i0 (bits 8)) (output o0 (bits 8)) \
                    (assign o0 (add i0 (const 8 3)))))";
        assert_eq!(
            lifted(core).unwrap(),
            "module m0() domains() {\n    input i0: UInt[8];\n    output o0: UInt[8];\n    \
             o0 := (i0 +% UInt[8](3));\n}\n"
        );
    }

    #[test]
    fn the_clock_and_the_reset_become_the_domain() {
        let core = "(design m0 (module m0 (input clk clock) (input rst (bits 1)) \
                    (reg r0 (bits 4) clk (reset sync rst (const 4 5))) \
                    (next r0 (add r0 (const 4 1)))))";
        assert_eq!(
            lifted(core).unwrap(),
            "module m0() {\n    reg r0: UInt[4] = UInt[4](5);\n    r0 := (r0 +% UInt[4](1));\n}\n"
        );
    }

    #[test]
    fn each_core_form_has_its_source_spelling() {
        let one = "UInt[1](1)";
        let zero = "UInt[1](0)";
        let table: &[(u32, &str, String)] = &[
            (8, "(not i0)", "(~i0)".into()),
            (8, "(sub i0 i0)", "(i0 -% i0)".into()),
            (8, "(mul i0 i0)", "(i0 *% i0)".into()),
            (8, "(and i0 i0)", "(i0 & i0)".into()),
            (8, "(or i0 i0)", "(i0 | i0)".into()),
            (8, "(xor i0 i0)", "(i0 ^ i0)".into()),
            (8, "(shl i0 i0)", "(i0 << i0)".into()),
            (8, "(shru i0 i0)", "(i0 >> i0)".into()),
            (
                8,
                "(shrs i0 i0)",
                "reinterpret(UInt[8], (reinterpret(SInt[8], i0) >> i0))".into(),
            ),
            (
                1,
                "(icmp ule i0 i0)",
                format!("(if ((i0 <= i0)) {{ {one} }} else {{ {zero} }})"),
            ),
            (
                1,
                "(icmp slt i0 i0)",
                format!(
                    "(if ((reinterpret(SInt[8], i0) < reinterpret(SInt[8], i0))) \
                     {{ {one} }} else {{ {zero} }})"
                ),
            ),
            (
                8,
                "(mux (icmp eq i0 i0) i0 i0)",
                format!(
                    "(if (((if ((i0 == i0)) {{ {one} }} else {{ {zero} }}) == {one})) \
                     {{ i0 }} else {{ i0 }})"
                ),
            ),
            (3, "(extract i0 2 3)", "resize(UInt[3], (i0 >> 2))".into()),
            (3, "(extract i0 0 3)", "resize(UInt[3], i0)".into()),
            (
                10,
                "(concat i0 i1)",
                "((resize(UInt[10], i0) << 2) | resize(UInt[10], i1))".into(),
            ),
            (
                6,
                "(replicate i1 3)",
                "(resize(UInt[6], i1) *% UInt[6](21))".into(),
            ),
            (2, "(replicate i1 1)", "i1".into()),
        ];
        for (width, core, source) in table {
            assert_eq!(&spelled(*width, core), source, "{core}");
        }
    }

    #[test]
    fn an_extract_is_a_bit_range_when_the_tape_chooses_it() {
        let core = "(design m0 (module m0 (input i0 (bits 8)) (output o0 (bits 3)) \
                    (output o1 (bits 1)) (assign o0 (extract i0 2 3)) \
                    (assign o1 (extract (add i0 i0) 7 1))))";
        let shape = Shape {
            groups: Vec::new(),
            ranges: true,
            width_calls: false,
            parts: false,
            literals: 0,
        };
        let shapes = HashMap::from([("m0", shape)]);
        let text = lift_shaped(&parse(core).unwrap(), &shapes).unwrap().text;
        assert!(text.contains("o0 := i0[4:2];"), "{text}");
        assert!(text.contains("o1 := (i0 +% i0)[7:7];"), "{text}");
        let design = parse(core).unwrap();
        // Three scalar ports take one number each, and the fourth number chooses the spelling.
        assert!(
            lift(&design, &[0, 0, 0, 1])
                .unwrap()
                .text
                .contains("i0[4:2]")
        );
        assert!(
            lift(&design, &[])
                .unwrap()
                .text
                .contains("resize(UInt[3], (i0 >> 2))")
        );
    }

    #[test]
    fn a_concat_is_a_join_when_the_tape_chooses_it() {
        let core = "(design m0 (module m0 (input i0 (bits 8)) (input i1 (bits 4)) \
                    (output o0 (bits 12)) (assign o0 (concat (concat i0 (extract i1 0 2)) \
                    (extract i1 2 2)))))";
        let shape = Shape {
            groups: Vec::new(),
            ranges: true,
            width_calls: false,
            parts: false,
            literals: 0,
        };
        let shapes = HashMap::from([("m0", shape)]);
        let text = lift_shaped(&parse(core).unwrap(), &shapes).unwrap().text;
        assert!(
            text.contains("o0 := ((i0 ## i1[1:0]) ## i1[3:2]);"),
            "{text}"
        );
        let design = parse(core).unwrap();
        assert!(!lift(&design, &[]).unwrap().text.contains("##"));
    }

    #[test]
    fn a_constant_is_a_width_call_when_the_tape_chooses_it() {
        let core = "(design m0 (module m0 (input i0 (bits 8)) (output o0 (bits 8)) \
                    (assign o0 (add i0 (const 8 5)))))";
        let shape = Shape {
            groups: Vec::new(),
            ranges: false,
            width_calls: true,
            parts: false,
            literals: 0,
        };
        let shapes = HashMap::from([("m0", shape)]);
        let text = lift_shaped(&parse(core).unwrap(), &shapes).unwrap().text;
        assert!(text.contains("5.u(8)"), "{text}");
        assert!(!text.contains("UInt[8](5)"), "{text}");
        let design = parse(core).unwrap();
        // Two scalar ports take one number each, the third number chooses the ranges, and the
        // fourth number chooses the width calls.
        assert!(
            lift(&design, &[0, 0, 0, 1])
                .unwrap()
                .text
                .contains("5.u(8)")
        );
        assert!(lift(&design, &[]).unwrap().text.contains("UInt[8](5)"));
    }

    #[test]
    fn a_group_binds_its_leaves_when_the_tape_chooses_it() {
        let core = "(design m0 (module m0 (input i0 (bits 4)) (output o0 (bits 4)) \
                    (output o1 (bits 4)) (output o2 (bits 4)) (output o3 (bits 4)) \
                    (assign o0 i0) (assign o1 (add i0 i0)) (assign o2 i0) (assign o3 i0)))";
        let shape = Shape {
            groups: vec![
                group(
                    "t",
                    Home::Port(Dir::Output),
                    Kind::Tuple,
                    &[("o0", 4), ("o1", 4)],
                ),
                group(
                    "a",
                    Home::Port(Dir::Output),
                    Kind::Array,
                    &[("o2", 4), ("o3", 4)],
                ),
            ],
            parts: true,
            ..Shape::default()
        };
        let shapes = HashMap::from([("m0", shape)]);
        let text = lift_shaped(&parse(core).unwrap(), &shapes).unwrap().text;
        for line in ["    t.0 := ", "    t.1 := ", "    a[0] := ", "    a[1] := "] {
            assert!(text.contains(line), "{text}");
        }
        assert!(!text.contains("    t := "), "{text}");
        let shapes = HashMap::from([(
            "m0",
            Shape {
                parts: false,
                ..shapes["m0"].clone()
            },
        )]);
        let text = lift_shaped(&parse(core).unwrap(), &shapes).unwrap().text;
        assert!(text.contains("    t := ("), "{text}");
        assert!(!text.contains("    t.0 := "), "{text}");
        let design = parse(core).unwrap();
        // `i0` is scalar (0), `o0` and `o1` a tuple (1, 0, 0), and `o2` and `o3` an array
        // (1, 1, 0). Then come the ranges (0), the width calls (0), and the parts (1).
        let tape = [0, 1, 0, 0, 1, 1, 0, 0, 0, 1];
        let text = lift(&design, &tape).unwrap().text;
        assert!(text.contains("    g_o0.0 := "), "{text}");
        assert!(text.contains("    g_o2[1] := "), "{text}");
        let text = lift(&design, &tape[..9]).unwrap().text;
        assert!(text.contains("    g_o0 := ("), "{text}");
    }

    /// The fourth number after the groups spells a record as a record literal of ADR 0052 when it
    /// is odd: the entries turn by half the number, an entry with the name of its field is short,
    /// a held field of a register comes from the base `..g`, and `n = 3` adds the base of the
    /// zero. An even number or no number keeps the positional constructor.
    #[test]
    fn a_record_is_a_literal_when_the_tape_chooses_it() {
        let core = "(design m0 (module m0 (input i0 (bits 4)) (input f1 (bits 4)) \
                    (output o0 (bits 4)) (output o1 (bits 4)) (assign o0 i0) (assign o1 f1)))";
        let design = parse(core).unwrap();
        // `i0` and `f1` are scalar (0, 0), `o0` and `o1` a record (1, 2, 0, 0). Then come the
        // ranges (0), the width calls (0), the parts (0), and the spelling of a record.
        let tape = [0, 0, 1, 2, 0, 0, 0, 0, 0, 1];
        let text = lift(&design, &tape).unwrap().text;
        assert!(
            text.contains("    g_o0 := R0 { f0: resize(UInt[4], i0), f1 };"),
            "{text}"
        );
        let tape = [0, 0, 1, 2, 0, 0, 0, 0, 0, 3];
        let text = lift(&design, &tape).unwrap().text;
        assert!(
            text.contains("    g_o0 := R0 { f1, f0: resize(UInt[4], i0), ..R0() };"),
            "{text}"
        );
        let text = lift(&design, &tape[..9]).unwrap().text;
        assert!(
            text.contains("    g_o0 := R0(resize(UInt[4], i0), resize(UInt[4], f1));"),
            "{text}"
        );
        let core = "(design m0 (module m0 (input clk clock) (input rst (bits 1)) \
                    (input i0 (bits 4)) (reg r0 (bits 4) clk (reset sync rst (const 4 0))) \
                    (reg r1 (bits 4) clk (reset sync rst (const 4 1))) \
                    (next r0 i0) (next r1 r1)))";
        let design = parse(core).unwrap();
        // `i0` is scalar (0), and `r0` and `r1` a record (1, 2, 0, 0).
        let tape = [0, 1, 2, 0, 0, 0, 0, 0, 1];
        let text = lift(&design, &tape).unwrap().text;
        assert!(
            text.contains("    g_r0 := R0 { f0: resize(UInt[4], i0), ..g_r0 };"),
            "{text}"
        );
        assert!(
            text.contains("= R0 { f0: UInt[4](0), f1: UInt[4](1) };"),
            "{text}"
        );
    }

    #[test]
    fn a_record_group_binds_each_field_by_its_name() {
        let g = group(
            "p",
            Home::Port(Dir::Output),
            Kind::Record {
                id: 0,
                param: false,
            },
            &[("y", 4), ("x", 4)],
        );
        let parts = ["a".to_owned(), "b".to_owned()];
        assert_eq!(
            g.binds("u.p", &parts, true, 0),
            ["    u.p.f0 := a;", "    u.p.f1 := b;"]
        );
        assert_eq!(g.binds("p", &parts, false, 0), ["    p := R0(a, b);"]);
    }

    #[test]
    fn nested_forms_take_the_width_of_their_operands() {
        let one = "UInt[1](1)";
        let zero = "UInt[1](0)";
        let table: &[(u32, &str, String)] = &[
            (
                1,
                "(icmp slt (concat i0 i1) (concat i0 i1))",
                format!(
                    "(if ((reinterpret(SInt[10], ((resize(UInt[10], i0) << 2) | resize(UInt[10], i1))) < \
                     reinterpret(SInt[10], ((resize(UInt[10], i0) << 2) | resize(UInt[10], i1))))) \
                     {{ {one} }} else {{ {zero} }})"
                ),
            ),
            (
                8,
                "(replicate (replicate i1 2) 2)",
                "(resize(UInt[8], (resize(UInt[4], i1) *% UInt[4](5))) *% UInt[8](17))".into(),
            ),
            (
                3,
                "(shrs (extract i0 1 3) (extract i0 1 3))",
                "reinterpret(UInt[3], (reinterpret(SInt[3], resize(UInt[3], (i0 >> 1))) >> \
                 resize(UInt[3], (i0 >> 1))))"
                    .into(),
            ),
            (
                9,
                "(concat (icmp eq i0 i0) i0)",
                format!(
                    "((resize(UInt[9], (if ((i0 == i0)) {{ {one} }} else {{ {zero} }})) << 8) | \
                     resize(UInt[9], i0))"
                ),
            ),
            (
                1,
                "(icmp slt (replicate i1 3) (replicate i1 3))",
                format!(
                    "(if ((reinterpret(SInt[6], (resize(UInt[6], i1) *% UInt[6](21))) < \
                     reinterpret(SInt[6], (resize(UInt[6], i1) *% UInt[6](21))))) \
                     {{ {one} }} else {{ {zero} }})"
                ),
            ),
            (
                10,
                "(shrs (mux (icmp eq i1 i1) (concat i0 i1) (concat i0 i1)) i0)",
                {
                    let cat = "((resize(UInt[10], i0) << 2) | resize(UInt[10], i1))";
                    format!(
                        "reinterpret(UInt[10], (reinterpret(SInt[10], (if (((if ((i1 == i1)) \
                         {{ {one} }} else {{ {zero} }}) == {one})) {{ {cat} }} else {{ {cat} }})) >> i0))"
                    )
                },
            ),
            (
                4,
                "(extract (concat i0 i1) 3 4)",
                "resize(UInt[4], (((resize(UInt[10], i0) << 2) | resize(UInt[10], i1)) >> 3))"
                    .into(),
            ),
        ];
        for (width, core, source) in table {
            assert_eq!(&spelled(*width, core), source, "{core}");
        }
    }

    #[test]
    fn each_predicate_has_its_operator() {
        let table = [
            ("eq", "==", false),
            ("ne", "!=", false),
            ("ult", "<", false),
            ("ule", "<=", false),
            ("ugt", ">", false),
            ("uge", ">=", false),
            ("slt", "<", true),
            ("sle", "<=", true),
            ("sgt", ">", true),
            ("sge", ">=", true),
        ];
        for (pred, op, signed) in table {
            let side = if signed {
                "reinterpret(SInt[8], i0)"
            } else {
                "i0"
            };
            let want =
                format!("(if (({side} {op} {side})) {{ UInt[1](1) }} else {{ UInt[1](0) }})");
            assert_eq!(spelled(1, &format!("(icmp {pred} i0 i0)")), want, "{pred}");
        }
    }

    #[test]
    fn instances_connect_data_ports_only() {
        let core = "(design m1 \
            (module m0 (input clk clock) (input rst (bits 1)) (input i0 (bits 4)) \
              (output o0 (bits 4)) (assign o0 i0)) \
            (module m1 (input clk clock) (input rst (bits 1)) (input i0 (bits 4)) \
              (output o0 (bits 4)) \
              (inst u0 m0 (clk clk) (rst rst) (i0 i0)) (assign o0 u0.o0)))";
        let text = lifted(core).unwrap();
        assert!(text.contains("    instance u0 = m0();\n"), "{text}");
        assert!(text.contains("    u0.i0 := i0;\n"), "{text}");
        assert!(text.contains("    o0 := u0.o0;\n"), "{text}");
        assert!(!text.contains("clk") && !text.contains("rst"), "{text}");
    }

    #[test]
    fn a_wire_is_declared_before_every_connection() {
        let core = "(design m0 (module m0 (input i0 (bits 4)) (output o0 (bits 4)) \
                    (let l0 (bits 4) (not l1)) (let l1 (bits 4) i0) (assign o0 l0)))";
        let text = lifted(core).unwrap();
        let last_wire = text
            .lines()
            .enumerate()
            .filter(|(_, l)| l.contains("wire "))
            .map(|(k, _)| k)
            .max()
            .unwrap();
        let first_assign = text.lines().position(|l| l.contains(":=")).unwrap();
        assert!(last_wire < first_assign, "{text}");
        assert!(text.contains("    l0 := (~l1);\n"), "{text}");
    }

    /// A core register without a reset lifts to a register without a reset value (ADR 0047),
    /// alone and in a group of registers. A group holds no register of the other kind.
    #[test]
    fn a_register_without_a_reset_lifts_to_no_reset_value() {
        let bare = "(design m0 (module m0 (input clk clock) (input rst (bits 1)) \
                    (reg r0 (bits 4) clk) (next r0 r0)))";
        let text = lifted(bare).unwrap();
        assert!(text.contains("    reg r0: UInt[4] = _;\n"), "{text}");
        let core = "(design m0 (module m0 (input clk clock) (input rst (bits 1)) \
            (reg r0 (bits 4) clk) (reg r1 (bits 2) clk) \
            (reg r2 (bits 2) clk (reset sync rst (const 2 1))) \
            (next r0 r0) (next r1 r1) (next r2 r2)))";
        let design = parse(core).unwrap();
        let Item::Module(m) = &design.items[0] else {
            panic!("a module");
        };
        let state = state_names(m, &modules_of(&design).unwrap());
        let homes: Vec<Home> = state.iter().map(|(_, home, _)| *home).collect();
        assert_eq!(homes, [Home::RegNoReset, Home::RegNoReset, Home::Reg]);
    }

    #[test]
    fn unsupported_forms_are_errors() {
        let mem = "(design m0 (module m0 (input clk clock) (input rst (bits 1)) \
                   (mem mem0 (bits 4) 4 clk)))";
        assert_eq!(lifted(mem), Err(Unsupported::Memory("mem0".into())));
        let ext = "(design m0 (module m0 (input i0 (bits 1))) \
                   (extern e0 (input i0 (bits 1))))";
        assert!(matches!(lifted(ext), Err(Unsupported::Extern(_))));
        let other = "(design m0 (module m0 (input clk clock) (input rst (bits 1)) \
                    (input i0 (bits 1)) (reg r0 (bits 4) clk (reset sync i0 (const 4 0))) \
                    (next r0 r0)))";
        assert_eq!(lifted(other), Err(Unsupported::Reset("r0".into())));
        let read = "(design m0 (module m0 (input clk clock) (input rst (bits 1)) \
                    (output o0 (bits 1)) (assign o0 rst)))";
        assert_eq!(lifted(read), Err(Unsupported::Reset("rst".into())));
        let comb_child = "(design m1 (module m0 (input rst (bits 1)) (output o0 (bits 1)) \
                    (assign o0 rst)) (module m1 (input clk clock) (input rst (bits 1)) \
                    (inst u0 m0 (rst rst))))";
        assert_eq!(lifted(comb_child), Err(Unsupported::Reset("u0".into())));
        let no_rst = "(design m0 (module m0 (input clk clock)))";
        assert_eq!(lifted(no_rst), Err(Unsupported::Reset("m0".into())));
        let mut keyword = parse("(design m0 (module m0 (input i0 (bits 1))))").unwrap();
        for bad in ["in", "a$0b"] {
            let Item::Module(m) = &mut keyword.items[0] else {
                unreachable!()
            };
            m.ports[0].name.text = bad.into();
            assert_eq!(
                lift(&keyword, &[]).err(),
                Some(Unsupported::Name(bad.into()))
            );
        }
    }

    #[test]
    fn vector_in_puts_the_reset_first_and_sorts_the_inputs() {
        let (top, top_layout) = top_of(
            "(design m0 (module m0 (input clk clock) (input silicon_i1 (bits 3)) \
             (input rst (bits 1)) (input i0 (bits 4)) \
             (reg r0 (bits 4) clk (reset sync rst (const 4 0))) (next r0 i0)))",
            Shape::default(),
        );
        let (inputs, _) = vectors::parse_input("in=(silicon_i1 3 rst 1 i0 7)", &top).unwrap();
        assert_eq!(
            top_layout.vector_in(&inputs).unwrap(),
            "in=(clock$0rst true i0 7 silicon_i1 3)"
        );
        let (inputs, _) = vectors::parse_input("in=(silicon_i1 3 rst 0 i0 7)", &top).unwrap();
        assert_eq!(
            top_layout.vector_in(&inputs).unwrap(),
            "in=(clock$0rst false i0 7 silicon_i1 3)"
        );

        let (comb, comb_layout) = top_of(
            "(design m0 (module m0 (input silicon_i1 (bits 3)) (input i0 (bits 4)) \
             (output o0 (bits 1)) (assign o0 (const 1 0))))",
            Shape::default(),
        );
        let (inputs, _) = vectors::parse_input("in=(silicon_i1 3 i0 7)", &comb).unwrap();
        assert_eq!(
            comb_layout.vector_in(&inputs).unwrap(),
            "in=(i0 7 silicon_i1 3)"
        );

        let (none, none_layout) = top_of(
            "(design m0 (module m0 (output o0 (bits 1)) (assign o0 (const 1 0))))",
            Shape::default(),
        );
        let (inputs, _) = vectors::parse_input("in=()", &none).unwrap();
        assert_eq!(none_layout.vector_in(&inputs).unwrap(), "in=()");
    }

    #[test]
    fn a_vector_of_the_wrong_length_is_an_error() {
        let (top, layout) = top_of(
            "(design m0 (module m0 (input a (bits 1)) (input b (bits 1)) \
             (output o (bits 1)) (assign o a)))",
            Shape::default(),
        );
        let (inputs, _) = vectors::parse_input("in=(a 1 b 0)", &top).unwrap();
        assert!(layout.vector_in(&inputs).is_ok());
        let (one_port, _) = top_of(
            "(design m0 (module m0 (input a (bits 1)) (output o (bits 1)) (assign o a)))",
            Shape::default(),
        );
        let (short, _) = vectors::parse_input("in=(a 1)", &one_port).unwrap();
        assert_eq!(
            layout.vector_in(&short),
            Err(VectorLen {
                expected: 2,
                found: 1
            })
        );
        let one = interp::Outputs::new(vec![Bits::new(1, 1u8.into()).unwrap(); 2]);
        assert_eq!(
            layout.vector_out(&one),
            Err(VectorLen {
                expected: 1,
                found: 2
            })
        );
    }

    #[test]
    fn vector_out_sorts_the_outputs() {
        let (_, top_layout) = top_of(
            "(design m0 (module m0 (output o1 (bits 2)) (output o0 (bits 3)) \
             (assign o1 (const 2 3)) (assign o0 (const 3 7))))",
            Shape::default(),
        );
        let outputs = interp::Outputs::new(vec![
            Bits::new(2, 3u8.into()).unwrap(),
            Bits::new(3, 7u8.into()).unwrap(),
        ]);
        assert_eq!(top_layout.vector_out(&outputs).unwrap(), "out=(o0 7 o1 3)");
        let (_, none_layout) = top_of(
            "(design m0 (module m0 (input i0 (bits 1))))",
            Shape::default(),
        );
        assert_eq!(
            none_layout
                .vector_out(&interp::Outputs::new(vec![]))
                .unwrap(),
            "out=()"
        );
    }

    fn group(name: &str, home: Home, kind: Kind, members: &[(&str, u32)]) -> Group {
        Group {
            name: name.to_owned(),
            home,
            kind,
            members: members.iter().map(|(n, w)| ((*n).to_owned(), *w)).collect(),
        }
    }

    fn shapes(list: Vec<(&str, Vec<Group>)>) -> HashMap<&str, Shape> {
        list.into_iter()
            .map(|(module, groups)| {
                let ranges = false;
                let width_calls = false;
                (
                    module,
                    Shape {
                        groups,
                        ranges,
                        width_calls,
                        parts: false,
                        literals: 0,
                    },
                )
            })
            .collect()
    }

    #[test]
    fn aggregate_ports_lift_to_one_literal_each() {
        let core = "(design m1 \
            (module m0 (input a (bits 4)) (input b (bits 4)) (output x (bits 4)) \
              (output y (bits 4)) (assign x b) (assign y a)) \
            (module m1 (input i0 (bits 4)) (input i1 (bits 4)) (output o0 (bits 4)) \
              (output o1 (bits 4)) (inst u m0 (a i0) (b i1)) \
              (assign o0 u.x) (assign o1 (add o0 u.y))))";
        let shapes = shapes(vec![
            (
                "m0",
                vec![
                    group(
                        "ab",
                        Home::Port(Dir::Input),
                        Kind::Array,
                        &[("a", 4), ("b", 4)],
                    ),
                    group(
                        "xy",
                        Home::Port(Dir::Output),
                        Kind::Record {
                            id: 0,
                            param: false,
                        },
                        &[("x", 4), ("y", 4)],
                    ),
                ],
            ),
            (
                "m1",
                vec![
                    group(
                        "ii",
                        Home::Port(Dir::Input),
                        Kind::Tuple,
                        &[("i0", 4), ("i1", 4)],
                    ),
                    group(
                        "oo",
                        Home::Port(Dir::Output),
                        Kind::Tuple,
                        &[("o0", 4), ("o1", 4)],
                    ),
                ],
            ),
        ]);
        let text = lift_shaped(&parse(core).unwrap(), &shapes).unwrap().text;
        assert_eq!(
            text,
            "struct R0 {\n    f0: UInt[4],\n    f1: UInt[4],\n}\n\
             module m0() domains() {\n    input ab: [UInt[4]; 2];\n    output xy: R0;\n    \
             xy := R0(resize(UInt[4], ab[1]), resize(UInt[4], ab[0]));\n}\n\
             module m1() domains() {\n    input ii: (UInt[4], UInt[4]);\n    \
             output oo: (UInt[4], UInt[4]);\n    instance u = m0();\n    \
             u.ab := [resize(UInt[4], ii.0), resize(UInt[4], ii.1)];\n    oo := (u.xy.f0, (oo.0 +% u.xy.f1));\n}\n"
        );
    }

    #[test]
    fn an_array_of_unequal_widths_resizes_its_narrow_leaves() {
        let core = "(design m1 \
            (module m0 (input a (bits 4)) (input b (bits 8)) (output x (bits 8)) \
              (output y (bits 4)) (assign x b) (assign y a)) \
            (module m1 (input i0 (bits 4)) (input i1 (bits 8)) (output o0 (bits 8)) \
              (output o1 (bits 4)) (inst u m0 (a i0) (b i1)) \
              (assign o0 u.x) (assign o1 u.y)))";
        let shapes = shapes(vec![(
            "m0",
            vec![
                group(
                    "ab",
                    Home::Port(Dir::Input),
                    Kind::Array,
                    &[("a", 4), ("b", 8)],
                ),
                group(
                    "xy",
                    Home::Port(Dir::Output),
                    Kind::Array,
                    &[("x", 8), ("y", 4)],
                ),
            ],
        )]);
        let text = lift_shaped(&parse(core).unwrap(), &shapes).unwrap().text;
        assert!(text.contains("input ab: [UInt[8]; 2];"), "{text}");
        assert!(
            text.contains(
                "xy := [resize(UInt[8], ab[1]), resize(UInt[8], resize(UInt[4], ab[0]))];"
            ),
            "{text}"
        );
    }

    #[test]
    fn a_record_with_a_width_parameter_has_a_specialized_type() {
        let core = "(design m0 (module m0 (input a (bits 8)) (input b (bits 8)) \
                    (output x (bits 8)) (output y (bits 8)) (assign x b) (assign y a)))";
        let shapes = shapes(vec![(
            "m0",
            vec![
                group(
                    "ab",
                    Home::Port(Dir::Input),
                    Kind::Record { id: 3, param: true },
                    &[("a", 8), ("b", 8)],
                ),
                group(
                    "xy",
                    Home::Port(Dir::Output),
                    Kind::Tuple,
                    &[("x", 8), ("y", 8)],
                ),
            ],
        )]);
        let text = lift_shaped(&parse(core).unwrap(), &shapes).unwrap().text;
        assert_eq!(
            text,
            "struct R3(comptime W: Nat) {\n    f0: UInt[W],\n    f1: UInt[8],\n}\n\
             module m0() domains() {\n    input ab: R3[8];\n    output xy: (UInt[8], UInt[8]);\n    \
             xy := (resize(UInt[8], ab.f1), resize(UInt[8], ab.f0));\n}\n"
        );
    }

    #[test]
    fn the_vector_map_follows_the_layout_not_the_byte_order() {
        let shape = Shape {
            ranges: false,
            width_calls: false,
            parts: false,
            literals: 0,
            groups: vec![
                group(
                    "b",
                    Home::Port(Dir::Input),
                    Kind::Tuple,
                    &[("z", 4), ("a", 4)],
                ),
                group(
                    "g",
                    Home::Port(Dir::Output),
                    Kind::Array,
                    &[("q", 4), ("p", 4)],
                ),
            ],
        };
        let (top, top_layout) = top_of(
            "(design m0 (module m0 (input z (bits 4)) (input a (bits 4)) (input c (bits 4)) \
             (output p (bits 4)) (output q (bits 4)) (assign p a) (assign q z)))",
            shape,
        );
        let (inputs, _) = vectors::parse_input("in=(z 3 a 5 c 7)", &top).unwrap();
        assert_eq!(
            top_layout.vector_in(&inputs).unwrap(),
            "in=(b.0 3 b.1 5 c 7)"
        );
        let outputs = interp::Outputs::new(vec![
            Bits::new(4, 2u8.into()).unwrap(),
            Bits::new(4, 9u8.into()).unwrap(),
        ]);
        assert_eq!(
            top_layout.vector_out(&outputs).unwrap(),
            "out=(g.0 9 g.1 2)"
        );
    }

    #[test]
    fn a_record_leaf_has_a_field_entry_after_the_reset() {
        let shape = Shape {
            ranges: false,
            width_calls: false,
            parts: false,
            literals: 0,
            groups: vec![group(
                "p",
                Home::Port(Dir::Input),
                Kind::Record {
                    id: 0,
                    param: false,
                },
                &[("y", 4), ("x", 4)],
            )],
        };
        let (top, top_layout) = top_of(
            "(design m0 (module m0 (input clk clock) (input rst (bits 1)) (input x (bits 4)) \
             (input y (bits 4)) (reg r (bits 4) clk (reset sync rst (const 4 0))) (next r x)))",
            shape,
        );
        let (inputs, _) = vectors::parse_input("in=(rst 1 x 3 y 6)", &top).unwrap();
        assert_eq!(
            top_layout.vector_in(&inputs).unwrap(),
            "in=(clock$0rst true p.f0 6 p.f1 3)"
        );
    }

    #[test]
    fn a_made_name_that_another_name_holds_is_an_error() {
        let ab = |name: &str, extra: &str| {
            let core = format!(
                "(design m0 (module m1) (module m0 (input clk clock) (input rst (bits 1)) \
                 (input a (bits 4)) (input b (bits 4)) (output o (bits 4)) \
                 (assign o a){extra}))"
            );
            let shapes = shapes(vec![(
                "m0",
                vec![group(
                    name,
                    Home::Port(Dir::Input),
                    Kind::Tuple,
                    &[("a", 4), ("b", 4)],
                )],
            )]);
            lift_shaped(&parse(&core).unwrap(), &shapes).err()
        };
        assert_eq!(ab("p", ""), None);
        // An instance or a wire that holds the name of the port.
        let inst = "(inst p m1)";
        assert_eq!(ab("p", inst), Some(Unsupported::Name("p".into())));
        let wire = "(let p (bits 4) a)";
        assert_eq!(ab("p", wire), Some(Unsupported::Name("p".into())));

        // A record type with the name of a module.
        let core = "(design m0 (module m0 (input a (bits 4)) (input b (bits 4)) \
                    (output o (bits 4)) (assign o a)) (module R0 (output o (bits 1)) \
                    (assign o (const 1 0))))";
        let record = Kind::Record {
            id: 0,
            param: false,
        };
        let shapes = shapes(vec![(
            "m0",
            vec![group(
                "p",
                Home::Port(Dir::Input),
                record,
                &[("a", 4), ("b", 4)],
            )],
        )]);
        assert_eq!(
            lift_shaped(&parse(core).unwrap(), &shapes).err(),
            Some(Unsupported::Name("R0".into()))
        );
    }

    #[test]
    fn registers_and_wires_lift_to_one_aggregate_each() {
        let core = "(design m0 \
            (module m0 (input clk clock) (input rst (bits 1)) (input a (bits 4)) \
              (output o (bits 4)) (output q (bits 2)) \
              (reg r0 (bits 4) clk (reset sync rst (const 4 3))) \
              (reg r1 (bits 2) clk (reset sync rst (const 2 1))) \
              (let w0 (bits 4) (add a r0)) (let w1 (bits 2) (extract w0 0 2)) \
              (next r0 w0) (next r1 w1) (assign o w0) (assign q r1)))";
        let shapes = shapes(vec![(
            "m0",
            vec![
                group("rr", Home::Reg, Kind::Array, &[("r0", 4), ("r1", 2)]),
                group("ww", Home::Wire, Kind::Tuple, &[("w0", 4), ("w1", 2)]),
            ],
        )]);
        let lifted = lift_shaped(&parse(core).unwrap(), &shapes).unwrap();
        assert_eq!((lifted.aggregate_regs, lifted.aggregate_wires), (1, 1));
        let text = lifted.text;
        for line in [
            "    reg rr: [UInt[4]; 2] = [UInt[4](3), UInt[4](1)];",
            "    wire ww: (UInt[4], UInt[2]);",
            "    ww := ((a +% rr[0]), resize(UInt[2], ww.0));",
            "    rr := [resize(UInt[4], ww.0), resize(UInt[4], ww.1)];",
            "    q := resize(UInt[2], rr[1]);",
        ] {
            assert!(text.contains(line), "{line}\n{text}");
        }
    }

    #[test]
    fn the_registers_of_a_memory_block_join_no_group() {
        let core = "(design m0 (module m0 (input clk clock) (input rst (bits 1)) \
            (input ra (bits 1)) (input re (bits 1)) (input wa (bits 1)) \
            (input wd (bits 4)) (input we (bits 1)) (output od (bits 4)) \
            (mem mem0 (bits 4) 2 clk) \
            (reg d0 (bits 4) clk (reset sync rst (const 4 0))) \
            (reg v0 (bits 1) clk (reset sync rst (const 1 0))) \
            (reg r0 (bits 4) clk (reset sync rst (const 4 0))) \
            (next d0 (mux re (read mem0 ra) d0)) (next v0 (and re (const 1 1))) \
            (next r0 wd) \
            (write mem0 0 wa wd (and we (xor rst (const 1 1)))) \
            (assign od r0)))";
        let design = parse(core).unwrap();
        let Item::Module(m) = &design.items[0] else {
            panic!("a module");
        };
        let state = state_names(m, &modules_of(&design).unwrap());
        assert_eq!(state, vec![("r0".to_owned(), Home::Reg, 4)]);
    }

    /// The children of [`two_clocks`]: `m0` with a clock and two inputs, and
    /// `m1` with no clock.
    const CHILDREN: &str = "(module m0 (input clk clock) (input rst (bits 1)) \
        (input i0 (bits 4)) (input i1 (bits 4)) (output o0 (bits 4)) \
        (reg r0 (bits 4) clk (reset sync rst (const 4 0))) (next r0 (add i0 i1)) (assign o0 r0)) \
        (module m1 (input i0 (bits 2)) (output o0 (bits 2)) (assign o0 i0))";

    /// A design whose top `top` has the clocks `clk` and `clk1` with the
    /// resets `ra` and `rb`, the given data ports, and the given statements.
    fn two_clocks(ports: &str, stmts: &str) -> String {
        format!(
            "(design top {CHILDREN} (module top (input clk clock) (input ra (bits 1)) \
             (input clk1 clock) (input rb (bits 1)) {ports} {stmts}))"
        )
    }

    /// The top of [`two_clocks`] that puts one `m0` in each domain and `m1`
    /// in no domain.
    fn two_domains() -> String {
        two_clocks(
            "(input a (bits 4)) (input a2 (bits 4)) (input b (bits 4)) (input b2 (bits 4)) \
             (input c (bits 2)) (output x (bits 4)) (output y (bits 4)) (output z (bits 2))",
            "(inst u0 m0 (clk clk) (rst ra) (i0 a) (i1 a2)) \
             (inst u1 m0 (clk clk1) (rst rb) (i0 b) (i1 b2)) (inst u2 m1 (i0 c)) \
             (assign x u0.o0) (assign y u1.o0) (assign z u2.o0)",
        )
    }

    #[test]
    fn a_top_with_more_clocks_gets_one_domain_for_each_clock() {
        let text = lifted(&two_domains()).unwrap();
        let top = text.split_once("module top()").unwrap().1;
        assert_eq!(
            top,
            " domains(clk, clk1) {\n    input a: UInt[4] in clk;\n    input a2: UInt[4] in clk;\n    \
             input b: UInt[4] in clk1;\n    input b2: UInt[4] in clk1;\n    \
             input c: UInt[2] in clk;\n    output x: UInt[4] in clk;\n    \
             output y: UInt[4] in clk1;\n    output z: UInt[2] in clk;\n    \
             instance u0 = m0() with { clock = clk };\n    \
             instance u1 = m0() with { clock = clk1 };\n    instance u2 = m1();\n    \
             u0.i0 := a;\n    u0.i1 := a2;\n    u1.i0 := b;\n    u1.i1 := b2;\n    u2.i0 := c;\n    \
             x := u0.o0;\n    y := u1.o0;\n    z := u2.o0;\n}\n"
        );
        assert!(lex(&text, 4096).errors.is_empty(), "{text}");
    }

    #[test]
    fn a_line_of_more_domains_has_each_reset_and_the_event() {
        let ast = parse(&two_domains()).unwrap();
        let design = check(&ast).unwrap();
        let top = &design.modules()[design.top().index()];
        let lifted = lift(&ast, &[]).unwrap();
        assert_eq!(lifted.domains, 2);
        let line = |core: &str| {
            let (inputs, event) = vectors::parse_input(core, top).unwrap();
            let values = lifted.vector_in(&inputs).unwrap();
            format!("{values}{}", lifted.event_field(&event))
        };
        assert_eq!(
            line("in=(ra 1 rb 0 a 1 a2 2 b 3 b2 4 c 1) ev=(clk1)"),
            "in=(clk$0rst true clk1$0rst false a 1 a2 2 b 3 b2 4 c 1) ev=(clk1$0clk)"
        );
        assert_eq!(
            line("in=(ra 0 rb 1 a 1 a2 2 b 3 b2 4 c 1) ev=()"),
            "in=(clk$0rst false clk1$0rst true a 1 a2 2 b 3 b2 4 c 1) ev=()"
        );
        assert_eq!(
            line("in=(ra 0 rb 0 a 1 a2 2 b 3 b2 4 c 1)"),
            "in=(clk$0rst false clk1$0rst false a 1 a2 2 b 3 b2 4 c 1) ev=(clk$0clk clk1$0clk)"
        );
    }

    #[test]
    fn a_top_with_one_clock_gets_no_event_field() {
        let core = "(design m0 (module m0 (input clk clock) (input rst (bits 1))))";
        let ast = parse(core).unwrap();
        let design = check(&ast).unwrap();
        let top = &design.modules()[design.top().index()];
        let lifted = lift(&ast, &[]).unwrap();
        assert_eq!(lifted.domains, 1);
        assert_eq!(lifted.event_field(&interp::Event::full(top)), "");
    }

    #[test]
    fn a_group_of_ports_stays_in_one_domain() {
        // Each choice 1 makes an array of the longest run of ports.
        let text = lift(&parse(&two_domains()).unwrap(), &[1; 64])
            .unwrap()
            .text;
        let top = text.split_once("module top()").unwrap().1;
        assert!(
            top.contains("    input g_a: [UInt[4]; 2] in clk;\n"),
            "{top}"
        );
        assert!(
            top.contains("    input g_b: [UInt[4]; 2] in clk1;\n"),
            "{top}"
        );
        assert!(top.contains("    input c: UInt[2] in clk;\n"), "{top}");
        assert!(top.contains("    output x: UInt[4] in clk;\n"), "{top}");
        assert!(top.contains("    output y: UInt[4] in clk1;\n"), "{top}");
    }

    #[test]
    fn a_top_with_more_clocks_only_connects_instances() {
        let top = || Unsupported::Clocks("top".into());
        let wire = two_clocks("(output x (bits 4))", "(assign x (const 4 0))");
        assert_eq!(lifted(&wire), Err(top()));
        let state = two_clocks(
            "",
            "(reg r0 (bits 4) clk (reset sync ra (const 4 0))) (next r0 r0)",
        );
        assert_eq!(lifted(&state), Err(top()));
        let crossing = two_clocks(
            "(input a (bits 4))",
            "(inst u0 m0 (clk clk) (rst ra) (i0 a) (i1 a)) \
             (inst u1 m0 (clk clk1) (rst rb) (i0 a) (i1 a))",
        );
        assert_eq!(lifted(&crossing), Err(top()));
        let unused = two_clocks("(input a (bits 4))", "");
        assert_eq!(lifted(&unused), Err(Unsupported::Clocks("a".into())));
        let other_reset = two_clocks(
            "(input a (bits 4))",
            "(inst u0 m0 (clk clk) (rst rb) (i0 a) (i1 a))",
        );
        assert_eq!(lifted(&other_reset), Err(Unsupported::Reset("u0".into())));
        let no_reset = "(design top (module top (input clk clock) (input ra (bits 1)) \
                        (input clk1 clock)))";
        assert_eq!(lifted(no_reset), Err(Unsupported::Reset("top".into())));
    }

    /// The lifted designs of 256 random tapes.
    fn lifted_sample() -> Vec<String> {
        let strategy = (design_with(Config::source()), vec(any::<u32>(), 0..256));
        let mut runner = TestRunner::deterministic();
        (0..256)
            .map(|_| {
                let (design, tape) = strategy.new_tree(&mut runner).unwrap().current();
                lift(&design, &tape).unwrap().text
            })
            .collect()
    }

    #[test]
    fn each_memory_and_aggregate_kind_occurs_in_a_tenth_of_the_designs() {
        type Has = fn(&str) -> bool;
        let texts = lifted_sample();
        let kinds: [(&str, Has); 10] = [
            ("memory", |t| t.contains("    mem ")),
            ("tuple", |t| t.contains(": (UInt[")),
            ("array", |t| {
                t.lines().any(|l| {
                    let l = l.trim_start();
                    (l.starts_with("input ") || l.starts_with("output ")) && l.contains(": [UInt[")
                })
            }),
            ("record", |t| {
                t.contains("struct R") && !t.contains("(comptime")
            }),
            ("record with width", |t| t.contains("(comptime W: Nat)")),
            ("aggregate register", |t| t.contains("    reg g_")),
            ("aggregate wire", |t| t.contains("    wire g_")),
            ("part binding", |t| {
                t.lines().any(|l| {
                    let target = l.trim_start().split(" := ").next().unwrap_or("");
                    l.contains(" := ") && target.starts_with("g_") && target.contains(['.', '['])
                })
            }),
            ("record literal", |t| t.contains(" { f")),
            ("zero base", |t| t.contains(", ..R") || t.contains("{ ..R")),
        ];
        // The base of a register, `..g_r`, needs a core register that holds its value, `(next r
        // r)`, in a record group. The generator makes few, so it comes in about 3 of 1,000 seeds
        // and has no floor here; `a_record_is_a_literal_when_the_tape_chooses_it` pins it. The
        // short entry has no floor either (#890).
        for (kind, has) in kinds {
            let count = texts.iter().filter(|t| has(t)).count();
            assert!(count * 10 >= texts.len(), "{kind}: {count} of 256");
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(256))]
        #[test]
        fn lifted_designs_lex(design in design_with(Config::source()), tape in vec(any::<u32>(), 0..256)) {
            let text = lift(&design, &tape).unwrap().text;
            let lexed = lex(&text, 4096);
            prop_assert!(lexed.errors.is_empty(), "{:?}\n{text}", lexed.errors);
        }
    }
}
