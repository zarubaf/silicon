// SPDX-License-Identifier: Apache-2.0
//! The tag check of section 7.5 of the front-end spec (slice 6b), as Lean `Source.Tags`
//! defines it. `flatten` calls `check` on the lowered core module of each instantiation with two
//! or more domains, right after its lowering, and it charges `node_count` before it.
//!
//! A tag is a set of domains of the owner. The check reads only three facts of a tag: it is
//! neutral, it holds exactly one domain, or it holds two or more. The union keeps these facts,
//! so `Tag` holds only them. Each tag thus changes at most twice. The fixed point runs a work
//! list over the readers of each `let` and each own output, so its work is linear in the size
//! of the module. Lean runs the same work list over the full sets, with the same result. Both
//! take the fuel of Lean, and a work list that is not empty when the fuel ends is a defect.
//!
//! The walk reads the statements in canonical order (core IR spec, section 3.3). In each
//! statement, it walks each expression in post-order. A node with two or more operands mixes
//! when the tags of its operands hold two different domains, and no operand holds two. After the
//! expressions of a statement, each target gets its check: a value with exactly one domain,
//! which is not the domain of the target, is "Crossing". The first error ends the check.
//!
//! The walk skips the statements that a memory block of section 7.6 makes. At the `mem`
//! statement of a memory, it walks the request values of `Memory::requests` instead, each a
//! target in the domain of the memory. A temporary of a request value is an ordinary `let`.
//!
//! An output `u.q` of a child with a domain has the parent domain that the map of `u` gives the
//! declared domain of `q`. At an `inst`, the walk skips the clock and the reset connections,
//! which the map makes. Each other connection in port order gets its walk, then the check of
//! its target. An input of a child with a domain is a target in the parent domain that the map
//! gives its declared domain, at the `:=` statement that binds it (the span of the connection).
//!
//! An input of a child without a domain is no target. An output `u.q` of such a child is a graph
//! node: it has the union of the tags of the connections to the inputs in the port dependencies
//! of `q` (`deps`, core IR spec, section 5.3). After the connections of its `inst`, each output
//! leaf in port order gets the mix check over the tags of those connections in port order, at
//! the `inst`. `flatten` computes the dependencies before the check.

mod deps;

pub(crate) use deps::{Deps, infer, read_units};

use crate::flatten::Failure;
use crate::{Code, Error};
use core_ir::ast::{Conn, Expr, Item, Module, Port, Stmt};
use core_ir::diag::Span;
use parse::ast::Pos;
use std::collections::{BTreeMap, BTreeSet};

/// A tag: neutral, one domain by its index in the domain table, or two or more domains.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tag {
    Neutral,
    One(usize),
    Many,
}

/// The union of two tags.
fn join(a: Tag, b: Tag) -> Tag {
    match (a, b) {
        (Tag::Neutral, t) | (t, Tag::Neutral) => t,
        (Tag::One(x), Tag::One(y)) if x == y => a,
        _ => Tag::Many,
    }
}

/// A request value of a memory: the position of its call, and its lowered value.
pub(crate) struct Request {
    pub pos: Pos,
    pub value: Expr,
}

/// A memory of the lowered module: its core name, the names of the registers and the request
/// `let` values of its block, and its request values in the order of section 7.5.
pub(crate) struct Memory {
    pub name: String,
    pub block: Vec<String>,
    pub requests: Vec<Request>,
}

/// A child item for the check of a parent, by core name: the declared domain of each port leaf
/// with a domain, as the index of a formal of the child, and its clock and reset inputs. `deps`
/// holds the port dependencies of the item once they are known: an extern has them from its
/// lowering, and a module from the first check that needs them.
#[derive(Default)]
pub(crate) struct Child {
    pub domains: BTreeMap<String, usize>,
    pub control: BTreeSet<String>,
    pub deps: Option<Deps>,
}

/// An `inst` of the lowered module: the core name of the instance, and the parent domain of
/// each formal of the child in clause order.
pub(crate) struct Link {
    pub name: String,
    pub map: Vec<usize>,
}

/// What the check needs beside the core module, by core name: the names of the domains, the
/// declared domain of each port leaf with a domain and of each reset input, the domain of each
/// clock input, the declared domain of each wire leaf with a domain, the memories, and each
/// `inst`.
#[derive(Default)]
pub(crate) struct Info {
    pub domains: Vec<String>,
    pub ports: Vec<(String, usize)>,
    pub clocks: Vec<(String, usize)>,
    pub wires: Vec<(String, usize)>,
    pub mems: Vec<Memory>,
    pub links: Vec<Link>,
}

/// A child item of the module with its tables, by the item name.
pub(crate) type Children<'m> = BTreeMap<String, (&'m Item, &'m Child)>;

/// The `S024` text "Mixed domains" of section 6.2, for the operation `z`.
fn mixed_text(z: &str, a: &str, b: &str) -> String {
    format!(
        "{z} mixes the domain `{a}` and the domain `{b}`; compute it in one domain, or cross \
         through an extern input with a `crossing` entry"
    )
}

/// The operation `{z}` of "Mixed domains" at a node.
const OPERATION: &str = "this operation";

/// The operation `{z}` of "Mixed domains" at the output `q` of the child without a domain `u`.
fn child_output(q: &str, u: &str) -> String {
    format!("the output `{q}` of the combinational child `{u}`")
}

/// The `S024` text "Crossing" of section 6.2, for the target `t`.
fn crossing_text(t: &str, a: &str, b: &str) -> String {
    format!(
        "{t} is in the domain `{a}`, but its value is in the domain `{b}`; compute the value in \
         `{a}`, or cross through an extern input with a `crossing` entry"
    )
}

fn count(n: u64) {
    #[cfg(test)]
    crate::counters::add(crate::counters::Count::Tagged, n);
    #[cfg(not(test))]
    let _ = n;
}

/// The operands of an expression node, in the order of the text.
fn operands(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::Ref(_) | Expr::InstOut { .. } | Expr::Const { .. } => Vec::new(),
        Expr::Unary { arg, .. }
        | Expr::Extract { arg, .. }
        | Expr::Replicate { arg, .. }
        | Expr::Read { addr: arg, .. } => vec![arg],
        Expr::Binary { lhs, rhs, .. } | Expr::Icmp { lhs, rhs, .. } => vec![lhs, rhs],
        Expr::Mux {
            cond, then, els, ..
        } => vec![cond, then, els],
    }
}

/// The number of core nodes of an expression. The walk keeps its own stack.
fn expr_nodes(e: &Expr) -> u64 {
    let mut n = 0;
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        n += 1;
        stack.extend(operands(e));
    }
    count(n);
    n
}

/// The charge of the module of section 7.5: one unit for each core node, that is the module,
/// each port, each statement, each reset, each connection, and each expression node.
pub(crate) fn node_count(m: &Module) -> u64 {
    let mut n = 1 + u64::try_from(m.ports.len()).unwrap_or(u64::MAX);
    for s in &m.stmts {
        n += 1 + match s {
            Stmt::Let { expr, .. } | Stmt::Next { expr, .. } | Stmt::Assign { expr, .. } => {
                expr_nodes(expr)
            }
            Stmt::Reg { reset: None, .. } | Stmt::Mem { .. } => 0,
            Stmt::Reg { reset: Some(r), .. } => 1 + expr_nodes(&r.signal) + expr_nodes(&r.value),
            Stmt::Write { addr, data, en, .. } => {
                expr_nodes(addr) + expr_nodes(data) + expr_nodes(en)
            }
            Stmt::Inst { conns, .. } => conns.iter().map(|c| 1 + expr_nodes(&c.expr)).sum(),
        };
    }
    n
}

/// The source position of a core node.
fn pos(s: Span) -> Pos {
    Pos {
        file: usize::try_from(s.file).unwrap_or(usize::MAX),
        line: usize::try_from(s.line).unwrap_or(usize::MAX),
        col: usize::try_from(s.col).unwrap_or(usize::MAX),
    }
}

/// The names of the base nodes with their domains, the outputs of each child with a domain by
/// the name of its instance, and the tag of each graph node.
struct Env<'m> {
    base: BTreeMap<&'m str, usize>,
    outs: BTreeMap<&'m str, (&'m BTreeMap<String, usize>, &'m [usize])>,
    nodes: BTreeMap<Read<'m>, usize>,
    tags: Vec<Tag>,
    domains: &'m [String],
}

impl Env<'_> {
    /// The tag of a name: a base name has its domain, a graph node its tag, and each other name
    /// is neutral.
    fn look(&self, n: &str) -> Tag {
        if let Some(&d) = self.base.get(n) {
            return Tag::One(d);
        }
        self.node(Read::Name(n))
    }

    /// The tag of a graph node, else neutral.
    fn node(&self, r: Read<'_>) -> Tag {
        self.nodes
            .get(&r)
            .and_then(|&k| self.tags.get(k).copied())
            .unwrap_or(Tag::Neutral)
    }

    /// The tag of the output `port` of the instance `inst`: the parent domain of its declared
    /// domain for a child with a domain, else the tag of its graph node.
    fn out(&self, inst: &str, port: &str) -> Tag {
        let Some((ds, map)) = self.outs.get(inst) else {
            return self.node(Read::Out(inst, port));
        };
        match ds.get(port).and_then(|&k| map.get(k)) {
            Some(&d) => Tag::One(d),
            None => Tag::Neutral,
        }
    }

    fn name(&self, d: usize) -> &str {
        self.domains.get(d).map_or("", String::as_str)
    }

    /// The walk of an expression in post-order. The result is its tag.
    fn walk(&self, e: &Expr) -> Result<Tag, Failure> {
        count(1);
        let ts = match e {
            Expr::Ref(n) => return Ok(self.look(&n.text)),
            Expr::InstOut { inst, port, .. } => return Ok(self.out(&inst.text, &port.text)),
            Expr::Const { .. } => return Ok(Tag::Neutral),
            _ => operands(e)
                .into_iter()
                .map(|a| self.walk(a))
                .collect::<Result<Vec<Tag>, Failure>>()?,
        };
        self.mix(&ts, pos(e.span()), || OPERATION.to_owned())
    }

    /// The mix check of the operation `z` at `at` with the operand tags `ts`. The result is the
    /// tag of the operation. `{a}` is the domain of the first operand with a domain, and `{b}`
    /// the domain of the first later operand with another domain.
    fn mix(&self, ts: &[Tag], at: Pos, z: impl Fn() -> String) -> Result<Tag, Failure> {
        let t = ts.iter().fold(Tag::Neutral, |t, &u| join(t, u));
        if ts.contains(&Tag::Many) {
            return Ok(t);
        }
        let mut first = None;
        for &u in ts {
            if let Tag::One(d) = u {
                match first {
                    None => first = Some(d),
                    Some(a) if a != d => {
                        return Err(Failure::Source(Error {
                            code: Code::S024,
                            pos: at,
                            message: mixed_text(&z(), self.name(a), self.name(d)),
                        }));
                    }
                    Some(_) => {}
                }
            }
        }
        Ok(t)
    }

    /// The walk of an expression, then the check of its target `what` of the domain `d`, if
    /// it has one, at `at`.
    fn walk_to(&self, e: &Expr, at: Pos, what: &str, d: Option<usize>) -> Result<(), Failure> {
        let t = self.walk(e)?;
        match (d, t) {
            (Some(d), Tag::One(b)) if b != d => Err(Failure::Source(Error {
                code: Code::S024,
                pos: at,
                message: crossing_text(what, self.name(d), self.name(b)),
            })),
            _ => Ok(()),
        }
    }

    /// The mix check of each output of the child without a domain `inst` with the dependencies
    /// `deps`, at `at`. `tagged` holds the tag of each connection with its place in port order.
    fn outputs(
        &self,
        inst: &str,
        deps: &Deps,
        tagged: &BTreeMap<&str, (usize, Tag)>,
        at: Pos,
    ) -> Result<(), Failure> {
        for (q, ins) in deps {
            let mut ts: Vec<(usize, Tag)> = ins
                .iter()
                .filter_map(|i| tagged.get(i.as_str()).copied())
                .collect();
            count(u64::try_from(ts.len()).unwrap_or(u64::MAX));
            ts.sort_by_key(|&(k, _)| k);
            let ts: Vec<Tag> = ts.into_iter().map(|(_, t)| t).collect();
            self.mix(&ts, at, || child_output(q, inst))?;
        }
        Ok(())
    }
}

/// A name that an expression reads, or an output of a child by its instance and its port. It is
/// also the key of a graph node (core IR spec, section 5.3). A connection of an instance to an
/// input is a key only: no expression reads it, but an output of a child without a domain reads
/// it through its dependencies.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Read<'m> {
    Name(&'m str),
    Out(&'m str, &'m str),
    Conn(&'m str, &'m str),
}

/// The reads of an expression, in any order. The walk keeps its own stack.
fn reads<'m>(e: &'m Expr, out: &mut Vec<Read<'m>>) {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        count(1);
        match e {
            Expr::Ref(n) => out.push(Read::Name(&n.text)),
            Expr::InstOut { inst, port, .. } => out.push(Read::Out(&inst.text, &port.text)),
            _ => {}
        }
        stack.extend(operands(e));
    }
}

/// A graph node of the tag check: its expressions, and the other nodes that it reads by key.
type GraphNode<'m> = (Vec<&'m Expr>, Vec<Read<'m>>);

/// The least fixed point of the unions (section 7.5) over the graph nodes `exprs`, by a work
/// list. The value of a node is the union of the tags of its expressions and of the nodes that
/// it reads by key. A node gets the union of the base names it reads first. Then each change of
/// a tag joins it into each reader. A tag changes at most twice, so the list takes each node at
/// most three times. The fuel bounds the steps, by the rule of Lean `Tags.solve`: the number of
/// nodes times one more than the number of domains, plus one. A list that outlives it is a
/// defect. A connection to a child without a domain is a node of its own here, so the work of
/// its expression comes once, not once for each output that reads it.
fn solve<'m>(env: &mut Env<'m>, exprs: &[GraphNode<'m>]) -> Result<(), Failure> {
    let mut readers: Vec<Vec<usize>> = exprs.iter().map(|_| Vec::new()).collect();
    let mut list = Vec::new();
    for (k, (es, links)) in exprs.iter().enumerate() {
        let mut names = links.clone();
        for e in es {
            reads(e, &mut names);
        }
        let mut t = Tag::Neutral;
        for r in names {
            let base = match r {
                Read::Out(inst, port) if env.outs.contains_key(inst) => {
                    t = join(t, env.out(inst, port));
                    continue;
                }
                Read::Out(..) | Read::Conn(..) => None,
                Read::Name(n) => env.base.get(n),
            };
            if let Some(&d) = base {
                t = join(t, Tag::One(d));
            } else if let Some(&j) = env.nodes.get(&r)
                && let Some(r) = readers.get_mut(j)
            {
                r.push(k);
            }
        }
        if let Some(slot) = env.tags.get_mut(k) {
            *slot = t;
        }
        if t != Tag::Neutral {
            list.push(k);
        }
    }
    let mut fuel = exprs
        .len()
        .saturating_mul(env.domains.len().saturating_add(1))
        .saturating_add(1);
    while let Some(j) = list.pop() {
        if fuel == 0 {
            return Err(Failure::Defect(
                "the fuel of the tag solver ended before its work list".to_owned(),
            ));
        }
        fuel -= 1;
        let t = env.tags.get(j).copied().unwrap_or(Tag::Neutral);
        for &k in readers.get(j).map_or(&[][..], Vec::as_slice) {
            count(1);
            if let Some(slot) = env.tags.get_mut(k) {
                let u = join(*slot, t);
                if u != *slot {
                    *slot = u;
                    list.push(k);
                }
            }
        }
    }
    Ok(())
}

/// The sort key of a statement in canonical order: its kind, its name, and its port.
fn key(s: &Stmt) -> (u8, &str, u32) {
    match s {
        Stmt::Reg { name, .. } => (0, &name.text, 0),
        Stmt::Mem { name, .. } => (1, &name.text, 0),
        Stmt::Inst { name, .. } => (2, &name.text, 0),
        Stmt::Let { name, .. } => (3, &name.text, 0),
        Stmt::Next { reg, .. } => (4, &reg.text, 0),
        Stmt::Write { mem, port, .. } => (5, &mem.text, *port),
        Stmt::Assign { out, .. } => (6, &out.text, 0),
    }
}

/// The ports of a child item.
fn ports_of(item: &Item) -> &[Port] {
    match item {
        Item::Module(m) => &m.ports,
        Item::Extern(x) => &x.ports,
    }
}

/// The tables of `info` by core name.
struct Tables<'m> {
    clocks: BTreeMap<&'m str, usize>,
    ports: BTreeMap<&'m str, usize>,
    wires: BTreeMap<&'m str, usize>,
    block: BTreeSet<&'m str>,
    mems: BTreeMap<&'m str, &'m Memory>,
    links: BTreeMap<&'m str, &'m [usize]>,
}

impl<'m> Tables<'m> {
    fn new(info: &'m Info) -> Tables<'m> {
        let by_name = |xs: &'m [(String, usize)]| -> BTreeMap<&'m str, usize> {
            xs.iter().map(|(n, d)| (n.as_str(), *d)).collect()
        };
        Tables {
            clocks: by_name(&info.clocks),
            ports: by_name(&info.ports),
            wires: by_name(&info.wires),
            block: info
                .mems
                .iter()
                .flat_map(|mm| mm.block.iter().map(String::as_str))
                .collect(),
            mems: info.mems.iter().map(|mm| (mm.name.as_str(), mm)).collect(),
            links: info
                .links
                .iter()
                .map(|l| (l.name.as_str(), l.map.as_slice()))
                .collect(),
        }
    }

    /// The domain of the clock `clk` of the statement `what`.
    fn clock(&self, clk: &str, what: &str) -> Result<usize, Failure> {
        self.clocks
            .get(clk)
            .copied()
            .ok_or_else(|| Failure::Defect(format!("{what} has no clock of a domain")))
    }

    /// The environment of the walk: the base names, the outputs of each child with a domain,
    /// and the fixed point of the graph nodes.
    fn env(
        &self,
        info: &'m Info,
        children: &'m Children<'m>,
        m: &'m Module,
    ) -> Result<Env<'m>, Failure> {
        let mut base = self.ports.clone();
        let mut outs = BTreeMap::new();
        for s in &m.stmts {
            match s {
                Stmt::Reg { name, clk, .. } => {
                    let what = format!("the register `{}`", name.text);
                    base.insert(&name.text, self.clock(&clk.text, &what)?);
                }
                Stmt::Inst { name, module, .. } => {
                    if let (Some(&map), Some((_, child))) = (
                        self.links.get(name.text.as_str()),
                        children.get(&module.text),
                    ) && !map.is_empty()
                    {
                        outs.insert(name.text.as_str(), (&child.domains, map));
                    }
                }
                _ => {}
            }
        }
        let mut nodes = BTreeMap::new();
        let mut exprs = Vec::new();
        for s in &m.stmts {
            if let Stmt::Let { name, expr, .. }
            | Stmt::Assign {
                out: name, expr, ..
            } = s
            {
                nodes.insert(Read::Name(&name.text), exprs.len());
                exprs.push((vec![expr], Vec::new()));
            }
        }
        // The outputs of each child without a domain read the connections in their
        // dependencies, and each connection is a node of its own.
        for s in &m.stmts {
            if let Stmt::Inst {
                name,
                module,
                conns,
                ..
            } = s
                && !outs.contains_key(name.text.as_str())
                && let Some(deps) = children
                    .get(&module.text)
                    .and_then(|(_, c)| c.deps.as_ref())
            {
                // The first connection to a port wins, as Lean `List.lookup` reads it.
                for c in conns {
                    if let std::collections::btree_map::Entry::Vacant(v) =
                        nodes.entry(Read::Conn(&name.text, &c.port.text))
                    {
                        v.insert(exprs.len());
                        exprs.push((vec![&c.expr], Vec::new()));
                    }
                }
                for (q, ins) in deps {
                    count(u64::try_from(ins.len()).unwrap_or(u64::MAX));
                    let links = ins.iter().map(|i| Read::Conn(&name.text, i)).collect();
                    nodes.insert(Read::Out(&name.text, q), exprs.len());
                    exprs.push((Vec::new(), links));
                }
            }
        }
        let mut env = Env {
            base,
            outs,
            nodes,
            tags: vec![Tag::Neutral; exprs.len()],
            domains: &info.domains,
        };
        solve(&mut env, &exprs)?;
        Ok(env)
    }

    /// The walk of one statement with the targets of section 7.5.
    fn stmt(&self, env: &Env<'_>, children: &Children<'_>, s: &Stmt) -> Result<(), Failure> {
        match s {
            Stmt::Reg { .. } | Stmt::Write { .. } => Ok(()),
            Stmt::Mem { name, clk, .. } => {
                let what = format!("the memory `{}`", name.text);
                let d = self.clock(&clk.text, &what)?;
                let Some(mm) = self.mems.get(name.text.as_str()) else {
                    return Err(Failure::Defect(format!("{what} has no requests")));
                };
                for r in &mm.requests {
                    env.walk_to(&r.value, r.pos, &what, Some(d))?;
                }
                Ok(())
            }
            Stmt::Inst {
                name,
                module,
                conns,
                span,
            } => {
                let entry = children.get(&module.text);
                let ps = entry.map_or(&[][..], |(i, _)| ports_of(i));
                let map = self.links.get(name.text.as_str());
                let index: BTreeMap<&str, usize> = ps
                    .iter()
                    .enumerate()
                    .map(|(k, p)| (p.name.text.as_str(), k))
                    .collect();
                let place = |c: &Conn| index.get(c.port.text.as_str()).copied().unwrap_or(ps.len());
                let mut cs: Vec<_> = conns.iter().collect();
                cs.sort_by_key(|c| {
                    count(1);
                    place(c)
                });
                // The tag of each connection to a child without a domain, with its place in
                // port order.
                let mut tagged = BTreeMap::new();
                for c in cs {
                    let port = c.port.text.as_str();
                    let Some((_, child)) = entry else {
                        env.walk(&c.expr)?;
                        continue;
                    };
                    if child.control.contains(port) {
                        continue;
                    }
                    // The parent domain of the declared domain of the input, for a child with a
                    // domain.
                    let target = child
                        .domains
                        .get(port)
                        .and_then(|&k| map.and_then(|map| map.get(k)))
                        .copied();
                    if let Some(d) = target {
                        let what = format!("the input `{port}` of `{}`", name.text);
                        env.walk_to(&c.expr, pos(c.span), &what, Some(d))?;
                    } else {
                        tagged.insert(port, (place(c), env.walk(&c.expr)?));
                    }
                }
                // Each output leaf of a child without a domain mixes the connections in its
                // dependencies.
                if let Some(deps) = entry.and_then(|(_, c)| c.deps.as_ref())
                    && !env.outs.contains_key(name.text.as_str())
                {
                    env.outputs(&name.text, deps, &tagged, pos(*span))?;
                }
                Ok(())
            }
            Stmt::Let {
                name, expr, span, ..
            } => {
                if self.block.contains(name.text.as_str()) {
                    return Ok(());
                }
                let what = format!("the wire `{}`", name.text);
                let d = self.wires.get(name.text.as_str()).copied();
                env.walk_to(expr, pos(*span), &what, d)
            }
            Stmt::Next { reg, expr, span } => {
                if self.block.contains(reg.text.as_str()) {
                    return Ok(());
                }
                let what = format!("the register `{}`", reg.text);
                let d = env.base.get(reg.text.as_str()).copied();
                env.walk_to(expr, pos(*span), &what, d)
            }
            Stmt::Assign { out, expr, span } => {
                let what = format!("the output `{}`", out.text);
                let d = self.ports.get(out.text.as_str()).copied();
                env.walk_to(expr, pos(*span), &what, d)
            }
        }
    }
}

/// The tag check of the lowered module `m` with the tables of `info`. `children` gives the
/// item of each child module of `m` with its tables, by its item name.
pub(crate) fn check<'m>(
    info: &'m Info,
    children: &'m Children<'m>,
    m: &'m Module,
) -> Result<(), Failure> {
    let tables = Tables::new(info);
    let env = tables.env(info, children, m)?;
    let mut order: Vec<&Stmt> = m.stmts.iter().collect();
    order.sort_by(|a, b| {
        count(1);
        key(a).cmp(&key(b))
    });
    for s in order {
        tables.stmt(&env, children, s)?;
    }
    Ok(())
}
