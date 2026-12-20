// SPDX-License-Identifier: Apache-2.0
//! The port dependencies of a lowered core module (core IR spec, section 5.3), as Lean
//! `Core.Deps.infer` defines them, with the cone charge of section 7.5 of the front-end spec. The
//! tag check reads them for a child without a domain. The module need not pass the core checker
//! yet: a cycle does not change the result, because an output depends on each input that it
//! reaches.
//!
//! The graph is the graph of the charge (section 7.5, "Cone of an output"): one node for each
//! `let`, each output, each connection of an `inst`, and each output of an `inst` that the
//! dependencies of its child list. A `let`, an output, and a connection read the names and the
//! instance outputs of their expression. An instance output reads the connections to the inputs
//! in its dependencies. Thus the reach of the inputs equals that of the core IR. One search from
//! each output, with a stamp for each node, finds the data inputs of its cone. Each visit of a
//! node pays one unit and one unit for each edge before it walks the edges, so the work stays
//! within the charge, also when the cones overlap.

use super::{Read, count, reads};
use core_ir::ast::{Dir, Expr, Module, Stmt, Ty};
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

/// The data inputs that each output reads in the same step, by core name, in port order.
pub(crate) type Deps = Vec<(String, Vec<String>)>;

/// The units of the read of the dependencies `d` (section 7.5): one for each entry and one for
/// each input of an entry.
pub(crate) fn read_units(d: &Deps) -> u64 {
    let pairs: usize = d.iter().map(|(_, ins)| 1 + ins.len()).sum();
    u64::try_from(pairs).unwrap_or(u64::MAX)
}

/// The target of an edge: a graph node, or a data input by its place in port order.
#[derive(Clone, Copy)]
enum Edge {
    Node(usize),
    Input(usize),
}

/// The graph of the charge: the key of each node, and for each node the number of its edges and
/// the targets that exist.
struct Graph<'m> {
    keys: BTreeMap<Read<'m>, usize>,
    nodes: Vec<(usize, Vec<Read<'m>>)>,
}

impl<'m> Graph<'m> {
    /// Adds the node `key` with the reads `rs`, unless a node has the key. The first equation of
    /// a key wins, as the look-up of Lean takes the first row.
    fn add(&mut self, key: Read<'m>, rs: Vec<Read<'m>>) {
        count(1);
        if let Entry::Vacant(v) = self.keys.entry(key) {
            v.insert(self.nodes.len());
            self.nodes.push((rs.len(), rs));
        }
    }
}

/// The port dependencies of `m`, or `None` when `fuel` cannot pay a unit of a cone. `child`
/// gives the dependencies of each item that `m` instantiates, by its name. Each unit of a cone
/// takes one unit of `fuel`.
pub(crate) fn infer<'a>(
    m: &Module,
    child: &impl Fn(&str) -> Option<&'a Deps>,
    fuel: &mut u64,
) -> Option<Deps> {
    let g = graph(m, child);
    search(m, &g, fuel)
}

/// The expression reads of `e` as graph keys.
fn keys_of(e: &Expr) -> Vec<Read<'_>> {
    let mut rs = Vec::new();
    reads(e, &mut rs);
    rs
}

/// The graph of the charge of `m`.
fn graph<'m, 'a>(m: &'m Module, child: &impl Fn(&str) -> Option<&'a Deps>) -> Graph<'m>
where
    'a: 'm,
{
    let mut g = Graph {
        keys: BTreeMap::new(),
        nodes: Vec::new(),
    };
    for s in &m.stmts {
        match s {
            Stmt::Let { name, expr, .. }
            | Stmt::Assign {
                out: name, expr, ..
            } => g.add(Read::Name(&name.text), keys_of(expr)),
            Stmt::Inst {
                name,
                module,
                conns,
                ..
            } => {
                for c in conns {
                    g.add(Read::Conn(&name.text, &c.port.text), keys_of(&c.expr));
                }
                for (q, ins) in child(&module.text).map_or(&[][..], Vec::as_slice) {
                    let rs = ins.iter().map(|i| Read::Conn(&name.text, i)).collect();
                    g.add(Read::Out(&name.text, q), rs);
                }
            }
            _ => {}
        }
    }
    g
}

/// Takes `units` from `fuel`, or ends it and gives `None`.
fn pay(fuel: &mut u64, units: usize) -> Option<()> {
    let units = u64::try_from(units).unwrap_or(u64::MAX);
    if units > *fuel {
        *fuel = 0;
        return None;
    }
    *fuel -= units;
    Some(())
}

/// One search from each output of `m` over the graph `g`, which pays the cone of each output.
fn search(m: &Module, g: &Graph<'_>, fuel: &mut u64) -> Option<Deps> {
    let data = |p: &&core_ir::ast::Port| p.dir == Dir::Input && matches!(p.ty, Ty::Bits(_));
    let names: Vec<&str> = m
        .ports
        .iter()
        .filter(data)
        .map(|p| p.name.text.as_str())
        .collect();
    let inputs: BTreeMap<&str, usize> = names.iter().enumerate().map(|(k, n)| (*n, k)).collect();
    // The targets of the edges of each node that exist: a node, else a data input.
    let edges: Vec<Vec<Edge>> = g
        .nodes
        .iter()
        .map(|(_, rs)| {
            rs.iter()
                .filter_map(|r| match (g.keys.get(r), r) {
                    (Some(&j), _) => Some(Edge::Node(j)),
                    (None, Read::Name(n)) => inputs.get(n).map(|&k| Edge::Input(k)),
                    (None, _) => None,
                })
                .collect()
        })
        .collect();
    let mut stamp = vec![usize::MAX; g.nodes.len()];
    let mut seen = vec![usize::MAX; names.len()];
    let mut out = Vec::new();
    for (o, p) in m.ports.iter().filter(|p| p.dir == Dir::Output).enumerate() {
        let mut found = Vec::new();
        let mut stack: Vec<usize> = g
            .keys
            .get(&Read::Name(&p.name.text))
            .copied()
            .into_iter()
            .collect();
        while let Some(j) = stack.pop() {
            if stamp[j] == o {
                continue;
            }
            stamp[j] = o;
            pay(fuel, 1 + g.nodes[j].0)?;
            for &edge in &edges[j] {
                count(1);
                match edge {
                    Edge::Node(k) if stamp[k] != o => stack.push(k),
                    Edge::Input(k) if seen[k] != o => {
                        seen[k] = o;
                        found.push(k);
                    }
                    Edge::Node(_) | Edge::Input(_) => {}
                }
            }
        }
        count(u64::try_from(found.len()).unwrap_or(u64::MAX));
        found.sort_unstable();
        out.push((
            p.name.text.clone(),
            found.into_iter().map(|k| names[k].to_owned()).collect(),
        ));
    }
    Some(out)
}
