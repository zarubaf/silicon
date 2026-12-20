// SPDX-License-Identifier: Apache-2.0
//! The port dependencies of a lowered core module (core IR spec, section 5.3), as Lean
//! `Core.Deps.infer` defines them. The tag check reads them for a child without a domain
//! (front-end spec, section 7.5). The module need not pass the core checker yet: a cycle does not
//! change the result, because an output depends on each input that it reaches.
//!
//! The graph has one node for each `let`, each output, and each output of an instance that the
//! dependencies of its child list. A node reads the names and the instance outputs of its
//! expressions. An instance output reads the connections to the inputs in its dependencies. A
//! read of a name that is no node and no data input makes no edge. One search from each output
//! finds the data inputs that it reaches, with a stamp for each node. Thus the work is the size
//! of the graph times the number of outputs at most, as in the core IR (front-end spec, section
//! 5.4), and the work of the outputs of disjoint cones is linear.

use super::{Read, count, reads};
use core_ir::ast::{Dir, Expr, Module, Stmt, Ty};
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

/// The data inputs that each output reads in the same step, by core name, in port order.
pub(crate) type Deps = Vec<(String, Vec<String>)>;

/// The port dependencies of `m`. `child` gives the dependencies of each item that `m`
/// instantiates, by its name.
pub(crate) fn infer<'a>(m: &Module, child: &impl Fn(&str) -> Option<&'a Deps>) -> Deps {
    let (nodes, exprs) = graph(m, child);
    search(m, &nodes, &exprs)
}

/// A graph node by its key, and the expressions of each node.
type Graph<'m> = (BTreeMap<Read<'m>, usize>, Vec<Vec<&'m Expr>>);

/// The graph nodes of `m` with their expressions. The first equation of a name wins, as the
/// look-up of Lean takes the first row.
fn graph<'m, 'a>(m: &'m Module, child: &impl Fn(&str) -> Option<&'a Deps>) -> Graph<'m>
where
    'a: 'm,
{
    let mut nodes: BTreeMap<Read<'_>, usize> = BTreeMap::new();
    let mut exprs: Vec<Vec<&Expr>> = Vec::new();
    let mut add = |key: Read<'m>, es: Vec<&'m Expr>| {
        count(1);
        if let Entry::Vacant(v) = nodes.entry(key) {
            v.insert(exprs.len());
            exprs.push(es);
        }
    };
    for s in &m.stmts {
        match s {
            Stmt::Let { name, expr, .. }
            | Stmt::Assign {
                out: name, expr, ..
            } => add(Read::Name(&name.text), vec![expr]),
            Stmt::Inst {
                name,
                module,
                conns,
                ..
            } => {
                let Some(deps) = child(&module.text) else {
                    continue;
                };
                let mut by_port: BTreeMap<&str, &Expr> = BTreeMap::new();
                for c in conns {
                    count(1);
                    by_port.entry(c.port.text.as_str()).or_insert(&c.expr);
                }
                for (q, ins) in deps {
                    let es = ins
                        .iter()
                        .filter_map(|i| by_port.get(i.as_str()).copied())
                        .collect();
                    add(Read::Out(&name.text, q), es);
                }
            }
            _ => {}
        }
    }
    (nodes, exprs)
}

/// One search from each output of `m` over the graph.
fn search(m: &Module, nodes: &BTreeMap<Read<'_>, usize>, exprs: &[Vec<&Expr>]) -> Deps {
    // The data inputs in port order, by name.
    let inputs: BTreeMap<&str, usize> = m
        .ports
        .iter()
        .filter(|p| p.dir == Dir::Input && matches!(p.ty, Ty::Bits(_)))
        .enumerate()
        .map(|(k, p)| (p.name.text.as_str(), k))
        .collect();
    let names: Vec<&str> = m
        .ports
        .iter()
        .filter(|p| p.dir == Dir::Input && matches!(p.ty, Ty::Bits(_)))
        .map(|p| p.name.text.as_str())
        .collect();
    // The edges of each node: to a node, or to a data input that is no node.
    let mut edges: Vec<Vec<Result<usize, usize>>> = Vec::with_capacity(exprs.len());
    for es in exprs {
        let mut rs = Vec::new();
        for e in es {
            reads(e, &mut rs);
        }
        edges.push(
            rs.into_iter()
                .filter_map(|r| match (nodes.get(&r), r) {
                    (Some(&j), _) => Some(Ok(j)),
                    (None, Read::Name(n)) => inputs.get(n).map(|&k| Err(k)),
                    (None, Read::Out(..)) => None,
                })
                .collect(),
        );
    }
    let mut stamp = vec![usize::MAX; exprs.len()];
    let mut seen = vec![usize::MAX; names.len()];
    let mut out = Vec::new();
    for (o, p) in m.ports.iter().filter(|p| p.dir == Dir::Output).enumerate() {
        let mut found = Vec::new();
        let mut stack: Vec<usize> = nodes
            .get(&Read::Name(&p.name.text))
            .copied()
            .into_iter()
            .collect();
        while let Some(j) = stack.pop() {
            if stamp[j] == o {
                continue;
            }
            stamp[j] = o;
            for &edge in &edges[j] {
                count(1);
                match edge {
                    Ok(k) if stamp[k] != o => stack.push(k),
                    Err(k) if seen[k] != o => {
                        seen[k] = o;
                        found.push(k);
                    }
                    _ => {}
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
    out
}
