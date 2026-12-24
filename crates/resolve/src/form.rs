// SPDX-License-Identifier: Apache-2.0
//! The short form of a call (ADR 0043, design section 5.6), as Lean `Resolve.Form`. The resolver
//! gives the form of each function once, and pass 4 and pass 5 read it.

use crate::{Decl, DeclId, Kind, Prelude, Target};
use parse::ast::{Expr, NodeId, Param, ParamMode, TypeExpr};
use std::collections::BTreeMap;

/// The short form of a function with an inferable parameter. The short form has one argument for
/// each parameter that is not inferable, and they bind in parameter order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Form {
    /// For each inferable parameter: the index of its first source, and the name node of the
    /// first deducible occurrence of the parameter in the type of that source.
    entries: Vec<Option<(usize, NodeId)>>,
    /// The names of the inferable parameters, in parameter order.
    names: Vec<String>,
    /// The parameters that are not inferable, in parameter order.
    kept: Vec<usize>,
    /// For each parameter, the inferable parameters that its type names at any position.
    named: Vec<Vec<usize>>,
    /// The index of each inferable parameter by its declaration.
    index: BTreeMap<DeclId, usize>,
}

impl Form {
    /// True if `got` arguments select the short form.
    #[must_use]
    pub fn short(&self, got: usize) -> bool {
        got == self.kept.len()
    }

    /// The parameters of the short form, in parameter order.
    #[must_use]
    pub fn kept(&self) -> &[usize] {
        &self.kept
    }

    /// The place of the parameter `b` in the short form: the number of parameters before it
    /// that the short form keeps.
    #[must_use]
    pub fn at(&self, b: usize) -> usize {
        self.kept.iter().take_while(|&&k| k < b).count()
    }

    /// For the inferable parameter `k`: its first source, and the name node of the first
    /// deducible occurrence of the parameter in the type of that source.
    #[must_use]
    pub fn first(&self, k: usize) -> Option<(usize, NodeId)> {
        self.entries.get(k).copied().flatten()
    }

    /// The index of the inferable parameter that the declaration `d` declares, if there is one.
    #[must_use]
    pub fn inferable(&self, d: DeclId) -> Option<usize> {
        self.index.get(&d).copied()
    }

    /// The inferable parameters that the type of the parameter `j` names, in parameter order.
    #[must_use]
    pub fn named(&self, j: usize) -> &[usize] {
        self.named.get(j).map_or(&[], Vec::as_slice)
    }

    /// The `S007` text "Arity of a call with inferable parameters" of design section 6.2 for the
    /// callee `f` with `got` arguments.
    #[must_use]
    pub fn short_arity_text(&self, f: &str, got: usize) -> String {
        let ps = name_list(&self.names);
        format!(
            "`{f}` takes {} argument(s), or {} without {ps}, but it has {got}; pass one argument \
             for each parameter, or leave out exactly {ps}",
            self.entries.len(),
            self.kept.len()
        )
    }
}

/// The names `ps` in a message, each in backticks: `` `A` ``, `` `A` and `B` ``, or
/// `` `T`, `N`, and `W` `` (design section 6.2).
fn name_list(ps: &[String]) -> String {
    let quoted: Vec<String> = ps.iter().map(|p| format!("`{p}`")).collect();
    match quoted.as_slice() {
        [] => String::new(),
        [a] => a.clone(),
        [a, b] => format!("{a} and {b}"),
        [rest @ .., z] => format!("{}, and {z}", rest.join(", ")),
    }
}

/// The name nodes in the deducible positions of a type expression, in pre-order, with the
/// declarations that they name (design section 5.6, **Deducible position**). A length, a width,
/// and a static argument of a struct specialization are expressions, so `expr` reads the same
/// forms in an expression: a name, `[T; N]`, `UInt[W]`, `SInt[W]`, and `P[...]`.
struct Deducible<'a> {
    names: &'a BTreeMap<NodeId, Target>,
    decls: &'a [Decl],
    found: Vec<(DeclId, NodeId)>,
}

impl Deducible<'_> {
    /// The deducible arguments of the index `base[args]`: the width of `UInt[W]` and `SInt[W]`,
    /// and each argument of a struct specialization.
    fn index(&mut self, base: Option<NodeId>, args: &[Expr]) {
        let parts = match base.and_then(|id| self.names.get(&id)) {
            Some(Target::Prelude(Prelude::UInt | Prelude::SInt)) => args.len() == 1,
            Some(Target::Decl(d)) => self.decls.get(d.0).is_some_and(|x| x.kind == Kind::Struct),
            _ => false,
        };
        if parts {
            for arg in args {
                self.expr(arg);
            }
        }
    }

    fn name(&mut self, id: NodeId) {
        if let Some(Target::Decl(d)) = self.names.get(&id) {
            self.found.push((*d, id));
        }
    }

    fn ty(&mut self, t: &TypeExpr) {
        match t {
            TypeExpr::Name { id, .. } => self.name(*id),
            TypeExpr::Array { elem, len, .. } => {
                self.ty(elem);
                self.expr(len);
            }
            TypeExpr::Index { base, args, .. } => {
                let base = match &**base {
                    TypeExpr::Name { id, .. } => Some(*id),
                    _ => None,
                };
                self.index(base, args);
            }
            TypeExpr::Tuple { elems, .. } => {
                for elem in elems {
                    self.ty(elem);
                }
            }
            _ => {}
        }
    }

    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Name { id, .. } => self.name(*id),
            Expr::ArrayType { elem, len, .. } => {
                self.ty(elem);
                self.expr(len);
            }
            Expr::Index { base, args, .. } => {
                let base = match &**base {
                    Expr::Name { id, .. } => Some(*id),
                    _ => None,
                };
                self.index(base, args);
            }
            _ => {}
        }
    }
}

/// The form of a function with the resolved parameters `params`, or `None` when it has no
/// inferable parameter (design section 5.6, **Inferable parameter**). A source is a parameter
/// without the written `comptime` mark. `uses[j]` holds the parameters that the type of the
/// parameter `j` names, at any position.
pub(crate) fn of(
    params: &[Param],
    uses: &[Vec<DeclId>],
    names: &BTreeMap<NodeId, Target>,
    decls: &[Decl],
) -> Option<Form> {
    let ids: Vec<Option<DeclId>> = params
        .iter()
        .map(|q| match names.get(&q.name.id) {
            Some(Target::Decl(d)) => Some(*d),
            _ => None,
        })
        .collect();
    let sources: Vec<(usize, Vec<(DeclId, NodeId)>)> = params
        .iter()
        .enumerate()
        .filter(|(_, q)| q.mode != ParamMode::Comptime)
        .map(|(j, q)| {
            let mut walk = Deducible {
                names,
                decls,
                found: Vec::new(),
            };
            walk.ty(&q.ty);
            (j, walk.found)
        })
        .collect();
    let entries: Vec<Option<(usize, NodeId)>> = params
        .iter()
        .zip(&ids)
        .map(|(q, id)| {
            let id = (*id)?;
            if q.mode != ParamMode::Comptime {
                return None;
            }
            sources
                .iter()
                .find_map(|(j, found)| found.iter().find(|(d, _)| *d == id).map(|(_, n)| (*j, *n)))
        })
        .collect();
    let inferable: Vec<usize> = (0..entries.len())
        .filter(|&k| entries.get(k).is_some_and(Option::is_some))
        .collect();
    if inferable.is_empty() {
        return None;
    }
    let inferable_names = inferable
        .iter()
        .filter_map(|&k| params.get(k).map(|q| q.name.name.clone()))
        .collect();
    let kept = (0..entries.len())
        .filter(|&k| entries.get(k).is_some_and(Option::is_none))
        .collect();
    let by_type = (0..params.len())
        .map(|j| {
            let seen = uses.get(j).map_or(&[][..], Vec::as_slice);
            inferable
                .iter()
                .copied()
                .filter(|&k| {
                    ids.get(k)
                        .copied()
                        .flatten()
                        .is_some_and(|d| seen.contains(&d))
                })
                .collect()
        })
        .collect();
    let index = inferable
        .iter()
        .filter_map(|&k| ids.get(k).copied().flatten().map(|d| (d, k)))
        .collect();
    Some(Form {
        entries,
        names: inferable_names,
        kept,
        named: by_type,
        index,
    })
}
