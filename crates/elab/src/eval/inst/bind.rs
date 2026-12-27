// SPDX-License-Identifier: Apache-2.0
//! The binding rule of the resources and the texts of `S018` (Lean `Elab`, section 6.2 of the
//! front-end spec). A record of `S018` holds symbols, item indices, and positions, so a binding
//! records in constant work, and the winner renders its text once.

use super::design::{Bind, Here, Sink};
use super::work::{Bound, Parts};
use crate::Code;
use crate::agg::Agg;
use crate::eval::{Evaluator, Res, fail};
use crate::hw::{Handle, Kind, Port, Val};
use crate::names::{PathId, Step, Sym, entry_text};
use crate::ops::str_text;
use crate::types::{Ty, TyId};
use parse::ast::{Item, Pos};
use std::collections::BTreeSet;

/// A resource in an `S018` text (section 6.2): an own resource by its source name, or the input
/// `port` of the child number `child`, which renders as `u.p`. The key of a family entry renders
/// as `x[k]`. An own output (the flag) and a child input have their public name, with the limit of
/// a string in a message.
#[derive(Clone, Copy)]
pub(super) enum Subject {
    Own(Sym, Option<u32>, bool),
    Input {
        child: usize,
        port: Sym,
        key: Option<u32>,
    },
}

/// The data of an `S018` text of section 6.2. A binding or a port call records it with no walk.
/// It holds symbols, indices, positions, and the item `h` of a helper. Its text renders once,
/// for the error that wins. `write` is true for `write_port`. `part` is the source form of a part
/// after its resource, empty for the whole resource.
#[derive(Clone)]
pub(super) enum Breach {
    Second {
        r: Subject,
        part: String,
        b: Pos,
        d: Pos,
    },
    SecondIn {
        r: Subject,
        part: String,
        h: usize,
    },
    /// An own resource with no binding. An output with an `as` key also names its binder.
    Unbound(Subject, Option<Sym>),
    /// The first child with a free input, by its number, with the free input.
    Input(usize, Option<(Sym, Option<u32>)>),
    NoPort {
        mem: usize,
        write: bool,
    },
    Port {
        mem: usize,
        write: bool,
        b: Pos,
    },
    PortIn {
        mem: usize,
        write: bool,
        h: usize,
    },
}

/// A part of a resource that a `:=` target selects (Lean `Piece`): the numbers of its path and its
/// leaf steps from the resource, and its type. The whole resource has empty lists.
#[derive(Clone)]
pub(in crate::eval) struct Piece {
    pub keys: Vec<usize>,
    pub steps: Vec<Step>,
    pub ty: TyId,
}

impl Piece {
    /// The whole resource of the type `ty`.
    pub(in crate::eval) fn whole(ty: TyId) -> Piece {
        Piece {
            keys: Vec::new(),
            steps: Vec::new(),
            ty,
        }
    }
}

/// The target of a `:=` binding: a part of an own resource of the type `ty`, or of the input
/// `port` of a child. It refers, so it charges nothing.
#[derive(Clone)]
pub(in crate::eval) enum Target {
    Own {
        kind: Kind,
        id: usize,
        ty: TyId,
        path: PathId,
        piece: Piece,
    },
    Child {
        inst: usize,
        path: PathId,
        port: Port,
        piece: Piece,
    },
}

impl Target {
    /// The part of the resource that the target names.
    pub(in crate::eval) fn piece(&self) -> &Piece {
        match self {
            Target::Own { piece, .. } | Target::Child { piece, .. } => piece,
        }
    }
}

impl Evaluator<'_> {
    /// A resource that needs one binding. An output has the `binder` of its `as` key for its
    /// `S018` text. The result is its handle.
    pub(super) fn resource(
        &mut self,
        kind: Kind,
        path: PathId,
        tid: TyId,
        pos: Pos,
        (name, key): (Sym, Option<u32>),
        binder: Option<Sym>,
    ) -> Val {
        let id = self
            .elab
            .work
            .add_need((name, key), (kind, tid), binder, pos);
        Val::Handle(Handle::Res {
            kind,
            id,
            ty: tid,
            path,
        })
    }

    /// The function whose body runs, the `{h}` of the `S018` texts of a helper (section 6.2). A
    /// module body gives none.
    pub(super) fn helper(&self) -> Option<usize> {
        matches!(self.file.ast().get(self.item), Some(Item::Fn { .. })).then_some(self.item)
    }

    /// The `S018` data of a second binding or a second port call at `pos`, whose first one is at
    /// `first.0` in the call frame `first.1`. When both are at `pos`, one `:=` or call runs
    /// again. When the first one ran in another call, the text names the function. A repeat in
    /// one call keeps the plain text (section 6.2).
    pub(super) fn again(&self, pos: Pos, first: Here) -> Option<usize> {
        if first.0 == pos && first.1 != self.call {
            self.helper()
        } else {
            None
        }
    }

    /// Records the second port call of the memory number `id` at `pos`, if its first call of
    /// that kind exists. The result tells if the call is a second one.
    pub(in crate::eval) fn second_call(&mut self, pos: Pos, id: usize, write: bool) -> bool {
        let Some(mem) = self.mem(id) else {
            return false;
        };
        let Some(b) = (if write { mem.write_at } else { mem.read_at }) else {
            return false;
        };
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Seconds, 1);
        let x = match self.again(pos, b) {
            Some(h) => Breach::PortIn { mem: id, write, h },
            None => Breach::Port {
                mem: id,
                write,
                b: b.0,
            },
        };
        self.elab.work.record_breach(pos, x);
        true
    }

    /// The `S018` data of the second binding at `pos` of the part `part` of the resource
    /// `subject`, whose first binding is at `first` and whose declaration is at `decl`.
    pub(super) fn second_binding(
        &self,
        pos: Pos,
        (subject, part): (Subject, String),
        first: Here,
        decl: Pos,
    ) -> Breach {
        match self.again(pos, first) {
            Some(h) => Breach::SecondIn {
                r: subject,
                part,
                h,
            },
            None => Breach::Second {
                r: subject,
                part,
                b: first.0,
                d: decl,
            },
        }
    }

    /// Records the binding of `t` to `value` at `pos`. A binding whose part overlaps an earlier
    /// binding of its resource is an `S018`, the second binding of the part. Only the first such
    /// binding of a resource records it, so a third binding of one resource records nothing.
    pub(super) fn bind_target(&mut self, pos: Pos, t: Target, value: Agg) {
        let keys = t.piece().keys.clone();
        let part = t.piece().steps.clone();
        let bound = Bound {
            keys: keys.clone(),
            site: (pos, self.call),
            leaves: self
                .tys
                .meta(t.piece().ty)
                .leaves
                .to_u64()
                .unwrap_or(u64::MAX),
        };
        let sink = match t {
            Target::Own {
                kind, id, ty, path, ..
            } => {
                if let Some(n) = self.elab.work.need(id) {
                    let subject = Subject::Own(n.name, n.key, n.kind == Kind::Output);
                    let x = if n.parts.clash {
                        None
                    } else {
                        n.parts.overlap(&keys).map(|e| {
                            self.second_binding(pos, (subject, String::new()), e.site, n.pos)
                        })
                    };
                    let clash = x.is_some();
                    if let Some(x) = x {
                        self.elab.work.record_breach(pos, x);
                    }
                    if let Some(parts) = self.elab.work.need_parts(id) {
                        parts.add(bound, clash);
                    }
                }
                let ty = self.tys.get(ty).clone();
                Sink::Own {
                    kind,
                    ty,
                    path,
                    part,
                }
            }
            Target::Child {
                inst, path, port, ..
            } => {
                let parts = self.elab.work.input_parts(inst, port.id());
                let earlier = if parts.clash {
                    None
                } else {
                    parts.overlap(&keys).cloned()
                };
                let clash = earlier.is_some();
                if let Some(e) = earlier {
                    let decl = self.elab.work.child(inst).map_or(pos, |child| child.pos);
                    let subject = Subject::Input {
                        child: inst,
                        port: port.sym,
                        key: port.key,
                    };
                    let x = self.second_binding(pos, (subject, String::new()), e.site, decl);
                    self.elab.work.record_breach(pos, x);
                }
                self.elab
                    .work
                    .input_parts(inst, port.id())
                    .add(bound, clash);
                let ty = self.tys.get(port.ty).clone();
                Sink::Child {
                    index: inst,
                    inst: path,
                    port: port.sym,
                    key: port.key,
                    ty,
                    part,
                }
            }
        };
        self.elab.work.add_bind(Bind { sink, value, pos });
    }

    /// The binding rule at the end of a body (Lean `bindings`). A missing binding of an own
    /// resource is at its declaration, and one of a child input is at the `instance` statement.
    /// The inputs with a binding of each child, counted at the end of the body, select the first
    /// child with a free input, so the search reads only the interface of that child. The records
    /// compete by position, and the text of the winner renders once (section 6.2).
    pub(super) fn bindings(&self) -> Res<()> {
        let work = &self.elab.work;
        let mut first = work.dup().cloned();
        let mut first_of = |at: Pos, x: Breach| {
            if first.as_ref().is_none_or(|(q, _)| at < *q) {
                first = Some((at, x));
            }
        };
        for need in work.needs() {
            if self.uncovered(need.ty, &need.parts).is_some() {
                let subject = Subject::Own(need.name, need.key, need.kind == Kind::Output);
                first_of(need.pos, Breach::Unbound(subject, need.binder));
            }
        }
        for (k, mem) in work.mems().iter().enumerate() {
            if mem.read.is_none() || mem.write.is_none() {
                let x = Breach::NoPort {
                    mem: k,
                    write: mem.read.is_some(),
                };
                first_of(mem.pos, x);
            }
        }
        let mut covered = vec![0usize; work.children().len()];
        for (&(k, id), parts) in work.inputs() {
            let port = self.child_port_decl(k, id);
            if let Some(q) = port
                && self.uncovered(q.ty, parts).is_none()
                && let Some(n) = covered.get_mut(k)
            {
                *n += 1;
            }
        }
        let mut free: Option<(Pos, usize)> = None;
        for (k, child) in work.children().iter().enumerate() {
            let inputs = self.elab.done.get(child.inst).map_or(0, |i| i.iface.inputs);
            if covered.get(k).copied().unwrap_or(0) < inputs
                && free.is_none_or(|(at, _)| child.pos < at)
            {
                free = Some((child.pos, k));
            }
        }
        if let Some((at, k)) = free {
            first_of(at, self.free_input(k));
        }
        let Some((pos, x)) = first else {
            return Ok(());
        };
        fail(Code::S018, pos, self.breach_text(x))
    }

    /// The input port with the identity `id` of the child number `k`.
    fn child_port_decl(&self, k: usize, id: crate::hw::PortId) -> Option<&Port> {
        let child = self.elab.work.child(k)?;
        self.elab.done.get(child.inst)?.iface.ports.get(&id)
    }

    /// The `S018` data of the first child number `k` with a free input: its free input with the
    /// first source position.
    fn free_input(&self, k: usize) -> Breach {
        let work = &self.elab.work;
        let empty = Parts::default();
        let iface = work
            .child(k)
            .and_then(|child| self.elab.done.get(child.inst))
            .map(|i| &i.iface);
        let found = iface.and_then(|i| {
            i.ports
                .values()
                .filter_map(|q| {
                    let parts = work.input(k, q.id()).unwrap_or(&empty);
                    let keys = self.uncovered(q.ty, parts)?;
                    q.input.then_some((q, keys))
                })
                .min_by_key(|(q, _)| (q.pos.line, q.pos.col, q.order))
        });
        Breach::Input(k, found.map(|(q, _)| (q.sym, q.key)))
    }

    /// The number of the parts of the type `t` and the type of its part `k` (Lean `freePart`): the
    /// elements of an array and of a tuple, and the fields of a struct.
    fn nth_part(&self, t: TyId, k: u64) -> Option<(u64, TyId)> {
        match self.tys.get(t) {
            Ty::Array(e, n) => Some((n.to_u64().unwrap_or(u64::MAX), *e)),
            Ty::Tuple(ts) => {
                let u = ts.get(usize::try_from(k).ok()?).copied()?;
                Some((ts.len() as u64, u))
            }
            _ => {
                let types = self.tys.parts(t)?.types;
                let u = types.get(usize::try_from(k).ok()?).copied()?;
                Some((types.len() as u64, u))
            }
        }
    }

    /// The first free part of a resource of the type `ty` with the bindings `parts` (Lean
    /// `uncovered`). A free part has a leaf, no bound leaf, and a bound leaf in its enclosing part,
    /// first in the declaration order of the fields and the elements. A resource without a
    /// binding, and one without a bound leaf, gives the empty path. Before an overlap the bound
    /// parts are disjoint, so the marks tell a full cover in constant work. Else the walk runs
    /// with its own stack, and it reads the parts of a container lazily: it runs only for an
    /// error (cost spec, **Part binding**).
    fn uncovered(&self, ty: TyId, parts: &Parts) -> Option<Vec<usize>> {
        if parts.list.is_empty() {
            return Some(Vec::new());
        }
        let total = self.tys.meta(ty).leaves.to_u64().unwrap_or(u64::MAX);
        if !parts.clash && parts.marked == total {
            return None;
        }
        // A set of the bound paths lets each visit read only the prefixes of its path and the
        // first path at or after it, so the walk stays linear in the parts that it visits.
        let bound: BTreeSet<&[usize]> = parts
            .list
            .iter()
            .filter(|b| b.leaves > 0)
            .map(|b| b.keys.as_slice())
            .collect();
        let visit = |here: &[usize], t: TyId| {
            let covered =
                (0..=here.len()).any(|i| here.get(..i).is_some_and(|p| bound.contains(p)));
            let below = bound
                .range(here..)
                .next()
                .is_some_and(|b| b.starts_with(here));
            if self.tys.meta(t).leaves.is_zero() || covered {
                Visit::Covered
            } else if !below {
                Visit::Free
            } else {
                Visit::Down
            }
        };
        let mut here: Vec<usize> = Vec::new();
        match visit(&here, ty) {
            Visit::Covered => return None,
            Visit::Free => return Some(here),
            Visit::Down => {}
        }
        // Each frame holds a container type and the number of its next part.
        let mut stack: Vec<(TyId, u64)> = vec![(ty, 0)];
        while let Some(&(t, k)) = stack.last() {
            let next = self.nth_part(t, k).filter(|(count, _)| k < *count);
            let Some((_, u)) = next else {
                stack.pop();
                here.pop();
                continue;
            };
            if let Some(frame) = stack.last_mut() {
                frame.1 = k + 1;
            }
            here.push(usize::try_from(k).unwrap_or(usize::MAX));
            match visit(&here, u) {
                Visit::Covered => {
                    here.pop();
                }
                Visit::Free => return Some(here),
                Visit::Down => stack.push((u, 0)),
            }
        }
        None
    }

    /// The text of the resource `r` in an `S018` text: an own resource by its source name, or
    /// `u.p` for a child input.
    fn subject_name(&self, r: Subject) -> String {
        let sym_text = |sym: Sym| self.syms.texts.get(sym).map_or("", String::as_str);
        match r {
            Subject::Own(sym, key, true) => str_text(&entry_text(sym_text(sym), key)),
            Subject::Own(sym, key, false) => entry_text(sym_text(sym), key),
            Subject::Input { child, port, key } => {
                let u = self.elab.work.child(child).map_or("", |c| c.name.as_str());
                format!("{u}.{}", str_text(&entry_text(sym_text(port), key)))
            }
        }
    }

    /// The `S018` text of the first free input `port` of the child number `k` (section 6.2).
    fn free_input_text(&self, k: usize, port: Option<(Sym, Option<u32>)>) -> String {
        let name = port.map_or_else(String::new, |(sym, key)| {
            let text = self.syms.texts.get(sym).map_or("", String::as_str);
            str_text(&entry_text(text, key))
        });
        let inst = self.elab.work.child(k).map_or("", |c| c.name.as_str());
        format!(
            "the input `{name}` of the instance `{inst}` has no binding; \
             bind it with `{inst}.{name} := ...;`"
        )
    }

    /// The text of the `S018` data `x` (section 6.2).
    pub(super) fn breach_text(&self, x: Breach) -> String {
        let work = &self.elab.work;
        let sym_text = |sym: Sym| self.syms.texts.get(sym).map_or("", String::as_str);
        let at = |p: Pos| format!("{}:{}", p.line, p.col);
        let subject = |r: Subject| self.subject_name(r);
        let mem_name = |k: usize| work.mem(k).map_or("", |m| sym_text(m.name));
        let item = |h: usize| self.item_name(h);
        let text = match x {
            Breach::Second { r, part, b, d } => format!(
                "`{}` has a second binding; the first binding is at {}, and the declaration is \
                 at {}; remove one of the two bindings",
                subject(r) + &part,
                at(b),
                at(d)
            ),
            Breach::SecondIn { r, part, h } => format!(
                "`{}` has a second binding, because the `:=` in `{}` runs again for it; run \
                 the `:=` once for each resource, for example with one call of `{}` for each",
                subject(r) + &part,
                item(h),
                item(h)
            ),
            Breach::Unbound(r, Some(binder)) => format!(
                "the output `{}` has no binding; bind its binder with `{} := ...;`, or remove its \
                 declaration",
                subject(r),
                sym_text(binder)
            ),
            Breach::Unbound(r, None) => {
                let r = subject(r);
                format!(
                    "`{r}` has no binding; bind it with `{r} := ...;`, or remove its declaration"
                )
            }
            Breach::Input(k, port) => self.free_input_text(k, port),
            Breach::NoPort { mem, write: false } => format!(
                "the memory `{}` has no `read_port`; call `read_port` on it once, or remove the \
                 memory",
                mem_name(mem)
            ),
            Breach::NoPort { mem, write: true } => format!(
                "the memory `{}` has no `write_port`; call `write_port` on it once, with the \
                 enable `false` when no logic writes the memory, or remove the memory",
                mem_name(mem)
            ),
            Breach::Port {
                mem,
                write: false,
                b,
            } => format!(
                "the memory `{}` has a second `read_port`; the first call is at {}; call \
                 `read_port` once and keep its response in a `let`",
                mem_name(mem),
                at(b)
            ),
            Breach::Port {
                mem,
                write: true,
                b,
            } => format!(
                "the memory `{}` has a second `write_port`; the first call is at {}; make one \
                 call, and select its address, data, and enable with a hardware `if`",
                mem_name(mem),
                at(b)
            ),
            Breach::PortIn {
                mem,
                write: false,
                h,
            } => format!(
                "the memory `{}` has a second `read_port`, because the call in `{}` runs again \
                 for it; run the call once for each memory, for example with one call of `{}` \
                 for each",
                mem_name(mem),
                item(h),
                item(h)
            ),
            Breach::PortIn {
                mem,
                write: true,
                h,
            } => format!(
                "the memory `{}` has a second `write_port`, because the call in `{}` runs again \
                 for it; run the call once for each memory, for example with one call of `{}` \
                 for each",
                mem_name(mem),
                item(h),
                item(h)
            ),
        };
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::TextBytes, text.len() as u64);
        text
    }
}

/// The state of a part in the walk of `uncovered`: covered by a binding or without a leaf, free,
/// or with bound parts below it.
enum Visit {
    Covered,
    Free,
    Down,
}
