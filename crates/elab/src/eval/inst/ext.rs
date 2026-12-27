// SPDX-License-Identifier: Apache-2.0
//! The run of an extern module and the checks of its entry in the dependency map, as Lean
//! `Eval.instantiate` and `Elab.externChecks` define them (section 5.6 of the front-end spec).
//!
//! An extern runs its body at each `instance` statement, in the mode `Ext`, with its external
//! name as its emitted name. Its outputs need no binding. Then come, in this order: the clock and
//! the domain, the `deps` field, the clock name and the reset name against the ports, the ports
//! against an earlier extern of the same key, and the emission. Each run charges the bytes of the
//! external name before the emission, and the `deps` field charges 1 for each name.

use super::design::{Body, Iface, Inst};
use super::work::Work;
use super::{Evaluator, ROOT, Res, fail};
use crate::Code;
use crate::eval::{Emitted, Mode, Stop, at, type_pos};
use crate::names::Name;
use crate::types::{Ty, TyId};
use crate::value::{InstantiationId, copy_text};
use parse::ast::{Ident, Item, Pos, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

/// The first emission of an emitted name (section 5.6): a module, or an extern with its key.
/// Each holds the index of its module item, so the source name and the key render only in the
/// error that wins. Each has the position of its `instance` statement or of the top selection.
pub(super) enum Emission {
    Module { item: usize, pos: Pos },
    Extern { item: usize, pos: Pos },
}

/// The first extern of a key: its done index and the position of its `instance` statement. Its
/// done interface holds its ports in the order of the port layout.
pub(super) struct Shared {
    done: usize,
    pos: Pos,
}

/// The `S010` text "Extern port type".
fn extern_type_text(x: &str, t: &str) -> String {
    format!(
        "the port `{x}` of an extern module has the type `{t}`; give it the type `Bool`, \
         `UInt[N]`, or `SInt[N]` in this slice"
    )
}

/// The `S022` text "Keyword port of an extern".
fn keyword_port_text(x: &str) -> String {
    format!(
        "the port `{x}` of an extern module is a core keyword, so its core name changes; choose a \
         port name that is not a core keyword"
    )
}

/// The `S023` text "Extern port in `deps`".
fn deps_port_text(k: &str, u: &str, m: &str) -> String {
    format!(
        "the extern `\"{k}\"` lists `{u}` in its dependencies, but `{m}` has no such port; fix \
         the map entry, or declare the port"
    )
}

/// The `S023` text "Input as an output".
fn input_as_output_text(k: &str, u: &str, m: &str) -> String {
    format!(
        "the extern `\"{k}\"` lists the input `{u}` of `{m}` as an output in its dependencies; \
         list each output once, with its inputs after it"
    )
}

/// The `S023` text "Output as an input".
fn output_as_input_text(k: &str, u: &str, m: &str) -> String {
    format!(
        "the extern `\"{k}\"` lists the output `{u}` of `{m}` as an input in its dependencies; \
         list only inputs in the inner list of an output"
    )
}

/// The `S023` text "Output listed twice".
fn output_twice_text(k: &str, u: &str) -> String {
    format!(
        "the extern `\"{k}\"` lists the output `{u}` twice in its dependencies; give each output \
         one list"
    )
}

/// The `S023` text "Input listed twice".
fn input_twice_text(k: &str, u: &str) -> String {
    format!("the extern `\"{k}\"` lists the input `{u}` twice for one output; list each input once")
}

/// The `S023` text "Extern without clock".
fn no_clock_text(m: &str, d: &str, k: &str) -> String {
    format!(
        "the extern module `{m}` has the domain `{d}`, but the entry of `\"{k}\"` has no clock \
         port; add `(clock NAME)` to the entry"
    )
}

/// The `S023` text "Extern domains": the extern `m` has `n` domains, and its entry of the key
/// `k` has the form of slice 5b.
fn extern_domains_text(m: &str, n: usize, k: &str) -> String {
    format!(
        "the extern module `{m}` has {n} domains, but the entry of `\"{k}\"` does not give them \
         in the order of its clause; give one `(domain NAME ...)` field for each of two or more \
         domains, else `(clock ...)` and `(reset ...)`"
    )
}

/// The `S023` text "Extern clock without domain".
fn clock_no_domain_text(m: &str, k: &str) -> String {
    format!(
        "the extern module `{m}` has no domain, but the entry of `\"{k}\"` names a clock or a \
         reset port; empty `(clock)` and `(reset)`, or give the extern a domain"
    )
}

/// The `S023` text "Crossing domains".
fn crossing_domains_text(input: &str, key: &str, from: &str, to: &str, module: &str) -> String {
    format!(
        "the crossing of `{input}` in `\"{key}\"` goes from `{from}` to `{to}`, but `{module}` has \
         no two such different domains; name two different domains of the clause of `{module}`"
    )
}

/// The `S023` text "Crossing input".
fn crossing_input_text(k: &str, u: &str, m: &str, e: &str) -> String {
    format!(
        "the crossing of `\"{k}\"` names `{u}`, but `{m}` has no input `{u}` in the domain `{e}`; \
         name an input that `{m}` declares with `in {e}`"
    )
}

/// The `S023` text "Crossing input twice".
fn crossing_twice_text(k: &str, u: &str) -> String {
    format!(
        "the entry of `\"{k}\"` has two crossings of the input `{u}`; keep one crossing for each \
         input"
    )
}

/// The `S024` text "Crossing input in a path".
fn crossing_path_text(m: &str, u: &str, q: &str, k: &str) -> String {
    format!(
        "the extern module `{m}` lists the crossing input `{u}` in the dependencies of the output \
         `{q}`; a crossing input feeds only state, so remove `{u}` from the dependencies of `{q}` \
         in `\"{k}\"`"
    )
}

/// The `S024` text "Extern path across domains".
fn path_across_text(
    module: &str,
    input: &str,
    from: &str,
    output: &str,
    to: &str,
    key: &str,
) -> String {
    format!(
        "the extern module `{module}` lists the input `{input}` of the domain `{from}` in the \
         dependencies of the output `{output}` of the domain `{to}`; remove the input from the \
         dependencies of `{output}` in `\"{key}\"`, or give both ports one domain"
    )
}

/// The `S019` text "External name taken". `b` is the position of the first emission.
fn external_taken_text(n: &str, k: &str, x: &str, b: Pos) -> String {
    format!(
        "the external name `{n}` of `\"{k}\"` is also the emitted name of `{x}` at {}:{}; give \
         the extern another name in the map, or rename the module",
        b.line, b.col
    )
}

/// The `S019` text "Module name of an extern". `b` is the position of the first emission.
fn module_of_extern_text(n: &str, x: &str, k: &str, b: Pos) -> String {
    format!(
        "the emitted name `{n}` of `{x}` is also the external name of `\"{k}\"` at {}:{}; \
         rename the module, or give the extern another name in the map",
        b.line, b.col
    )
}

/// The `S019` text "Extern port name taken".
fn port_taken_text(r: &str, n: &str, k: &str, m: &str) -> String {
    format!(
        "the {r} name `{n}` in the entry of `\"{k}\"` is also a port of `{m}`; rename the port, \
         or change the name in the map"
    )
}

/// The `S019` text "Two interfaces of one key". `b` is the first `instance` statement of the key.
fn two_interfaces_text(k: &str, b: Pos) -> String {
    format!(
        "the extern `\"{k}\"` has other ports here than at {}:{}; declare one interface for each \
         key",
        b.line, b.col
    )
}

impl<'a> Evaluator<'a> {
    /// `S019` at `pos` if the emitted name `text` of the module `module` is taken: by another
    /// instantiation, or by the external name of an extern.
    pub(super) fn check_name(&self, pos: Pos, text: &str, module: &str) -> Res<()> {
        match self.elab.names.get(text) {
            Some(Emission::Extern { item, pos: first }) => {
                let key = &self.entry_of(*item)?.key;
                fail(
                    Code::S019,
                    pos,
                    module_of_extern_text(text, module, key, *first),
                )
            }
            Some(Emission::Module { .. }) => fail(
                Code::S019,
                pos,
                format!("two instantiations have the emitted name `{text}`"),
            ),
            None => Ok(()),
        }
    }

    /// The entry of the map of the extern module item `i`. The resolver gives each extern
    /// module an entry or fails with `S003`, so an extern without one is a defect.
    fn entry_of(&self, i: usize) -> Res<&'a package::Extern> {
        let file = self.file;
        file.extern_entry(i)
            .ok_or_else(|| Stop::Defect(format!("the extern module item {i} has no entry")))
    }

    /// The source name of the module item `i`. An emission holds the index of a module item,
    /// so another item is a defect.
    fn source_name(&self, i: usize) -> Res<&'a str> {
        let file = self.file;
        match file.ast().get(i) {
            Some(Item::Module { name, .. }) => Ok(&name.name),
            _ => Err(Stop::Defect(format!("the item {i} is no module"))),
        }
    }

    /// The checks of a scalar port of an extern body, with the type `t` written at `ty`
    /// (section 5.6): a scalar type (`S010`), then a name that is no core keyword (`S022`).
    pub(in crate::eval) fn extern_port(&self, ty: &TypeExpr, name: &Ident, t: TyId) -> Res<()> {
        if !matches!(self.tys.get(t), Ty::Bool | Ty::UInt(_) | Ty::SInt(_)) {
            return fail(
                Code::S010,
                type_pos(ty),
                extern_type_text(&name.name, &self.tys.text(t)),
            );
        }
        if core_ir::text::is_keyword(&name.name) {
            return fail(Code::S022, name.pos, keyword_port_text(&name.name));
        }
        Ok(())
    }

    /// The instantiation of the extern module item `i`, for the statement at `pos`. The body
    /// runs at each instantiation, and its fuel belongs to the parent. The result is the index of
    /// the done extern of the key of the entry of `i`.
    pub(super) fn instantiate_extern(&mut self, pos: Pos, i: usize) -> Res<usize> {
        let entry = self.entry_of(i)?;
        let file = self.file;
        let Some(Item::Module {
            pos: mp,
            name: module,
            domains,
            body,
            ..
        }) = file.ast().get(i)
        else {
            return fail(Code::S010, pos, "an instance needs a module".to_owned());
        };
        let table = self.module_domains(domains.as_deref())?;
        let parent = std::mem::replace(&mut self.elab.work, Work::new(table, i));
        let naming = std::mem::take(&mut self.naming);
        let start = self.fuel.left();
        // The records of the body name the extern by its external name. The entry holds the
        // text, so the run copies no name before the charge of its bytes.
        self.emitted.push(Emitted::Extern(i));
        let outer = (
            self.inst.replace(self.emitted.len() - 1),
            std::mem::take(&mut self.calls),
            std::mem::take(&mut self.call),
            self.mode.replace(Mode::Ext(i)),
        );
        let ran = self.nested(pos, |ev| {
            ev.in_frame(None, |ev| ev.in_item(i, ROOT, |ev| ev.block(*mp, body)))
        });
        (self.inst, self.calls, self.call, self.mode) = outer;
        self.naming = naming;
        ran?;
        let used = start - self.fuel.left();
        let (body, publics, _) = std::mem::replace(&mut self.elab.work, parent).close();
        self.elab.work.charge_child(used);
        let names: Vec<&str> = match domains {
            None => vec!["clock"],
            Some(ds) => ds.iter().map(|d| d.name.as_str()).collect(),
        };
        self.extern_checks(pos, &module.name, &names, entry, &body)?;
        self.charge(pos, entry.name.len() as u128)?;
        // The interface gets its name and its entry only as the first extern of its key, so a
        // later run copies neither.
        let mut iface = Iface::of(
            Name {
                head: String::new(),
                rest: Vec::new(),
            },
            &body,
            i,
            &publics,
            &self.syms.texts,
        );
        if let Some(first) = self.elab.externs.get(&entry.key) {
            if !self.same_ports(first.done, &iface)? {
                return fail(Code::S019, pos, two_interfaces_text(&entry.key, first.pos));
            }
            return Ok(first.done);
        }
        if let Some(Emission::Module { item, pos: earlier }) = self.elab.names.get(&entry.name) {
            let x = self.source_name(*item)?;
            return fail(
                Code::S019,
                pos,
                external_taken_text(&entry.name, &entry.key, x, *earlier),
            );
        }
        let index = self.elab.done.len();
        self.elab
            .names
            .insert(copy_text(&entry.name), Emission::Extern { item: i, pos });
        self.elab
            .externs
            .insert(copy_text(&entry.key), Shared { done: index, pos });
        iface.name = Name {
            head: copy_text(&entry.name),
            rest: Vec::new(),
        };
        // The clone copies the texts and the lists of the entry.
        #[cfg(test)]
        crate::counters::copied(
            (entry.key.len() + entry.name.len())
                .saturating_add(entry.deps.len() + entry.domains.len() + entry.crossings.len())
                as u64,
        );
        iface.ext = Some(entry.clone());
        self.elab.done.push(Inst {
            id: InstantiationId::of_package(
                self.file.package_of(module.pos.file),
                copy_text(&module.name),
                Vec::new(),
            ),
            iface,
            body,
            units: used,
            pos: *mp,
            attach: None,
        });
        Ok(index)
    }

    /// Whether the interface `iface` has the ports of the done extern `done`, in the order of the
    /// port layout: the same names, directions, types, and declared domains by their places, and
    /// the same number of domains (Lean `externSig`). A text has one
    /// symbol and a type has one id, so the comparison copies no text. A shared key holds the
    /// index of an interface that exists, so an absent index is a defect.
    fn same_ports(&self, done: usize, iface: &Iface) -> Res<bool> {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Externed, iface.schema.len() as u64);
        let first = self
            .elab
            .interface(done)
            .ok_or_else(|| Stop::Defect(format!("the shared extern {done} has no interface")))?;
        Ok(first.domains.len() == iface.domains.len()
            && first.schema.len() == iface.schema.len()
            && first
                .schema
                .iter()
                .zip(&iface.schema)
                .all(|(a, b)| (a.sym, a.input, a.ty, a.domain) == (b.sym, b.input, b.ty, b.domain)))
    }

    /// Steps 2 to 4 of the checks of an extern at the `instance` statement `pos` (section 5.6),
    /// as Lean `Elab.externChecks`. They check the domains `domains` of the clause of the extern
    /// module `module` first: two or more domains need one `domain` field for each, in clause
    /// order, and one domain or none needs the form of slice 5b. Then they check the clock of
    /// each domain and "Extern clock without domain", then the `deps` field of the entry
    /// `entry`. Slice 6b adds the `crossing` fields and the paths of an extern with two or more
    /// domains. Then they check each clock name and each reset name in entry order against the
    /// ports of the `body`. A port name taken is at the port declaration.
    fn extern_checks(
        &mut self,
        pos: Pos,
        module: &str,
        domains: &[&str],
        entry: &package::Extern,
        body: &Body,
    ) -> Res<()> {
        let key = &entry.key;
        let form = if domains.len() >= 2 {
            entry.domains.len() == domains.len()
                && entry.domains.iter().zip(domains).all(|(f, d)| f.name == *d)
        } else {
            entry.domains.is_empty()
        };
        if !form {
            return fail(
                Code::S023,
                pos,
                extern_domains_text(module, domains.len(), key),
            );
        }
        if domains.len() >= 2 {
            if let Some(f) = entry.domains.iter().find(|f| f.clock.is_none()) {
                return fail(Code::S023, pos, no_clock_text(module, &f.name, key));
            }
        } else {
            match (domains.first().copied(), &entry.clock) {
                (Some(d), None) => return fail(Code::S023, pos, no_clock_text(module, d, key)),
                (None, Some(_)) => {
                    return fail(Code::S023, pos, clock_no_domain_text(module, key));
                }
                (None, None) if entry.reset.is_some() => {
                    return fail(Code::S023, pos, clock_no_domain_text(module, key));
                }
                _ => {}
            }
        }
        self.extern_deps(pos, module, entry, body)?;
        let crossed = self.extern_crossings(pos, module, domains, entry, body)?;
        if domains.len() >= 2 {
            self.extern_paths(pos, module, domains, entry, body, &crossed)?;
        }
        for (c, r) in entry.fields() {
            for (role, named) in [("clock", c), ("reset", r)] {
                let Some((n, _)) = named else { continue };
                #[cfg(test)]
                crate::counters::searched(body.ports.len() as u64);
                let taken = body
                    .ports
                    .iter()
                    .find(|q| self.syms.texts.get(q.sym).is_some_and(|t| t == n));
                if let Some(q) = taken {
                    return fail(Code::S019, q.pos, port_taken_text(role, n, key, module));
                }
            }
        }
        Ok(())
    }

    /// The `crossing` fields of the entry `entry` of the extern module `module` with the domains
    /// `domains` and the `body`, in entry order (slice 6b, section 5.6), as Lean
    /// `Elab.externCrossings`. Each field charges 1 at the `instance` statement `pos`, then
    /// checks "Crossing domains", "Crossing input", and "Crossing input twice". The result holds
    /// the crossing inputs. One pass over the ports gives the set of the inputs with their
    /// domains, so a field looks its input up and scans no port.
    fn extern_crossings<'e>(
        &mut self,
        pos: Pos,
        module: &str,
        domains: &[&str],
        entry: &'e package::Extern,
        body: &Body,
    ) -> Res<BTreeSet<&'e str>> {
        let mut crossed = BTreeSet::new();
        if entry.crossings.is_empty() {
            return Ok(crossed);
        }
        let texts = &self.syms.texts;
        let known: BTreeSet<&str> = domains.iter().copied().collect();
        let mut inputs: BTreeSet<(&str, &str)> = BTreeSet::new();
        for q in body.ports.iter().filter(|q| q.input) {
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Externed, 1);
            let domain = q.domain.and_then(|k| domains.get(k));
            if let (Some(name), Some(d)) = (texts.get(q.sym), domain) {
                inputs.insert((name.as_str(), *d));
            }
        }
        for c in &entry.crossings {
            self.fuel.pay(1).map_err(at(pos))?;
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Externed, 1);
            let has = |d: &str| known.contains(d);
            if !(has(c.src.as_str()) && has(c.dst.as_str()) && c.src != c.dst) {
                return fail(
                    Code::S023,
                    pos,
                    crossing_domains_text(&c.input, &entry.key, &c.src, &c.dst, module),
                );
            }
            if !inputs.contains(&(c.input.as_str(), c.dst.as_str())) {
                return fail(
                    Code::S023,
                    pos,
                    crossing_input_text(&entry.key, &c.input, module, &c.dst),
                );
            }
            if !crossed.insert(c.input.as_str()) {
                return fail(Code::S023, pos, crossing_twice_text(&entry.key, &c.input));
            }
        }
        Ok(crossed)
    }

    /// The paths of the extern module `module` with the domains `domains`, the entry `entry`,
    /// the `body`, and the crossing inputs `crossed` (slice 6b, section 5.6), as Lean
    /// `Elab.externPaths`. Each output in the order of the declarations visits each input in
    /// that order, and each pair charges 1 at the `instance` statement `pos`. An input in the
    /// dependencies of the output is "Crossing input in a path" when it is a crossing input, else
    /// "Extern path across domains" when its domain is not that of the output.
    fn extern_paths(
        &mut self,
        pos: Pos,
        module: &str,
        domains: &[&str],
        entry: &package::Extern,
        body: &Body,
        crossed: &BTreeSet<&str>,
    ) -> Res<()> {
        let texts = &self.syms.texts;
        let name = |q: &super::design::PortDecl| texts.get(q.sym).map_or("", String::as_str);
        let domain = |k: Option<usize>| k.and_then(|k| domains.get(k)).copied().unwrap_or("");
        let mut by_out: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for d in &entry.deps {
            by_out
                .entry(d.output.as_str())
                .or_insert_with(|| d.inputs.iter().map(|(u, _)| u.as_str()).collect());
        }
        let ins: Vec<&super::design::PortDecl> = body.ports.iter().filter(|q| q.input).collect();
        for o in body.ports.iter().filter(|q| !q.input) {
            let listed = by_out.get(name(o));
            for u in &ins {
                self.fuel.pay(1).map_err(at(pos))?;
                #[cfg(test)]
                crate::counters::add(crate::counters::Count::Externed, 1);
                if listed.is_none_or(|l| l.contains(name(u))) {
                    if crossed.contains(name(u)) {
                        return fail(
                            Code::S024,
                            pos,
                            crossing_path_text(module, name(u), name(o), &entry.key),
                        );
                    }
                    if u.domain != o.domain {
                        return fail(
                            Code::S024,
                            pos,
                            path_across_text(
                                module,
                                name(u),
                                domain(u.domain),
                                name(o),
                                domain(o.domain),
                                &entry.key,
                            ),
                        );
                    }
                }
            }
        }
        Ok(())
    }

    /// The `deps` field of the entry `entry` of the extern module `module`, in the order of the entry
    /// (section 5.6, step 3). Each output name comes before its inner list. Each name charges 1
    /// at the `instance` statement `pos`, before its checks.
    fn extern_deps(
        &mut self,
        pos: Pos,
        module: &str,
        entry: &package::Extern,
        body: &Body,
    ) -> Res<()> {
        // The fuel and the symbols are two fields, so the names borrow no part of the payment.
        let texts = &self.syms.texts;
        let mut dirs: BTreeMap<&str, bool> = BTreeMap::new();
        for q in &body.ports {
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Externed, 1);
            if let Some(name) = texts.get(q.sym) {
                dirs.insert(name, q.input);
            }
        }
        let mut outs: BTreeSet<&str> = BTreeSet::new();
        for d in &entry.deps {
            self.fuel.pay(1).map_err(at(pos))?;
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Externed, 1);
            match dirs.get(d.output.as_str()) {
                None => {
                    return fail(
                        Code::S023,
                        pos,
                        deps_port_text(&entry.key, &d.output, module),
                    );
                }
                Some(true) => {
                    return fail(
                        Code::S023,
                        pos,
                        input_as_output_text(&entry.key, &d.output, module),
                    );
                }
                Some(false) => {}
            }
            if !outs.insert(&d.output) {
                return fail(Code::S023, pos, output_twice_text(&entry.key, &d.output));
            }
            let mut ins: BTreeSet<&str> = BTreeSet::new();
            for (u, _) in &d.inputs {
                self.fuel.pay(1).map_err(at(pos))?;
                #[cfg(test)]
                crate::counters::add(crate::counters::Count::Externed, 1);
                match dirs.get(u.as_str()) {
                    None => return fail(Code::S023, pos, deps_port_text(&entry.key, u, module)),
                    Some(false) => {
                        return fail(Code::S023, pos, output_as_input_text(&entry.key, u, module));
                    }
                    Some(true) => {}
                }
                if !ins.insert(u) {
                    return fail(Code::S023, pos, input_twice_text(&entry.key, u));
                }
            }
        }
        Ok(())
    }
}
