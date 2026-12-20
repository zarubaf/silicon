// SPDX-License-Identifier: Apache-2.0
//! The description of an instantiation (`Body`, `Iface`, `Inst`) and the `Design` of an
//! elaboration. They are the data that the instantiation fills and the lowering reads.

use super::public::{PubKey, Public};
use crate::agg::Agg;
use crate::eval::Let;
use crate::hw::{Graph, Kind, Port, PortId};
use crate::layout;
use crate::names::{Name, PathId, Paths, Sym, encode};
use crate::types::{Ty, TyId, Types};
use crate::value::{InstantiationId, Value};
use parse::StackError;
use parse::ast::Pos;
use std::collections::{BTreeMap, BTreeSet};

/// A port declaration. A port keeps its source name. A family entry has its key. `domain` is
/// the declared domain, as an index of the domain table, or none (section 5.6).
pub(crate) struct PortDecl {
    pub sym: Sym,
    pub key: Option<u32>,
    pub input: bool,
    pub ty: Ty,
    pub tid: TyId,
    pub pos: Pos,
    pub domain: Option<usize>,
}

/// A register. Its declared domain is an index of the domain table (section 5.6).
pub(crate) struct RegDecl {
    pub path: PathId,
    pub ty: Ty,
    pub init: Value,
    pub pos: Pos,
    pub domain: usize,
}

/// A position with the number of the call frame that ran it (`Ev::call`).
pub(crate) type Here = (Pos, usize);

/// A memory of one instantiation (section 7.6): its name, its path, its word type, its depth,
/// its `mem` statement, and the index of its declared domain. `read` holds the request of its first `read_port` call: the address
/// and the enable. `write` holds the request of its first `write_port` call: the address, the
/// data, and the enable. Each part of a request is after its typed use. `read_at` and `write_at`
/// hold the positions of the first calls, each with its call frame number (section 6.2).
pub(crate) struct Mem {
    pub name: Sym,
    pub path: PathId,
    pub word: TyId,
    pub depth: u64,
    pub pos: Pos,
    pub domain: usize,
    pub read: Option<(Agg, Agg)>,
    pub write: Option<(Agg, Agg, Agg)>,
    pub read_at: Option<Here>,
    pub write_at: Option<Here>,
}

/// A child instance: its path, the index of its done instantiation, its statement, and its name.
pub(crate) struct ChildDecl {
    pub path: PathId,
    pub inst: usize,
    pub pos: Pos,
    pub name: String,
}

/// The target of a `:=` binding: an own resource, or an input of the child number `index`. The
/// input names its port by symbol, so a binding copies no name; the lowering renders it.
pub(crate) enum Sink {
    Own {
        kind: Kind,
        ty: Ty,
        path: PathId,
    },
    Child {
        index: usize,
        inst: PathId,
        port: Sym,
        key: Option<u32>,
        ty: Ty,
    },
}

/// A `:=` binding. Its value has the type of the sink, and the lowering takes it leaf by leaf.
pub(crate) struct Bind {
    pub sink: Sink,
    pub value: Agg,
    pub pos: Pos,
}

/// A wire, as Lean `WireDecl`: its path, and the index of its declared domain. A wire without an
/// annotation in a module without a default domain has none (section 5.6). Only the tests read
/// it: a wire lowers through its binding.
#[cfg(test)]
pub(crate) struct WireDecl {
    pub path: PathId,
    pub domain: Option<usize>,
}

/// The hardware description of one instantiation, in evaluation order. `domains` is the domain
/// table: the formals of the `domains` clause, in clause order (section 9.6). A module without a
/// clause has the one formal `clock`, and a combinational module has an empty table.
pub(crate) struct Body {
    pub domains: Vec<Sym>,
    pub ports: Vec<PortDecl>,
    pub regs: Vec<RegDecl>,
    /// The wires. Only the tests read them: a wire lowers through its binding.
    #[cfg(test)]
    pub(super) wires: Vec<WireDecl>,
    pub lets: Vec<Let>,
    pub mems: Vec<Mem>,
    pub children: Vec<ChildDecl>,
    pub binds: Vec<Bind>,
}

impl Body {
    pub(super) fn new(domains: Vec<Sym>) -> Body {
        Body {
            domains,
            ports: Vec::new(),
            regs: Vec::new(),
            #[cfg(test)]
            wires: Vec::new(),
            lets: Vec::new(),
            mems: Vec::new(),
            children: Vec::new(),
            binds: Vec::new(),
        }
    }
}

/// The interface of a done instantiation: its emitted name, its ports by their identity, its
/// number of inputs, its domain table, and its `schema`: each port in the order of the port layout
/// (section 7.5), inputs first, also an empty port. The interface sorts it once, so a query
/// reads it with no sort. `item` is the module item. Its port families are the static
/// families of the resolver (`Syms::families`), which include a family without an entry, and the
/// families of the public names of its body (`families`). An extern has its entry in the map
/// (`ext`).
pub(crate) struct Iface {
    pub name: Name,
    pub(super) ports: BTreeMap<PortId, Port>,
    pub item: usize,
    pub(super) inputs: usize,
    pub(crate) schema: Vec<Port>,
    pub domains: Vec<Sym>,
    pub(super) families: BTreeSet<Sym>,
    pub ext: Option<package::Extern>,
}

impl Iface {
    pub(super) fn of(
        name: Name,
        b: &Body,
        item: usize,
        publics: &BTreeMap<PubKey, (Public, Pos, usize)>,
        texts: &[String],
    ) -> Iface {
        let mut ports = BTreeMap::new();
        let mut schema = Vec::with_capacity(b.ports.len());
        let mut inputs = 0;
        for (order, q) in b.ports.iter().enumerate() {
            let port = Port {
                sym: q.sym,
                key: q.key,
                input: q.input,
                ty: q.tid,
                pos: q.pos,
                order,
                domain: q.domain,
            };
            schema.push(port.clone());
            ports.insert(port.id(), port);
            inputs += usize::from(q.input);
        }
        schema.sort_by(|x, y| {
            y.input
                .cmp(&x.input)
                .then_with(|| layout::port_order(x.id(), y.id(), texts))
        });
        Iface {
            name,
            ports,
            item,
            inputs,
            schema,
            domains: b.domains.clone(),
            families: publics
                .iter()
                .filter(|(_, (form, ..))| matches!(form, Public::Family(_)))
                .map(|(k, _)| k.0)
                .collect(),
            ext: None,
        }
    }

    /// Whether a public name of the body is the family `sym`.
    pub(crate) fn declares_family(&self, sym: Sym) -> bool {
        self.families.contains(&sym)
    }
}

/// A done instantiation: its `InstantiationId`, its interface, its description, its units, and
/// the position of its module item. `attach` holds the position of `conforms` and the line of
/// the command `contract` for a module with an attachment (slice 6a, section 8).
pub(crate) struct Inst {
    pub id: InstantiationId,
    pub iface: Iface,
    pub body: Body,
    pub units: u64,
    pub pos: Pos,
    pub attach: Option<(Pos, String)>,
}

/// An elaborated design: the done instantiations in the order they finish, the top among
/// them, the position of the top selection, the used fuel, and the fuel that remains for the
/// lowering. It keeps the arenas of the hardware values and of the paths that its
/// descriptions refer to, the table of types and the field names of the struct items (the
/// lowering names the leaves of a record by them), and the text of each symbol. Dropping it is safe on any stack: it
/// holds no recursive value.
pub struct Design {
    pub(crate) insts: Vec<Inst>,
    pub(crate) top: usize,
    pub(crate) pos: Pos,
    pub(super) used: u64,
    pub(crate) left: u64,
    pub(crate) graph: Graph,
    pub(crate) paths: Paths,
    pub(crate) tys: Types,
    pub(crate) field_order: Vec<Vec<Sym>>,
    pub(crate) texts: Vec<String>,
}

impl Design {
    /// The fuel that the elaboration used.
    #[must_use]
    pub fn used(&self) -> u64 {
        self.used
    }

    /// The line of the command `contract` (section 8, slice 6a): the attachment of the top, or
    /// `None` for a top without an attachment. A top with two or more domains is `C002` until
    /// phase 16 (section 12.7).
    ///
    /// # Errors
    ///
    /// The `C002` error "Top with more domains".
    pub fn contract(&self) -> Result<Option<&str>, crate::Error> {
        if let Some(e) = self.more_domains() {
            return Err(e);
        }
        Ok(self
            .insts
            .get(self.top)
            .and_then(|t| t.attach.as_ref())
            .map(|(_, line)| line.as_str()))
    }

    /// The name map of section 7.1, as Lean `Elab.nameMap`: one line for each
    /// instantiation, sorted by the bytes of its emitted name, each with an LF. An extern has an
    /// extern line, once for its key. `paths` holds the path in the map of each package in index
    /// order. The work is the bytes of the lines, and the sort adds a factor of `log n` for `n`
    /// instantiations.
    #[must_use]
    pub fn name_map(&self, paths: &[&str]) -> String {
        let mut lines: Vec<(String, String)> = self
            .insts
            .iter()
            .map(|i| {
                let name = encode(&i.iface.name);
                let line = self.name_line(&name, paths, i);
                (name, line)
            })
            .collect();
        lines.sort_unstable_by(|a, b| {
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Listed, 1);
            a.0.cmp(&b.0)
        });
        let mut out = String::new();
        for (_, line) in lines {
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Listed, 1);
            out.push_str(&line);
            out.push('\n');
        }
        out
    }

    /// The line `(module NAME TOKEN ITEM ARGS FILE LINE COL)` of the done instantiation `i`
    /// with the emitted name `name`, as Lean `Elab.nameLine`. An extern has the line
    /// `(extern NAME TOKEN ITEM "KEY" FILE LINE COL)`. A position of the root has the file
    /// `root`, and a position of a dependency has the path of its entry as a string.
    fn name_line(&self, name: &str, paths: &[&str], i: &Inst) -> String {
        let file = match i.pos.file.checked_sub(1).and_then(|k| paths.get(k)) {
            Some(path) => {
                let mut quoted = String::new();
                parse::quote(path, &mut quoted);
                quoted
            }
            None => "root".to_owned(),
        };
        if let Some(x) = &i.iface.ext {
            let mut key = String::new();
            parse::quote(&x.key, &mut key);
            return format!(
                "(extern {name} {} {} {key} {file} {} {})",
                self.tys.token(i.id.package),
                i.id.module,
                i.pos.line,
                i.pos.col
            );
        }
        let args: Vec<String> = i.id.args.iter().map(|a| a.serialize(&self.tys)).collect();
        format!(
            "(module {name} {} {} ({}) {file} {} {})",
            self.tys.token(i.id.package),
            i.id.module,
            args.join(" "),
            i.pos.line,
            i.pos.col
        )
    }

    /// The output of `cost` (section 8) without the charges of the lowering: the total, then
    /// the units of each instantiation, sorted by its emitted name.
    #[cfg(test)]
    pub(crate) fn cost(&self) -> String {
        let lines = self
            .insts
            .iter()
            .map(|i| (encode(&i.iface.name), i.units))
            .collect();
        crate::flatten::cost_lines(self.used, lines)
    }

    /// The lowering of the design to core IR with the fuel that its elaboration leaves.
    /// The lowering recurses over the hardware values, so it runs on a thread with a stack
    /// for the highest of them.
    ///
    /// # Errors
    /// Returns an error if the machine cannot give the stack.
    pub fn lower(&self) -> Result<Result<crate::Lowered, crate::Failure>, StackError> {
        crate::flatten::lower(self)
    }

    /// The emitted names in the order in which the instantiations finish.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn order(&self) -> Vec<String> {
        self.insts.iter().map(|i| encode(&i.iface.name)).collect()
    }

    /// The declared domain of each wire of the instantiation with the emitted name `module`, in
    /// declaration order.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn wire_domains(&self, module: &str) -> Option<Vec<Option<usize>>> {
        let i = self
            .insts
            .iter()
            .find(|i| encode(&i.iface.name) == module)?;
        Some(i.body.wires.iter().map(|w| w.domain).collect())
    }

    /// The core names of the named bindings, the registers, the wires, and the children of
    /// the instantiation with the emitted name `module`.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn core_names(&self, module: &str) -> Option<Vec<String>> {
        let i = self
            .insts
            .iter()
            .find(|i| encode(&i.iface.name) == module)?;
        let b = &i.body;
        let paths = b
            .lets
            .iter()
            .map(|l| l.path)
            .chain(b.regs.iter().map(|r| r.path))
            .chain(b.wires.iter().map(|w| w.path))
            .chain(b.children.iter().map(|c| c.path));
        Some(
            paths
                .map(|p| encode(&self.paths.name(p, &self.texts)))
                .collect(),
        )
    }
}
