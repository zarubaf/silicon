// SPDX-License-Identifier: Apache-2.0
//! The work state of the current instantiation.

use super::bind::Breach;
use super::design::{Bind, Body, ChildDecl, Here, Mem, PortDecl, RegDecl, WireDecl};
use super::public::{PubKey, Public};
use crate::hw::{Kind, PortId, Val};
use crate::names::{PathId, Sym};
use crate::types::TyId;
use parse::ast::Pos;
use std::collections::{BTreeMap, BTreeSet};

/// A binding of a part of a resource (ADR 0052, Lean `Bound`): the numbers of the path of the
/// part with the first step from the resource first, as in Lean, the position of the `:=` with its call frame number, and the leaf
/// count of the part. A whole binding has the empty path.
#[derive(Clone)]
pub(super) struct Bound {
    pub keys: Vec<usize>,
    pub site: Here,
    pub leaves: u64,
}

/// The bindings of one resource in evaluation order. `paths` gives the number of the binding of
/// each bound path, so an overlap check reads only the prefixes of a path and the paths below
/// it. `clash` is true after the first binding that overlaps an earlier one. Until then the bound
/// parts are disjoint, and `marked` counts their leaves, so a full cover is `marked` equal to the
/// leaf count of the resource.
#[derive(Default)]
pub(super) struct Parts {
    pub list: Vec<Bound>,
    paths: BTreeMap<Vec<usize>, usize>,
    pub clash: bool,
    pub marked: u64,
}

impl Parts {
    /// The first binding in evaluation order whose part overlaps the part `keys`: one whose path
    /// is a prefix of `keys`, or one whose path starts with `keys`. Each prefix is one look-up,
    /// and the paths below `keys` are one range of the map.
    pub(super) fn overlap(&self, keys: &[usize]) -> Option<&Bound> {
        let above = (0..=keys.len()).filter_map(|n| keys.get(..n).and_then(|k| self.paths.get(k)));
        let below = self
            .paths
            .range(keys.to_vec()..)
            .take_while(|(k, _)| k.starts_with(keys))
            .map(|(_, n)| n);
        above.chain(below).min().and_then(|&n| self.list.get(n))
    }

    /// Records the binding `b`. Before the first overlap, its leaves add to the marks.
    pub(super) fn add(&mut self, b: Bound, clash: bool) {
        if !self.clash && !clash {
            self.marked += b.leaves;
        }
        self.clash |= clash;
        self.paths.entry(b.keys.clone()).or_insert(self.list.len());
        self.list.push(b);
    }
}

/// A resource that needs one binding of each leaf: its name, its kind, its declaration, its
/// type, and its bindings. An own output has its public name. An output with an `as` key has its
/// `binder` for the fix of its `S018` text.
pub(super) struct Need {
    pub name: Sym,
    pub key: Option<u32>,
    pub kind: Kind,
    pub binder: Option<Sym>,
    pub pos: Pos,
    pub ty: TyId,
    pub parts: Parts,
}

/// Whether the position `a` is before `b`.
fn before(a: Pos, b: Pos) -> bool {
    a < b
}

/// The work of the current instantiation. The resource number indexes `needs`. The memories are
/// in the body, where `Handle::Mem` indexes them. `inputs` holds the bindings of each child input
/// that has one. `own_inputs` holds the path of each own input port and input entry (section 5.2,
/// case 4). `dup` holds the first `S018` of a second binding or a second port call by position. `spent` is the
/// fuel of the new children. `entries` holds the declared family entries by the symbol of the
/// public name and the key: the value of each entry and the position of its declaration. A family
/// binder has no frame slot. `publics` is the table of the public names of the owner. It holds the
/// form of each name by its symbol, with the position and the call frame number of its first
/// declaration. `owner` is the module item of the instantiation, whose static families the table
/// does not copy (`public_of`).
pub(super) struct Work {
    body: Body,
    needs: Vec<Need>,
    inputs: BTreeMap<(usize, PortId), Parts>,
    own_inputs: BTreeSet<PathId>,
    entries: BTreeMap<(Sym, u32), (Val, Pos)>,
    publics: BTreeMap<PubKey, (Public, Pos, usize)>,
    owner: usize,
    dup: Option<(Pos, Breach)>,
    spent: u64,
    /// The index of each domain formal in the domain table, by its symbol (section 9.6).
    formals: BTreeMap<Sym, usize>,
}

impl Work {
    pub(super) fn new(domains: Vec<Sym>, owner: usize) -> Work {
        let formals = domains.iter().enumerate().map(|(j, &d)| (d, j)).collect();
        Work {
            formals,
            body: Body::new(domains),
            needs: Vec::new(),
            inputs: BTreeMap::new(),
            own_inputs: BTreeSet::new(),
            entries: BTreeMap::new(),
            publics: BTreeMap::new(),
            owner,
            dup: None,
            spent: 0,
        }
    }

    /// Whether the instantiation has a clock domain.
    pub(super) fn clocked(&self) -> bool {
        !self.body.domains.is_empty()
    }

    /// The number of the domain formals of the instantiation.
    pub(super) fn domain_count(&self) -> usize {
        self.body.domains.len()
    }

    /// The default domain of the instantiation: its one formal, if it has exactly one.
    pub(super) fn only_domain(&self) -> Option<Sym> {
        match self.body.domains.as_slice() {
            [d] => Some(*d),
            _ => None,
        }
    }

    /// The index of the domain formal `d` in the domain table, if it is a formal.
    pub(super) fn formal(&self, d: Sym) -> Option<usize> {
        self.formals.get(&d).copied()
    }

    /// The module item of the instantiation.
    pub(super) fn owner(&self) -> usize {
        self.owner
    }

    /// Declares a port.
    pub(super) fn add_port(&mut self, port: PortDecl) {
        self.body.ports.push(port);
    }

    /// Declares a register.
    pub(super) fn add_reg(&mut self, reg: RegDecl) {
        self.body.regs.push(reg);
    }

    /// Declares a wire.
    pub(super) fn add_wire(&mut self, wire: WireDecl) {
        self.body.wires.push(wire);
    }

    /// Records a `:=` binding.
    pub(super) fn add_bind(&mut self, bind: Bind) {
        self.body.binds.push(bind);
    }

    /// Declares a memory. The result is its number.
    pub(super) fn add_mem(&mut self, mem: Mem) -> usize {
        self.body.mems.push(mem);
        self.body.mems.len() - 1
    }

    /// The memory number `id`.
    pub(super) fn mem(&self, id: usize) -> Option<&Mem> {
        self.body.mems.get(id)
    }

    /// The memory number `id`, for a request.
    pub(super) fn mem_mut(&mut self, id: usize) -> Option<&mut Mem> {
        self.body.mems.get_mut(id)
    }

    /// Declares a child instance, with no binding of its inputs. The result is its number.
    pub(super) fn add_child(&mut self, child: ChildDecl) -> usize {
        self.body.children.push(child);
        self.body.children.len() - 1
    }

    /// The child instance number `k`.
    pub(super) fn child(&self, k: usize) -> Option<&ChildDecl> {
        self.body.children.get(k)
    }

    /// Declares a resource that needs one binding of each leaf. The result is its number.
    pub(super) fn add_need(
        &mut self,
        (name, key): (Sym, Option<u32>),
        (kind, ty): (Kind, TyId),
        binder: Option<Sym>,
        pos: Pos,
    ) -> usize {
        self.needs.push(Need {
            name,
            key,
            kind,
            binder,
            pos,
            ty,
            parts: Parts::default(),
        });
        self.needs.len() - 1
    }

    /// The own resource number `id`.
    pub(super) fn need(&self, id: usize) -> Option<&Need> {
        self.needs.get(id)
    }

    /// The resources that need a binding, in declaration order.
    pub(super) fn needs(&self) -> &[Need] {
        &self.needs
    }

    /// The bindings of the own resource number `id`.
    pub(super) fn need_parts(&mut self, id: usize) -> Option<&mut Parts> {
        self.needs.get_mut(id).map(|n| &mut n.parts)
    }

    /// The bindings of the input `port` of the child number `inst`, made empty on the first use.
    pub(super) fn input_parts(&mut self, inst: usize, port: PortId) -> &mut Parts {
        self.inputs.entry((inst, port)).or_default()
    }

    /// The bindings of the input `port` of the child number `k`, if it has one.
    pub(super) fn input(&self, k: usize, port: PortId) -> Option<&Parts> {
        self.inputs.get(&(k, port))
    }

    /// The child inputs with a binding, by the child number and the port identity.
    pub(super) fn inputs(&self) -> impl Iterator<Item = (&(usize, PortId), &Parts)> {
        self.inputs.iter()
    }

    /// Records the path of an own input port or input entry.
    pub(super) fn add_own_input(&mut self, path: PathId) {
        self.own_inputs.insert(path);
    }

    /// Whether `path` is the path of an own input port or input entry.
    pub(super) fn own_input(&self, path: PathId) -> bool {
        self.own_inputs.contains(&path)
    }

    /// The memories of the instantiation.
    pub(super) fn mems(&self) -> &[Mem] {
        &self.body.mems
    }

    /// The child instances of the instantiation.
    pub(super) fn children(&self) -> &[ChildDecl] {
        &self.body.children
    }

    /// The first `S018` of a second binding or a second port call, if any.
    pub(super) fn dup(&self) -> Option<&(Pos, Breach)> {
        self.dup.as_ref()
    }

    /// Records the `S018` data `x` at `pos`. The first by position wins, and a tie keeps the
    /// first recorded one (section 6.2).
    pub(super) fn record_breach(&mut self, pos: Pos, x: Breach) {
        if self.dup.as_ref().is_none_or(|(q, _)| before(pos, *q)) {
            self.dup = Some((pos, x));
        }
    }

    /// The value and the declaration position of the entry `key` of the family with the public
    /// name `sym`.
    pub(super) fn entry(&self, sym: Sym, key: u32) -> Option<&(Val, Pos)> {
        self.entries.get(&(sym, key))
    }

    /// Declares the entry `key` of the family with the public name `sym`.
    pub(super) fn add_entry(&mut self, sym: Sym, key: u32, value: Val, pos: Pos) {
        self.entries.insert((sym, key), (value, pos));
    }

    /// Enters the public name `sym` with the form `form`, declared at `pos` in the call frame
    /// `call`, into the table of the owner.
    pub(super) fn publish(&mut self, sym: Sym, form: Public, pos: Pos, call: usize) {
        self.publics.insert(PubKey(sym), (form, pos, call));
    }

    /// The public name `sym` in the table of the owner, then in the static families of the owner
    /// (`families`, indexed by module item), which the table does not copy. A static family has
    /// the frame 0.
    pub(super) fn public_of(
        &self,
        sym: Sym,
        families: &[BTreeMap<Sym, (bool, Pos)>],
    ) -> Option<(Public, Pos, usize)> {
        if let Some(&e) = self.publics.get(&PubKey(sym)) {
            return Some(e);
        }
        let (input, pos) = *families.get(self.owner)?.get(&sym)?;
        Some((Public::Family(input), pos, 0))
    }

    /// Adds the fuel `used` by a new child to `spent`.
    pub(super) fn charge_child(&mut self, used: u64) {
        self.spent += used;
    }

    /// Ends the instantiation. The result is its body, the table of its public names, and the
    /// fuel of its new children.
    pub(super) fn close(self) -> (Body, BTreeMap<PubKey, (Public, Pos, usize)>, u64) {
        (self.body, self.publics, self.spent)
    }
}
