// SPDX-License-Identifier: Apache-2.0
//! The top with two or three domains (front-end spec 5.6 and 7.5, slice 6b).
//!
//! One program in `ODDS` gets the module `Doms` after its other items. It has
//! the parameters of `M0` and the clause `domains(ea, eb)` or `domains(ea, eb,
//! ec)`, and it becomes the top. It instantiates `M0` in one domain, with the
//! map `clock = d` for a clocked `M0`, and forwards each port of `M0` with the
//! loop of the wrapper and the annotation `in d`. Each domain gets its own
//! inputs, a register, and an output, all with `in d`. It can also get a wire
//! with or without an annotation, a local that holds the domain, a call of
//! the helper `dmh0` that takes a `Domain` and reads `reset(d)`, the child
//! `Ek0` with two formals and a map, and the combinational child `Ec0` whose
//! two outputs each read one input. Its last draw can add the child `Ei0`
//! without a clause, which names its implicit domain `clock` in `in` and in
//! `reset`, and the output `dmo9` of the top reads it. A value reads only
//! values of its own domain, so no node mixes and no target crosses. The
//! draws come from a tape of their own, so a program without `Doms` keeps its
//! text.

use super::portinfo::rows;
use super::reflect::RTy;
use super::{Builder, Built, Tape};
use crate::eval::Fault;
use crate::program::{Dom, FTy, FwdPort, HBin, HExpr, Item, Place, SExpr, Stmt, Ty, int};

/// One program in this many gets a top with domains.
const ODDS: u32 = 4;

/// The domain formals of the top, and of the child with two formals.
const FORMALS: [&str; 3] = ["ea", "eb", "ec"];
pub(crate) const CHILD_FORMALS: [&str; 2] = ["ep", "eq"];

/// The name of the top with domains.
pub(crate) const TOP: &str = "Doms";

/// The operators of a value of one domain.
const OPS: [HBin; 5] = [HBin::Addw, HBin::Subw, HBin::Xor, HBin::And, HBin::Or];

/// The body of `Doms` under construction: the names of each domain, the
/// values that each domain can read, and the statements.
struct Doms<'t> {
    tape: &'t mut Tape,
    ty: Ty,
    /// The name of each domain in the body: the formal or a local.
    names: Vec<String>,
    pools: Vec<Vec<HExpr>>,
    body: Vec<Stmt>,
    helper: bool,
}

impl Doms<'_> {
    fn lit(&mut self) -> HExpr {
        let w = match &self.ty {
            Ty::UInt(SExpr::Int(w, _)) => u32::try_from(w).unwrap_or(1),
            _ => 1,
        };
        HExpr::Make(self.ty.clone(), int(self.tape.below(1 << w)))
    }

    fn pick(&mut self, k: usize) -> HExpr {
        let pool = &self.pools[k];
        pool[self.tape.index(pool.len())].clone()
    }

    /// A value of the domain `k`.
    fn value(&mut self, k: usize) -> HExpr {
        let a = self.pick(k);
        match self.tape.below(5) {
            0 => a,
            1 => HExpr::Binary(HBin::Xor, Box::new(a), Box::new(self.lit())),
            2 => {
                let reset =
                    HExpr::Call("reset".to_owned(), vec![HExpr::Name(self.names[k].clone())]);
                HExpr::If(Box::new(reset), Box::new(self.lit()), Box::new(a))
            }
            3 if self.helper => HExpr::Call(
                "dmh0".to_owned(),
                vec![HExpr::Name(self.names[k].clone()), a],
            ),
            _ => {
                let op = OPS[self.tape.index(OPS.len())];
                HExpr::Binary(op, Box::new(a), Box::new(self.pick(k)))
            }
        }
    }

    /// `stmt` with `in d` of the domain `k`: a local for a register or a
    /// wire, and the formal for a port, whose schema names the formal.
    fn annotated(&self, k: usize, stmt: Stmt) -> Stmt {
        let d = match stmt {
            Stmt::Reg(..) | Stmt::Wire(..) => &self.names[k],
            _ => &FORMALS[k].to_owned(),
        };
        Stmt::Dom(Dom::In(d.clone()), Box::new(stmt))
    }

    /// An instance of `child` with the map `map`, and the binding of each
    /// input `ex<j>` to a value of the domain `ks[j]`. The outputs `ey<j>` join
    /// the values of `ks[j]`.
    fn child(&mut self, u: &str, child: &str, map: Option<Vec<(String, String)>>, ks: [usize; 2]) {
        let inst = Stmt::Instance(u.to_owned(), child.to_owned(), Vec::new());
        self.body.push(match map {
            Some(map) => Stmt::Dom(Dom::With(map), Box::new(inst)),
            None => inst,
        });
        for (j, k) in ks.into_iter().enumerate() {
            let v = self.value(k);
            self.body.push(Stmt::Connect(
                Place::Field(u.to_owned(), format!("ex{j}")),
                v,
            ));
        }
        for (j, k) in ks.into_iter().enumerate() {
            self.pools[k].push(HExpr::Field(u.to_owned(), format!("ey{j}")));
        }
    }

    /// The inputs and the register of each domain.
    fn own_state(&mut self) {
        for k in 0..self.pools.len() {
            for j in 0..=self.tape.below(2) {
                let name = format!("dmi{k}{j}");
                self.body
                    .push(self.annotated(k, Stmt::Input(name.clone(), self.ty.clone())));
                self.pools[k].push(HExpr::Name(name));
            }
            let reset = int(self.tape.below(2));
            self.body
                .push(self.annotated(k, Stmt::Reg(format!("dmr{k}"), self.ty.clone(), reset)));
            self.pools[k].push(HExpr::Name(format!("dmr{k}")));
        }
    }

    /// The helper `dmh0`, the child `Ek0`, and the child `Ec0`, each if the
    /// tape draws it: the items to add, after the instances of the children.
    fn extras(&mut self) -> Vec<Item> {
        let mut extra = Vec::new();
        if self.tape.flag() {
            self.helper = true;
            let reset = HExpr::Call("reset".to_owned(), vec![HExpr::Name("d".to_owned())]);
            extra.push(Item::Helper {
                name: "dmh0".to_owned(),
                params: vec![
                    ("d".to_owned(), FTy::Domain),
                    ("x".to_owned(), FTy::Data(self.ty.clone())),
                ],
                mut_first: false,
                ret: FTy::Data(self.ty.clone()),
                body: Vec::new(),
                result: HExpr::If(
                    Box::new(reset),
                    Box::new(self.lit()),
                    Box::new(HExpr::Name("x".to_owned())),
                ),
            });
        }
        // Three programs in four get `Ek0`: its map gives most sites of `Missing`.
        if self.tape.below(4) != 0 {
            let ks = [
                self.tape.index(self.pools.len()),
                self.tape.index(self.pools.len()),
            ];
            let map = CHILD_FORMALS
                .iter()
                .zip(ks)
                .map(|(c, k)| ((*c).to_owned(), self.names[k].clone()))
                .collect();
            self.child("dmu0", "Ek0", Some(map), ks);
            extra.push(two_formals(&self.ty));
        }
        if self.tape.flag() {
            let ks = [
                self.tape.index(self.pools.len()),
                self.tape.index(self.pools.len()),
            ];
            let map = self.tape.flag().then(Vec::new);
            self.child("dmu1", "Ec0", map, ks);
            let (left, right) = (self.lit(), self.lit());
            extra.push(combinational(&self.ty, left, right));
        }
        extra
    }

    /// A wire, if the tape draws it, then the value of each register and
    /// each output.
    fn bind(&mut self) {
        if self.tape.flag() {
            let k = self.tape.index(self.pools.len());
            let wire = Stmt::Wire("dmw0".to_owned(), self.ty.clone());
            self.body.push(if self.tape.flag() {
                self.annotated(k, wire)
            } else {
                wire
            });
            let v = self.value(k);
            self.body
                .push(Stmt::Connect(Place::Name("dmw0".to_owned()), v));
            self.pools[k].push(HExpr::Name("dmw0".to_owned()));
        }
        for k in 0..self.pools.len() {
            let v = self.value(k);
            self.body
                .push(Stmt::Connect(Place::Name(format!("dmr{k}")), v));
            let out = format!("dmo{k}");
            self.body
                .push(self.annotated(k, Stmt::Output(out.clone(), self.ty.clone())));
            let v = self.value(k);
            self.body.push(Stmt::Connect(Place::Name(out), v));
        }
    }

    /// The child `Ei0` in one domain, if the tape draws it: the item to add.
    /// The draw is the last one, so the top keeps its other statements.
    fn implicit(&mut self) -> Option<Item> {
        if !self.tape.flag() {
            return None;
        }
        let k = self.tape.index(self.pools.len());
        let map = vec![("clock".to_owned(), self.names[k].clone())];
        let inst = Stmt::Instance("dmu2".to_owned(), "Ei0".to_owned(), Vec::new());
        self.body.push(Stmt::Dom(Dom::With(map), Box::new(inst)));
        let (v, to) = (
            self.value(k),
            Place::Field("dmu2".to_owned(), "ex0".to_owned()),
        );
        self.body.push(Stmt::Connect(to, v));
        // An output of the top reads the child, so a run sees its register and its reset.
        let out = Stmt::Output("dmo9".to_owned(), self.ty.clone());
        self.body.push(self.annotated(k, out));
        let read = HExpr::Field("dmu2".to_owned(), "ey0".to_owned());
        self.body
            .push(Stmt::Connect(Place::Name("dmo9".to_owned()), read));
        Some(implicit_clock(&self.ty))
    }
}

impl Builder {
    /// Appends `Doms` and its items to `items` if the program draws them, and
    /// gives the name of the top.
    pub(super) fn domains(&mut self, items: &mut Vec<Item>) -> Built<String> {
        let mut tape = std::mem::replace(
            &mut self.dom,
            Tape {
                numbers: Vec::new().into_iter(),
            },
        );
        let top = self.domains_on(&mut tape, items);
        self.dom = tape;
        top
    }

    fn domains_on(&mut self, tape: &mut Tape, items: &mut Vec<Item>) -> Built<String> {
        let sig = self.sigs.first().cloned().ok_or(Fault::Type)?;
        if tape.below(ODDS) != ODDS - 1 {
            return Ok(sig.name);
        }
        let count = 2 + tape.below(2) as usize;
        let formals: Vec<String> = FORMALS[..count].iter().map(|d| (*d).to_owned()).collect();
        let ty = Ty::UInt(int(tape.between(1, 12)));
        let mut top = Doms {
            tape,
            ty,
            names: formals.clone(),
            pools: vec![Vec::new(); count],
            body: Vec::new(),
            helper: false,
        };
        // `M0` in the domain `k`, with each of its ports forwarded.
        let k = top.tape.index(count);
        let args = sig
            .params
            .iter()
            .map(|(p, _)| SExpr::Name(p.clone()))
            .collect();
        let inst = Stmt::Instance("u0".to_owned(), sig.name.clone(), args);
        top.body.push(match (sig.clocked, top.tape.flag()) {
            (true, _) => Stmt::Dom(
                Dom::With(vec![("clock".to_owned(), formals[k].clone())]),
                Box::new(inst),
            ),
            (false, true) => Stmt::Dom(Dom::With(Vec::new()), Box::new(inst)),
            (false, false) => inst,
        });
        let ports = rows(&sig, &self.port_helpers, RTy::of)
            .into_iter()
            .map(|r| FwdPort {
                public: r.public,
                output: !r.input,
                ty: r.plan_ty,
            })
            .collect();
        top.body.push(top.annotated(
            k,
            Stmt::Forward {
                inst: "u0".to_owned(),
                ports,
            },
        ));
        if top.tape.flag() {
            let k = top.tape.index(count);
            top.body.push(Stmt::Let {
                name: "dml0".to_owned(),
                mutable: false,
                ty: None,
                value: HExpr::Name(formals[k].clone()),
            });
            "dml0".clone_into(&mut top.names[k]);
        }
        top.own_state();
        let extra = top.extras();
        top.bind();
        let implicit = top.implicit();
        let body = top.body;
        items.extend(extra.into_iter().chain(implicit));
        items.push(Item::Module {
            name: TOP.to_owned(),
            params: sig.params,
            clocked: true,
            domains: formals,
            body,
        });
        Ok(TOP.to_owned())
    }
}

/// `module Ek0() domains(ep, eq)`: the input `ex<j>` feeds the register
/// `ez<j>`, and the output `ey<j>` reads it, all in the formal `j`.
fn two_formals(ty: &Ty) -> Item {
    let mut body = Vec::new();
    for (j, f) in CHILD_FORMALS.iter().enumerate() {
        let annotated = |s| Stmt::Dom(Dom::In((*f).to_owned()), Box::new(s));
        body.push(annotated(Stmt::Input(format!("ex{j}"), ty.clone())));
        body.push(annotated(Stmt::Output(format!("ey{j}"), ty.clone())));
        body.push(annotated(Stmt::Reg(format!("ez{j}"), ty.clone(), int(j))));
    }
    for (j, op) in OPS.iter().take(2).enumerate() {
        let (x, z) = (HExpr::Name(format!("ex{j}")), HExpr::Name(format!("ez{j}")));
        let next = HExpr::Binary(*op, Box::new(x), Box::new(z.clone()));
        body.push(Stmt::Connect(Place::Name(format!("ez{j}")), next));
        body.push(Stmt::Connect(Place::Name(format!("ey{j}")), z));
    }
    Item::Module {
        name: "Ek0".to_owned(),
        params: Vec::new(),
        clocked: true,
        domains: CHILD_FORMALS.iter().map(|f| (*f).to_owned()).collect(),
        body,
    }
}

/// `module Ei0()` without a clause: its body names the implicit domain
/// `clock` in each annotation and in `reset(clock)`.
fn implicit_clock(ty: &Ty) -> Item {
    let annotated = |s| Stmt::Dom(Dom::In("clock".to_owned()), Box::new(s));
    let name = |n: &str| Box::new(HExpr::Name(n.to_owned()));
    let reset = HExpr::Call("reset".to_owned(), vec![*name("clock")]);
    let next = HExpr::Binary(HBin::Xor, name("ex0"), name("ez0"));
    let body = vec![
        annotated(Stmt::Input("ex0".to_owned(), ty.clone())),
        annotated(Stmt::Output("ey0".to_owned(), ty.clone())),
        annotated(Stmt::Reg("ez0".to_owned(), ty.clone(), int(0))),
        Stmt::Connect(Place::Name("ez0".to_owned()), next),
        Stmt::Connect(
            Place::Name("ey0".to_owned()),
            HExpr::If(Box::new(reset), name("ex0"), name("ez0")),
        ),
    ];
    Item::Module {
        name: "Ei0".to_owned(),
        params: Vec::new(),
        clocked: true,
        domains: Vec::new(),
        body,
    }
}

/// `module Ec0() domains()`: the output `ey<j>` reads only the input `ex<j>`,
/// so its two paths can stand in two domains of the parent.
fn combinational(ty: &Ty, a: HExpr, b: HExpr) -> Item {
    let mut body = Vec::new();
    for j in 0..2 {
        body.push(Stmt::Input(format!("ex{j}"), ty.clone()));
        body.push(Stmt::Output(format!("ey{j}"), ty.clone()));
    }
    for (j, c) in [a, b].into_iter().enumerate() {
        let v = HExpr::Binary(
            OPS[2 + j],
            Box::new(HExpr::Name(format!("ex{j}"))),
            Box::new(c),
        );
        body.push(Stmt::Connect(Place::Name(format!("ey{j}")), v));
    }
    Item::Module {
        name: "Ec0".to_owned(),
        params: Vec::new(),
        clocked: false,
        domains: Vec::new(),
        body,
    }
}
