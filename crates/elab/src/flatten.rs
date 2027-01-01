// SPDX-License-Identifier: Apache-2.0
//! The lowering of section 7 of the front-end spec, as Lean `Source.Flatten` defines it.
//! `lower` maps the hardware descriptions of an elaborated design to a core design, and
//! `check` runs the core checker on it, as pass 6.
//!
//! Each instantiation gives one core module with its emitted name. Each name of a description
//! is its structural path. The expressions follow the table of section 7.4, and the
//! statements, the ports, and the domain follow section 7.5.
//!
//! The lowering charges the fuel that elaboration leaves. Each core node charges 1 unit: the
//! design, a module, a port, a statement, a reset, a connection, or an expression node. Each
//! field of a core name charges its length in bytes, at least 1, at each place where it
//! occurs. A made field that holds an integer charges the square of the size of the integer
//! instead. A charge comes before the node or the name that it pays. Above the fuel, the
//! result is `S015` at the source position of the node.
//!
//! A node whose effective height reaches 64 binds to a temporary, unless it is the value of
//! its statement. An operand that a rule uses twice binds to a temporary unless it is a leaf.
//! A leaf is copied, and the copy charges as a new node. The temporaries of one node bind
//! after its operands lower, in operand order.
//!
//! A port, a register, and a `:=` binding lower one leaf at a time in packing order, and each
//! leaf charges before it exists (`layout::Leaves`). An empty part gives nothing. A static
//! leaf is a constant, and a leaf of a reference refers to its core name at the position of the
//! statement. The temporaries of a leaf statement count from 0 and take the name of the leaf. A
//! shared condition binds in the first leaf statement of the module that lowers it.
//!
//! A memory lowers as one block after the registers, in the order of section 7.6: the core
//! memory, the response registers, the request `let` values, the two `next` statements, and the
//! `write`. Each core node of the block charges before it exists, at the position of the `mem`
//! statement. A leaf of a word is an `extract` of the read register. The write data is a
//! right-nested `concat` chain that a loop over the leaves builds.
//!
//! The lowering recurses over the hardware values, except along the left spine of a chain of
//! binary nodes, which lowers in a loop: the chain of `==` on an aggregate is as long as its leaf
//! count. It runs on a thread with a stack for the highest recursion (`Graph::height`). The core
//! design that it makes is at most 256 levels deep.

use crate::agg::{Agg, Base};
use crate::eval::{Bind, Design, Inst, Mem, Sink, addr_width};
use crate::hw::{HwId, Kind, Op, port_name};
use crate::int::{Nat, constant, nat};
use crate::layout::{self, Env, Leaves, Shapes, part_field};
use crate::names::{Field, Name, PathId, Role, Step, Sym, encode};
use crate::tags::{self, Child, Info, Memory, Request};
use crate::types::{Ty, TyId, upward};
use crate::value::{Value, copy_text, int_size};
use crate::{Code, Error};
use core_ir::ast::{
    BinOp as CBin, Conn, Dep, Design as CDesign, Dir, Expr, Extern, Item, Module, Name as CName,
    Num, Port, Reset, Stmt, Ty as CTy, UnOp as CUn,
};
use core_ir::diag::{ErrorCode, Span};
use core_ir::{Bits, Pred};
use parse::StackError;
use parse::ast::{BinOp, Pos, UnOp};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::num::NonZeroU32;

/// The failure of a lowering or of its check: a source error, or a defect of this elaborator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    Source(Error),
    Defect(String),
}

/// A lowered design: the core design, the emitted name and the units of each instantiation
/// in the order they finish, and the fuel of the elaboration with the lowering.
pub struct Lowered {
    pub design: CDesign,
    units: Vec<(String, u64)>,
    used: u64,
}

impl Lowered {
    /// The fuel of the elaboration with the lowering.
    #[must_use]
    pub fn used(&self) -> u64 {
        self.used
    }

    /// The output of `cost` (section 8): the total, then the units of each instantiation,
    /// sorted by its emitted name.
    #[must_use]
    pub fn cost(&self) -> String {
        cost_lines(self.used, self.units.clone())
    }
}

/// The lines of `cost` for the total `total` and the units of each emitted name.
pub(crate) fn cost_lines(total: u64, mut lines: Vec<(String, u64)>) -> String {
    lines.sort();
    let mut out = format!("total {total}\n");
    for (x, u) in lines {
        let _ = writeln!(out, "{x} {u}");
    }
    out
}

/// Lowers `d` with the fuel that its elaboration leaves.
pub(crate) fn lower(d: &Design) -> Result<Result<Lowered, Failure>, StackError> {
    #[cfg(test)]
    let run = crate::counters::current();
    parse::on_stack(d.graph.height(), || {
        // The lowering thread counts into the run of its parent.
        #[cfg(test)]
        if let Some(run) = run {
            crate::counters::join(run);
        }
        let mut lower = Lower {
            design: d,
            fuel: d.left,
            temps: Vec::new(),
            count: 0,
            shares: BTreeMap::new(),
            shapes: Shapes::default(),
            mems: Vec::new(),
        };
        let lowered = lower.design();
        lowered.map(|(design, units)| Lowered {
            design,
            units,
            used: d.used() + (d.left - lower.fuel),
        })
    })
}

/// The check of pass 6. A core `E008` is `S020` at its position, with its file index, and each
/// other core error is a defect.
///
/// # Errors
/// Returns the failure of the check.
pub fn check(design: &CDesign) -> Result<core_ir::typed::Design, Failure> {
    core_ir::check::check(design).map_err(|e| {
        if e.code == ErrorCode::E008 {
            Failure::Source(Error {
                code: Code::S020,
                pos: Pos {
                    file: usize::try_from(e.span.file).unwrap_or(usize::MAX),
                    line: usize::try_from(e.span.line).unwrap_or(usize::MAX),
                    col: usize::try_from(e.span.col).unwrap_or(usize::MAX),
                },
                message: "the design has a combinational cycle through this statement, so its \
                          value depends on itself in one cycle; break the cycle with a register"
                    .to_owned(),
            })
        } else {
            Failure::Defect(e.to_string())
        }
    })
}

type R<T> = Result<T, Failure>;

fn defect<T>(msg: &str) -> R<T> {
    Err(Failure::Defect(msg.to_owned()))
}

/// The request values of the memory `mem` for the tag check (section 7.5): the address and
/// the enable of the read at its first `read_port` call, then the address, each leaf of the data,
/// and the enable of the write at its first `write_port` call.
fn requests(mem: &Mem, read: [Expr; 2], addr: Expr, data: Vec<Expr>, en: Expr) -> Vec<Request> {
    let rp = mem.read_at.map_or(mem.pos, |h| h.0);
    let wp = mem.write_at.map_or(mem.pos, |h| h.0);
    let mut out: Vec<Request> = read
        .into_iter()
        .map(|value| Request { pos: rp, value })
        .collect();
    out.extend(
        std::iter::once(addr)
            .chain(data)
            .chain(std::iter::once(en))
            .map(|value| Request { pos: wp, value }),
    );
    out
}

/// Where the value of a leaf comes from, while the walk over the leaves of a type descends: a
/// static value, a hardware value, a node of an aggregate, a reference, or nothing. A reference
/// is the node of the aggregate and the number of leaf fields of the walk at which it starts, so
/// a descent copies nothing: the leaf makes its name from the leaf fields below that number.
/// The walk of a type never expands a reference.
enum Src<'a> {
    Missing,
    Val(&'a Value),
    /// The tag or the payload of a static enum: a finite value of the width of its bits.
    Bits(&'a Bits),
    Hw(HwId),
    Agg(&'a Agg),
    /// A reference, the number of leaf fields at which it starts, and the bit offset of the
    /// part in the word of the reference. Only a word reads the offset.
    Ref(&'a Agg, usize, u64),
}

impl<'a> Src<'a> {
    /// The source of the part `a` that starts at `depth` leaf fields.
    fn of(a: &'a Agg, depth: usize) -> Src<'a> {
        match a {
            Agg::Static(v) => Src::Val(v),
            Agg::Hw(h) => Src::Hw(*h),
            Agg::Ref(..) => Src::Ref(a, depth, 0),
            a => Src::Agg(a),
        }
    }

    /// The source of the part `k` at `depth` leaf fields, at the bit offset `offset` in its
    /// parent.
    fn part(&self, k: u64, depth: usize, offset: u64) -> Src<'a> {
        let k = usize::try_from(k).unwrap_or(usize::MAX);
        match self {
            Src::Val(Value::Array(_, xs) | Value::Tuple(_, xs) | Value::Record(_, xs)) => {
                xs.get(k).map_or(Src::Missing, Src::Val)
            }
            Src::Val(Value::Enum(_, tag, payload)) => match k {
                0 => Src::Bits(tag),
                1 => payload.as_ref().map_or(Src::Missing, Src::Bits),
                _ => Src::Missing,
            },
            Src::Agg(Agg::Array(_, p) | Agg::Tuple(_, p) | Agg::Record(_, p)) => {
                p.0.get(k).map_or(Src::Missing, |a| Src::of(a, depth))
            }
            Src::Ref(a, from, at) => Src::Ref(a, *from, at.saturating_add(offset)),
            _ => Src::Missing,
        }
    }
}

/// A part of the write data of a memory (`word_parts`): a leaf with its type, its source, and
/// its leaf fields, or the constant 0 of reserved bits of a width (ADR 0057).
enum WordPart<'a> {
    Leaf(TyId, Src<'a>, Vec<Field>),
    Zero(u32),
}

/// The charge of a field: its length in bytes, at least 1. A made field that holds an
/// integer charges the square of the size of the integer instead, at least 1. The version
/// field of a package prefix charges its length in bytes, because its integers are below
/// `2^64` (section 5.4).
fn field_units(f: &Field) -> u128 {
    match f {
        Field::Release(..) => f.encode().len() as u128,
        Field::User(x) => x.len().max(1) as u128,
        Field::Int(n) | Field::Elem(n) => u128::from(int_size(n)).pow(2),
        Field::Call(_) | Field::Version(_) | Field::Temp(_) | Field::Family(_) => 1,
        Field::Bool(_) => 2,
        Field::Digest(h) => 2 + h.len() as u128,
        Field::Role(r) => r.text().len() as u128,
    }
}

/// The charge of a name: the charge of each field of `encode p`, with the field `0k`.
fn name_units(p: &Name) -> u128 {
    let head = p.head.len().max(1) as u128;
    if p.keyword() {
        return head + 2;
    }
    let mut n = head;
    for f in &p.rest {
        n += field_units(f);
    }
    n
}

/// The step of the walk over the leaves of a type: the source of a part.
fn parts<'a>(src: &Src<'a>, k: u64, _: &Field, depth: usize, offset: u64) -> Src<'a> {
    src.part(k, depth, offset)
}

/// The name `base` with the leaf fields `fields`.
fn with_fields(base: &Name, fields: &[Field]) -> Name {
    Name {
        head: base.head.clone(),
        rest: base.rest.iter().chain(fields).cloned().collect(),
    }
}

/// The core position of `p`. It keeps the file index, so that the core check orders by file
/// first and an `S020` in a module of a package names the file of that package.
fn span(p: Pos) -> Span {
    Span {
        file: u32::try_from(p.file).unwrap_or(u32::MAX),
        line: u32::try_from(p.line).unwrap_or(u32::MAX),
        col: u32::try_from(p.col).unwrap_or(u32::MAX),
    }
}

fn cname(text: String, c: Span) -> CName {
    CName { text, span: c }
}

fn num(value: u32, c: Span) -> Num {
    Num { value, span: c }
}

fn konst(c: Span, w: u32, v: Nat) -> Expr {
    Expr::Const {
        width: num(w, c),
        value: v,
        value_span: c,
        span: c,
    }
}

fn small(c: Span, w: u32, v: u32) -> Expr {
    konst(c, w, nat(u64::from(v)))
}

fn bin(c: Span, op: CBin, a: Expr, b: Expr) -> Expr {
    Expr::Binary {
        op,
        lhs: Box::new(a),
        rhs: Box::new(b),
        span: c,
    }
}

fn icmp(c: Span, pred: Pred, a: Expr, b: Expr) -> Expr {
    Expr::Icmp {
        pred,
        lhs: Box::new(a),
        rhs: Box::new(b),
        span: c,
    }
}

fn mux(c: Span, s: Expr, a: Expr, b: Expr) -> Expr {
    Expr::Mux {
        cond: Box::new(s),
        then: Box::new(a),
        els: Box::new(b),
        span: c,
    }
}

fn replicate(c: Span, a: Expr, count: u32) -> Expr {
    Expr::Replicate {
        arg: Box::new(a),
        count: num(count, c),
        span: c,
    }
}

fn extract(c: Span, a: Expr, lo: u32, w: u32) -> Expr {
    Expr::Extract {
        arg: Box::new(a),
        lo,
        width: num(w, c),
        span: c,
    }
}

/// The width of a hardware type.
fn width(t: &Ty) -> u32 {
    match t {
        Ty::UInt(w) | Ty::SInt(w) => *w,
        _ => 1,
    }
}

fn signed(t: &Ty) -> bool {
    matches!(t, Ty::SInt(_))
}

/// The constant of a static scalar value at a hardware use: its value modulo `2^w`. A value
/// that is not a scalar has no constant: a leaf never holds one.
fn const_of(c: Span, v: &Value) -> R<Expr> {
    #[cfg(test)]
    crate::counters::add(
        crate::counters::Count::Words,
        match v {
            Value::UInt(x) | Value::SInt(x) => crate::int::word_count(x),
            _ => 1,
        },
    );
    match v {
        Value::Bool(b) => Ok(small(c, 1, u32::from(*b))),
        Value::UInt(x) | Value::SInt(x) => Ok(konst(c, x.width(), constant(x))),
        _ => defect("a static leaf is not a scalar"),
    }
}

/// The constant of the bits of a static enum part.
fn const_bits(c: Span, x: &Bits) -> Expr {
    #[cfg(test)]
    crate::counters::add(crate::counters::Count::Words, crate::int::word_count(x));
    konst(c, x.width(), constant(x))
}

/// The core operation of a binary node that is not a shift, or its predicate.
#[derive(Clone, Copy)]
enum Core {
    Bin(CBin),
    Pred(Pred),
}

fn bin_op(op: BinOp, signed: bool) -> Option<Core> {
    Some(match op {
        BinOp::Addw => Core::Bin(CBin::Add),
        BinOp::Subw => Core::Bin(CBin::Sub),
        BinOp::Mulw => Core::Bin(CBin::Mul),
        BinOp::And | BinOp::Land => Core::Bin(CBin::And),
        BinOp::Or | BinOp::Lor => Core::Bin(CBin::Or),
        BinOp::Xor => Core::Bin(CBin::Xor),
        BinOp::Concat => Core::Bin(CBin::Concat),
        BinOp::Eq => Core::Pred(Pred::Eq),
        BinOp::Ne => Core::Pred(Pred::Ne),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Core::Pred(crate::ops::pred(op, signed)),
        _ => return None,
    })
}

/// A node of the left spine of a chain of binary nodes: its position, the width of its type,
/// its core operation, and its right operand.
struct Link {
    pos: Pos,
    width: u32,
    core: Core,
    right: HwId,
}

/// The core node of a binary operation or of a predicate.
fn core_bin(c: Span, core: Core, a: Expr, b: Expr) -> Expr {
    match core {
        Core::Bin(op) => bin(c, op, a, b),
        Core::Pred(pred) => icmp(c, pred, a, b),
    }
}

/// A lowered expression and its effective height. A leaf and a reference to a temporary
/// have the height 1 and the charge of a copy of them.
struct Low {
    expr: Expr,
    copy: Option<u128>,
    height: u64,
}

/// The `inst` statements of `m` in canonical order: the name of each instance and of its item.
fn insts_in_order(m: &Module) -> Vec<(&str, &str)> {
    let mut insts: Vec<(&str, &str)> = m
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Inst { name, module, .. } => Some((name.text.as_str(), module.text.as_str())),
            _ => None,
        })
        .collect();
    insts.sort_unstable_by(|a, b| {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Tagged, 1);
        a.0.cmp(b.0)
    });
    insts
}

fn up(height: u64) -> u64 {
    height + 1
}

/// A node that a copy cannot repeat.
fn inner(expr: Expr, height: u64) -> Low {
    Low {
        expr,
        copy: None,
        height,
    }
}

/// The core name of the target of a statement: the name of its leaf, or the name of a child
/// input with its leaf fields. Its temporaries are named after it.
type Target<'a> = &'a Name;

/// The fuel, the temporaries of the current module, and the number of the next temporary of
/// the current statement.
struct Lower<'d> {
    design: &'d Design,
    fuel: u64,
    temps: Vec<Stmt>,
    count: u64,
    /// The temporary of each shared condition (`Op::Share`) that a statement of the current
    /// module already bound.
    shares: BTreeMap<u64, Name>,
    /// The non-empty parts of the tuple and struct types that the walks over leaves met.
    shapes: Shapes,
    /// The request values of each memory of the current module, for the tag check.
    mems: Vec<Memory>,
}

/// A node that a rule uses twice: its two uses and its effective height.
struct Twice {
    first: Expr,
    second: Expr,
    height: u64,
}

impl<'d> Lower<'d> {
    fn charge(&mut self, pos: Pos, units: u128) -> R<()> {
        match u64::try_from(units) {
            Ok(units) if units <= self.fuel => {
                self.fuel -= units;
                Ok(())
            }
            _ => Err(Failure::Source(Error {
                code: Code::S015,
                pos,
                message: format!(
                    "the fuel cannot pay {units} unit(s) of the lowering; {} remain; raise --fuel",
                    self.fuel
                ),
            })),
        }
    }

    fn text(&self, sym: Sym) -> String {
        self.design.texts.get(sym).cloned().unwrap_or_default()
    }

    fn path(&self, path: PathId) -> Name {
        self.design.paths.name(path, &self.design.texts)
    }

    /// The domain port `<domain>$<role>`.
    fn role(&self, domain: Sym, role: Role) -> Name {
        Name {
            head: self.text(domain),
            rest: vec![Field::Role(role)],
        }
    }

    fn ty(&self, hw: HwId) -> Ty {
        self.design.graph.ty(hw)
    }

    fn pos(&self, hw: HwId, or: Pos) -> Pos {
        self.design.graph.node(hw).map_or(or, |node| node.pos)
    }

    /// The core name of `name`. It charges the fields first.
    fn name(&mut self, pos: Pos, name: &Name) -> R<CName> {
        self.charge(pos, name_units(name))?;
        Ok(cname(encode(name), span(pos)))
    }

    /// Binds `expr` of width `width` to the next temporary of `target` at `at`.
    fn bind_temp(&mut self, pos: Pos, target: Target, width: u32, at: Pos, expr: Expr) -> R<Name> {
        let mut temp = target.clone();
        temp.rest.push(Field::Temp(self.count));
        self.count += 1;
        self.charge(pos, 1)?;
        let name = self.name(pos, &temp)?;
        let at = span(at);
        self.temps.push(Stmt::Let {
            name: CName { span: at, ..name },
            width: num(width, at),
            expr,
            span: at,
        });
        Ok(temp)
    }

    /// A reference to the temporary `temp`.
    fn temp_ref(&mut self, pos: Pos, temp: &Name) -> R<Expr> {
        self.charge(pos, 1)?;
        Ok(Expr::Ref(self.name(pos, temp)?))
    }

    /// The operand `low` of width `width` for a rule that uses it twice. A leaf is copied.
    /// Another operand binds to a temporary at `at`, both uses refer to it, and its effective
    /// height is 1.
    fn twice(&mut self, pos: Pos, target: Target, width: u32, at: Pos, low: Low) -> R<Twice> {
        if let Some(units) = low.copy {
            self.charge(pos, units)?;
            return Ok(Twice {
                first: low.expr.clone(),
                second: low.expr,
                height: low.height,
            });
        }
        let temp = self.bind_temp(pos, target, width, at, low.expr)?;
        Ok(Twice {
            first: self.temp_ref(pos, &temp)?,
            second: self.temp_ref(pos, &temp)?,
            height: 1,
        })
    }

    /// A node whose effective height reaches 64 binds to a temporary, unless it is the value
    /// of the statement.
    fn deep(&mut self, pos: Pos, target: Target, width: u32, root: bool, low: Low) -> R<Low> {
        if root || low.height < 64 {
            return Ok(low);
        }
        let temp = self.bind_temp(pos, target, width, pos, low.expr)?;
        Ok(Low {
            expr: self.temp_ref(pos, &temp)?,
            copy: Some(1 + name_units(&temp)),
            height: 1,
        })
    }

    /// An operand of a node of the statement of `target`.
    fn operand(&mut self, target: Target, hw: HwId) -> R<Low> {
        self.lower(target, false, hw)
    }

    /// The lowering of the hardware value `hw` for the statement of `target`. Each case
    /// charges its own core nodes, then lowers its operands from left to right. `root` marks
    /// the value of the statement.
    fn lower(&mut self, target: Target, root: bool, hw: HwId) -> R<Low> {
        let graph = &self.design.graph;
        let Some(node) = graph.node(hw) else {
            return defect("a hardware id is outside its arena");
        };
        let (pos, ty) = (node.pos, node.ty.clone());
        let at = span(pos);
        let low = match (&node.op, node.args.as_slice()) {
            (op, []) => self.leaf(pos, &ty, op)?,
            (Op::Un(op), [arg]) => self.unary(target, pos, &ty, *op, *arg)?,
            (Op::Bin(op @ (BinOp::Shl | BinOp::Shr)), [arg, count]) => {
                self.shift(target, pos, &ty, *op, *arg, *count)?
            }
            (Op::Bin(op), [lhs, rhs]) => self.binary(target, pos, *op, *lhs, *rhs)?,
            (Op::Mux, [sel, then, els]) => {
                self.charge(pos, 1)?;
                let sel = self.operand(target, *sel)?;
                let then = self.operand(target, *then)?;
                let els = self.operand(target, *els)?;
                let height = up(sel.height.max(then.height).max(els.height));
                inner(mux(at, sel.expr, then.expr, els.expr), height)
            }
            (Op::Share(k), [arg]) => self.share(target, pos, *k, *arg)?,
            (Op::Extract { off, w }, [arg]) => {
                self.charge(pos, 1)?;
                let arg = self.operand(target, *arg)?;
                inner(extract(at, arg.expr, *off, *w), up(arg.height))
            }
            (Op::Pack(w), args) => self.pack(target, pos, *w, args)?,
            (Op::Resize, [arg]) => self.resize(target, pos, &ty, *arg)?,
            (Op::Reinterpret, [arg]) => {
                let arg = self.operand(target, *arg)?;
                Low {
                    height: up(arg.height),
                    ..arg
                }
            }
            // A retype is its operand: no core node, and the same effective height.
            (Op::Retype, [arg]) => return self.lower(target, root, *arg),
            (Op::Onehot, args) => self.onehot(target, pos, width(&ty), args)?,
            (Op::Rest, args) => self.rest(target, pos, args)?,
            _ => return defect("a hardware node has the wrong number of operands"),
        };
        self.deep(pos, target, width(&ty), root, low)
    }

    /// A binary node and the chain of binary nodes on its left spine. The chain of `==` on an
    /// aggregate is as long as its leaf count, so the spine lowers in a loop, in the order of
    /// the recursion: each node charges before its left operand, and each node lowers its right
    /// operand and binds after its left operand. The recursion only enters the right operands.
    fn binary(&mut self, target: Target, pos: Pos, op: BinOp, lhs: HwId, rhs: HwId) -> R<Low> {
        let design = self.design;
        let graph = &design.graph;
        let Some(core) = bin_op(op, signed(&graph.ty(lhs))) else {
            return defect("a binary node has no core operation");
        };
        self.charge(pos, 1)?;
        let mut links: Vec<Link> = Vec::new();
        let mut cur = lhs;
        while let Some(node) = graph.node(cur)
            && let (Op::Bin(o), [l, r]) = (&node.op, node.args.as_slice())
            && let Some(core) = bin_op(*o, signed(&graph.ty(*l)))
        {
            self.charge(node.pos, 1)?;
            links.push(Link {
                pos: node.pos,
                width: width(&node.ty),
                core,
                right: *r,
            });
            cur = *l;
        }
        let mut low = self.operand(target, cur)?;
        for link in links.into_iter().rev() {
            let right = self.operand(target, link.right)?;
            let height = up(low.height.max(right.height));
            let expr = core_bin(span(link.pos), link.core, low.expr, right.expr);
            low = self.deep(link.pos, target, link.width, false, inner(expr, height))?;
        }
        let right = self.operand(target, rhs)?;
        let height = up(low.height.max(right.height));
        Ok(inner(
            core_bin(span(pos), core, low.expr, right.expr),
            height,
        ))
    }

    /// A `onehot` node of the selects `s_0` to `s_(m-1)` and the values `v_0` to `v_(m-1)`, in the
    /// AND-OR form of section 7.4: `(or (... (or a_0 a_1) ...) a_(m-1))` with
    /// `a_j = (and (replicate s_j w) v_j)`. The operands lower first, in order: the selects, then
    /// the values. Thus the temporary numbers of the selects do not depend on the temporaries of
    /// the values. Then a loop runs over the arms. Arm `j` charges and builds its `replicate`
    /// node, then its `and` node. Each of them binds right after it is built when its effective
    /// height reaches 64. From arm 1 on, the chain so far then binds by the same rule, and the
    /// `or` node charges and builds. Thus the `and` node of an arm binds before the chain that
    /// it joins, and the recursion does not follow the arm count.
    fn onehot(&mut self, target: Target, pos: Pos, w: u32, args: &[HwId]) -> R<Low> {
        let m = args.len() / 2;
        if args.len() != 2 * m {
            return defect("a `onehot` node has the wrong number of operands");
        }
        let at = span(pos);
        let mut lows = Vec::with_capacity(args.len());
        for arg in args {
            lows.push(self.operand(target, *arg)?);
        }
        let values = lows.split_off(m);
        let mut chain: Option<Low> = None;
        for (select, value) in lows.into_iter().zip(values) {
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Chained, 1);
            self.charge(pos, 1)?;
            let low = inner(replicate(at, select.expr, w), up(select.height));
            let mask = self.deep(pos, target, w, false, low)?;
            self.charge(pos, 1)?;
            let height = up(mask.height.max(value.height));
            let term = inner(bin(at, CBin::And, mask.expr, value.expr), height);
            let term = self.deep(pos, target, w, false, term)?;
            chain = Some(match chain.take() {
                None => term,
                Some(low) => {
                    let low = self.deep(pos, target, w, false, low)?;
                    self.charge(pos, 1)?;
                    let height = up(low.height.max(term.height));
                    inner(bin(at, CBin::Or, low.expr, term.expr), height)
                }
            });
        }
        match chain {
            Some(low) => Ok(low),
            None => defect("a `onehot` node has no arm"),
        }
    }

    /// A `rest` node of the selects `s_0` to `s_(n-1)`: `(xor (or (... (or s_0 s_1) ...) s_(n-1))
    /// (const 1 1))`. The `xor` node and its constant charge first. Then the chain builds from
    /// `s_0`: each step binds the chain so far, charges its `or` node, then lowers its select. At
    /// the end, the chain binds before the `xor` node. One select gives `(xor s_0 (const 1 1))`.
    fn rest(&mut self, target: Target, pos: Pos, args: &[HwId]) -> R<Low> {
        let at = span(pos);
        self.charge(pos, 2)?;
        let mut chain: Option<Low> = None;
        for arg in args {
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Chained, 1);
            chain = Some(match chain.take() {
                None => self.operand(target, *arg)?,
                Some(low) => {
                    let low = self.deep(pos, target, 1, false, low)?;
                    self.charge(pos, 1)?;
                    let select = self.operand(target, *arg)?;
                    let height = up(low.height.max(select.height));
                    inner(bin(at, CBin::Or, low.expr, select.expr), height)
                }
            });
        }
        let Some(low) = chain else {
            return defect("a `rest` node has no select");
        };
        let low = self.deep(pos, target, 1, false, low)?;
        Ok(inner(
            bin(at, CBin::Xor, low.expr, small(at, 1, 1)),
            up(low.height),
        ))
    }

    /// The pack of the leaves `args` into `UInt[w]` (section 7.4):
    /// `(concat l_(n-1) (concat ... l_0))` of the leaves `l_0` to `l_(n-1)` with `q` bits, inside
    /// `(concat (const (w - q) 0) ..)` when `q < w`. One leaf is that leaf. The high bits
    /// charge their two nodes first. Then the chain builds in a loop from `l_0`, as the write
    /// data of a memory does: each step charges its `concat` node, then lowers its leaf. Before
    /// that, the chain so far binds to a temporary of `target` when its effective height reaches
    /// 64. Thus the recursion does not follow the leaf count.
    fn pack(&mut self, target: Target, pos: Pos, w: u32, args: &[HwId]) -> R<Low> {
        let at = span(pos);
        let widths: Vec<u32> = args.iter().map(|a| width(&self.ty(*a))).collect();
        let bits: u64 = widths.iter().map(|x| u64::from(*x)).sum();
        if bits < u64::from(w) {
            self.charge(pos, 2)?;
        }
        let mut chain: Option<(Low, u32)> = None;
        for (arg, leaf) in args.iter().zip(widths) {
            chain = Some(match chain.take() {
                None => (self.operand(target, *arg)?, leaf),
                Some((low, n)) => {
                    let low = self.deep(pos, target, n, false, low)?;
                    #[cfg(test)]
                    crate::counters::add(crate::counters::Count::Chained, 1);
                    self.charge(pos, 1)?;
                    let high = self.operand(target, *arg)?;
                    let height = up(high.height.max(low.height));
                    let expr = bin(at, CBin::Concat, high.expr, low.expr);
                    (inner(expr, height), n + leaf)
                }
            });
        }
        let Some((low, n)) = chain else {
            return defect("a pack has no leaf");
        };
        if n < w {
            let low = self.deep(pos, target, n, false, low)?;
            let expr = bin(at, CBin::Concat, small(at, w - n, 0), low.expr);
            return Ok(inner(expr, up(low.height)));
        }
        Ok(low)
    }

    /// A shared condition. Its first lowering in the module binds it to a temporary of that
    /// statement, after the temporaries of the condition itself. Each later use refers to it.
    fn share(&mut self, target: Target, pos: Pos, k: u64, arg: HwId) -> R<Low> {
        let temp = if let Some(temp) = self.shares.get(&k) {
            temp.clone()
        } else {
            let (width, at) = (width(&self.ty(arg)), self.pos(arg, pos));
            let low = self.operand(target, arg)?;
            let temp = self.bind_temp(pos, target, width, at, low.expr)?;
            self.shares.insert(k, temp.clone());
            temp
        };
        Ok(Low {
            expr: self.temp_ref(pos, &temp)?,
            copy: Some(1 + name_units(&temp)),
            height: 1,
        })
    }

    /// A reference to the core name `name`, and the charge of a copy of it.
    fn ref_leaf(&mut self, pos: Pos, name: &Name) -> R<(Expr, u128)> {
        let units = 1 + name_units(name);
        self.charge(pos, 1)?;
        Ok((Expr::Ref(self.name(pos, name)?), units))
    }

    /// A reference to the output `port` of the child `inst`, and the charge of a copy of it.
    fn out_leaf(&mut self, pos: Pos, inst: &Name, port: &Name) -> R<(Expr, u128)> {
        let units = 1 + name_units(inst) + name_units(port);
        self.charge(pos, 1)?;
        let inst = self.name(pos, inst)?;
        let port = self.name(pos, port)?;
        let expr = Expr::InstOut {
            inst,
            port,
            span: span(pos),
        };
        Ok((expr, units))
    }

    /// A leaf of the word of the memory with the path `mem`, at the bit offset `off`: an
    /// `extract` of the read register `<mem>$0rdata` of the width `w`. It is no leaf to copy, and
    /// its height is 2.
    fn word_leaf(&mut self, pos: Pos, mem: &Name, off: u64, w: u32) -> R<Low> {
        self.charge(pos, 2)?;
        let x = self.name(pos, &with_fields(mem, &[Field::Role(Role::Rdata)]))?;
        let lo = u32::try_from(off).unwrap_or(u32::MAX);
        Ok(inner(extract(span(pos), Expr::Ref(x), lo, w), 2))
    }

    /// A node without operands: a name, a child output, a leaf of a memory word, or a constant.
    fn leaf(&mut self, pos: Pos, ty: &Ty, op: &Op) -> R<Low> {
        let at = span(pos);
        let (expr, units) = match op {
            Op::Word(mem, off) => return self.word_leaf(pos, &self.path(*mem), *off, width(ty)),
            Op::Ref(path) => self.ref_leaf(pos, &self.path(*path))?,
            Op::Out(inst, port) => self.out_leaf(pos, &self.path(*inst), &self.path(*port))?,
            Op::Lit(v) => {
                self.charge(pos, 1)?;
                (const_of(at, v)?, 1)
            }
            Op::Count { .. } => {
                self.charge(pos, 1)?;
                (small(at, 1, 0), 1)
            }
            _ => return defect("a hardware node has the wrong number of operands"),
        };
        Ok(Low {
            expr,
            copy: Some(units),
            height: 1,
        })
    }

    /// `!a`, `~a`, and `-a`.
    fn unary(&mut self, target: Target, pos: Pos, ty: &Ty, op: UnOp, arg: HwId) -> R<Low> {
        let at = span(pos);
        self.charge(pos, if op == UnOp::Inv { 1 } else { 2 })?;
        let arg = self.operand(target, arg)?;
        let expr = match op {
            UnOp::Not => bin(at, CBin::Xor, arg.expr, small(at, 1, 1)),
            UnOp::Inv => Expr::Unary {
                op: CUn::Not,
                arg: Box::new(arg.expr),
                span: at,
            },
            UnOp::Neg => bin(at, CBin::Sub, small(at, width(ty), 0), arg.expr),
        };
        Ok(inner(expr, up(arg.height)))
    }

    /// A shift of `arg` by `count`, with the rows of section 7.4 for the width of the count.
    fn shift(
        &mut self,
        target: Target,
        pos: Pos,
        ty: &Ty,
        op: BinOp,
        arg: HwId,
        count: HwId,
    ) -> R<Low> {
        let at = span(pos);
        let w = width(ty);
        let core = match (op, signed(ty)) {
            (BinOp::Shl, _) => CBin::Shl,
            (_, true) => CBin::Shrs,
            (_, false) => CBin::Shru,
        };
        if let Some(Op::Count { amount, .. }) = self.design.graph.node(count).map(|n| &n.op) {
            let amount = (*amount).min(w);
            self.charge(pos, 2)?;
            let arg = self.operand(target, arg)?;
            let expr = bin(at, core, arg.expr, small(at, w, amount));
            return Ok(inner(expr, up(arg.height)));
        }
        let wc = width(&self.ty(count));
        if wc <= w {
            self.charge(pos, if wc == w { 1 } else { 3 })?;
            let arg = self.operand(target, arg)?;
            let amount = self.operand(target, count)?;
            let height = up(arg.height.max(amount.height));
            let amount = if wc == w {
                amount.expr
            } else {
                bin(at, CBin::Concat, small(at, w - wc, 0), amount.expr)
            };
            return Ok(inner(bin(at, core, arg.expr, amount), height));
        }
        let shrs = core == CBin::Shrs;
        self.charge(pos, if shrs { 7 } else { 6 })?;
        let lowered = self.operand(target, arg)?;
        let amount = self.operand(target, count)?;
        let (fill, arg, arg_height) = if shrs {
            let at_arg = self.pos(arg, pos);
            let arg = self.twice(pos, target, w, at_arg, lowered)?;
            let fill = bin(at, CBin::Shrs, arg.first, small(at, w, w - 1));
            (fill, arg.second, arg.height)
        } else {
            (small(at, w, 0), lowered.expr, lowered.height)
        };
        let at_count = self.pos(count, pos);
        let amount = self.twice(pos, target, wc, at_count, amount)?;
        let over = icmp(at, Pred::Uge, amount.first, small(at, wc, w));
        let shifted = bin(at, core, arg, extract(at, amount.second, 0, w));
        let height = up(arg_height.max(amount.height));
        Ok(inner(mux(at, over, fill, shifted), height))
    }

    /// `resize` of `arg` to the type `ty`.
    fn resize(&mut self, target: Target, pos: Pos, ty: &Ty, arg: HwId) -> R<Low> {
        let at = span(pos);
        let (to, from) = (width(ty), width(&self.ty(arg)));
        if to == from {
            let arg = self.operand(target, arg)?;
            return Ok(Low {
                height: up(arg.height),
                ..arg
            });
        }
        if to < from {
            self.charge(pos, 1)?;
            let arg = self.operand(target, arg)?;
            return Ok(inner(extract(at, arg.expr, 0, to), up(arg.height)));
        }
        if !signed(ty) {
            self.charge(pos, 2)?;
            let arg = self.operand(target, arg)?;
            let expr = bin(at, CBin::Concat, small(at, to - from, 0), arg.expr);
            return Ok(inner(expr, up(arg.height)));
        }
        self.charge(pos, 3)?;
        let lowered = self.operand(target, arg)?;
        let at_arg = self.pos(arg, pos);
        let arg = self.twice(pos, target, from, at_arg, lowered)?;
        let sign = Expr::Replicate {
            arg: Box::new(extract(at, arg.first, from - 1, 1)),
            count: num(to - from, at),
            span: at,
        };
        Ok(inner(
            bin(at, CBin::Concat, sign, arg.second),
            up(arg.height),
        ))
    }

    /// The value of one statement with the target `target`. Its temporaries count from 0.
    fn value(&mut self, target: Target, hw: HwId) -> R<Expr> {
        self.count = 0;
        Ok(self.lower(target, true, hw)?.expr)
    }

    /// A reference to a domain port.
    fn domain_ref(&mut self, pos: Pos, name: &Name) -> R<Expr> {
        self.charge(pos, 1)?;
        Ok(Expr::Ref(self.name(pos, name)?))
    }

    /// The connections of the domains of a child with the formals `child` that get the parent
    /// domains `parent` (section 7.5), as Lean `domainConns`. Each formal in clause order gives
    /// its clock, then its reset.
    fn domain_conns(&mut self, pos: Pos, child: &[Sym], parent: &[Sym]) -> R<Vec<Conn>> {
        if child.len() != parent.len() {
            return defect("a map without a domain for each formal");
        }
        let mut conns = Vec::with_capacity(2 * child.len());
        for (&c, &p) in child.iter().zip(parent) {
            for role in [Role::Clk, Role::Rst] {
                self.charge(pos, 1)?;
                let port = self.name(pos, &self.role(c, role))?;
                let expr = self.domain_ref(pos, &self.role(p, role))?;
                conns.push(Conn {
                    port,
                    expr,
                    span: span(pos),
                });
            }
        }
        Ok(conns)
    }

    /// The connections of the domains of a child extern with the entry `x` whose formals get
    /// the parent domains `parents`, in clause order, as Lean `externConns`. Each field of the
    /// entry gives its clock port, then its reset port, if it has one. Each name charges 1 and
    /// its bytes. A field without a clock belongs to an extern without a domain, so it gives no
    /// connection.
    fn extern_conns(&mut self, pos: Pos, x: &package::Extern, parents: &[Sym]) -> R<Vec<Conn>> {
        let at = span(pos);
        let mut conns = Vec::new();
        for (k, (clock, reset)) in x.fields().into_iter().enumerate() {
            let Some((clock, _)) = clock else { continue };
            let Some(&parent) = parents.get(k) else {
                return defect("a clocked child in a combinational module");
            };
            self.charge(pos, 1 + clock.len() as u128)?;
            let expr = self.domain_ref(pos, &self.role(parent, Role::Clk))?;
            conns.push(Conn {
                port: cname(clock.clone(), at),
                expr,
                span: at,
            });
            if let Some((reset, _)) = reset {
                self.charge(pos, 1 + reset.len() as u128)?;
                let expr = self.domain_ref(pos, &self.role(parent, Role::Rst))?;
                conns.push(Conn {
                    port: cname(reset.clone(), at),
                    expr,
                    span: at,
                });
            }
        }
        Ok(conns)
    }

    /// The domain `FROM` of each crossing input of the entry `x` of the done extern `inst`, by
    /// its public name, as an index of the domain table of the extern.
    fn crossing_froms<'x>(&self, inst: &Inst, x: &'x package::Extern) -> BTreeMap<&'x str, usize> {
        let mut froms = BTreeMap::new();
        for c in &x.crossings {
            let src = inst
                .body
                .domains
                .iter()
                .position(|&d| self.design.texts.get(d).is_some_and(|t| *t == c.src));
            if let Some(k) = src {
                froms.insert(c.input.as_str(), k);
            }
        }
        froms
    }

    /// The core extern of the done extern `inst` with the entry `x` (section 7.5), as Lean
    /// `lowerExtern`, and its name. The clock port and the reset port of each field of the entry
    /// come first, in entry order, if the extern has a domain. The scalar ports follow in the
    /// order of the port layout, and an empty port gives none. Each port charges 1 and the bytes
    /// of its name. Each output gets one `deps` entry: the inputs of its entry, else each input
    /// of the declaration. Each input of an entry charges 1. For the tag check of a parent, a
    /// crossing input has the domain `FROM` of its `crossing` field (slice 6b).
    fn extern_item(&mut self, inst: &Inst, x: &package::Extern) -> R<(Extern, String, Child)> {
        let at = span(inst.pos);
        self.charge(inst.pos, 1 + x.name.len() as u128)?;
        let mut ports = Vec::new();
        // The item for the check of a parent: the declared domains and the clock and reset
        // inputs.
        let mut child = Child::default();
        if !inst.body.domains.is_empty() {
            for (clock, reset) in x.fields() {
                if let Some((clock, _)) = clock {
                    self.charge(inst.pos, 1 + clock.len() as u128)?;
                    child.control.insert(clock.clone());
                    ports.push(Port {
                        dir: Dir::Input,
                        name: cname(clock.clone(), at),
                        ty: CTy::Clock,
                        span: at,
                    });
                }
                if let Some((reset, _)) = reset {
                    self.charge(inst.pos, 1 + reset.len() as u128)?;
                    child.control.insert(reset.clone());
                    ports.push(Port {
                        dir: Dir::Input,
                        name: cname(reset.clone(), at),
                        ty: CTy::Bits(num(1, at)),
                        span: at,
                    });
                }
            }
        }
        let froms = self.crossing_froms(inst, x);
        let mut inputs: Vec<String> = Vec::new();
        for q in &inst.iface.schema {
            let w = width(self.design.tys.get(q.ty));
            if w == 0 {
                continue;
            }
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Externed, 1);
            let at = span(q.pos);
            self.charge(q.pos, 1)?;
            let name = self.name(q.pos, &port_name(&self.text(q.sym), q.key))?;
            if q.input {
                inputs.push(name.text.clone());
            }
            if let Some(k) = froms.get(self.text(q.sym).as_str()).copied().or(q.domain) {
                child.domains.insert(name.text.clone(), k);
            }
            ports.push(Port {
                dir: if q.input { Dir::Input } else { Dir::Output },
                name,
                ty: CTy::Bits(num(w, at)),
                span: at,
            });
        }
        let by_output: BTreeMap<&str, &package::Dep> =
            x.deps.iter().map(|d| (d.output.as_str(), d)).collect();
        let live: BTreeSet<&str> = inputs.iter().map(String::as_str).collect();
        let mut deps = Vec::new();
        for q in &inst.iface.schema {
            if q.input || width(self.design.tys.get(q.ty)) == 0 {
                continue;
            }
            let output = self.text(q.sym);
            let listed: Vec<String> = match by_output.get(output.as_str()) {
                Some(d) => d
                    .inputs
                    .iter()
                    .filter(|(u, _)| live.contains(u.as_str()))
                    .map(|(u, _)| copy_text(u))
                    .collect(),
                None => inputs.iter().map(|u| copy_text(u)).collect(),
            };
            self.charge(q.pos, listed.len() as u128)?;
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Externed, listed.len() as u64);
            let at = span(q.pos);
            deps.push(Dep {
                out: cname(output, at),
                ins: listed.into_iter().map(|u| cname(u, at)).collect(),
                span: at,
            });
        }
        child.deps = Some(
            deps.iter()
                .map(|d| {
                    let ins = d.ins.iter().map(|i| i.text.clone()).collect();
                    (d.out.text.clone(), ins)
                })
                .collect(),
        );
        let name = encode(&inst.iface.name);
        let item = Extern {
            name: cname(x.name.clone(), at),
            ports,
            deps,
            span: at,
        };
        Ok((item, name, child))
    }

    /// The ports of `inst` in the port layout. They lower in declaration order. `info` gets the
    /// domain of each clock input, each reset input, and each port leaf with a domain. `child`
    /// gets the domain of each port leaf with a domain and the clock and reset inputs.
    fn ports(&mut self, inst: &Inst, info: &mut Info, child: &mut Child) -> R<Vec<Port>> {
        let body = &inst.body;
        let at = span(inst.pos);
        // The domain ports come for each formal of the domain table, the clock and then the reset.
        let mut domain = Vec::new();
        for (k, &d) in body.domains.iter().enumerate() {
            for (role, ty) in [(Role::Clk, CTy::Clock), (Role::Rst, CTy::Bits(num(1, at)))] {
                self.charge(inst.pos, 1)?;
                let name = self.name(inst.pos, &self.role(d, role))?;
                child.control.insert(name.text.clone());
                match role {
                    Role::Clk => info.clocks.push((name.text.clone(), k)),
                    _ => info.ports.push((name.text.clone(), k)),
                }
                domain.push(Port {
                    dir: Dir::Input,
                    name: CName { span: at, ..name },
                    ty,
                    span: at,
                });
            }
        }
        let mut ports = Vec::with_capacity(body.ports.len());
        for decl in &body.ports {
            let at = span(decl.pos);
            let mut leaves = Vec::new();
            let mut cursor = self.leaves(&decl.ty, ())?;
            while let Some((t, ())) = self.next_leaf(&mut cursor, |(), _, _, _, _| ())? {
                self.charge(decl.pos, 1)?;
                // The name of the leaf renders after its charge, so a port without a leaf copies
                // no text.
                let source = self.design.texts.get(decl.sym).map_or("", String::as_str);
                let name = layout::leaf_name(source, decl.key, cursor.fields());
                let name = self.name(decl.pos, &name)?;
                leaves.push(Port {
                    dir: if decl.input { Dir::Input } else { Dir::Output },
                    name,
                    ty: CTy::Bits(num(width(t), at)),
                    span: at,
                });
            }
            if let Some(k) = decl.domain {
                info.ports
                    .extend(leaves.iter().map(|l| (l.name.text.clone(), k)));
                child
                    .domains
                    .extend(leaves.iter().map(|l| (l.name.text.clone(), k)));
            }
            ports.push(layout::Declared {
                sym: decl.sym,
                key: decl.key,
                input: decl.input,
                leaves,
            });
        }
        let layout = layout::arrange(domain, ports, &self.design.texts);
        let mut ports = layout.inputs;
        ports.extend(layout.outputs);
        Ok(ports)
    }

    /// The registers of `inst`, one for each leaf, each with the reset of its domain. The
    /// reset constant is the leaf of the initial value. A register without a reset value has
    /// no reset node and no reset constant (section 7.5).
    fn regs(&mut self, inst: &Inst, stmts: &mut Vec<Stmt>) -> R<()> {
        // A register and a memory use the clock and the reset of their declared domain.
        for reg in &inst.body.regs {
            let Some(&domain) = inst.body.domains.get(reg.domain) else {
                return defect("a register without its domain");
            };
            let at = span(reg.pos);
            let base = self.path(reg.path);
            let origin = reg.init.as_ref().map_or(Src::Missing, Src::Val);
            let mut cursor = self.leaves(&reg.ty, origin)?;
            while let Some((t, src)) = self.next_leaf(&mut cursor, parts)? {
                self.charge(reg.pos, 2)?;
                let name = self.name(reg.pos, &with_fields(&base, cursor.fields()))?;
                let clk = self.name(reg.pos, &self.role(domain, Role::Clk))?;
                // Nor has a leaf below a hole of the reset value: each pair of the leaf and a
                // hole charges 1 (F92).
                let mut free = false;
                if reg.init.is_some() {
                    for q in &reg.free {
                        self.charge(reg.pos, 1)?;
                        free = free || cursor.fields().starts_with(q);
                    }
                }
                if reg.init.is_none() || free {
                    stmts.push(Stmt::Reg {
                        name,
                        width: num(width(t), at),
                        clk,
                        reset: None,
                        span: at,
                    });
                    continue;
                }
                let signal = self.domain_ref(reg.pos, &self.role(domain, Role::Rst))?;
                self.charge(reg.pos, 1)?;
                let value = match src {
                    Src::Val(zero) => const_of(at, zero)?,
                    Src::Bits(zero) => const_bits(at, zero),
                    _ => return defect("a register value has no constant leaf"),
                };
                stmts.push(Stmt::Reg {
                    name,
                    width: num(width(t), at),
                    clk,
                    reset: Some(Reset {
                        signal,
                        value,
                        span: at,
                    }),
                    span: at,
                });
            }
        }
        Ok(())
    }

    /// The memories of `inst`, one block each in declaration order.
    fn mems(&mut self, inst: &Inst, stmts: &mut Vec<Stmt>) -> R<()> {
        for mem in &inst.body.mems {
            let Some(&domain) = inst.body.domains.get(mem.domain) else {
                return defect("a memory without its domain");
            };
            self.mem(domain, mem, stmts)?;
        }
        Ok(())
    }

    /// A reference to the core name `name` at `pos`: one node and the bytes of the name.
    fn name_ref(&mut self, pos: Pos, name: &Name) -> R<Expr> {
        self.charge(pos, 1)?;
        Ok(Expr::Ref(self.name(pos, name)?))
    }

    /// Charges `units` core nodes of the memory block, apart from its write chain.
    fn block_charge(&mut self, pos: Pos, units: u128) -> R<()> {
        #[cfg(test)]
        crate::counters::add(
            crate::counters::Count::Blocked,
            u64::try_from(units).unwrap_or(0),
        );
        self.charge(pos, units)
    }

    /// A response register of a memory at `pos`, of the width `w`, with the reset value 0.
    fn mem_reg(&mut self, pos: Pos, domain: Sym, name: &Name, w: u32) -> R<Stmt> {
        let at = span(pos);
        self.block_charge(pos, 2)?;
        let reg = self.name(pos, name)?;
        let clk = self.name(pos, &self.role(domain, Role::Clk))?;
        let signal = self.domain_ref(pos, &self.role(domain, Role::Rst))?;
        self.block_charge(pos, 1)?;
        Ok(Stmt::Reg {
            name: reg,
            width: num(w, at),
            clk,
            reset: Some(Reset {
                signal,
                value: small(at, w, 0),
                span: at,
            }),
            span: at,
        })
    }

    /// A request `let` of a memory at `pos`: the value of the scalar `a` of the type `t`.
    fn mem_let(&mut self, pos: Pos, name: &Name, t: &Ty, a: &Agg) -> R<Stmt> {
        let at = span(pos);
        self.block_charge(pos, 1)?;
        let x = self.name(pos, name)?;
        self.count = 0;
        let leaf = self.request_leaf(name, true, pos, t, a)?;
        Ok(Stmt::Let {
            name: x,
            width: num(width(t), at),
            expr: leaf.expr,
            span: at,
        })
    }

    /// The lowered scalar `a` of a request, a hardware or a static value of the type `t`.
    fn request_leaf(&mut self, target: Target, root: bool, pos: Pos, t: &Ty, a: &Agg) -> R<Low> {
        match Src::of(a, 0) {
            Src::Hw(h) => self.lower(target, root, h),
            Src::Val(v) => self.leaf_low(target, root, pos, &[], (t, &Src::Val(v))),
            _ => defect("a request is not a scalar"),
        }
    }

    /// The type of the part `k` of the container type `t`.
    fn part_type(&self, t: TyId, k: u64) -> Option<TyId> {
        let tys = &self.design.tys;
        let k = usize::try_from(k).ok()?;
        match tys.get(t) {
            Ty::Array(elem, _) => Some(*elem),
            Ty::Tuple(ts) => ts.get(k).copied(),
            _ => tys.parts(t)?.types.get(k).copied(),
        }
    }

    /// The parts of the pack of the word `src` of the type `root` in packing order (Lean
    /// `Agg.packLeaves`): each leaf with its type, its source, and its leaf fields, and the
    /// constant 0 of each reserved range of a layout record and of each part with bits and no
    /// leaf (ADR 0057). A layout record gives its parts from the bit 0 up. The walk keeps its own
    /// stack, and it gives the parts with no charge, as the walk of a hardware pack does.
    fn word_parts<'s>(&self, root: TyId, src: Src<'s>) -> R<Vec<WordPart<'s>>> {
        let design = self.design;
        let env = Env {
            tys: &design.tys,
            order: &design.field_order,
            texts: &design.texts,
        };
        let tys = &design.tys;
        let mut parts = Vec::new();
        let mut work = vec![WordPart::Leaf(root, src, Vec::new())];
        while let Some(item) = work.pop() {
            let (t, src, fields) = match item {
                WordPart::Leaf(t, src, fields) => (t, src, fields),
                zero @ WordPart::Zero(_) => {
                    parts.push(zero);
                    continue;
                }
            };
            let meta = tys.meta(t);
            if meta.leaves.is_zero() {
                if let Some(w) = meta.width.to_u64().filter(|w| *w > 0) {
                    parts.push(WordPart::Zero(u32::try_from(w).unwrap_or(u32::MAX)));
                }
                continue;
            }
            // The parts of a container in packing order: the number and the leaf field of a part,
            // or the width of reserved bits.
            let kids: Vec<Result<(u64, Field), u32>> = match tys.get(t) {
                Ty::Bool | Ty::UInt(_) | Ty::SInt(_) => {
                    parts.push(WordPart::Leaf(t, src, fields));
                    continue;
                }
                Ty::Array(_, n) => (0..n.to_u64().unwrap_or(0))
                    .map(|k| Ok((k, Field::Elem(crate::int::Int::from_u64(k)))))
                    .collect(),
                Ty::Tuple(ts) => (0..ts.len())
                    .map(|k| Ok((k as u64, Field::Elem(crate::int::Int::from_u64(k as u64)))))
                    .collect(),
                Ty::Struct(_) | Ty::Enum(_) => {
                    if let Some(spans) = tys.layout(t) {
                        upward(spans)
                            .into_iter()
                            .map(|(k, span)| match k {
                                Some(k) => part_field(env, t, k)
                                    .map(|f| (k as u64, f))
                                    .ok_or(span.width),
                                None => Err(span.width),
                            })
                            .collect()
                    } else {
                        let n = tys.parts(t).map_or(0, |p| p.types.len());
                        (0..n)
                            .map(|k| part_field(env, t, k).map(|f| (k as u64, f)).ok_or(0))
                            .collect()
                    }
                }
                _ => return defect("a memory word is not hardware data"),
            };
            for kid in kids.into_iter().rev() {
                match kid {
                    Ok((k, field)) => {
                        let Some(u) = self.part_type(t, k) else {
                            return defect("a part of a memory word has no type");
                        };
                        let child = src.part(k, fields.len() + 1, tys.offset(t, k));
                        let mut below = fields.clone();
                        below.push(field);
                        work.push(WordPart::Leaf(u, child, below));
                    }
                    Err(w) => work.push(WordPart::Zero(w)),
                }
            }
        }
        Ok(parts)
    }

    /// The write data of a memory at `pos`: `(concat l_(n-1) (concat ... l_0))` over the parts
    /// of the pack of the word `a` of the type `t` (section 7.6, `word_parts`). The parts are the
    /// leaves in packing order and the constant 0 of each reserved range (ADR 0057). The loop
    /// starts at `l_0`. Each step binds the chain so far to a temporary of the target `m` when
    /// its effective height reaches 64, then charges its `concat` node, then lowers its part. A
    /// word of one part is that part. The chain is the value of the statement, so its top never
    /// binds. The result also has the lowered value of each part in packing order, the request
    /// values of the tag check.
    fn mem_data(&mut self, pos: Pos, m: Target, word: TyId, a: &Agg) -> R<(Expr, Vec<Expr>)> {
        let design = self.design;
        let parts = self.word_parts(word, Src::of(a, 0))?;
        let one = parts.len() == 1;
        let mut chain: Option<(Low, u32)> = None;
        let mut leaves = Vec::new();
        for part in parts {
            let (t, src, fields, zero) = match part {
                WordPart::Leaf(t, src, fields) => (design.tys.get(t), src, fields, None),
                WordPart::Zero(w) => (&Ty::Bool, Src::Missing, Vec::new(), Some(w)),
            };
            let zero = zero.and_then(NonZeroU32::new).map(Bits::zero);
            let src = match &zero {
                Some(bits) => Src::Bits(bits),
                None => src,
            };
            let w = zero.as_ref().map_or_else(|| width(t), Bits::width);
            chain = Some(match chain.take() {
                None => {
                    let low = self.leaf_low(m, one, pos, &fields, (t, &src))?;
                    leaves.push(low.expr.clone());
                    (low, w)
                }
                Some((low, bits)) => {
                    let low = self.deep(pos, m, bits, false, low)?;
                    #[cfg(test)]
                    crate::counters::add(crate::counters::Count::Chained, 1);
                    self.charge(pos, 1)?;
                    let high = self.leaf_low(m, false, pos, &fields, (t, &src))?;
                    leaves.push(high.expr.clone());
                    let height = up(high.height.max(low.height));
                    let expr = bin(span(pos), CBin::Concat, high.expr, low.expr);
                    (inner(expr, height), bits + w)
                }
            });
        }
        match chain {
            Some((low, _)) => Ok((low.expr, leaves)),
            None => defect("the memory word has no leaf"),
        }
    }

    /// The block of the memory `mem` of the domain `domain` (section 7.6): the core memory, the
    /// response registers, the request `let` values, the two `next` statements, and the `write`.
    /// Each core node charges before it exists, at the position of the `mem` statement. The
    /// `write` has the target of the memory, so its temporaries count from 0 over the address,
    /// the data, and the enable. The request values go to `mems` for the tag check. They are the
    /// address and the enable of the read, at the first `read_port` call. Then come the address,
    /// each data leaf, and the enable of the write, at the first `write_port` call.
    fn mem(&mut self, domain: Sym, mem: &Mem, stmts: &mut Vec<Stmt>) -> R<()> {
        let (pos, at) = (mem.pos, span(mem.pos));
        let (Some((raddr, ren)), Some(_)) = (&mem.read, &mem.write) else {
            return defect("a memory has no read request or no write request");
        };
        let design = self.design;
        let word = design
            .tys
            .meta(mem.word)
            .width
            .to_u64()
            .and_then(|w| u32::try_from(w).ok())
            .unwrap_or(u32::MAX);
        let aw = addr_width(mem.depth);
        let path = self.path(mem.path);
        let role = |role: Role| with_fields(&path, &[Field::Role(role)]);
        let (rdata, rvalid, en_name, addr_name) = (
            role(Role::Rdata),
            role(Role::Rvalid),
            role(Role::Ren),
            role(Role::Raddr),
        );
        self.block_charge(pos, 1)?;
        let x = self.name(pos, &path)?;
        let clk = self.name(pos, &self.role(domain, Role::Clk))?;
        stmts.push(Stmt::Mem {
            name: x,
            width: num(word, at),
            depth: num(u32::try_from(mem.depth).unwrap_or(u32::MAX), at),
            clk,
            span: at,
        });
        stmts.push(self.mem_reg(pos, domain, &rdata, word)?);
        stmts.push(self.mem_reg(pos, domain, &rvalid, 1)?);
        let en_let = self.mem_let(pos, &en_name, &Ty::Bool, ren)?;
        let addr_let = self.mem_let(pos, &addr_name, &Ty::UInt(aw), raddr)?;
        let value = |s: &Stmt| match s {
            Stmt::Let { expr, .. } => expr.clone(),
            _ => small(at, 1, 0),
        };
        let (raddr_value, ren_value) = (value(&addr_let), value(&en_let));
        stmts.push(en_let);
        stmts.push(addr_let);
        self.block_charge(pos, 3)?;
        let reg = self.name(pos, &rdata)?;
        let en = self.name_ref(pos, &en_name)?;
        let memory = self.name(pos, &path)?;
        let addr = self.name_ref(pos, &addr_name)?;
        let old = self.name_ref(pos, &rdata)?;
        let read = Expr::Read {
            mem: memory,
            addr: Box::new(addr),
            span: at,
        };
        stmts.push(Stmt::Next {
            reg,
            expr: mux(at, en, read, old),
            span: at,
        });
        self.block_charge(pos, 2)?;
        let reg = self.name(pos, &rvalid)?;
        let en = self.name_ref(pos, &en_name)?;
        let in_range = if mem.depth == 1u64 << aw {
            self.block_charge(pos, 1)?;
            small(at, 1, 1)
        } else {
            self.block_charge(pos, 1)?;
            let addr = self.name_ref(pos, &addr_name)?;
            self.block_charge(pos, 1)?;
            icmp(at, Pred::Ult, addr, konst(at, aw, nat(mem.depth)))
        };
        stmts.push(Stmt::Next {
            reg,
            expr: bin(at, CBin::And, en, in_range),
            span: at,
        });
        let block = [&rdata, &rvalid, &en_name, &addr_name]
            .into_iter()
            .map(encode)
            .collect();
        self.mem_write(domain, mem, [raddr_value, ren_value], block, stmts)
    }

    /// The `write` of the block of the memory `mem` of the domain `domain`, after the read
    /// requests `read` (section 7.6). It records the memory with its block names `block` and
    /// its request values in `mems`.
    fn mem_write(
        &mut self,
        domain: Sym,
        mem: &Mem,
        read: [Expr; 2],
        block: Vec<String>,
        stmts: &mut Vec<Stmt>,
    ) -> R<()> {
        let (pos, at) = (mem.pos, span(mem.pos));
        let Some((waddr, wdata, wen)) = &mem.write else {
            return defect("a memory has no write request");
        };
        let aw = addr_width(mem.depth);
        let path = self.path(mem.path);
        self.block_charge(pos, 1)?;
        let memory = self.name(pos, &path)?;
        self.count = 0;
        let addr = self.request_leaf(&path, true, pos, &Ty::UInt(aw), waddr)?;
        let (data, leaves) = self.mem_data(pos, &path, mem.word, wdata)?;
        self.block_charge(pos, 1)?;
        let enable = self.request_leaf(&path, false, pos, &Ty::Bool, wen)?;
        self.block_charge(pos, 1)?;
        let reset = self.domain_ref(pos, &self.role(domain, Role::Rst))?;
        self.block_charge(pos, 1)?;
        let not_reset = bin(at, CBin::Xor, reset, small(at, 1, 1));
        let requests = requests(mem, read, addr.expr.clone(), leaves, enable.expr.clone());
        self.mems.push(Memory {
            name: memory.text.clone(),
            block,
            requests,
        });
        stmts.push(Stmt::Write {
            mem: memory,
            port: 0,
            addr: addr.expr,
            data,
            en: bin(at, CBin::And, enable.expr, not_reset),
            span: at,
        });
        Ok(())
    }

    /// The core module of one instantiation, its emitted name, and the tables of its tag check.
    fn module(&mut self, inst: &Inst) -> R<(Module, String, Info, Child)> {
        let body = &inst.body;
        let at = span(inst.pos);
        self.charge(inst.pos, 1)?;
        let name = self.name(inst.pos, &inst.iface.name)?;
        self.temps.clear();
        self.shares.clear();
        self.mems.clear();
        let mut info = Info {
            domains: body.domains.iter().map(|&d| self.text(d)).collect(),
            ..Info::default()
        };
        let mut child = Child::default();
        let ports = self.ports(inst, &mut info, &mut child)?;
        let mut stmts = Vec::new();
        self.regs(inst, &mut stmts)?;
        self.mems(inst, &mut stmts)?;
        for local in &body.lets {
            let at = span(local.pos);
            self.charge(local.pos, 1)?;
            let x = self.name(local.pos, &self.path(local.path))?;
            let w = width(&self.ty(local.value));
            let expr = self.value(&self.path(local.path), local.value)?;
            stmts.push(Stmt::Let {
                name: x,
                width: num(w, at),
                expr,
                span: at,
            });
        }
        let mut conns: Vec<Vec<Conn>> = body.children.iter().map(|_| Vec::new()).collect();
        // A wire with a declared domain is a target of the tag check.
        let wires: BTreeMap<PathId, usize> = body
            .wires
            .iter()
            .filter_map(|w| w.domain.map(|d| (w.path, d)))
            .collect();
        for bind in &body.binds {
            let start = stmts.len();
            self.bind(bind, &mut stmts, &mut conns)?;
            if let Sink::Own {
                kind: Kind::Wire,
                path,
                ..
            } = bind.sink
                && let Some(&d) = wires.get(&path)
            {
                for s in stmts.get(start..).unwrap_or_default() {
                    if let Stmt::Let { name, .. } = s {
                        info.wires.push((name.text.clone(), d));
                    }
                }
            }
        }
        for (decl, conns) in body.children.iter().zip(&mut conns) {
            let Some(done) = self.design.insts.get(decl.inst) else {
                return defect("a child is not a done instantiation");
            };
            self.charge(decl.pos, 1)?;
            let x = self.name(decl.pos, &self.path(decl.path))?;
            let module = self.name(decl.pos, &done.iface.name)?;
            // The map gives each formal of the child a domain of the parent (section 5.6).
            let mut parents = Vec::with_capacity(decl.domains.len());
            for &j in &decl.domains {
                let Some(&d) = body.domains.get(j) else {
                    return defect("a map to no domain of the parent");
                };
                parents.push(d);
            }
            let mut all = match &done.iface.ext {
                Some(e) => self.extern_conns(decl.pos, e, &parents)?,
                None => self.domain_conns(decl.pos, &done.iface.domains, &parents)?,
            };
            all.append(conns);
            info.links.push(tags::Link {
                name: x.text.clone(),
                map: decl.domains.clone(),
            });
            stmts.push(Stmt::Inst {
                name: x,
                module,
                conns: all,
                span: span(decl.pos),
            });
        }
        stmts.append(&mut self.temps);
        info.mems = std::mem::take(&mut self.mems);
        let text = name.text.clone();
        let module = Module {
            name: CName { span: at, ..name },
            ports,
            stmts,
            span: at,
        };
        Ok((module, text, info, child))
    }

    /// The tag check of section 7.5 on the lowered module `m` of `inst`, with the tables `info`.
    /// `items` holds the items lowered before it, and `tables` their tables, by the index of
    /// their instantiation. `names` gives that index by the item name. It runs only for two or
    /// more domains. It charges one unit for each core node first, then the dependencies of each
    /// child without a domain in canonical order (`child_deps`), at the top selection (`1:1`).
    /// `tables` keeps the dependencies that it computes.
    fn tag_check(
        &mut self,
        inst: &Inst,
        (items, tables, names): (&[Item], &mut [Child], &BTreeMap<String, usize>),
        m: &Module,
        info: &Info,
    ) -> R<()> {
        if inst.body.domains.len() < 2 {
            return Ok(());
        }
        self.charge(self.design.pos, u128::from(tags::node_count(m)))?;
        let mapped: BTreeSet<&str> = info
            .links
            .iter()
            .filter(|l| !l.map.is_empty())
            .map(|l| l.name.as_str())
            .collect();
        for (name, module) in insts_in_order(m) {
            if !mapped.contains(name)
                && let Some(&k) = names.get(module)
            {
                self.child_deps(k, (items, &mut *tables, names))?;
                let units = tables
                    .get(k)
                    .and_then(|c| c.deps.as_ref())
                    .map_or(0, tags::read_units);
                self.charge(self.design.pos, u128::from(units))?;
            }
        }
        let tables: &[Child] = tables;
        // The key is the item name, as in Lean: an extern item has the name of its entry.
        let mut children = BTreeMap::new();
        for child in &inst.body.children {
            if let (Some(item), Some(table)) = (items.get(child.inst), tables.get(child.inst)) {
                let name = match item {
                    Item::Module(m) => &m.name.text,
                    Item::Extern(x) => &x.name.text,
                };
                children.insert(name.clone(), (item, table));
            }
        }
        tags::check(info, &children, m)
    }

    /// The port dependencies of the item `root` (section 7.5, "Computation of the
    /// dependencies"). A module item computes them at most once in a run. The items of its own
    /// `inst` statements come first, in canonical order. Then it charges at the top selection:
    /// one unit for each core node of its module, and the read of the dependencies of each
    /// `inst` in canonical order. `tags::infer` then pays the cone of each output, one unit at a
    /// time, and gives the dependencies (core IR spec, section 5.3). An extern has them from its
    /// lowering, with no charge. The walk keeps its own stack, in the order of the recursion of
    /// Lean `childDeps`.
    fn child_deps(
        &mut self,
        root: usize,
        (items, tables, names): (&[Item], &mut [Child], &BTreeMap<String, usize>),
    ) -> R<()> {
        let open = |k: usize, tables: &[Child]| -> Option<(usize, Vec<usize>)> {
            let Some(Item::Module(m)) = items.get(k) else {
                return None;
            };
            if tables.get(k).is_none_or(|c| c.deps.is_some()) {
                return None;
            }
            let kids = insts_in_order(m)
                .into_iter()
                .filter_map(|(_, module)| names.get(module).copied())
                .collect();
            Some((k, kids))
        };
        let mut stack: Vec<(usize, Vec<usize>, usize)> = Vec::new();
        if let Some((k, kids)) = open(root, tables) {
            stack.push((k, kids, 0));
        }
        while let Some((k, kids, next)) = stack.last_mut() {
            if let Some(&kid) = kids.get(*next) {
                *next += 1;
                if let Some((j, grand)) = open(kid, tables) {
                    stack.push((j, grand, 0));
                }
                continue;
            }
            let (k, kids) = (*k, std::mem::take(kids));
            stack.pop();
            let Some(Item::Module(m)) = items.get(k) else {
                return defect("the dependencies of an item that is no module");
            };
            self.charge(self.design.pos, u128::from(tags::node_count(m)))?;
            for kid in kids {
                let units = tables
                    .get(kid)
                    .and_then(|c| c.deps.as_ref())
                    .map_or(0, tags::read_units);
                self.charge(self.design.pos, u128::from(units))?;
            }
            let known = |name: &str| {
                names
                    .get(name)
                    .and_then(|&j| tables.get(j))
                    .and_then(|c| c.deps.as_ref())
            };
            let Some(deps) = tags::infer(m, &known, &mut self.fuel) else {
                // The fuel ended in a cone, so this charge gives the `S015` of one unit.
                return self.charge(self.design.pos, 1);
            };
            if let Some(c) = tables.get_mut(k) {
                c.deps = Some(deps);
            }
        }
        Ok(())
    }

    /// One `:=` binding, one statement for each leaf in packing order: a statement of an own
    /// resource, or a connection of a child input. Each leaf charges before it exists. A
    /// binding of an empty type gives nothing.
    fn bind(&mut self, bind: &Bind, stmts: &mut Vec<Stmt>, conns: &mut [Vec<Conn>]) -> R<()> {
        let at = span(bind.pos);
        let src = Src::of(&bind.value, 0);
        match bind.sink {
            Sink::Own {
                kind,
                ref ty,
                path,
                ref part,
            } => {
                let base = with_fields(&self.path(path), &self.part_fields(part));
                let mut cursor = self.leaves(ty, src)?;
                while let Some((t, src)) = self.next_leaf(&mut cursor, parts)? {
                    self.charge(bind.pos, 1)?;
                    let fields = cursor.fields();
                    let name = with_fields(&base, fields);
                    let x = self.name(bind.pos, &name)?;
                    let expr = self.leaf_value(&name, bind.pos, fields, (t, &src))?;
                    stmts.push(match kind {
                        Kind::Reg => Stmt::Next {
                            reg: x,
                            expr,
                            span: at,
                        },
                        Kind::Wire => Stmt::Let {
                            name: x,
                            width: num(width(t), at),
                            expr,
                            span: at,
                        },
                        Kind::Output => Stmt::Assign {
                            out: x,
                            expr,
                            span: at,
                        },
                    });
                }
                Ok(())
            }
            Sink::Child {
                index,
                inst,
                port,
                key,
                ref ty,
                ref part,
            } => {
                let text = self.design.texts.get(port).map_or("", String::as_str);
                let port = &with_fields(&port_name(text, key), &self.part_fields(part));
                let Some(conns) = conns.get_mut(index) else {
                    return defect("a connection names no child");
                };
                let mut base = self.path(inst);
                base.rest.push(Field::User(port.head.clone()));
                base.rest.extend(port.rest.iter().cloned());
                let mut cursor = self.leaves(ty, src)?;
                while let Some((t, src)) = self.next_leaf(&mut cursor, parts)? {
                    self.charge(bind.pos, 1)?;
                    let fields = cursor.fields();
                    let x = self.name(bind.pos, &with_fields(port, fields))?;
                    let expr =
                        self.leaf_value(&with_fields(&base, fields), bind.pos, fields, (t, &src))?;
                    conns.push(Conn {
                        port: x,
                        expr,
                        span: at,
                    });
                }
                Ok(())
            }
        }
    }

    /// The leaf fields of the steps `part` of a part of a resource (ADR 0052).
    fn part_fields(&self, part: &[Step]) -> Vec<Field> {
        part.iter().map(|s| s.field(&self.design.texts)).collect()
    }

    /// The cursor over the leaves of the type `ty` in packing order. `src` is the source of the
    /// root. The cursor makes no list of the leaves, so a caller charges each leaf before it
    /// makes it.
    fn leaves<S>(&self, ty: &Ty, src: S) -> R<Leaves<S>> {
        match self.design.tys.id_of(ty) {
            Some(root) => Ok(Leaves::new(root, src)),
            None => defect("a type is not in the table of types"),
        }
    }

    /// The next leaf of `cursor`: its type and its source. `down` gives the source of a part.
    fn next_leaf<S>(
        &mut self,
        cursor: &mut Leaves<S>,
        down: impl Fn(&S, u64, &Field, usize, u64) -> S,
    ) -> R<Option<(&'d Ty, S)>> {
        let design = self.design;
        let env = Env {
            tys: &design.tys,
            order: &design.field_order,
            texts: &design.texts,
        };
        let next = cursor.next(env, &mut self.shapes, down, |_| {
            Failure::Defect("a struct type has no field names".to_owned())
        })?;
        Ok(next.map(|(t, src)| (design.tys.get(t), src)))
    }

    /// The value of a leaf statement with the target `target` at `pos`. A static leaf is a
    /// constant, and a leaf of a reference refers to its core name or to its child output at
    /// the position of the statement.
    fn leaf_value(
        &mut self,
        target: Target,
        pos: Pos,
        fields: &[Field],
        leaf: (&Ty, &Src),
    ) -> R<Expr> {
        self.count = 0;
        Ok(self.leaf_low(target, true, pos, fields, leaf)?.expr)
    }

    /// The lowered leaf `src` of the type `t` at `pos`, for a statement with the target
    /// `target`. `root` marks the value of the statement. It keeps the number of the next
    /// temporary, so a statement that lowers several leaves numbers them together.
    fn leaf_low(
        &mut self,
        target: Target,
        root: bool,
        pos: Pos,
        fields: &[Field],
        (t, src): (&Ty, &Src),
    ) -> R<Low> {
        match src {
            Src::Hw(h) => self.lower(target, root, *h),
            Src::Val(v) => {
                self.charge(pos, 1)?;
                Ok(Low {
                    expr: const_of(span(pos), v)?,
                    copy: Some(1),
                    height: 1,
                })
            }
            Src::Bits(x) => {
                self.charge(pos, 1)?;
                Ok(Low {
                    expr: const_bits(span(pos), x),
                    copy: Some(1),
                    height: 1,
                })
            }
            Src::Ref(Agg::Ref(base, _), from, offset) => {
                let below = fields.get(*from..).unwrap_or_default();
                let (expr, units) = match base {
                    Base::Name(p) => {
                        let name = with_fields(&self.path(*p), below);
                        self.ref_leaf(pos, &name)?
                    }
                    Base::Out(i, q) => {
                        let inst = self.path(*i);
                        let port = with_fields(&self.path(*q), below);
                        self.out_leaf(pos, &inst, &port)?
                    }
                    Base::Word(m, at) => {
                        return self.word_leaf(
                            pos,
                            &self.path(*m),
                            at.saturating_add(*offset),
                            width(t),
                        );
                    }
                };
                Ok(Low {
                    expr,
                    copy: Some(units),
                    height: 1,
                })
            }
            Src::Missing | Src::Agg(_) | Src::Ref(..) => defect("a bound value has no leaf there"),
        }
    }

    /// The core design: the modules in the order the instantiations finish, then the name of
    /// the top at the top selection. The units of each module count toward its
    /// instantiation.
    fn design(&mut self) -> R<(CDesign, Vec<(String, u64)>)> {
        let design = self.design;
        let mut items = Vec::with_capacity(design.insts.len());
        let mut tables = Vec::with_capacity(design.insts.len());
        // The index of each item by its name, for the dependencies of the tag check.
        let mut names = BTreeMap::new();
        let mut units = Vec::with_capacity(design.insts.len());
        for inst in &design.insts {
            let start = self.fuel;
            let (item, name, table) = if let Some(x) = &inst.iface.ext {
                let (e, name, table) = self.extern_item(inst, x)?;
                (Item::Extern(e), name, table)
            } else {
                let (m, name, info, table) = self.module(inst)?;
                self.tag_check(inst, (&items, &mut tables, &names), &m, &info)?;
                (Item::Module(m), name, table)
            };
            let key = match &item {
                Item::Module(m) => &m.name.text,
                Item::Extern(x) => &x.name.text,
            };
            names.insert(key.clone(), items.len());
            items.push(item);
            tables.push(table);
            units.push((name, inst.units + (start - self.fuel)));
        }
        self.charge(design.pos, 1)?;
        let Some(top) = design.insts.get(design.top) else {
            return defect("the top is not a done instantiation");
        };
        let top = self.name(design.pos, &top.iface.name)?;
        Ok((
            CDesign {
                top,
                items,
                span: span(design.pos),
            },
            units,
        ))
    }
}
