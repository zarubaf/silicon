// SPDX-License-Identifier: Apache-2.0
//! The values of the evaluator, as Lean `Source.Eval` defines them (section 5.1): a static
//! value, a hardware value, or a handle. A hardware value is a typed tree of operations over
//! core names. Its nodes live in one arena, so an operand tree is shared, not copied: a new
//! node holds the indices of its operands.

use crate::agg::Agg;
use crate::names::{Field, Name, PathId, Sym};
use crate::types::{Ty, TyId, Types};
use crate::value::{Value, copy_list, width_size};
use parse::ast::{BinOp, Pos, UnOp};
use resolve::DeclId;

/// A node of a hardware value: an index into the arena of its elaboration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct HwId(usize);

/// The core name of the port with the source name `x` and the key `key` of a family entry. A
/// port keeps its source name, and an entry has the field `<k>f` (section 7.2).
pub(crate) fn port_name(x: &str, key: Option<u32>) -> Name {
    #[cfg(test)]
    crate::counters::add(crate::counters::Count::TextBytes, x.len() as u64);
    Name {
        head: x.to_owned(),
        rest: key.map(Field::Family).into_iter().collect(),
    }
}

/// The operation of a node. Section 7.4 lowers each node to core operations.
pub(crate) enum Op {
    Ref(PathId),
    Out(PathId, PathId),
    /// A leaf of the word of the memory at the path, at a bit offset. It holds the path once, as
    /// an id, and it lowers to an `extract` of the read register (section 7.6).
    Word(PathId, u64),
    Lit(Value),
    /// A static shift count `k`, as the `Int` constant of Lean. The lowering reads only
    /// `min k w` for a width `w` of at most 65536, so the node keeps `min k 65536`, and the
    /// size of `k` for the charges.
    Count {
        amount: u32,
        size: u64,
    },
    Un(UnOp),
    Bin(BinOp),
    Mux,
    /// The operand of an aggregate `if` or of a hardware unpack, which several leaf statements
    /// share. The lowering binds it to one temporary at its first use. `k` numbers the marks of
    /// one instantiation. The mark charges the size of its operand once, when it is made, and
    /// it has the size of a core name of its type.
    Share(u64),
    Resize,
    Reinterpret,
    /// The pack of its operands, the leaves in packing order, into `UInt[w]`: the first leaf in
    /// the low bits, and zero high bits (section 7.4).
    Pack(u32),
    /// The `w` bits of its one operand from the bit `off` (section 7.4).
    Extract {
        off: u32,
        w: u32,
    },
    /// Its one operand at another type of the same width: the result of a pack or an unpack with
    /// one leaf (section 7.4). It lowers to its operand, and it adds no size and no core node.
    Retype,
    /// One leaf of a hardware `match` (section 5.4): the `m` selects of its arms, then the `m`
    /// values of the leaf. It gives the value of the arm whose select is true.
    Onehot,
    /// The select of the arm `_` of a hardware `match`: true when none of its operands, the other
    /// selects, is true.
    Rest,
}

impl Op {
    /// The size of a node of the type `ty` without its operands. A name, a child output, and a
    /// leaf of a memory word refer to a core name, and each has the size of a finite value of its
    /// type (section 5.4). A mark of a shared operand paid for its operand once, when it was
    /// made. It lowers to a temporary, so it has this size too. A constant has the size of its
    /// value. A retype is its operand, so it adds no size. Each other node has the size 1.
    fn size(&self, ty: &Ty) -> u64 {
        match self {
            Op::Lit(v) => v.size(),
            Op::Count { size, .. } => *size,
            Op::Retype => 0,
            Op::Ref(_) | Op::Out(..) | Op::Word(..) | Op::Share(_) => match ty {
                Ty::UInt(w) | Ty::SInt(w) => width_size(*w),
                _ => 1,
            },
            _ => 1,
        }
    }
}

/// A node keeps the position of the source node that made it, and its recursive size, so a
/// charge reads the size in one step. Its height is the levels of recursion that the lowering
/// needs, which sizes its stack.
pub(crate) struct Node {
    pub pos: Pos,
    pub ty: Ty,
    size: u64,
    height: usize,
    pub op: Op,
    pub args: Vec<HwId>,
}

/// The nodes of the hardware values of one elaboration. It grows only with charged work.
#[derive(Default)]
pub(crate) struct Graph {
    nodes: Vec<Node>,
    height: usize,
}

impl Graph {
    /// A new node. Its size is the size of its operation plus the sizes of its operands, except
    /// for a mark of a shared operand, whose operand does not count again. The caller pays a
    /// hardware operation; a reference and a constant only refer.
    pub(crate) fn mk(&mut self, pos: Pos, ty: Ty, op: Op, args: Vec<HwId>) -> HwId {
        let mut size = op.size(&ty);
        // A node costs its operand slots and the words of its constant, which no charge sees.
        #[cfg(test)]
        crate::counters::add(
            crate::counters::Count::Words,
            1 + args.len() as u64
                + match &op {
                    Op::Lit(Value::UInt(x) | Value::SInt(x)) => crate::int::word_count(x),
                    _ => 0,
                },
        );
        if !matches!(op, Op::Share(_)) {
            for a in &args {
                size = size.saturating_add(self.size(*a));
            }
        }
        let height = self.lowering_height(&op, &args);
        self.height = self.height.max(height);
        self.nodes.push(Node {
            pos,
            ty,
            size,
            height,
            op,
            args,
        });
        HwId(self.nodes.len() - 1)
    }

    /// The levels of recursion that the lowering needs for a new node with the operation `op`
    /// and the operands `args`: 1 more than its highest operand. The lowering visits the left
    /// spine of a chain of binary nodes in a loop, so a binary node on such a spine adds no
    /// level for its left operand. Only its right operand adds one.
    fn lowering_height(&self, op: &Op, args: &[HwId]) -> usize {
        let of = |h: HwId| self.nodes.get(h.0).map_or(0, |n| n.height);
        if let (Op::Bin(o), [left, right]) = (op, args)
            && !matches!(o, BinOp::Shl | BinOp::Shr)
            && let Some(Node { op: Op::Bin(l), .. }) = self.nodes.get(left.0)
            && !matches!(l, BinOp::Shl | BinOp::Shr)
        {
            return of(*left).max(of(*right) + 1);
        }
        args.iter().map(|a| of(*a)).max().unwrap_or(0) + 1
    }

    /// The value `h` at the type `ty` of the same width, at `pos`: the result of a pack or an
    /// unpack with one leaf (section 7.4, Lean `Hw.retype`). It is `h` itself at its own type. A
    /// core name, a child output, a word leaf, a constant, and a mark lower by their width alone,
    /// so each of them takes `ty` in a node with its own position, size, and height. Thus a core
    /// name stays a core name, and it gets no shared mark. Each other node gets a `Retype` node,
    /// because its lowering reads its type, for example the signedness of a shift. The copy of a
    /// constant is in the copy charge of the argument that holds it.
    pub(crate) fn retype(&mut self, pos: Pos, h: HwId, ty: Ty) -> HwId {
        let Some(node) = self.nodes.get(h.0) else {
            return h;
        };
        if node.ty == ty {
            return h;
        }
        let op = match &node.op {
            Op::Ref(path) => Op::Ref(*path),
            Op::Out(inst, port) => Op::Out(*inst, *port),
            Op::Word(mem, off) => Op::Word(*mem, *off),
            Op::Lit(v) => Op::Lit(v.clone()),
            Op::Share(k) => Op::Share(*k),
            _ => return self.mk(pos, ty, Op::Retype, vec![h]),
        };
        let same = Node {
            pos: node.pos,
            ty,
            size: node.size,
            height: node.height,
            op,
            args: copy_list(&node.args),
        };
        self.nodes.push(same);
        HwId(self.nodes.len() - 1)
    }

    /// The node `h`. Each id of an elaboration indexes its arena.
    pub(crate) fn node(&self, h: HwId) -> Option<&Node> {
        self.nodes.get(h.0)
    }

    /// The height of the highest hardware value: a leaf has the height 1.
    pub(crate) fn height(&self) -> usize {
        self.height
    }

    pub(crate) fn ty(&self, h: HwId) -> Ty {
        self.nodes.get(h.0).map_or(Ty::Bool, |n| n.ty.clone())
    }

    pub(crate) fn size(&self, h: HwId) -> u64 {
        self.nodes.get(h.0).map_or(1, |n| n.size)
    }
}

/// The resources that need one binding with `:=`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Reg,
    Wire,
    Output,
}

/// The identity of a port: the symbol of its name and the key of a family entry. A scalar port
/// has no key.
pub(crate) type PortId = (Sym, Option<u32>);

/// A port of an instantiation, as its parent sees it. `sym` is the symbol of its name, and
/// `key` the key of a family entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Port {
    pub sym: Sym,
    pub key: Option<u32>,
    pub input: bool,
    pub ty: TyId,
    pub pos: Pos,
    /// The number of the port in the declaration order at run time.
    pub order: usize,
    /// The declared domain, as an index of the domain table of the child (section 9.6).
    pub domain: Option<usize>,
}

impl Port {
    pub(crate) fn id(&self) -> PortId {
        (self.sym, self.key)
    }
}

/// A handle. Its number indexes the resources or the instances of its instantiation. An
/// instance also holds the index of its done instantiation, and a child input the number of
/// its instance.
#[derive(Clone)]
pub(crate) enum Handle {
    Res {
        kind: Kind,
        id: usize,
        ty: TyId,
        path: PathId,
    },
    /// A memory by its number in the memories of its instantiation. It is never data, so it
    /// holds nothing to read.
    Mem(usize),
    Inst {
        id: usize,
        path: PathId,
        inst: usize,
        /// The instance type `Instance[M, args]` of the `instance` statement (section 5.1).
        ty: TyId,
    },
    Input {
        inst: usize,
        path: PathId,
        port: Port,
    },
    /// A domain by its declaration. The evaluator keeps the text of its name, so a read copies
    /// no text.
    Domain(DeclId),
}

/// Where a reference starts: the local of the frame at this index of the frame stack, or the
/// constant at this index of the table of constants.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Root {
    Local(usize, DeclId),
    Const(usize),
}

/// A reference to a value that exists: a root, then the numbers of the elements of the
/// containers below it. It copies nothing, so a read that the cost model does not charge does
/// no work in the size of the value.
pub(crate) struct Ref {
    pub root: Root,
    pub path: Vec<usize>,
}

/// A copy of a reference copies its path, so the tests count its numbers.
impl Clone for Ref {
    fn clone(&self) -> Ref {
        #[cfg(test)]
        crate::counters::copied(self.path.len() as u64);
        Ref {
            root: self.root,
            path: self.path.clone(),
        }
    }
}

/// A part of a literal that waits for its type. It is a value in its normal form as an
/// aggregate part, the literal `[]` at the position, an array or a tuple literal at the
/// position, or a select of integers. Such a literal has at least one part that waits.
pub(crate) enum Part {
    Value(Agg),
    Empty(Pos),
    Array(Pos, Vec<Part>),
    Tuple(Pos, Vec<Part>),
    Select(Box<Select>),
}

/// A select of integers (section 5.1, F84, Lean `Part.select`): a hardware `if` or `match` whose
/// arms are static integers that differ, at its keyword `pos`. `kw` is `if` or `match`. `sels`
/// holds the condition of an `if`, or the select of each arm of a `match`, which built at the
/// evaluation. Each arm is a static integer or a select of integers, and `spots` holds the
/// position of each arm.
#[derive(Clone)]
pub(crate) struct Select {
    pub(crate) pos: Pos,
    pub(crate) kw: &'static str,
    pub(crate) sels: Vec<HwId>,
    pub(crate) arms: Vec<Part>,
    pub(crate) spots: Vec<Pos>,
}

/// A copy of a part counts each of its nodes. The clone of an aggregate counts its own nodes.
impl Clone for Part {
    fn clone(&self) -> Part {
        #[cfg(test)]
        crate::counters::copied(1);
        match self {
            Part::Value(a) => Part::Value(a.clone()),
            Part::Empty(p) => Part::Empty(*p),
            Part::Array(p, xs) => Part::Array(*p, xs.clone()),
            Part::Tuple(p, xs) => Part::Tuple(*p, xs.clone()),
            Part::Select(x) => Part::Select(x.clone()),
        }
    }
}

/// A value of the evaluator: a static value, a hardware value, or a handle. `Pending` is a
/// literal with `[]` or a select of integers before a typed use gives it its type. It holds the
/// position of its first part that waits.
#[derive(Clone)]
pub(crate) enum Val {
    Static(Value),
    Hw(HwId),
    Handle(Handle),
    Pending(Pos, Box<Part>),
    /// A hardware aggregate: a tree with at least one hardware leaf.
    Agg(Box<Agg>),
}

/// What a result is, without a copy: a static value, a hardware value, a handle, or a literal
/// that waits for its type.
#[derive(Clone, Copy)]
pub(crate) enum Seen<'a> {
    Static(&'a Value),
    Hw(HwId),
    Handle(&'a Handle),
    Pending(Pos, &'a Part),
    Agg(&'a Agg),
}

impl Val {
    pub(crate) fn seen(&self) -> Seen<'_> {
        match self {
            Val::Static(v) => Seen::Static(v),
            Val::Hw(h) => Seen::Hw(*h),
            Val::Handle(h) => Seen::Handle(h),
            Val::Pending(q, p) => Seen::Pending(*q, p),
            Val::Agg(a) => Seen::Agg(a),
        }
    }

    /// The type. A handle and a literal that waits have none.
    pub(crate) fn ty(&self, g: &Graph, tys: &mut Types) -> Option<TyId> {
        self.seen().ty(g, tys)
    }

    /// Whether the value has a hardware leaf (Lean `Val.hasHw`): a hardware value, or an
    /// aggregate with a hardware leaf. A container of handles has none. A use that takes only
    /// static values asks this, so it does not depend on the form of the value.
    pub(crate) fn has_hw(&self, tys: &Types) -> bool {
        self.seen().has_hw(tys)
    }
}

impl Seen<'_> {
    /// Whether the value has a hardware leaf (`Val::has_hw`), with no copy of the value.
    pub(crate) fn has_hw(&self, tys: &Types) -> bool {
        match self {
            Seen::Hw(_) => true,
            Seen::Agg(a) => a.leaves(tys) > 0,
            _ => false,
        }
    }

    /// The type. A handle and a literal that waits have none.
    pub(crate) fn ty(&self, g: &Graph, tys: &mut Types) -> Option<TyId> {
        match self {
            Seen::Static(v) => Some(v.ty(tys)),
            Seen::Hw(h) => Some(tys.mk(g.ty(*h))),
            Seen::Agg(a) => Some(a.ty(g, tys)),
            Seen::Handle(_) | Seen::Pending(..) => None,
        }
    }

    /// What the value is, for a message. A literal that waits is `None`: its text needs the
    /// values that it refers to.
    pub(crate) fn text(&self, g: &Graph, tys: &Types) -> Option<String> {
        Some(match self {
            Seen::Static(v) => v.text(tys),
            Seen::Hw(h) => format!("hardware {}", tys.text_of(&g.ty(*h))),
            Seen::Handle(h) => match h {
                Handle::Res {
                    kind: Kind::Reg, ..
                } => "a register",
                Handle::Res {
                    kind: Kind::Wire, ..
                } => "a wire",
                Handle::Res {
                    kind: Kind::Output, ..
                } => "an output",
                Handle::Mem(_) => "a memory",
                Handle::Inst { .. } => "an instance",
                Handle::Input { .. } => "an input of a child",
                Handle::Domain(_) => "a domain",
            }
            .to_owned(),
            // A node without a hardware leaf names its type only, because it is not hardware.
            Seen::Agg(a) => a.stored_ty().map_or_else(
                || "hardware".to_owned(),
                |t| {
                    if a.leaves(tys) == 0 {
                        tys.text(t)
                    } else {
                        format!("hardware {}", tys.text(t))
                    }
                },
            ),
            Seen::Pending(..) => return None,
        })
    }
}
