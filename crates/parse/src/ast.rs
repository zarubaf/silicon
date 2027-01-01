// SPDX-License-Identifier: Apache-2.0
//! The source AST of slices 1 to 5. It mirrors `Silicon.Source.Syntax` in Lean: the same types,
//! the same constructors, and the same field order. Only the `NodeId` of a node is not in
//! Lean. The Lean name of a constructor is the lowercase name of the variant here, so the
//! AST dump can print both with one rule.

use std::fmt::Write;

pub use syntax::Pos;

/// The id of a node: an `Ident`, an `Expr::Name`, a `TypeExpr::Name`, an `Expr::Num`, a
/// `Pattern::Int`, an `Expr::Call`, or an `Expr::Method`. The lowering gives each such node of one
/// parse its own id, in source order. The id holds the file index of its parse (section 9.7), so
/// the ids of the files of one workspace differ. A later pass keys its facts about a node by the
/// id and not by the position, because two nodes can share a position or have none. The id is not
/// in the Lean AST, and the dump does not print it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId {
    file: usize,
    n: usize,
}

impl NodeId {
    /// The first id of a parse of the file with the index `file`.
    pub(crate) fn first(file: usize) -> NodeId {
        NodeId { file, n: 0 }
    }

    /// The id of a node that a `Drop` makes and frees at once. No pass sees it.
    const DROPPED: NodeId = NodeId {
        file: usize::MAX,
        n: usize::MAX,
    };

    /// The id after this one.
    pub(crate) fn next(self) -> NodeId {
        NodeId {
            file: self.file,
            n: self.n + 1,
        }
    }

    /// The id of the node `k` of the prelude struct item, which `resolve` builds. No file has
    /// the index of these ids.
    #[must_use]
    pub fn prelude(k: usize) -> NodeId {
        NodeId {
            file: usize::MAX,
            n: usize::MAX - 1 - k,
        }
    }
}

/// A natural number of any size, as its canonical decimal digits: no leading zero.
/// Lean has an unbounded `Nat`, and a source number has no size limit.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Nat(String);

impl Nat {
    /// The value of digits in a radix of 2 to 16. The digits must be valid for the radix.
    pub(crate) fn from_digits(digits: &str, radix: u32) -> Nat {
        // Little-endian limbs of base 10^9.
        const BASE: u64 = 1_000_000_000;
        let mut limbs: Vec<u64> = Vec::new();
        for digit in digits.chars().filter_map(|c| c.to_digit(radix)) {
            let mut carry = u64::from(digit);
            for limb in &mut limbs {
                let value = *limb * u64::from(radix) + carry;
                *limb = value % BASE;
                carry = value / BASE;
            }
            if carry > 0 {
                limbs.push(carry);
            }
        }
        let Some((top, rest)) = limbs.split_last() else {
            return Nat("0".to_owned());
        };
        let mut out = top.to_string();
        for limb in rest.iter().rev() {
            write!(out, "{limb:09}").ok();
        }
        Nat(out)
    }

    /// The canonical decimal digits.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// A name at a declaration or a selection keeps its own position for `S002` and `S003`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ident {
    pub pos: Pos,
    pub id: NodeId,
    pub name: String,
}

/// An entry `c = p` of a domain map (slice 6b): the domain formal `c` of the child gets the
/// domain value `p` of the parent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainBinding {
    pub formal: Ident,
    pub actual: Ident,
}

/// The prefix operators `!`, `~`, and `-`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Inv,
    Neg,
}

/// The operands of a builtin in the form of the builtin, so no node has the wrong number of
/// operands. The parser reports that error first.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub enum BuiltinArgs {
    TypeOf(Box<Expr>),
    TypeInfo(Box<Expr>),
    Struct(Box<Expr>),
    Field(Box<Expr>, Box<Expr>),
    Ports(Box<Expr>),
}

impl BuiltinArgs {
    /// The builtin of the operands.
    #[must_use]
    pub fn builtin(&self) -> Builtin {
        match self {
            BuiltinArgs::TypeOf(_) => Builtin::TypeOf,
            BuiltinArgs::TypeInfo(_) => Builtin::TypeInfo,
            BuiltinArgs::Struct(_) => Builtin::Struct,
            BuiltinArgs::Field(..) => Builtin::Field,
            BuiltinArgs::Ports(_) => Builtin::Ports,
        }
    }

    /// The operands in source order.
    pub fn operands(&self) -> impl Iterator<Item = &Expr> {
        let (first, second) = match self {
            BuiltinArgs::TypeOf(x)
            | BuiltinArgs::TypeInfo(x)
            | BuiltinArgs::Struct(x)
            | BuiltinArgs::Ports(x) => (x, None),
            BuiltinArgs::Field(b, k) => (b, Some(k)),
        };
        std::iter::once(&**first).chain(second.map(|k| &**k))
    }

    /// The operands in source order, to change in place, as the resolver does with a path.
    pub fn operands_mut(&mut self) -> impl Iterator<Item = &mut Expr> {
        let (first, second) = match self {
            BuiltinArgs::TypeOf(x)
            | BuiltinArgs::TypeInfo(x)
            | BuiltinArgs::Struct(x)
            | BuiltinArgs::Ports(x) => (x, None),
            BuiltinArgs::Field(b, k) => (b, Some(k)),
        };
        std::iter::once(&mut **first).chain(second.map(|k| &mut **k))
    }

    /// The operands of `builtin` from the list `args`, if their number is its arity.
    pub(crate) fn of_list(builtin: Builtin, args: Vec<Expr>) -> Option<BuiltinArgs> {
        if args.len() != builtin.arity() {
            return None;
        }
        let mut args = args.into_iter().map(Box::new);
        Some(match builtin {
            Builtin::TypeOf => BuiltinArgs::TypeOf(args.next()?),
            Builtin::TypeInfo => BuiltinArgs::TypeInfo(args.next()?),
            Builtin::Struct => BuiltinArgs::Struct(args.next()?),
            Builtin::Field => BuiltinArgs::Field(args.next()?, args.next()?),
            Builtin::Ports => BuiltinArgs::Ports(args.next()?),
        })
    }

    fn take_children(&mut self, work: &mut Vec<Pending>) {
        match self {
            BuiltinArgs::TypeOf(x)
            | BuiltinArgs::TypeInfo(x)
            | BuiltinArgs::Struct(x)
            | BuiltinArgs::Ports(x) => {
                take_expr(x, work);
            }
            BuiltinArgs::Field(b, k) => {
                take_expr(b, work);
                take_expr(k, work);
            }
        }
    }
}

/// A builtin of slice 4: `@TypeOf`, `@typeInfo`, `@Struct`, `@field`, and `@ports`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    TypeOf,
    TypeInfo,
    Struct,
    Field,
    Ports,
}

impl Builtin {
    /// The name after the `@`.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Builtin::TypeOf => "TypeOf",
            Builtin::TypeInfo => "typeInfo",
            Builtin::Struct => "Struct",
            Builtin::Field => "field",
            Builtin::Ports => "ports",
        }
    }

    /// The name with its `@`, as a message writes it.
    pub(crate) fn at_name(self) -> String {
        format!("@{}", self.name())
    }

    /// The builtin of a name after the `@`, if it is one.
    pub(crate) fn of_name(name: &str) -> Option<Builtin> {
        match name {
            "TypeOf" => Some(Builtin::TypeOf),
            "typeInfo" => Some(Builtin::TypeInfo),
            "Struct" => Some(Builtin::Struct),
            "field" => Some(Builtin::Field),
            "ports" => Some(Builtin::Ports),
            _ => None,
        }
    }

    /// Whether the operand is a query place: a name or a selection of a name.
    pub(crate) fn queries(self) -> bool {
        matches!(self, Builtin::TypeOf | Builtin::Ports)
    }

    /// The number of operands: 2 for `@field`, 1 for each other builtin.
    pub(crate) fn arity(self) -> usize {
        match self {
            Builtin::TypeOf | Builtin::TypeInfo | Builtin::Struct | Builtin::Ports => 1,
            Builtin::Field => 2,
        }
    }

    /// The form of the builtin, for the fix of the arity error.
    pub(crate) fn form(self) -> &'static str {
        match self {
            Builtin::TypeOf => "@TypeOf(x)",
            Builtin::TypeInfo => "@typeInfo(T)",
            Builtin::Struct => "@Struct(fs)",
            Builtin::Field => "@field(x, k)",
            Builtin::Ports => "@ports(h)",
        }
    }
}

/// The infix operators. A name ending in `w` is the wrapping form: `+%`, `-%`, `*%`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Lor,
    Land,
    Or,
    Xor,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// The concatenation `##` of ADR 0049 (F86): the left operand takes the high bits.
    Concat,
    Shl,
    Shr,
    Add,
    Sub,
    Addw,
    Subw,
    Mul,
    Div,
    Rem,
    Mulw,
}

impl BinOp {
    /// The source text of the operator, for example `+%` for `Addw`.
    #[must_use]
    pub fn text(self) -> &'static str {
        match self {
            BinOp::Lor => "||",
            BinOp::Land => "&&",
            BinOp::Or => "|",
            BinOp::Xor => "^",
            BinOp::And => "&",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::Concat => "##",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Addw => "+%",
            BinOp::Subw => "-%",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Mulw => "*%",
        }
    }
}

/// An expression. A type in an expression position, such as `UInt[8]`, is an `Index`. An array
/// type `[T; N]` is an `ArrayType`. Its element is a type expression, so `Expr` and
/// `TypeExpr` are mutually recursive, as in Lean.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub enum Expr {
    Num {
        pos: Pos,
        id: NodeId,
        value: Nat,
    },
    Bool {
        pos: Pos,
        value: bool,
    },
    Str {
        pos: Pos,
        value: String,
    },
    Name {
        pos: Pos,
        id: NodeId,
        name: String,
    },
    Unary {
        pos: Pos,
        op: UnOp,
        arg: Box<Expr>,
    },
    Binary {
        pos: Pos,
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Cond {
        pos: Pos,
        cond: Box<Expr>,
        yes: Box<Expr>,
        no: Box<Expr>,
    },
    Call {
        pos: Pos,
        id: NodeId,
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    Index {
        pos: Pos,
        base: Box<Expr>,
        args: Vec<Expr>,
    },
    /// The receiver call `recv.f(args)`, with the function `f` as a name or a path (ADR 0046).
    /// Its position is the position of the receiver.
    Method {
        pos: Pos,
        id: NodeId,
        recv: Box<Expr>,
        callee: Callee,
        args: Vec<Expr>,
    },
    Field {
        pos: Pos,
        base: Box<Expr>,
        field: Ident,
    },
    Unit {
        pos: Pos,
    },
    /// At least one element: `()` is `Unit`.
    Tuple {
        pos: Pos,
        elems: Vec<Expr>,
    },
    Array {
        pos: Pos,
        elems: Vec<Expr>,
    },
    /// The selector `.N` of a tuple. `lit_pos` is the position of the number literal, for `S013`.
    Select {
        pos: Pos,
        base: Box<Expr>,
        lit_pos: Pos,
        index: Nat,
    },
    /// A path `x::y` of two names (slice 3), or a path `a::x::y` of three names with the first
    /// name in `head` (slice 5). A constructor `E::V(args)` is a `Call` of a `Path`.
    Path {
        pos: Pos,
        head: Option<Ident>,
        ty: Ident,
        variant: Ident,
    },
    /// `match (scrut) { arms }`. It has the level of `Cond`.
    Match {
        pos: Pos,
        scrut: Box<Expr>,
        arms: Vec<Arm>,
    },
    /// The builtin `@name(args)` at the position of its `@`. Its operands have the form of the
    /// builtin.
    Builtin {
        pos: Pos,
        args: BuiltinArgs,
    },
    /// The array type `[T; N]` in an expression.
    ArrayType {
        pos: Pos,
        elem: Box<TypeExpr>,
        len: Box<Expr>,
    },
    /// The function type `fn (T, mut U) -> V` in an expression: a unary operand.
    FnType {
        pos: Pos,
        params: Vec<FnParam>,
        ret: Box<TypeExpr>,
    },
    /// The bit range `base[hi:lo]` of ADR 0049 (F82). A bit index `x[i]` is an `Index`.
    Range {
        pos: Pos,
        base: Box<Expr>,
        hi: Box<Expr>,
        lo: Box<Expr>,
    },
    /// The record literal `head { f: e, g, ..b }` of ADR 0052 (F85), at the position of its head.
    /// The entries keep their written order. A short entry `f` holds the value `name f`. The
    /// `base` is the value `b` of the update form, if any.
    Record {
        pos: Pos,
        head: Box<Expr>,
        fields: Vec<RecordEntry>,
        base: Option<Box<Expr>>,
    },
    /// The array comprehension `[comptime for i in lo..hi { e }]` of ADR 0055 (F90), at the
    /// position of its `[`. It holds the binder, the two bounds, and the body.
    Compr {
        pos: Pos,
        var: Ident,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
}

/// An entry of a record literal: the name of a field and its value (F85).
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub struct RecordEntry {
    pub name: Ident,
    pub value: Expr,
}

/// The function of a receiver call (ADR 0046): a name, or a path with the fields of `Expr::Path`.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub enum Callee {
    Name(Ident),
    Path {
        pos: Pos,
        head: Option<Ident>,
        ty: Ident,
        variant: Ident,
    },
}

impl Callee {
    /// The name node of the function. `resolve` rewrites a path to a function as a name with the
    /// text of the path, at the start of the path, so each later pass sees a name. Before that,
    /// a path gives its last part.
    #[must_use]
    pub fn name(&self) -> &Ident {
        match self {
            Callee::Name(name) | Callee::Path { variant: name, .. } => name,
        }
    }
}

/// A pattern of a `match` arm: `_`, an integer literal with its sign, `true`, `false`, or a
/// variant path with one binder or `_` for each payload value. A binder `_` is `None`. A
/// variant pattern without binders has an empty list, so `E::V` and `E::V()` give one AST.
/// The position of a negative literal is the position of its `-`.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub enum Pattern {
    Wild {
        pos: Pos,
    },
    Int {
        pos: Pos,
        id: NodeId,
        neg: bool,
        value: Nat,
    },
    Bool {
        pos: Pos,
        value: bool,
    },
    /// A variant path with one binder or `_` for each payload value. A path of three parts
    /// `a::E::V` has the first part `a` in `head` (slice 5).
    Variant {
        pos: Pos,
        head: Option<Ident>,
        ty: Ident,
        variant: Ident,
        binders: Vec<Option<Ident>>,
    },
}

/// An arm of a `match`: a list of patterns and its expression (ADR 0054). The parser makes a
/// list of one pattern.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub struct Arm {
    pub pats: Vec<Pattern>,
    pub value: Expr,
}

/// A type expression: a type name, a type family with its static arguments, the unit type,
/// a tuple type, an array type `[T; N]`, or a function type `fn (T, mut U) -> V`.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub enum TypeExpr {
    Name {
        pos: Pos,
        id: NodeId,
        name: String,
    },
    Index {
        pos: Pos,
        base: Box<TypeExpr>,
        args: Vec<Expr>,
    },
    Unit {
        pos: Pos,
    },
    /// At least one element type: `()` is `Unit`.
    Tuple {
        pos: Pos,
        elems: Vec<TypeExpr>,
    },
    Array {
        pos: Pos,
        elem: Box<TypeExpr>,
        len: Box<Expr>,
    },
    Fn {
        pos: Pos,
        params: Vec<FnParam>,
        ret: Box<TypeExpr>,
    },
    /// A builtin in a type position, such as `@TypeOf(x)`: the same form as in an expression.
    Builtin {
        pos: Pos,
        args: BuiltinArgs,
    },
    /// A type path `a::x` of two names, or `a::x::y` of three names with the first name in
    /// `head` (slice 5).
    Path {
        pos: Pos,
        head: Option<Ident>,
        qual: Ident,
        name: Ident,
    },
    /// A call `T(args)` in a type position (slice 6a). The callee is the type before the `(`, in
    /// the form of the expression of the same text: the callee resolves and evaluates as an
    /// expression (design section 5.6). Lean `TypeExpr.call` holds the type form, so the dump
    /// prints the callee as a type. The fields are those of `Expr::Call`.
    Call {
        pos: Pos,
        id: NodeId,
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
}

/// A parameter type of a function type, with its `mut` mark. It has no `comptime` mark,
/// because that mark is `S001`.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub struct FnParam {
    pub mutable: bool,
    pub ty: TypeExpr,
}

/// The name form of a port (section 5.6). A scalar port has a name only. An indexed port has its
/// family key in brackets after the name. A keyed port has an `as` key after the type. A port has
/// one form, so no port has both an index and an `as` key.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub enum PortForm {
    Scalar,
    Indexed(Expr),
    Keyed(Expr),
}

/// A statement. A target of `Assign` or `Connect` is a `Name`, a `Field`, or an `Index`
/// expression.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub enum Stmt {
    Local {
        pos: Pos,
        mutable: bool,
        name: Ident,
        ty: Option<TypeExpr>,
        value: Expr,
    },
    Assign {
        pos: Pos,
        target: Expr,
        value: Expr,
    },
    Connect {
        pos: Pos,
        target: Expr,
        value: Expr,
    },
    /// The `domain` of a register, a wire, a memory, or a port is the name of its annotation
    /// `in d`, or `None` (slice 6b). The `init` of a register is its reset value, or `None` for
    /// a register without a reset value (`= _`, F81).
    Reg {
        pos: Pos,
        name: Ident,
        ty: TypeExpr,
        domain: Option<Ident>,
        init: Option<Expr>,
    },
    Wire {
        pos: Pos,
        name: Ident,
        ty: TypeExpr,
        domain: Option<Ident>,
    },
    Mem {
        pos: Pos,
        name: Ident,
        word: TypeExpr,
        depth: Expr,
        domain: Option<Ident>,
    },
    Input {
        pos: Pos,
        name: Ident,
        form: PortForm,
        ty: TypeExpr,
        domain: Option<Ident>,
    },
    Output {
        pos: Pos,
        name: Ident,
        form: PortForm,
        ty: TypeExpr,
        domain: Option<Ident>,
    },
    /// The module of an `instance` is a path: the parts before its last part are in `quals`,
    /// for example `[a]` for `a::M` (slice 5). `map` is the domain map `with { ... }`, or `None`
    /// without a `with` clause (slice 6b).
    Inst {
        pos: Pos,
        name: Ident,
        quals: Vec<Ident>,
        module: Ident,
        args: Vec<Expr>,
        map: Option<Vec<DomainBinding>>,
    },
    Ret {
        pos: Pos,
        value: Option<Expr>,
    },
    CtIf {
        pos: Pos,
        cond: Expr,
        yes: Vec<Stmt>,
        no: Option<Vec<Stmt>>,
    },
    CtFor {
        pos: Pos,
        var: Ident,
        lo: Expr,
        hi: Expr,
        body: Vec<Stmt>,
    },
    Block {
        pos: Pos,
        body: Vec<Stmt>,
    },
    Expr {
        pos: Pos,
        value: Expr,
    },
    /// The statement `type N = T;`.
    Alias {
        pos: Pos,
        name: Ident,
        ty: TypeExpr,
    },
}

/// The mode of a parameter: no mark, `comptime`, or `mut`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamMode {
    None,
    Comptime,
    Mut,
}

/// A parameter of a function, a module, or a struct. A module parameter and a struct parameter
/// always have the mode `Comptime`.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub struct Param {
    pub pos: Pos,
    pub mode: ParamMode,
    pub name: Ident,
    pub ty: TypeExpr,
}

/// The bit range of a part of a layout record (ADR 0057): `[hi:lo]`, or `[i]` with no `lo` for
/// the one bit `i`.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub struct BitRange {
    pub hi: Expr,
    pub lo: Option<Expr>,
}

/// A field of a struct: `name: ty`. A field of a layout record states its bit range:
/// `name[hi:lo]: ty` (ADR 0057).
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub struct StructField {
    pub name: Ident,
    pub range: Option<BitRange>,
    pub ty: TypeExpr,
}

/// A member of a struct in declaration order: a field, or the reserved bits `_[hi:lo]` of a
/// layout record (ADR 0057). Reserved bits have the position of their `_`, no name, and no type.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub enum Member {
    Field(Box<StructField>),
    Reserved { pos: Pos, range: Box<BitRange> },
}

impl Member {
    /// The field of the member, or `None` for reserved bits.
    #[must_use]
    pub fn field(&self) -> Option<&StructField> {
        match self {
            Member::Field(f) => Some(f),
            Member::Reserved { .. } => None,
        }
    }
}

/// A variant of an enum: `name(payload) = tag`. A variant without payload types has an empty
/// `payload`.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub struct Variant {
    pub name: Ident,
    pub payload: Vec<TypeExpr>,
    pub tag: Expr,
}

/// The artifact key of an `extern module`: the string and the position of its token.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub struct Key {
    pub pos: Pos,
    pub key: String,
}

/// The attachment `conforms c(args) using p(args)` of a module (slice 6a, design section 5.6), as
/// Lean `Attachment`. `pos` is the position of the keyword `conforms`. Each path holds its parts
/// before its last part, and its last part, as the module of an `Inst` does. Then come its
/// arguments. The contract path comes first, then the proof path.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub struct Attachment {
    pub pos: Pos,
    pub contract_quals: Vec<Ident>,
    pub contract: Ident,
    pub contract_args: Vec<Expr>,
    pub proof_quals: Vec<Ident>,
    pub proof: Ident,
    pub proof_args: Vec<Expr>,
}

/// A top-level item. A `Struct` without parameters has an empty list of parameters. A `Struct`
/// with a `word` type is a layout record (ADR 0057). An `Alias`
/// is the item `type N = T;`. The `domains` of a module are `None` without a clause and `Some` with
/// one. The list holds at most one name in slice 1. An `extern module` is a `Module` with its
/// key in `ext` and no parameters, because its body runs as a module body (slice 5b). The
/// `attach` of a module is its attachment or `None`. The parser gives `None` until the attachments
/// of slice 6a exist.
#[cfg_attr(test, derive(Clone, Debug, PartialEq, Eq))]
pub enum Item {
    Const {
        pos: Pos,
        name: Ident,
        ty: TypeExpr,
        value: Expr,
    },
    Fn {
        pos: Pos,
        comptime: bool,
        name: Ident,
        params: Vec<Param>,
        ret: TypeExpr,
        body: Vec<Stmt>,
    },
    Module {
        pos: Pos,
        name: Ident,
        params: Vec<Param>,
        domains: Option<Vec<Ident>>,
        attach: Option<Attachment>,
        body: Vec<Stmt>,
        ext: Option<Key>,
    },
    Struct {
        pos: Pos,
        name: Ident,
        params: Vec<Param>,
        word: Option<TypeExpr>,
        members: Vec<Member>,
    },
    Alias {
        pos: Pos,
        name: Ident,
        ty: TypeExpr,
    },
    /// An enum has its tag type and its variants.
    Enum {
        pos: Pos,
        name: Ident,
        tag: TypeExpr,
        variants: Vec<Variant>,
    },
    /// `import dep as name;` binds the import alias `name` to the dependency `dep` (slice 5).
    Import {
        pos: Pos,
        dep: Ident,
        name: Ident,
    },
    /// A `pub` item holds the item after `pub` (slice 5).
    Pub {
        pos: Pos,
        item: Box<Item>,
    },
}

impl Item {
    /// The name of the item.
    #[must_use]
    pub fn name(&self) -> &Ident {
        match self {
            Item::Const { name, .. }
            | Item::Fn { name, .. }
            | Item::Module { name, .. }
            | Item::Struct { name, .. }
            | Item::Alias { name, .. }
            | Item::Enum { name, .. }
            | Item::Import { name, .. } => name,
            Item::Pub { item, .. } => item.name(),
        }
    }

    /// The item after its `pub` mark, and whether it has the mark.
    #[must_use]
    pub fn unpub(self) -> (Item, bool) {
        match self {
            Item::Pub { item, .. } => (*item, true),
            item => (item, false),
        }
    }
}

// The recursive types free their children from a work list, so that a drop uses no recursion
// and is safe on any stack. `Expr` and `TypeExpr` contain each other, so they share one work
// list. Each `Drop` moves the children out and leaves a leaf behind.

/// A child that waits to be freed.
enum Pending {
    Expr(Expr),
    Type(TypeExpr),
}

impl Pending {
    fn take_children(&mut self, work: &mut Vec<Pending>) {
        match self {
            Pending::Expr(e) => e.take_children(work),
            Pending::Type(t) => t.take_children(work),
        }
    }
}

/// Frees what the children of a node hold, from a work list.
fn free(mut work: Vec<Pending>) {
    while let Some(mut pending) = work.pop() {
        pending.take_children(&mut work);
    }
}

fn take_expr(e: &mut Expr, work: &mut Vec<Pending>) {
    work.push(Pending::Expr(std::mem::replace(e, Expr::leaf())));
}

fn take_type(t: &mut TypeExpr, work: &mut Vec<Pending>) {
    work.push(Pending::Type(std::mem::replace(t, TypeExpr::leaf())));
}

fn take_exprs(es: &mut Vec<Expr>, work: &mut Vec<Pending>) {
    work.extend(es.drain(..).map(Pending::Expr));
}

fn take_params(params: &mut Vec<FnParam>, work: &mut Vec<Pending>) {
    work.extend(params.drain(..).map(|p| Pending::Type(p.ty)));
}

impl Expr {
    /// The position of the expression: the start of its first token.
    #[must_use]
    pub fn pos(&self) -> Pos {
        match self {
            Expr::Num { pos, .. }
            | Expr::Bool { pos, .. }
            | Expr::Str { pos, .. }
            | Expr::Name { pos, .. }
            | Expr::Unary { pos, .. }
            | Expr::Binary { pos, .. }
            | Expr::Cond { pos, .. }
            | Expr::Call { pos, .. }
            | Expr::Method { pos, .. }
            | Expr::Index { pos, .. }
            | Expr::Field { pos, .. }
            | Expr::Unit { pos }
            | Expr::Tuple { pos, .. }
            | Expr::Array { pos, .. }
            | Expr::Select { pos, .. }
            | Expr::Path { pos, .. }
            | Expr::Match { pos, .. }
            | Expr::Builtin { pos, .. }
            | Expr::ArrayType { pos, .. }
            | Expr::FnType { pos, .. }
            | Expr::Range { pos, .. }
            | Expr::Record { pos, .. }
            | Expr::Compr { pos, .. } => *pos,
        }
    }

    fn leaf() -> Expr {
        Expr::Bool {
            pos: Pos::root(0, 0),
            value: false,
        }
    }

    fn take_children(&mut self, work: &mut Vec<Pending>) {
        match self {
            Expr::Unary { arg, .. } => take_expr(arg, work),
            Expr::Binary { lhs, rhs, .. } => {
                take_expr(lhs, work);
                take_expr(rhs, work);
            }
            Expr::Cond { cond, yes, no, .. } => {
                take_expr(cond, work);
                take_expr(yes, work);
                take_expr(no, work);
            }
            Expr::Call { callee, args, .. } => {
                take_expr(callee, work);
                take_exprs(args, work);
            }
            Expr::Index { base, args, .. } => {
                take_expr(base, work);
                take_exprs(args, work);
            }
            Expr::Range { base, hi, lo, .. } => {
                take_expr(base, work);
                take_expr(hi, work);
                take_expr(lo, work);
            }
            Expr::Compr { lo, hi, body, .. } => {
                take_expr(lo, work);
                take_expr(hi, work);
                take_expr(body, work);
            }
            Expr::Method { recv, args, .. } => {
                take_expr(recv, work);
                take_exprs(args, work);
            }
            Expr::Field { base, .. } | Expr::Select { base, .. } => take_expr(base, work),
            Expr::Tuple { elems, .. } | Expr::Array { elems, .. } => take_exprs(elems, work),
            Expr::Builtin { args, .. } => args.take_children(work),
            Expr::Match { scrut, arms, .. } => {
                take_expr(scrut, work);
                work.extend(arms.drain(..).map(|arm| Pending::Expr(arm.value)));
            }
            Expr::Record {
                head, fields, base, ..
            } => {
                take_expr(head, work);
                work.extend(fields.drain(..).map(|f| Pending::Expr(f.value)));
                work.extend(base.take().map(|b| Pending::Expr(*b)));
            }
            Expr::ArrayType { elem, len, .. } => {
                take_type(elem, work);
                take_expr(len, work);
            }
            Expr::FnType { params, ret, .. } => {
                take_params(params, work);
                take_type(ret, work);
            }
            Expr::Num { .. }
            | Expr::Bool { .. }
            | Expr::Str { .. }
            | Expr::Name { .. }
            | Expr::Path { .. }
            | Expr::Unit { .. } => {}
        }
    }
}

impl Drop for Expr {
    fn drop(&mut self) {
        let mut work = Vec::new();
        self.take_children(&mut work);
        free(work);
    }
}

impl TypeExpr {
    fn leaf() -> TypeExpr {
        TypeExpr::Name {
            pos: Pos::root(0, 0),
            id: NodeId::DROPPED,
            name: String::new(),
        }
    }

    fn take_children(&mut self, work: &mut Vec<Pending>) {
        match self {
            TypeExpr::Index { base, args, .. } => {
                take_type(base, work);
                take_exprs(args, work);
            }
            TypeExpr::Call { callee, args, .. } => {
                take_expr(callee, work);
                take_exprs(args, work);
            }
            TypeExpr::Array { elem, len, .. } => {
                take_type(elem, work);
                take_expr(len, work);
            }
            TypeExpr::Tuple { elems, .. } => work.extend(elems.drain(..).map(Pending::Type)),
            TypeExpr::Fn { params, ret, .. } => {
                take_params(params, work);
                take_type(ret, work);
            }
            TypeExpr::Builtin { args, .. } => args.take_children(work),
            TypeExpr::Name { .. } | TypeExpr::Unit { .. } | TypeExpr::Path { .. } => {}
        }
    }
}

impl Drop for TypeExpr {
    fn drop(&mut self) {
        let mut work = Vec::new();
        self.take_children(&mut work);
        free(work);
    }
}

impl Stmt {
    fn take_children(&mut self, work: &mut Vec<Stmt>) {
        match self {
            Stmt::CtIf { yes, no, .. } => {
                work.append(yes);
                if let Some(no) = no {
                    work.append(no);
                }
            }
            Stmt::CtFor { body, .. } | Stmt::Block { body, .. } => work.append(body),
            _ => {}
        }
    }
}

impl Drop for Stmt {
    fn drop(&mut self) {
        let mut work = Vec::new();
        self.take_children(&mut work);
        while let Some(mut s) = work.pop() {
            s.take_children(&mut work);
        }
    }
}
