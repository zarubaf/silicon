// SPDX-License-Identifier: Apache-2.0
//! Lowers an error-free syntax tree into the AST. Every function returns `None` for a
//! tree that does not have the shape that the parser builds.

use crate::ast::{
    Arm, Attachment, BinOp, BitRange, Builtin, BuiltinArgs, Callee, DomainBinding, Expr, FnParam,
    Ident, Item, Key, Member, Nat, NodeId, Param, ParamMode, Pattern, PortForm, Pos, Stmt,
    StructField, TypeExpr, UnOp, Variant,
};
use crate::error::LineIndex;
use rowan::NodeOrToken;
use std::cell::Cell;
use syntax::{SyntaxKind, SyntaxNode, SyntaxToken};

pub(crate) struct Lower<'a> {
    index: LineIndex<'a>,
    /// The id of the next node that has one.
    next: Cell<NodeId>,
}

fn tokens(node: &SyntaxNode) -> impl Iterator<Item = SyntaxToken> {
    node.children_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|t| !t.kind().is_trivia())
}

fn token(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxToken> {
    tokens(node).find(|t| t.kind() == kind)
}

fn has(node: &SyntaxNode, kind: SyntaxKind) -> bool {
    token(node, kind).is_some()
}

fn param_mode(param: &SyntaxNode) -> ParamMode {
    if has(param, SyntaxKind::ComptimeKw) {
        ParamMode::Comptime
    } else if has(param, SyntaxKind::MutKw) {
        ParamMode::Mut
    } else {
        ParamMode::None
    }
}

fn unescape(literal: &str) -> String {
    let body = literal
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(literal);
    let mut out = String::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('t') => out.push('\t'),
            Some(other) => out.push(other),
            None => {}
        }
    }
    out
}

fn number(text: &str) -> Nat {
    if let Some(digits) = text.strip_prefix("0x") {
        Nat::from_digits(digits, 16)
    } else if let Some(digits) = text.strip_prefix("0b") {
        Nat::from_digits(digits, 2)
    } else {
        Nat::from_digits(text, 10)
    }
}

fn binop(kind: SyntaxKind) -> Option<BinOp> {
    #[allow(clippy::enum_glob_use)]
    use SyntaxKind::*;
    Some(match kind {
        PipePipe => BinOp::Lor,
        AmpAmp => BinOp::Land,
        Pipe => BinOp::Or,
        Caret => BinOp::Xor,
        Amp => BinOp::And,
        EqEq => BinOp::Eq,
        BangEq => BinOp::Ne,
        Lt => BinOp::Lt,
        LtEq => BinOp::Le,
        Gt => BinOp::Gt,
        GtEq => BinOp::Ge,
        HashHash => BinOp::Concat,
        Shl => BinOp::Shl,
        Shr => BinOp::Shr,
        Plus => BinOp::Add,
        Minus => BinOp::Sub,
        PlusPercent => BinOp::Addw,
        MinusPercent => BinOp::Subw,
        Star => BinOp::Mul,
        Slash => BinOp::Div,
        Percent => BinOp::Rem,
        StarPercent => BinOp::Mulw,
        _ => return None,
    })
}

impl<'a> Lower<'a> {
    pub(crate) fn new(index: LineIndex<'a>) -> Lower<'a> {
        let file = index.file();
        Lower {
            index,
            next: Cell::new(NodeId::first(file)),
        }
    }

    /// A new id for a node. The lowering builds the nodes in source order, and a node takes
    /// its id before its children.
    fn id(&self) -> NodeId {
        let id = self.next.get();
        self.next.set(id.next());
        id
    }

    /// The position of the first token of the node. The parser opens each node after the
    /// trivia, so the node starts at its first token, and this costs no walk of the node.
    fn pos_of(&self, node: &SyntaxNode) -> Pos {
        self.index.pos(usize::from(node.text_range().start()))
    }

    fn pos_at(&self, token: &SyntaxToken) -> Pos {
        self.index.pos(usize::from(token.text_range().start()))
    }

    /// The entries of the domain map of an `instance`, if it has one: its names in pairs.
    fn domain_map(&self, node: &SyntaxNode) -> Option<Vec<DomainBinding>> {
        let map = node
            .children()
            .find(|n| n.kind() == SyntaxKind::DomainMap)?;
        let mut names = self.idents_from(&map, 0).into_iter();
        let mut entries = Vec::new();
        while let (Some(formal), Some(actual)) = (names.next(), names.next()) {
            entries.push(DomainBinding { formal, actual });
        }
        Some(entries)
    }

    /// The names of the `domains` clause of a module or an extern, if it has one.
    fn domains(&self, node: &SyntaxNode) -> Option<Vec<Ident>> {
        node.children()
            .find(|n| n.kind() == SyntaxKind::DomainsClause)
            .map(|clause| {
                tokens(&clause)
                    .filter(|t| t.kind() == SyntaxKind::Ident)
                    .map(|t| Ident {
                        pos: self.pos_at(&t),
                        id: self.id(),
                        name: t.text().to_owned(),
                    })
                    .collect()
            })
    }

    /// The attachment node `att` of a module, as Lean `Parse.attachment` gives it.
    fn attachment(&self, att: &SyntaxNode) -> Option<Attachment> {
        let pos = self.pos_at(&token(att, SyntaxKind::ConformsKw)?);
        let mut apps = att
            .children()
            .filter(|n| n.kind() == SyntaxKind::Application);
        let (contract_quals, contract, contract_args) = self.application(&apps.next()?)?;
        let (proof_quals, proof, proof_args) = self.application(&apps.next()?)?;
        Some(Attachment {
            pos,
            contract_quals,
            contract,
            contract_args,
            proof_quals,
            proof,
            proof_args,
        })
    }

    /// A contract or a proof: the parts of its path before the last, the last part, and the
    /// arguments.
    fn application(&self, node: &SyntaxNode) -> Option<(Vec<Ident>, Ident, Vec<Expr>)> {
        let mut parts = self.idents_from(node, 0);
        let last = parts.pop()?;
        Some((parts, last, self.args(node)?))
    }

    /// The body of a module, a function, or an extern.
    fn item_block(&self, node: &SyntaxNode) -> Option<Vec<Stmt>> {
        self.block(&node.children().find(|n| n.kind() == SyntaxKind::Block)?)
    }

    /// The first name token of the node.
    fn ident(&self, node: &SyntaxNode) -> Option<Ident> {
        self.ident_at(node, 0)
    }

    fn ident_at(&self, node: &SyntaxNode, n: usize) -> Option<Ident> {
        let token = tokens(node)
            .filter(|t| t.kind() == SyntaxKind::Ident)
            .nth(n)?;
        Some(Ident {
            pos: self.pos_at(&token),
            id: self.id(),
            name: token.text().to_owned(),
        })
    }

    /// The name tokens of the node from the `n`-th one on.
    fn idents_from(&self, node: &SyntaxNode, n: usize) -> Vec<Ident> {
        tokens(node)
            .filter(|t| t.kind() == SyntaxKind::Ident)
            .skip(n)
            .map(|t| Ident {
                pos: self.pos_at(&t),
                id: self.id(),
                name: t.text().to_owned(),
            })
            .collect()
    }

    /// The parts of a path of two or three names at the start of the node, as Lean `pathRest`
    /// gives them: the first part of a path of three parts, and the last two parts. The number
    /// of `::` tokens tells the parts.
    fn path_parts(&self, node: &SyntaxNode) -> Option<(Option<Ident>, Ident, Ident)> {
        let three = tokens(node)
            .filter(|t| t.kind() == SyntaxKind::ColonColon)
            .count()
            == 2;
        if three {
            Some((
                Some(self.ident_at(node, 0)?),
                self.ident_at(node, 1)?,
                self.ident_at(node, 2)?,
            ))
        } else {
            Some((None, self.ident_at(node, 0)?, self.ident_at(node, 1)?))
        }
    }

    /// The function of a receiver call: its name, or the parts of its path. The tokens of the
    /// node are the dot and the parts, because the arguments are in a child node.
    fn method_callee(&self, node: &SyntaxNode) -> Option<Callee> {
        if !tokens(node).any(|t| t.kind() == SyntaxKind::ColonColon) {
            return Some(Callee::Name(self.ident(node)?));
        }
        let (head, ty, variant) = self.path_parts(node)?;
        Some(Callee::Path {
            pos: head.as_ref().unwrap_or(&ty).pos,
            head,
            ty,
            variant,
        })
    }

    pub(crate) fn source(&self, root: &SyntaxNode) -> Option<Vec<Item>> {
        root.children().map(|n| self.item(&n)).collect()
    }

    /// The expression of a tree from `Parser::finish_expr` without an error.
    pub(crate) fn source_expr(&self, root: &SyntaxNode) -> Option<Expr> {
        self.expr(&root.children().find(is_expr)?)
    }

    fn item(&self, node: &SyntaxNode) -> Option<Item> {
        let pos = self.pos_of(node);
        if node.kind() == SyntaxKind::PubItem {
            return Some(Item::Pub {
                pos,
                item: Box::new(self.item(&node.children().next()?)?),
            });
        }
        let name = self.ident(node)?;
        match node.kind() {
            SyntaxKind::ImportItem => Some(Item::Import {
                pos,
                dep: name,
                name: self.ident_at(node, 1)?,
            }),
            SyntaxKind::ConstItem => Some(Item::Const {
                pos,
                name,
                ty: self.type_expr(&node.children().find(is_type)?)?,
                value: self.expr(&node.children().find(is_expr)?)?,
            }),
            SyntaxKind::FnItem => Some(Item::Fn {
                pos,
                comptime: has(node, SyntaxKind::ComptimeKw),
                name,
                params: self.params(node)?,
                ret: self.type_expr(&node.children().find(is_type)?)?,
                body: self.block(&node.children().find(|n| n.kind() == SyntaxKind::Block)?)?,
            }),
            SyntaxKind::ModuleItem => Some(Item::Module {
                pos,
                name,
                params: self.params(node)?,
                domains: self.domains(node),
                attach: match node.children().find(|n| n.kind() == SyntaxKind::Attachment) {
                    Some(a) => Some(self.attachment(&a)?),
                    None => None,
                },
                body: self.item_block(node)?,
                ext: None,
            }),
            SyntaxKind::ExternItem => {
                let key = token(node, SyntaxKind::Str)?;
                Some(Item::Module {
                    pos,
                    name,
                    params: Vec::new(),
                    domains: self.domains(node),
                    attach: None,
                    body: self.item_block(node)?,
                    ext: Some(Key {
                        pos: self.pos_at(&key),
                        key: unescape(key.text()),
                    }),
                })
            }
            SyntaxKind::StructItem => Some(Item::Struct {
                pos,
                name,
                params: self.optional_params(node)?,
                word: match node.children().find(is_type) {
                    Some(word) => Some(self.type_expr(&word)?),
                    None => None,
                },
                members: node
                    .children()
                    .filter(|n| n.kind() == SyntaxKind::StructField)
                    .map(|field| self.member(&field))
                    .collect::<Option<_>>()?,
            }),
            SyntaxKind::AliasItem => Some(Item::Alias {
                pos,
                name,
                ty: self.type_expr(&node.children().find(is_type)?)?,
            }),
            SyntaxKind::EnumItem => Some(Item::Enum {
                pos,
                name,
                tag: self.type_expr(&node.children().find(is_type)?)?,
                variants: node
                    .children()
                    .filter(|n| n.kind() == SyntaxKind::EnumVariant)
                    .map(|variant| self.variant(&variant))
                    .collect::<Option<_>>()?,
            }),
            _ => None,
        }
    }

    fn variant(&self, node: &SyntaxNode) -> Option<Variant> {
        Some(Variant {
            name: self.ident(node)?,
            payload: node
                .children()
                .filter(is_type)
                .map(|t| self.type_expr(&t))
                .collect::<Option<_>>()?,
            tag: self.expr(&node.children().find(is_expr)?)?,
        })
    }

    /// The parameters of a struct: none without parentheses.
    fn optional_params(&self, node: &SyntaxNode) -> Option<Vec<Param>> {
        if node.children().any(|n| n.kind() == SyntaxKind::ParamList) {
            self.params(node)
        } else {
            Some(Vec::new())
        }
    }

    fn params(&self, node: &SyntaxNode) -> Option<Vec<Param>> {
        let list = node
            .children()
            .find(|n| n.kind() == SyntaxKind::ParamList)?;
        list.children()
            .map(|param| {
                Some(Param {
                    pos: self.pos_of(&param),
                    mode: param_mode(&param),
                    name: self.ident(&param)?,
                    ty: self.type_expr(&param.children().find(is_type)?)?,
                })
            })
            .collect()
    }

    fn block(&self, node: &SyntaxNode) -> Option<Vec<Stmt>> {
        node.children().map(|n| self.stmt(&n)).collect()
    }

    fn stmt(&self, node: &SyntaxNode) -> Option<Stmt> {
        #[allow(clippy::enum_glob_use)]
        use SyntaxKind::*;
        if node.kind() == Block {
            return Some(Stmt::Block {
                pos: self.pos_of(node),
                body: self.block(node)?,
            });
        }
        let pos = self.pos_of(node);
        let exprs: Vec<SyntaxNode> = node.children().filter(is_expr).collect();
        let types: Vec<SyntaxNode> = node.children().filter(is_type).collect();
        let nth_expr = |n: usize| self.expr(exprs.get(n)?);
        let ty = || self.type_expr(types.first()?);
        match node.kind() {
            LetStmt => Some(Stmt::Local {
                pos,
                mutable: has(node, MutKw),
                name: self.ident(node)?,
                ty: types
                    .first()
                    .map_or(Some(None), |t| self.type_expr(t).map(Some))?,
                value: nth_expr(0)?,
            }),
            AssignStmt => Some(Stmt::Assign {
                pos,
                target: nth_expr(0)?,
                value: nth_expr(1)?,
            }),
            ConnectStmt => Some(Stmt::Connect {
                pos,
                target: nth_expr(0)?,
                value: nth_expr(1)?,
            }),
            RegStmt | WireStmt | MemStmt | InputStmt | OutputStmt => self.resource_stmt(node, pos),
            InstStmt => {
                let name = self.ident(node)?;
                let mut parts = self.idents_from(node, 1);
                let module = parts.pop()?;
                let args = self.args(node)?;
                Some(Stmt::Inst {
                    pos,
                    name,
                    quals: parts,
                    module,
                    args,
                    map: self.domain_map(node),
                })
            }
            ReturnStmt => Some(Stmt::Ret {
                pos,
                value: exprs
                    .first()
                    .map_or(Some(None), |e| self.expr(e).map(Some))?,
            }),
            CtIfStmt => {
                let blocks: Vec<SyntaxNode> =
                    node.children().filter(|n| n.kind() == Block).collect();
                Some(Stmt::CtIf {
                    pos,
                    cond: nth_expr(0)?,
                    yes: self.block(blocks.first()?)?,
                    no: blocks
                        .get(1)
                        .map_or(Some(None), |b| self.block(b).map(Some))?,
                })
            }
            CtForStmt => Some(Stmt::CtFor {
                pos,
                var: self.ident(node)?,
                lo: nth_expr(0)?,
                hi: nth_expr(1)?,
                body: self.block(&node.children().find(|n| n.kind() == Block)?)?,
            }),
            ExprStmt => Some(Stmt::Expr {
                pos,
                value: nth_expr(0)?,
            }),
            AliasStmt => Some(Stmt::Alias {
                pos,
                name: self.ident(node)?,
                ty: ty()?,
            }),
            _ => None,
        }
    }

    /// A statement that declares a register, a wire, a memory, or a port.
    fn resource_stmt(&self, node: &SyntaxNode, pos: Pos) -> Option<Stmt> {
        #[allow(clippy::enum_glob_use)]
        use SyntaxKind::*;
        let exprs: Vec<SyntaxNode> = node.children().filter(is_expr).collect();
        let types: Vec<SyntaxNode> = node.children().filter(is_type).collect();
        let nth_expr = |n: usize| self.expr(exprs.get(n)?);
        let ty = || self.type_expr(types.first()?);
        match node.kind() {
            RegStmt => Some(Stmt::Reg {
                pos,
                name: self.ident(node)?,
                ty: ty()?,
                domain: self.domain(node),
                init: match exprs.first() {
                    Some(init) => Some(self.expr(init)?),
                    None => None,
                },
            }),
            WireStmt => Some(Stmt::Wire {
                pos,
                name: self.ident(node)?,
                ty: ty()?,
                domain: self.domain(node),
            }),
            MemStmt => Some(Stmt::Mem {
                pos,
                name: self.ident(node)?,
                word: ty()?,
                depth: nth_expr(0)?,
                domain: self.domain(node),
            }),
            InputStmt => Some(Stmt::Input {
                pos,
                name: self.ident(node)?,
                form: self.port_form(node, &exprs)?,
                ty: ty()?,
                domain: self.domain(node),
            }),
            OutputStmt => Some(Stmt::Output {
                pos,
                name: self.ident(node)?,
                form: self.port_form(node, &exprs)?,
                ty: ty()?,
                domain: self.domain(node),
            }),
            _ => None,
        }
    }

    /// The domain annotation `in d` of a declaration: the name after the keyword `in`, if any.
    fn domain(&self, node: &SyntaxNode) -> Option<Ident> {
        let token = tokens(node)
            .skip_while(|t| t.kind() != SyntaxKind::InKw)
            .nth(1)?;
        Some(Ident {
            pos: self.pos_at(&token),
            id: self.id(),
            name: token.text().to_owned(),
        })
    }

    /// The form of a port from its expressions: the key after `as`, the family key in brackets,
    /// or none.
    fn port_form(&self, node: &SyntaxNode, exprs: &[SyntaxNode]) -> Option<PortForm> {
        let Some(first) = exprs.first() else {
            return Some(PortForm::Scalar);
        };
        let key = self.expr(first)?;
        Some(if has(node, SyntaxKind::AsKw) {
            PortForm::Keyed(key)
        } else {
            PortForm::Indexed(key)
        })
    }

    /// The expressions of the `ArgList` child.
    fn args(&self, node: &SyntaxNode) -> Option<Vec<Expr>> {
        let list = node.children().find(|n| n.kind() == SyntaxKind::ArgList)?;
        list.children().map(|e| self.expr(&e)).collect()
    }

    fn builtin_args(&self, node: &SyntaxNode) -> Option<BuiltinArgs> {
        BuiltinArgs::of_list(
            Builtin::of_name(token(node, SyntaxKind::Ident)?.text())?,
            self.args(node)?,
        )
    }

    /// A member of a struct: a field with its range, if it has one, or reserved bits, which
    /// have a range and no type (ADR 0057).
    fn member(&self, field: &SyntaxNode) -> Option<Member> {
        let name = self.ident(field)?;
        let range = match field.children().find(|n| n.kind() == SyntaxKind::BitRange) {
            Some(r) => Some(self.bit_range(&r)?),
            None => None,
        };
        Some(match field.children().find(is_type) {
            Some(ty) => Member::Field(Box::new(StructField {
                name,
                range,
                ty: self.type_expr(&ty)?,
            })),
            None => Member::Reserved {
                pos: name.pos,
                range: Box::new(range?),
            },
        })
    }

    /// The bounds of a bit range: `hi`, then `lo` unless the range is the one bit `[i]`.
    fn bit_range(&self, node: &SyntaxNode) -> Option<BitRange> {
        let mut bounds = node.children().filter(is_expr);
        let hi = self.expr(&bounds.next()?)?;
        let lo = match bounds.next() {
            Some(lo) => Some(self.expr(&lo)?),
            None => None,
        };
        Some(BitRange { hi, lo })
    }

    pub(crate) fn type_expr(&self, node: &SyntaxNode) -> Option<TypeExpr> {
        let pos = self.pos_of(node);
        match node.kind() {
            SyntaxKind::NameType => Some(TypeExpr::Name {
                pos,
                id: self.id(),
                name: token(node, SyntaxKind::Ident)?.text().to_owned(),
            }),
            SyntaxKind::PathType => {
                let (head, qual, name) = self.path_parts(node)?;
                Some(TypeExpr::Path {
                    pos,
                    head,
                    qual,
                    name,
                })
            }
            SyntaxKind::IndexType => Some(TypeExpr::Index {
                pos,
                base: Box::new(self.type_expr(&node.children().find(is_type)?)?),
                args: self.args(node)?,
            }),
            SyntaxKind::CallType => Some(TypeExpr::Call {
                pos,
                id: self.id(),
                callee: Box::new(self.callee(&node.children().find(is_type)?)?),
                args: self.args(node)?,
            }),
            SyntaxKind::UnitType => Some(TypeExpr::Unit { pos }),
            SyntaxKind::TupleType => Some(TypeExpr::Tuple {
                pos,
                elems: node
                    .children()
                    .map(|t| self.type_expr(&t))
                    .collect::<Option<_>>()?,
            }),
            SyntaxKind::ArrayType => Some(TypeExpr::Array {
                pos,
                elem: Box::new(self.type_expr(&node.children().find(is_type)?)?),
                len: Box::new(self.expr(&node.children().find(is_expr)?)?),
            }),
            SyntaxKind::ParenType => self.type_expr(&node.children().find(is_type)?),
            SyntaxKind::BuiltinType => Some(TypeExpr::Builtin {
                pos,
                args: self.builtin_args(node)?,
            }),
            SyntaxKind::FnType => Some(TypeExpr::Fn {
                pos,
                params: self.fn_params(node)?,
                ret: Box::new(self.type_expr(&node.children().find(is_type)?)?),
            }),
            _ => None,
        }
    }

    /// The type node `node` as the expression of the same text: the callee of a call in a type
    /// position (design section 5.6). A tuple type is a tuple of types, `[T; N]` is an array type,
    /// and `fn (...) -> R` is a function type in an expression.
    fn callee(&self, node: &SyntaxNode) -> Option<Expr> {
        let pos = self.pos_of(node);
        let ty = || node.children().find(is_type);
        match node.kind() {
            SyntaxKind::NameType => Some(Expr::Name {
                pos,
                id: self.id(),
                name: token(node, SyntaxKind::Ident)?.text().to_owned(),
            }),
            SyntaxKind::PathType => {
                let (head, ty, variant) = self.path_parts(node)?;
                Some(Expr::Path {
                    pos,
                    head,
                    ty,
                    variant,
                })
            }
            SyntaxKind::IndexType => Some(Expr::Index {
                pos,
                base: Box::new(self.callee(&ty()?)?),
                args: self.args(node)?,
            }),
            SyntaxKind::CallType => Some(Expr::Call {
                pos,
                id: self.id(),
                callee: Box::new(self.callee(&ty()?)?),
                args: self.args(node)?,
            }),
            SyntaxKind::UnitType => Some(Expr::Unit { pos }),
            SyntaxKind::TupleType => Some(Expr::Tuple {
                pos,
                elems: node
                    .children()
                    .map(|t| self.callee(&t))
                    .collect::<Option<_>>()?,
            }),
            SyntaxKind::ArrayType => Some(Expr::ArrayType {
                pos,
                elem: Box::new(self.type_expr(&ty()?)?),
                len: Box::new(self.expr(&node.children().find(is_expr)?)?),
            }),
            SyntaxKind::ParenType => self.callee(&ty()?),
            SyntaxKind::BuiltinType => Some(Expr::Builtin {
                pos,
                args: self.builtin_args(node)?,
            }),
            SyntaxKind::FnType => Some(Expr::FnType {
                pos,
                params: self.fn_params(node)?,
                ret: Box::new(self.type_expr(&ty()?)?),
            }),
            _ => None,
        }
    }

    /// The parameter types of a function type.
    fn fn_params(&self, node: &SyntaxNode) -> Option<Vec<FnParam>> {
        node.children()
            .filter(|n| n.kind() == SyntaxKind::FnTypeParam)
            .map(|param| {
                Some(FnParam {
                    mutable: has(&param, SyntaxKind::MutKw),
                    ty: self.type_expr(&param.children().find(is_type)?)?,
                })
            })
            .collect()
    }

    #[allow(clippy::too_many_lines)] // One arm for each kind of expression node.
    fn expr(&self, node: &SyntaxNode) -> Option<Expr> {
        #[allow(clippy::enum_glob_use)]
        use SyntaxKind::*;
        let pos = self.pos_of(node);
        let operands: Vec<SyntaxNode> = node.children().filter(is_expr).collect();
        let operand =
            |n: usize| -> Option<Box<Expr>> { Some(Box::new(self.expr(operands.get(n)?)?)) };
        match node.kind() {
            Literal => {
                let token = tokens(node).next()?;
                Some(match token.kind() {
                    Dec | Hex | Bin => Expr::Num {
                        pos,
                        id: self.id(),
                        value: number(token.text()),
                    },
                    Str => Expr::Str {
                        pos,
                        value: unescape(token.text()),
                    },
                    TrueKw | FalseKw => Expr::Bool {
                        pos,
                        value: token.kind() == TrueKw,
                    },
                    _ => return None,
                })
            }
            NameExpr => Some(Expr::Name {
                pos,
                id: self.id(),
                name: token(node, Ident)?.text().to_owned(),
            }),
            PathExpr => {
                let (head, ty, variant) = self.path_parts(node)?;
                Some(Expr::Path {
                    pos,
                    head,
                    ty,
                    variant,
                })
            }
            ParenExpr => self.expr(operands.first()?),
            UnaryExpr => Some(Expr::Unary {
                pos,
                op: match tokens(node).next()?.kind() {
                    Bang => UnOp::Not,
                    Tilde => UnOp::Inv,
                    Minus => UnOp::Neg,
                    _ => return None,
                },
                arg: operand(0)?,
            }),
            BinExpr => Some(Expr::Binary {
                pos,
                op: binop(tokens(node).next()?.kind())?,
                lhs: operand(0)?,
                rhs: operand(1)?,
            }),
            CondExpr => Some(Expr::Cond {
                pos,
                cond: operand(0)?,
                yes: operand(1)?,
                no: operand(2)?,
            }),
            MatchExpr => Some(Expr::Match {
                pos,
                scrut: operand(0)?,
                arms: node
                    .children()
                    .filter(|n| n.kind() == MatchArm)
                    .map(|arm| self.arm(&arm))
                    .collect::<Option<_>>()?,
            }),
            FnTypeExpr => Some(Expr::FnType {
                pos,
                params: self.fn_params(node)?,
                ret: Box::new(self.type_expr(&node.children().find(is_type)?)?),
            }),
            CallExpr | MethodExpr | IndexExpr | FieldExpr | SelectExpr | RecordExpr => {
                self.postfix(node, pos)
            }
            UnitExpr => Some(Expr::Unit { pos }),
            TupleExpr => Some(Expr::Tuple {
                pos,
                elems: self.args(node)?,
            }),
            ArrayExpr => Some(Expr::Array {
                pos,
                elems: self.args(node)?,
            }),
            ComprExpr => self.compr(node, pos),
            BuiltinExpr => Some(Expr::Builtin {
                pos,
                args: self.builtin_args(node)?,
            }),
            ArrayTypeExpr => Some(Expr::ArrayType {
                pos,
                elem: Box::new(self.type_expr(&node.children().find(is_type)?)?),
                len: operand(0)?,
            }),
            _ => None,
        }
    }

    /// An array comprehension (ADR 0055): the binder, then the bounds and the body, the three
    /// expression children in source order.
    fn compr(&self, node: &SyntaxNode, pos: Pos) -> Option<Expr> {
        let var = self.ident(node)?;
        let mut parts = node.children().filter(is_expr);
        let mut next = || -> Option<Box<Expr>> { Some(Box::new(self.expr(&parts.next()?)?)) };
        Some(Expr::Compr {
            pos,
            var,
            lo: next()?,
            hi: next()?,
            body: next()?,
        })
    }

    /// An entry of a record literal. A short entry `f` gets the value `name f` at the name.
    fn record_entry(&self, node: &SyntaxNode) -> Option<crate::ast::RecordEntry> {
        let name = self.ident(node)?;
        let value = match node.children().find(is_expr) {
            Some(value) => self.expr(&value)?,
            None => Expr::Name {
                pos: name.pos,
                id: self.id(),
                name: name.name.clone(),
            },
        };
        Some(crate::ast::RecordEntry { name, value })
    }

    fn arm(&self, node: &SyntaxNode) -> Option<Arm> {
        let pats = node
            .children()
            .filter(|n| n.kind() == SyntaxKind::Pattern)
            .map(|n| self.pattern(&n))
            .collect::<Option<Vec<_>>>()?;
        Some(Arm {
            pats,
            value: self.expr(&node.children().find(is_expr)?)?,
        })
    }

    fn pattern(&self, node: &SyntaxNode) -> Option<Pattern> {
        let pos = self.pos_of(node);
        let first = tokens(node).next()?;
        Some(match first.kind() {
            SyntaxKind::Dec | SyntaxKind::Hex | SyntaxKind::Bin => Pattern::Int {
                pos,
                id: self.id(),
                neg: false,
                value: number(first.text()),
            },
            SyntaxKind::Minus => Pattern::Int {
                pos,
                id: self.id(),
                neg: true,
                value: number(tokens(node).nth(1)?.text()),
            },
            SyntaxKind::TrueKw | SyntaxKind::FalseKw => Pattern::Bool {
                pos,
                value: first.kind() == SyntaxKind::TrueKw,
            },
            SyntaxKind::Ident if first.text() == "_" => Pattern::Wild { pos },
            SyntaxKind::Ident => {
                let parts = 1 + tokens(node)
                    .filter(|t| t.kind() == SyntaxKind::ColonColon)
                    .count();
                let (head, ty, variant) = self.path_parts(node)?;
                Pattern::Variant {
                    pos,
                    head,
                    ty,
                    variant,
                    binders: tokens(node)
                        .filter(|t| t.kind() == SyntaxKind::Ident)
                        .skip(parts)
                        .map(|t| {
                            (t.text() != "_").then(|| Ident {
                                pos: self.pos_at(&t),
                                id: self.id(),
                                name: t.text().to_owned(),
                            })
                        })
                        .collect(),
                }
            }
            _ => return None,
        })
    }

    /// A call, a receiver call, an index, a field, or a selector: the postfix forms, which
    /// have an operand first.
    fn postfix(&self, node: &SyntaxNode, pos: Pos) -> Option<Expr> {
        #[allow(clippy::enum_glob_use)]
        use SyntaxKind::*;
        let operand = || Some(Box::new(self.expr(&node.children().find(is_expr)?)?));
        match node.kind() {
            CallExpr => Some(Expr::Call {
                pos,
                id: self.id(),
                callee: operand()?,
                args: self.args(node)?,
            }),
            MethodExpr => Some(Expr::Method {
                pos,
                id: self.id(),
                recv: operand()?,
                callee: self.method_callee(node)?,
                args: self.args(node)?,
            }),
            // A `:` in the brackets makes a bit range (F82).
            IndexExpr
                if node
                    .children()
                    .find(|n| n.kind() == ArgList)
                    .is_some_and(|list| has(&list, Colon)) =>
            {
                let base = operand()?;
                let mut bounds = self.args(node)?.into_iter();
                Some(Expr::Range {
                    pos,
                    base,
                    hi: Box::new(bounds.next()?),
                    lo: Box::new(bounds.next()?),
                })
            }
            IndexExpr => Some(Expr::Index {
                pos,
                base: operand()?,
                args: self.args(node)?,
            }),
            RecordExpr => Some(Expr::Record {
                pos,
                head: operand()?,
                fields: node
                    .children()
                    .filter(|n| n.kind() == RecordEntry)
                    .map(|entry| self.record_entry(&entry))
                    .collect::<Option<_>>()?,
                // The base is the expression child after the head.
                base: match node.children().filter(is_expr).nth(1) {
                    Some(base) => Some(Box::new(self.expr(&base)?)),
                    None => None,
                },
            }),
            FieldExpr => Some(Expr::Field {
                pos,
                base: operand()?,
                field: self.ident(node)?,
            }),
            SelectExpr => {
                let literal = tokens(node).find(|t| matches!(t.kind(), Dec | Hex | Bin))?;
                Some(Expr::Select {
                    pos,
                    base: operand()?,
                    lit_pos: self.pos_at(&literal),
                    index: number(literal.text()),
                })
            }
            _ => None,
        }
    }
}

pub(crate) fn is_type(node: &SyntaxNode) -> bool {
    matches!(
        node.kind(),
        SyntaxKind::NameType
            | SyntaxKind::PathType
            | SyntaxKind::IndexType
            | SyntaxKind::CallType
            | SyntaxKind::UnitType
            | SyntaxKind::TupleType
            | SyntaxKind::ArrayType
            | SyntaxKind::ParenType
            | SyntaxKind::BuiltinType
            | SyntaxKind::FnType
    )
}

fn is_expr(node: &SyntaxNode) -> bool {
    #[allow(clippy::enum_glob_use)]
    use SyntaxKind::*;
    matches!(
        node.kind(),
        Literal
            | NameExpr
            | PathExpr
            | ParenExpr
            | UnaryExpr
            | BinExpr
            | CondExpr
            | MatchExpr
            | CallExpr
            | IndexExpr
            | FieldExpr
            | MethodExpr
            | SelectExpr
            | UnitExpr
            | TupleExpr
            | ArrayExpr
            | BuiltinExpr
            | ArrayTypeExpr
            | FnTypeExpr
            | RecordExpr
            | ComprExpr
    )
}
