// SPDX-License-Identifier: Apache-2.0
//! The grammar of types and expressions, with the precedence of the grammar file.
#![allow(clippy::enum_glob_use)] // The grammar names token kinds on almost every line.

use crate::ast::Builtin;
use crate::parser::{AstForm, Parser, Res, TypeForm};
use crate::tree::Checkpoint;
use syntax::SyntaxKind::{self, *};

/// The `S001` text "Minus before a width call" of design section 6.2 (F84).
const MINUS_WIDTH_TEXT: &str = "a `-` before `1.u(8)` or `1.s(8)` applies after the call, not to \
    the number; write the value, for example `255.u(8)`, or a signed value, for example \
    `(-1).s(8)`";

/// The `S001` text "Comprehension without `comptime`" of design section 6.2 (F90).
const COMPR_TEXT: &str =
    "an array comprehension starts with `comptime for`; write `[comptime for i in 0..N { e }]`";

/// The binding power of an infix operator. A higher number binds tighter.
fn binding_power(kind: SyntaxKind) -> Option<u8> {
    Some(match kind {
        PipePipe => 1,
        AmpAmp => 2,
        Pipe => 3,
        Caret => 4,
        Amp => 5,
        EqEq | BangEq | Lt | LtEq | Gt | GtEq => 6,
        HashHash => 7,
        Shl | Shr => 8,
        Plus | Minus | PlusPercent | MinusPercent => 9,
        Star | Slash | Percent | StarPercent => 10,
        _ => return None,
    })
}

const COMPARISON: u8 = 6;

/// The place of the `S001` of a pattern in a list of two or more patterns (ADR 0054): none, the
/// offset of `_`, or the offset of the first binder of a variant pattern.
#[derive(Clone, Copy)]
enum Listed {
    Plain,
    Wild(usize),
    Binder(usize),
}

impl Parser<'_> {
    /// A type expression: a name, `()`, a tuple type, an array type, or a grouped type, then
    /// any number of `[arguments]` and `(arguments)`. A call `T(args)` in a type position is a
    /// `CallType` (slice 6a).
    pub(crate) fn type_expr(&mut self) -> Res {
        let start = self.offset();
        self.outermost(start, Self::type_form)
    }

    fn type_form(&mut self) -> Res {
        let checkpoint = self.checkpoint();
        // A group `(T)` is the type `T`, so it keeps the answer of its inner type.
        let group = self.is(LParen) && !self.at_unit_or_tuple();
        let aggregate = match self.cur() {
            Some(LBracket) => true,
            Some(LParen) => self.at_unit_or_tuple() && self.next() != Some(RParen),
            _ => false,
        };
        let mut form = if aggregate {
            TypeForm::Aggregate
        } else {
            TypeForm::Other
        };
        match self.cur() {
            Some(Ident) if self.next() == Some(ColonColon) => {
                self.node(PathType, |p| {
                    p.bump();
                    p.bump();
                    p.path_rest()
                })?;
                self.height = 1;
            }
            Some(Ident) => {
                self.node(NameType, |p| {
                    p.bump();
                    Some(())
                })?;
                self.height = 1;
            }
            Some(LParen) => {
                self.paren_type()?;
                if group {
                    form = self.type_form;
                }
            }
            Some(LBracket) => self.array_type()?,
            // The result type of a function type takes the suffixes, so the chain ends here.
            Some(FnKw) => {
                let res = self.fn_chain(FnType);
                self.type_form = TypeForm::Other;
                return res;
            }
            Some(At) => self.builtin(BuiltinType)?,
            _ => {
                self.syntax_error("expected a type");
                return None;
            }
        }
        let mut height = self.height;
        loop {
            match self.cur() {
                Some(LBracket) => {
                    form = TypeForm::Other;
                    self.chain_at(checkpoint, IndexType, height, |p| {
                        p.arg_list(RBracket, false)
                    })?;
                    height = height.max(self.height) + 1;
                }
                Some(LParen) => {
                    self.chain_at(checkpoint, CallType, height, |p| p.arg_list(RParen, true))?;
                    height = height.max(self.height) + 1;
                    form = TypeForm::Call;
                }
                _ => break,
            }
        }
        self.height = height;
        self.type_form = form;
        Some(())
    }

    /// A chain of function types `fn (A) -> fn (B) -> T`, then the result type of the last. A
    /// loop opens one node for each arrow, so the recursion does not grow with the chain. The
    /// height of a function type is 1 plus the largest height of its parameter types and its
    /// result type: a `mut` mark adds none. `outer` is the kind of the first node.
    fn fn_chain(&mut self, outer: SyntaxKind) -> Res {
        let mut params = Vec::new();
        let mut opened = 0;
        let mut kind = outer;
        let res = loop {
            self.start(kind);
            opened += 1;
            let Some(height) = self.fn_head() else {
                break None;
            };
            params.push(height);
            if !self.is(FnKw) {
                break self.type_expr();
            }
            kind = FnType;
        };
        for _ in 0..opened {
            self.finish_node();
        }
        res?;
        for height in params.into_iter().rev() {
            self.height = height.max(self.height) + 1;
        }
        Some(())
    }

    /// `fn (P, mut Q,) ->`. The value is the largest height of the parameter types. A
    /// `comptime` mark is `S001` at the mark.
    fn fn_head(&mut self) -> Option<usize> {
        self.bump();
        self.expect(LParen, "`(`")?;
        let mut height = 0;
        while !self.is(RParen) {
            self.node(FnTypeParam, |p| {
                if p.is(ComptimeKw) {
                    p.syntax_error("a parameter of a function type has no `comptime` mark");
                    return None;
                }
                p.eat(MutKw);
                p.type_expr()?;
                height = height.max(p.height);
                Some(())
            })?;
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(RParen, "`,` or `)`")?;
        self.expect(Arrow, "`->`")?;
        Some(height)
    }

    /// `()`, a tuple type, or a grouped type. A group makes no node of the AST, so it adds
    /// nothing to the height.
    fn paren_type(&mut self) -> Res {
        if self.at_unit_or_tuple() {
            if self.next() == Some(RParen) {
                self.height = 1;
                return self.node(UnitType, |p| {
                    p.bump();
                    p.bump();
                    Some(())
                });
            }
            return self.node(TupleType, |p| {
                p.bump();
                let mut height = 0;
                loop {
                    p.type_expr()?;
                    height = height.max(p.height);
                    if !p.eat(Comma) || p.is(RParen) {
                        break;
                    }
                }
                p.expect(RParen, "`,` or `)`")?;
                p.height = height + 1;
                Some(())
            });
        }
        self.node(ParenType, |p| {
            p.bump();
            p.type_expr()?;
            p.expect(RParen, "`)`")
        })
    }

    /// `[T; N]`
    fn array_type(&mut self) -> Res {
        self.node(ArrayType, Self::array_type_parts)
    }

    /// The tokens and children of `[T; N]`, in a type and in an expression.
    fn array_type_parts(&mut self) -> Res {
        self.bump();
        self.type_expr()?;
        let elem = self.height;
        self.expect(Semi, "`;`")?;
        self.expr()?;
        self.expect(RBracket, "`]`")?;
        self.height = elem.max(self.height) + 1;
        Some(())
    }

    /// An expression: a conditional, a `match`, or the operators by precedence. A `match` is at
    /// the level of the conditional.
    pub(crate) fn expr(&mut self) -> Res {
        let start = self.offset();
        let conditional = match self.cur() {
            Some(MatchKw) => Some("match"),
            Some(IfKw) => Some("if"),
            _ => None,
        };
        let records = std::mem::replace(&mut self.records, true);
        let res = self.expr_form(start);
        self.records = records;
        // An inner expression ends before this one, so the mark is that of the whole value.
        self.conditional = conditional;
        res
    }

    fn expr_form(&mut self, start: usize) -> Res {
        self.outermost(start, |p| {
            if p.is(MatchKw) {
                let res = p.match_form();
                p.ast = AstForm::default();
                res
            } else if p.is(IfKw) {
                let res = p.cond_form();
                p.ast = AstForm::default();
                res
            } else {
                p.binary(0)
            }
        })
    }

    /// A bound of a `comptime for` or of an array comprehension (F85, F90, Lean `boundNode`):
    /// an `if` or a `match` as an expression, else the operators by precedence with no record
    /// literal outside a pair of brackets. Thus the `{` after the second bound opens the body.
    pub(crate) fn bound(&mut self) -> Res {
        if matches!(self.cur(), Some(IfKw | MatchKw)) {
            return self.expr();
        }
        let start = self.offset();
        let records = std::mem::replace(&mut self.records, false);
        let res = self.outermost(start, |p| p.binary(0));
        self.records = records;
        res
    }

    /// `match (x) { p => e, }`. A `,` can end the arms. The height is 1 plus the largest height
    /// of the scrutinee and the arm expressions: a pattern adds none.
    fn match_form(&mut self) -> Res {
        self.node(MatchExpr, |p| {
            p.bump();
            p.expect(LParen, "`(`")?;
            p.expr()?;
            let mut height = p.height;
            p.expect(RParen, "`)`")?;
            p.expect(LBrace, "`{`")?;
            while !p.eat(RBrace) {
                p.node(MatchArm, |p| {
                    p.patterns()?;
                    p.expr()
                })?;
                height = height.max(p.height);
                if p.eat(RBrace) {
                    break;
                }
                p.expect(Comma, "`,` or `}`")?;
            }
            p.height = height + 1;
            Some(())
        })
    }

    /// `S001` with the pattern text at the current token.
    fn bad_pattern(&mut self) -> Res {
        self.syntax_error(
            "expected a pattern: an integer, `true`, `false`, `E::V(..)`, or `_`; compare with \
             a constant in an `if`",
        );
        None
    }

    /// The patterns of an arm with a `|` between two, then its `=>`, in a loop (ADR 0054, Lean
    /// `patterns`). A `|` and the `=>` are in the arm, not in a pattern. Another token after a
    /// pattern is `S001` with the pattern text. The checks of the list run at its `=>`, so a
    /// syntax error inside the list comes first. In a list of two or more patterns, the first
    /// `_` or binder in source order is `S001` with its own text (Lean `listError`).
    fn patterns(&mut self) -> Res {
        let mut first = Listed::Plain;
        let mut count = 0usize;
        loop {
            let found = self.pattern()?;
            count += 1;
            if matches!(first, Listed::Plain) {
                first = found;
            }
            if self.eat(Pipe) {
                continue;
            }
            if self.eat(FatArrow) {
                break;
            }
            return self.bad_pattern();
        }
        match first {
            Listed::Wild(offset) if count >= 2 => {
                self.syntax_error_at(
                    offset,
                    "the pattern `_` matches each other value, so it stands alone in its arm; \
                     remove `_` or the other patterns of the arm",
                );
                None
            }
            Listed::Binder(offset) if count >= 2 => {
                self.syntax_error_at(
                    offset,
                    "a pattern of a list binds no name; write `_` for each payload value, or \
                     give the variant its own arm",
                );
                None
            }
            _ => Some(()),
        }
    }

    /// A pattern, and the place of its `S001` in a list of two or more patterns.
    fn pattern(&mut self) -> Option<Listed> {
        let mut found = Listed::Plain;
        self.node(Pattern, |p| match p.cur() {
            Some(Dec | Hex | Bin | TrueKw | FalseKw) => {
                p.bump();
                Some(())
            }
            Some(Minus) => {
                p.bump();
                if !matches!(p.cur(), Some(Dec | Hex | Bin)) {
                    return p.bad_pattern();
                }
                p.bump();
                Some(())
            }
            Some(Ident) if p.cur_text() == "_" => {
                found = Listed::Wild(p.offset());
                p.bump();
                Some(())
            }
            Some(Ident) => {
                found = p.variant_pattern()?;
                Some(())
            }
            _ => p.bad_pattern(),
        })?;
        Some(found)
    }

    /// `E::V` or `a::E::V` and its binders: a name or `_` for each payload value. A part after
    /// a `::` that is `_` is `S001`, and a third `::` is `S004`, as in an expression. The result
    /// holds the offset of the first binder that is a name.
    fn variant_pattern(&mut self) -> Option<Listed> {
        self.bump();
        if !self.eat(ColonColon) {
            self.bad_pattern()?;
        }
        self.variant_part()?;
        if self.eat(ColonColon) {
            self.variant_part()?;
            if self.is(ColonColon) {
                self.four_parts(self.offset());
                return None;
            }
        }
        let mut found = Listed::Plain;
        if !self.eat(LParen) {
            return Some(found);
        }
        loop {
            if self.eat(RParen) {
                return Some(found);
            }
            if self.is(Ident) && self.cur_text() != "_" && matches!(found, Listed::Plain) {
                found = Listed::Binder(self.offset());
            }
            if !self.eat(Ident) {
                self.bad_pattern()?;
            }
            if self.eat(RParen) {
                return Some(found);
            }
            if !self.eat(Comma) {
                self.bad_pattern()?;
            }
        }
    }

    /// `if (c) { a } else { b }`, and a chain `else if` of ADR 0053 (F88, Lean `ifChain`). The
    /// links are read in a loop. Each link opens a `CondExpr` node that holds the links after
    /// it, so the tree has the nesting of the AST. A link whose chain is already higher than
    /// the depth opens no node: the input has a height error, and the tokens of the rest of the
    /// chain stay in the last node.
    fn cond_form(&mut self) -> Res {
        // The largest height of the condition and the first arm of each link, in source order.
        let mut links: Vec<usize> = Vec::new();
        let mut open = 0;
        let res = loop {
            if links.len() < self.depth {
                self.start(CondExpr);
                open += 1;
            }
            match self.cond_link() {
                Some(height) => links.push(height),
                None => break None,
            }
            if !self.is(IfKw) {
                break self.else_block();
            }
        };
        for _ in 0..open {
            self.finish_node();
        }
        res?;
        // The node of each link is 1 higher than its parts, from the last link back.
        self.height = links
            .iter()
            .rev()
            .fold(self.height, |inner, &link| inner.max(link) + 1);
        Some(())
    }

    /// One link of an `if` chain, from its `if` up to its `else`. The result is the largest
    /// height of its condition and its first arm.
    fn cond_link(&mut self) -> Option<usize> {
        self.bump();
        self.expect(LParen, "`(`")?;
        self.expr()?;
        let cond = self.height;
        self.expect(RParen, "`)`")?;
        self.expect(LBrace, "`{`")?;
        self.expr()?;
        let height = cond.max(self.height);
        self.expect(RBrace, "`}`")?;
        self.expect(ElseKw, "`else`")?;
        Some(height)
    }

    /// The last arm `{ n }` of an `if` chain. Its height stays in `self.height`.
    fn else_block(&mut self) -> Res {
        self.expect(LBrace, "`{` or `if`")?;
        self.expr()?;
        self.expect(RBrace, "`}`")
    }

    /// The `;` after the value of a statement. An infix operator after an `if` expression or a
    /// `match` expression gets the `S001` text "Operator after a conditional" (design section
    /// 6.2).
    pub(crate) fn end_value(&mut self) -> Res {
        if self.eat(Semi) {
            return Some(());
        }
        match self.conditional {
            Some(w) if self.cur().and_then(binding_power).is_some() => {
                self.syntax_error(&format!(
                    "the `{w}` expression ends at its `}}`, and an operator cannot follow it; \
                     put the whole `{w}` expression in parentheses to use it as an operand"
                ));
            }
            _ => self.syntax_error("expected `;`"),
        }
        None
    }

    /// Operators of at least `min` binding power. All are left-associative, except the
    /// comparisons, which do not chain.
    fn binary(&mut self, min: u8) -> Res {
        let checkpoint = self.checkpoint();
        self.unary()?;
        self.climb(checkpoint, min)
    }

    /// The operators of at least `min` binding power after an operand that is already parsed.
    /// The operand starts at the checkpoint.
    pub(crate) fn climb(&mut self, checkpoint: Checkpoint, min: u8) -> Res {
        let mut height = self.height;
        while let Some(power) = self.cur().and_then(binding_power).filter(|&b| b >= min) {
            self.chain_at(checkpoint, BinExpr, height, |p| {
                p.bump();
                p.binary(power + 1)
            })?;
            self.ast = AstForm::default();
            height = height.max(self.height) + 1;
            if power == COMPARISON && self.cur().and_then(binding_power) == Some(COMPARISON) {
                self.syntax_error("a comparison does not chain; use parentheses");
                return None;
            }
        }
        self.height = height;
        Some(())
    }

    /// Whether the tokens after the current one are a number, `.`, a name or a path of two or
    /// three parts whose last part is `u` or `s`, and `(` (design section 1, F84). Lean
    /// `widthAt`.
    fn width_ahead(&self) -> bool {
        let kind = |n: usize| self.token_at(n).map(|t| t.0);
        let call = |n: usize| {
            self.token_at(n)
                .is_some_and(|t| t.0 == Ident && matches!(t.1, "u" | "s"))
                && kind(n + 1) == Some(LParen)
        };
        matches!(kind(1), Some(Dec | Hex | Bin))
            && kind(2) == Some(Dot)
            && kind(3) == Some(Ident)
            && (call(3)
                || kind(4) == Some(ColonColon)
                    && kind(5) == Some(Ident)
                    && (call(5) || kind(6) == Some(ColonColon) && call(7)))
    }

    /// A chain of unary operators. The loop opens one node for each operator, so the
    /// recursion does not grow with the length of the chain. A `-` directly before a number
    /// literal whose postfix is a call of `u` or `s` is `S001` at the `-` (F84).
    fn unary(&mut self) -> Res {
        let mut ops = 0;
        while matches!(self.cur(), Some(Bang | Tilde | Minus)) {
            if self.is(Minus) && self.width_ahead() {
                self.syntax_error(MINUS_WIDTH_TEXT);
            }
            self.start(UnaryExpr);
            self.bump();
            ops += 1;
        }
        let res = if self.is(FnKw) {
            // A function type is a unary operand: its result type takes the suffixes.
            self.place = false;
            let res = self.fn_chain(FnTypeExpr);
            self.ast = AstForm::default();
            res
        } else {
            self.postfix_expr()
        };
        if ops > 0 {
            self.ast = AstForm::default();
        }
        for _ in 0..ops {
            self.finish_node();
        }
        res?;
        self.height += ops;
        Some(())
    }

    /// A primary expression with its calls, indexes, field selections, and selectors `.N`.
    pub(crate) fn postfix_expr(&mut self) -> Res {
        let checkpoint = self.checkpoint();
        let at_builtin = self.is(At);
        let mut place = self.is(Ident) && self.next() != Some(ColonColon);
        self.primary()?;
        if at_builtin {
            place = self.ast.place;
        }
        let mut ast_place = self.ast.place;
        // A head of a record literal: a name, a path, or an index of a head (F85). A group has
        // the head of its expression, as the AST holds no group.
        let mut head = self.ast.head;
        let mut height = self.height;
        loop {
            let suffix = self.cur();
            match suffix {
                Some(LParen) => {
                    place = false;
                    ast_place = false;
                    self.chain_at(checkpoint, CallExpr, height, |p| p.arg_list(RParen, true))?;
                }
                Some(LBracket) => {
                    let mut range = false;
                    self.chain_at(checkpoint, IndexExpr, height, |p| {
                        range = p.index_args()?;
                        Some(())
                    })?;
                    head = head && !range;
                }
                Some(LBrace) if self.records && head => {
                    place = false;
                    ast_place = false;
                    self.chain_at(checkpoint, RecordExpr, height, Self::record_body)?;
                }
                Some(Dot) if matches!(self.next(), Some(Dec | Hex | Bin)) => {
                    self.chain_at(checkpoint, SelectExpr, height, |p| {
                        p.bump();
                        p.bump();
                        Some(())
                    })?;
                    self.height = 0;
                }
                // A path after the dot names the function of a receiver call (ADR 0046). The
                // `(` of the arguments must follow the path.
                Some(Dot)
                    if self.next() == Some(Ident) && self.after_next() == Some(ColonColon) =>
                {
                    place = false;
                    ast_place = false;
                    self.chain_at(checkpoint, MethodExpr, height, |p| {
                        p.bump();
                        p.bump();
                        p.bump();
                        p.path_rest()?;
                        p.arg_list(RParen, true)
                    })?;
                }
                Some(Dot) if self.next() == Some(Ident) && self.after_next() == Some(LParen) => {
                    place = false;
                    ast_place = false;
                    self.chain_at(checkpoint, MethodExpr, height, |p| {
                        p.bump();
                        p.bump();
                        p.arg_list(RParen, true)
                    })?;
                }
                Some(Dot) => {
                    self.chain_at(checkpoint, FieldExpr, height, |p| {
                        p.bump();
                        if !p.eat(Ident) {
                            p.syntax_error("expected a field name");
                            return None;
                        }
                        Some(())
                    })?;
                    self.height = 0;
                }
                _ => break,
            }
            if suffix != Some(LBracket) {
                head = false;
            }
            height = height.max(self.height) + 1;
        }
        self.height = height;
        self.place = place;
        self.ast = AstForm {
            place: ast_place,
            head,
        };
        Some(())
    }

    /// The inside of the `[` of a postfix form, up to its `]` (F82, Lean `bracket`): the
    /// arguments of an index, or the bounds `hi:lo` of a bit range. Only a `:` after the first
    /// expression starts a range. A range has exactly two bounds, so a `,` after `lo` is
    /// `S001` with the text of an index. The result tells whether the form is a bit range.
    fn index_args(&mut self) -> Option<bool> {
        let mut range = false;
        self.node(ArgList, |p| {
            p.expect(LBracket, "`[`")?;
            p.expr()?;
            let mut height = p.height;
            range = p.eat(Colon);
            if range {
                p.expr()?;
                height = height.max(p.height);
            } else {
                while p.eat(Comma) && !p.is(RBracket) {
                    p.expr()?;
                    height = height.max(p.height);
                }
            }
            p.expect(RBracket, "`,` or `]`")?;
            p.height = height;
            Some(())
        })?;
        Some(range)
    }

    /// The entries of a record literal in its braces (F85, Lean `entries`): `f: e`, or a name `f`
    /// for `f: f`, with a `,` between two and an optional `,` at the end. Another entry is `S001`
    /// "Entry of a record literal". The base `..b` comes in place of an entry, and a `}` must
    /// follow it. Its expression is the second expression child of the node, after the head.
    fn record_body(&mut self) -> Res {
        self.expect(LBrace, "`{`")?;
        let mut height = 0;
        while !self.eat(RBrace) {
            if self.eat(DotDot) {
                self.expr()?;
                height = height.max(self.height);
                self.expect(RBrace, "`}`")?;
                break;
            }
            if !self.is(Ident) {
                return self.bad_entry();
            }
            self.node(RecordEntry, |p| {
                p.bump();
                if p.eat(Colon) {
                    p.expr()
                } else if matches!(p.cur(), Some(Comma | RBrace)) {
                    p.height = 1;
                    Some(())
                } else {
                    p.bad_entry()
                }
            })?;
            height = height.max(self.height);
            if self.eat(RBrace) {
                break;
            }
            self.expect(Comma, "`,` or `}`")?;
        }
        self.height = height;
        Some(())
    }

    /// `S001` "Entry of a record literal" at the current token (design section 6.2).
    fn bad_entry(&mut self) -> Res {
        self.syntax_error(
            "an entry of a record literal is `f: e`, or a name `f` for `f: f`; write the name of \
             the field before its value",
        );
        None
    }

    /// The arguments between a pair of delimiters, with an optional trailing comma. The
    /// opening delimiter is the one that pairs with `close`.
    pub(crate) fn arg_list(&mut self, close: SyntaxKind, may_be_empty: bool) -> Res {
        self.arg_list_with(close, may_be_empty, |_, _| {})
    }

    /// Like `arg_list`, and `each` sees the start offset of each argument after its parse.
    fn arg_list_with(
        &mut self,
        close: SyntaxKind,
        may_be_empty: bool,
        mut each: impl FnMut(&Self, usize),
    ) -> Res {
        let (open, what, next) = if close == RParen {
            (LParen, "`(`", "`,` or `)`")
        } else {
            (LBracket, "`[`", "`,` or `]`")
        };
        self.node(ArgList, |p| {
            p.expect(open, what)?;
            let mut height = 0;
            if !(may_be_empty && p.is(close)) {
                loop {
                    let start = p.offset();
                    p.expr()?;
                    each(p, start);
                    height = height.max(p.height);
                    if !p.eat(Comma) || p.is(close) {
                        break;
                    }
                }
            }
            p.expect(close, next)?;
            p.height = height;
            Some(())
        })
    }

    /// A primary expression. It sets `ast`: a name is a place and a head, a path is a head, a
    /// group has the form of its expression, and a builtin sets its own.
    fn primary(&mut self) -> Res {
        let name = self.is(Ident) && self.next() != Some(ColonColon);
        let path = self.is(Ident) && self.next() == Some(ColonColon);
        let keeps = self.is(At) || (self.is(LParen) && !self.at_unit_or_tuple());
        self.ast = AstForm::default();
        self.primary_form()?;
        if name || path {
            self.ast = AstForm {
                place: name,
                head: true,
            };
        } else if !keeps {
            self.ast = AstForm::default();
        }
        Some(())
    }

    /// A part after a `::` of a variant pattern: a name that is not `_`.
    fn variant_part(&mut self) -> Res {
        if self.is(Ident) && self.cur_text() == "_" {
            self.syntax_error(
                "a variant pattern names a variant, not `_`; write `_` alone to match each \
                 other value",
            );
            return None;
        }
        if !self.eat(Ident) {
            return self.bad_pattern();
        }
        Some(())
    }

    fn primary_form(&mut self) -> Res {
        match self.cur() {
            Some(Dec | Hex | Bin | Str | TrueKw | FalseKw) => {
                self.node(Literal, |p| {
                    p.bump();
                    Some(())
                })?;
            }
            Some(Ident) if self.next() == Some(ColonColon) => {
                self.node(PathExpr, |p| {
                    p.bump();
                    p.bump();
                    p.path_rest()
                })?;
            }
            Some(Ident) => {
                self.node(NameExpr, |p| {
                    p.bump();
                    Some(())
                })?;
            }
            Some(LParen) => return self.paren(),
            Some(LBracket) => return self.array(),
            Some(At) => return self.builtin(BuiltinExpr),
            _ => {
                self.syntax_error("expected an expression");
                return None;
            }
        }
        self.height = 1;
        Some(())
    }

    /// `@` where no builtin node can stand: a name after `@` that is no builtin is `S001` "Not a
    /// builtin" at that name, and any other token is `S001` too.
    fn not_builtin(&mut self) -> Res {
        let name = self.next_text();
        if self.next() == Some(Ident) {
            self.syntax_error_at(
                self.offset_of(1),
                &format!(
                    "`@{}` is not a builtin; use `@TypeOf`, `@typeInfo`, `@Struct`, `@field`, or \
                     `@ports`",
                    str_text(name)
                ),
            );
        } else {
            self.syntax_error_at(self.offset_of(1), "expected a builtin name");
        }
        None
    }

    /// `@TypeOf(x)`, `@typeInfo(T)`, `@Struct(fs)`, `@field(x, k)`, or `@ports(h)`, a primary, and
    /// a builtin in a type position. The node has the `kind`. It reads all operands, then checks
    /// their number at the name, then the form of the operand of `@TypeOf` and of `@ports` at its
    /// first token. Thus a syntax error in an operand comes first. The operand of `@typeInfo` and
    /// of `@Struct` is any expression.
    fn builtin(&mut self, kind: SyntaxKind) -> Res {
        let known = (self.next() == Some(Ident))
            .then(|| Builtin::of_name(self.next_text()))
            .flatten();
        let Some(builtin) = known else {
            return self.not_builtin();
        };
        let name_offset = self.offset_of(1);
        let mut operands = Vec::new();
        self.node(kind, |p| {
            p.bump();
            p.bump();
            p.arg_list_with(RParen, true, |p, start| operands.push((start, p.ast.place)))
        })?;
        if operands.len() != builtin.arity() {
            self.syntax_error_at(
                name_offset,
                &format!(
                    "`{}` takes {} argument(s), but it has {}; write `{}`",
                    builtin.at_name(),
                    builtin.arity(),
                    operands.len(),
                    builtin.form()
                ),
            );
            return None;
        }
        if builtin.queries()
            && let Some(&(start, false)) = operands.first()
        {
            self.syntax_error_at(
                start,
                &format!(
                    "`{}` takes a name or a selection of a name; bind the value with `let` and \
                     pass the name",
                    builtin.at_name()
                ),
            );
            return None;
        }
        self.height += 1;
        // The `@field` of a place is a place, so it can be a target.
        self.ast = AstForm {
            place: builtin == Builtin::Field && operands.first().is_some_and(|o| o.1),
            head: false,
        };
        Some(())
    }

    /// A parenthesized expression, `()`, or a tuple. Parentheses make no node of the AST, so a
    /// group adds nothing to the height.
    fn paren(&mut self) -> Res {
        if !self.at_unit_or_tuple() {
            return self.node(ParenExpr, |p| {
                p.bump();
                p.expr()?;
                p.expect(RParen, "`)`")
            });
        }
        if self.next() == Some(RParen) {
            self.height = 1;
            return self.node(UnitExpr, |p| {
                p.bump();
                p.bump();
                Some(())
            });
        }
        self.node(TupleExpr, |p| p.arg_list(RParen, true))?;
        self.height += 1;
        Some(())
    }

    /// An array value, an array comprehension, or an array type `[T; N]`. The token after the
    /// `[` decides first (F90): `comptime` starts a comprehension, and `for` is `S001`. Then the
    /// `;` in the bracket decides, and the parser never reads a token again: the element of
    /// `[T; N]` is a type.
    fn array(&mut self) -> Res {
        match self.next() {
            Some(ComptimeKw) => return self.comprehension(),
            Some(ForKw) => {
                self.syntax_error_at(self.offset_of(1), COMPR_TEXT);
                return None;
            }
            _ => {}
        }
        if self.at_array_type() {
            return self.array_type_expr();
        }
        self.node(ArrayExpr, |p| p.arg_list(RBracket, true))?;
        self.height += 1;
        Some(())
    }

    /// `[comptime for i in lo..hi { e }]` (ADR 0055, Lean `comprehension`). The bounds read as
    /// the bounds of a `comptime for` header, and the body is one expression in braces. The
    /// height is 1 plus the largest height of the bounds and the body.
    fn comprehension(&mut self) -> Res {
        self.node(ComprExpr, |p| {
            p.bump();
            p.bump();
            p.expect(ForKw, "`for`")?;
            p.expect(Ident, "a name")?;
            p.expect(InKw, "`in`")?;
            p.bound()?;
            let mut height = p.height;
            p.expect(DotDot, "`..`")?;
            p.bound()?;
            height = height.max(p.height);
            p.expect(LBrace, "`{`")?;
            p.expr()?;
            height = height.max(p.height);
            p.expect(RBrace, "`}`")?;
            p.expect(RBracket, "`]`")?;
            p.height = height + 1;
            Some(())
        })
    }

    /// `[T; N]` in an expression.
    fn array_type_expr(&mut self) -> Res {
        self.node(ArrayTypeExpr, Self::array_type_parts)
    }
}

/// A string in a message: at most 64 characters, then a note of the full length.
fn str_text(m: &str) -> String {
    match m.char_indices().nth(64) {
        None => m.to_owned(),
        Some((cut, _)) => format!("{}... ({} characters)", &m[..cut], m.chars().count()),
    }
}
