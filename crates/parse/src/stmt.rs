// SPDX-License-Identifier: Apache-2.0
//! The grammar of blocks and statements.
#![allow(clippy::enum_glob_use)] // The grammar names token kinds on almost every line.

use crate::parser::{Parser, Res, TypeForm};
use syntax::SyntaxKind::{self, *};

/// Whether a token starts a statement of any slice, other than an expression.
fn starts_stmt(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        LetKw
            | RegKw
            | WireKw
            | MemKw
            | TypeKw
            | InputKw
            | OutputKw
            | InstanceKw
            | ReturnKw
            | ComptimeKw
    )
}

impl<'a> Parser<'a> {
    /// A block: statements between braces. Statements recover from an error, so the block
    /// always ends at its closing brace or at the end of the input.
    pub(crate) fn block(&mut self) -> Res {
        self.node(Block, |p| {
            p.expect(LBrace, "`{`")?;
            while !p.is(RBrace) && p.cur().is_some() {
                let before = p.offset();
                let first = p.cur();
                if p.stmt().is_some() {
                    continue;
                }
                // The failed statement may have consumed nothing, so the loop must move.
                if p.offset() == before {
                    p.start(ErrorNode);
                    p.bump();
                    p.finish_node();
                    if first == Some(Semi) {
                        continue;
                    }
                }
                p.skip_stmt();
            }
            p.expect(RBrace, "`}`")
        })
    }

    /// Skips to the end of the statement: after its `;`, or before the `}` of the block.
    fn skip_stmt(&mut self) {
        self.start(ErrorNode);
        let mut braces = 0;
        while let Some(kind) = self.cur() {
            match kind {
                LBrace => braces += 1,
                RBrace if braces == 0 => break,
                RBrace => braces -= 1,
                Semi if braces == 0 => {
                    self.bump();
                    break;
                }
                _ if braces == 0 && starts_stmt(kind) => break,
                _ => {}
            }
            self.bump();
        }
        self.finish_node();
    }

    fn stmt(&mut self) -> Res {
        let kind = self.cur()?;
        match kind {
            LetKw => self.node(LetStmt, Self::let_stmt),
            RegKw => self.node(RegStmt, Self::reg_stmt),
            WireKw => self.node(WireStmt, |p| p.declaration(true)),
            InputKw => self.node(InputStmt, Self::port),
            OutputKw => self.node(OutputStmt, Self::port),
            InstanceKw => self.node(InstStmt, Self::inst_stmt),
            ReturnKw => self.node(ReturnStmt, Self::return_stmt),
            ComptimeKw => self.comptime_stmt(),
            TypeKw => self.node(AliasStmt, Self::alias_item),
            MemKw => self.node(MemStmt, Self::mem_stmt),
            LBrace => self.block(),
            Error => {
                self.bump();
                Some(())
            }
            _ => self.expr_or_assign(),
        }
    }

    /// The domain annotation `in d` after the type of a declaration, if any (slice 6b).
    fn domain_annotation(&mut self) -> Res {
        if self.eat(InKw) {
            self.expect(Ident, "a name")?;
        }
        Some(())
    }

    fn let_stmt(&mut self) -> Res {
        self.bump();
        self.eat(MutKw);
        self.expect(Ident, "a name")?;
        if self.eat(Colon) {
            self.type_expr()?;
        }
        self.expect(Eq, "`=`")?;
        self.expr()?;
        self.end_value()
    }

    fn reg_stmt(&mut self) -> Res {
        self.declaration(false)
    }

    /// `reg x: T = e;` or `wire x: T;`
    fn declaration(&mut self, wire: bool) -> Res {
        self.bump();
        self.expect(Ident, "a name")?;
        self.expect(Colon, "`:`")?;
        self.type_expr()?;
        let call = self.type_form == TypeForm::Call;
        self.domain_annotation()?;
        if wire {
            if matches!(self.cur(), Some(Eq | ColonEq)) {
                self.syntax_error(
                    "a wire has no reset value; end the declaration with `;`, and bind the wire \
                     in its own statement with `:=`",
                );
                return None;
            }
            return self.expect(Semi, "`;`");
        }
        if !call && matches!(self.cur(), Some(Semi) | None) {
            self.syntax_error(
                "a register needs `= VALUE` here, where `VALUE` is the value of the register \
                 after reset; write `= _` for a register without a reset value",
            );
            return None;
        }
        self.expect(Eq, "`=`")?;
        // `= _;` declares a register without a reset value. The `_` is then no expression.
        if self.is(Ident) && self.cur_text() == "_" && self.next() == Some(Semi) {
            self.bump();
            return self.expect(Semi, "`;`");
        }
        self.expr()?;
        self.end_value()
    }

    /// `mem x: [T; e];` The brackets belong to the statement, not to an array type.
    fn mem_stmt(&mut self) -> Res {
        self.bump();
        self.expect(Ident, "a name")?;
        self.expect(Colon, "`:`")?;
        self.expect(LBracket, "`[`")?;
        self.type_expr()?;
        self.expect(Semi, "`;`")?;
        self.expr()?;
        self.expect(RBracket, "`]`")?;
        self.domain_annotation()?;
        self.expect(Semi, "`;`")
    }

    /// `input x: T;`, `input x[k]: T;`, or `input x: T as key;`, and the same for `output`.
    fn port(&mut self) -> Res {
        let at = self.offset();
        let (name, indexed) = self.port_head()?;
        let beyond = self.port_tail(name, indexed)?;
        self.ports.push((at, indexed || beyond));
        Some(())
    }

    /// The keyword, the name, and the key of a family entry in brackets. The key is one
    /// expression, so `[]` and `[a, b]` are `S001`. The result is the name and whether the port
    /// has a key in brackets.
    fn port_head(&mut self) -> Option<(&'a str, bool)> {
        self.bump();
        let name = self.cur_text();
        self.expect(Ident, "a name")?;
        let indexed = self.eat(LBracket);
        if indexed {
            self.expr()?;
            self.expect(RBracket, "`]`")?;
        }
        Some((name, indexed))
    }

    /// The type, the domain annotation, the `as` key, and the `;` of a port declaration. An indexed
    /// port takes no `as` key (section 5.6), so its `as` is `S001`. The result tells if the port
    /// has an `as` key or an array or tuple type, which an extern module cannot have.
    fn port_tail(&mut self, name: &str, indexed: bool) -> Option<bool> {
        self.expect(Colon, "`:`")?;
        self.type_expr()?;
        let aggregate = self.type_form == TypeForm::Aggregate;
        self.domain_annotation()?;
        let keyed = self.is(AsKw);
        if keyed {
            if indexed {
                self.syntax_error(&format!(
                    "an indexed port takes no `as` key; declare a scalar port with `as \
                     PortKey(\"{name}\", true, k)`"
                ));
                return None;
            }
            self.bump();
            self.expr()?;
        }
        self.expect(Semi, "`;`")?;
        Some(aggregate || keyed)
    }

    fn inst_stmt(&mut self) -> Res {
        self.bump();
        self.expect(Ident, "a name")?;
        self.expect(Eq, "`=`")?;
        self.expect(Ident, "a module name")?;
        if self.eat(ColonColon) {
            self.path_rest()?;
        }
        self.arg_list(RParen, true)?;
        if self.is(WithKw) {
            self.domain_map()?;
        }
        self.expect(Semi, "`;`")
    }

    /// `with { c = p, }`: pairs of names with `=`, and a `,` can end the list (slice 6b).
    fn domain_map(&mut self) -> Res {
        self.node(DomainMap, |p| {
            p.bump();
            p.expect(LBrace, "`{`")?;
            loop {
                if p.eat(RBrace) {
                    return Some(());
                }
                p.expect(Ident, "a name")?;
                p.expect(Eq, "`=`")?;
                p.expect(Ident, "a name")?;
                if p.eat(RBrace) {
                    return Some(());
                }
                p.expect(Comma, "`,` or `}`")?;
            }
        })
    }

    fn return_stmt(&mut self) -> Res {
        self.bump();
        if self.eat(Semi) {
            return Some(());
        }
        self.expr()?;
        self.end_value()
    }

    /// `comptime if` or `comptime for`.
    fn comptime_stmt(&mut self) -> Res {
        match self.next() {
            Some(IfKw) => self.node(CtIfStmt, |p| {
                p.bump();
                p.bump();
                p.expect(LParen, "`(`")?;
                p.expr()?;
                p.expect(RParen, "`)`")?;
                p.block()?;
                if p.eat(ElseKw) {
                    if matches!(p.cur(), Some(IfKw | ComptimeKw)) {
                        p.syntax_error(
                            "an `else` arm is a block, and the language has no `else if`; write \
                             `else { comptime if (c) { ... } }`",
                        );
                        return None;
                    }
                    p.block()?;
                }
                Some(())
            }),
            Some(ForKw) => self.node(CtForStmt, |p| {
                p.bump();
                p.bump();
                p.expect(Ident, "a name")?;
                p.expect(InKw, "`in`")?;
                p.bound()?;
                p.expect(DotDot, "`..`")?;
                p.bound()?;
                p.block()
            }),
            _ => {
                self.syntax_error_at(self.offset_of(1), "expected `if` or `for`");
                None
            }
        }
    }

    /// An assignment, a connection, or an expression statement. A statement that starts with
    /// a name or a builtin parses its postfix form first, because it can be a place.
    fn expr_or_assign(&mut self) -> Res {
        if !self.is(Ident) && !self.is(At) {
            return self.node(ExprStmt, |p| {
                p.expr()?;
                p.end_value()
            });
        }
        let start = self.offset();
        let checkpoint = self.checkpoint();
        self.outermost(start, Self::postfix_expr)?;
        let place = self.place;
        if let Some(op @ (Eq | ColonEq)) = self.cur() {
            if !place {
                self.syntax_error("expected `;`");
                return None;
            }
            let kind = if op == ColonEq {
                ConnectStmt
            } else {
                AssignStmt
            };
            return self.node_at(checkpoint, kind, |p| {
                p.bump();
                p.expr()?;
                p.end_value()
            });
        }
        self.outermost(start, |p| p.climb(checkpoint, 0))?;
        self.node_at(checkpoint, ExprStmt, |p| p.expect(Semi, "`;`"))
    }
}
