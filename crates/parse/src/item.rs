// SPDX-License-Identifier: Apache-2.0
//! The grammar of items: imports, `pub`, constants, functions, modules, structs, enums, and
//! type aliases.
#![allow(clippy::enum_glob_use)] // The grammar names token kinds on almost every line.

use crate::parser::{Parser, Res};
use syntax::SyntaxKind::{self, *};

/// The `S001` text "Range without a word type" of design section 6.2 (ADR 0057).
fn range_field_text(f: &str, s: &str) -> String {
    format!(
        "the field `{f}` states its bits, but the struct `{s}` has no word type; write \
         `struct {s}: UInt[W]`"
    )
}

/// The `S001` text "Layout field without a range" of design section 6.2 (ADR 0057), with the
/// text `t` of the word type.
pub(crate) fn layout_field_text(s: &str, t: &str, f: &str) -> String {
    format!(
        "the struct `{s}` has the word type `{t}`, so each field states its bits: write \
         `{f}[hi:lo]: T` or `_[hi:lo]`"
    )
}

/// Whether a token starts an item of any slice.
fn starts_item(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        ConstKw
            | FnKw
            | ModuleKw
            | ComptimeKw
            | ImportKw
            | PubKw
            | TypeKw
            | StructKw
            | ExternKw
            | EnumKw
    )
}

impl Parser<'_> {
    pub(crate) fn source(&mut self) {
        while let Some(kind) = self.cur() {
            let before = self.offset();
            self.item(kind);
            // A parse function that fails at once consumes nothing.
            if self.offset() == before {
                self.start(ErrorNode);
                self.bump();
                self.skip_item(false);
                self.finish_node();
            }
        }
    }

    /// An item: an import, `pub` and an item that can follow it, or such an item.
    fn item(&mut self, kind: SyntaxKind) {
        let constant = kind == ConstKw || (kind == PubKw && self.next() == Some(ConstKw));
        let res = match kind {
            ImportKw => self.node(ImportItem, Self::import_item),
            PubKw => self.node(PubItem, Self::pub_item),
            _ => self.decl_item(kind),
        };
        if res.is_none() {
            self.start(ErrorNode);
            self.skip_item(constant);
            self.finish_node();
        }
    }

    /// `pub` and an item. `pub` before an import or a second `pub` is `S001` at that keyword.
    fn pub_item(&mut self) -> Res {
        self.bump();
        match self.cur() {
            Some(kind) if kind != ImportKw && kind != PubKw => self.decl_item(kind),
            _ => {
                self.syntax_error("expected an item");
                None
            }
        }
    }

    /// An import: `import`, a path, `as`, the import alias, and `;`. A path of more than one
    /// part is `S004` "Import path" at its first `::`. Its text names the alias, so the parser
    /// reads the alias first, and a syntax error before the alias wins (design section 6.2).
    fn import_item(&mut self) -> Res {
        self.bump();
        let dep = self.cur_text();
        self.expect(Ident, "a name")?;
        let mut first = None;
        while self.is(ColonColon) {
            first.get_or_insert(self.offset());
            self.bump();
            self.expect(Ident, "a name")?;
        }
        self.expect(AsKw, "`as`")?;
        let alias = self.cur_text();
        self.expect(Ident, "a name")?;
        if let Some(at) = first {
            self.import_path(at, dep, alias);
            return None;
        }
        self.expect(Semi, "`;`")
    }

    /// An item that can follow `pub`: each item but an import.
    fn decl_item(&mut self, kind: SyntaxKind) -> Res {
        match kind {
            ConstKw => self.node(ConstItem, Self::const_item),
            FnKw => self.node(FnItem, Self::fn_item),
            ComptimeKw if self.next() == Some(FnKw) => self.node(FnItem, Self::fn_item),
            ComptimeKw => {
                self.syntax_error_at(self.offset_of(1), "expected `fn`");
                None
            }
            ModuleKw => self.node(ModuleItem, Self::module_item),
            StructKw => self.node(StructItem, Self::struct_item),
            TypeKw => self.node(AliasItem, Self::alias_item),
            ExternKw => self.node(ExternItem, Self::extern_item),
            EnumKw => self.node(EnumItem, Self::enum_item),
            _ => {
                self.syntax_error("expected an item");
                None
            }
        }
    }

    /// Skips to the end of the item: after its `;` or its closing brace, or before the
    /// next item. A `const` item ends only at its `;`, because a `}` in its value closes a record
    /// literal (F85).
    fn skip_item(&mut self, constant: bool) {
        let mut braces = 0;
        while let Some(kind) = self.cur() {
            match kind {
                LBrace => braces += 1,
                RBrace if braces > 0 => {
                    braces -= 1;
                    self.bump();
                    if braces == 0 && !constant {
                        return;
                    }
                    continue;
                }
                Semi if braces == 0 => {
                    self.bump();
                    return;
                }
                _ if braces == 0 && starts_item(kind) => return,
                _ => {}
            }
            self.bump();
        }
    }

    fn const_item(&mut self) -> Res {
        self.bump();
        self.expect(Ident, "a name")?;
        self.expect(Colon, "`:`")?;
        self.type_expr()?;
        self.expect(Eq, "`=`")?;
        self.expr()?;
        self.expect(Semi, "`;`")
    }

    fn fn_item(&mut self) -> Res {
        self.eat(ComptimeKw);
        self.bump();
        self.expect(Ident, "a name")?;
        self.param_list(false)?;
        self.expect(Arrow, "`->`")?;
        self.type_expr()?;
        self.block()
    }

    fn module_item(&mut self) -> Res {
        self.bump();
        self.expect(Ident, "a name")?;
        self.param_list(true)?;
        if self.is(DomainsKw) {
            self.domains_clause()?;
        }
        if self.is(ConformsKw) {
            self.attachment()?;
        }
        self.block()
    }

    /// `conforms c(x) using p(y)`, as Lean `Parse.attachment` (slice 6a, design section 5.6).
    fn attachment(&mut self) -> Res {
        self.node(Attachment, |p| {
            p.bump();
            p.application()?;
            p.expect(UsingKw, "`using`")?;
            p.application()
        })
    }

    /// A contract or a proof: a path of one to three parts, as the module of an `instance`, then
    /// its arguments in parentheses.
    fn application(&mut self) -> Res {
        self.node(Application, |p| {
            p.expect(Ident, "a name")?;
            if p.eat(ColonColon) {
                p.path_rest()?;
            }
            p.arg_list(RParen, true)
        })
    }

    /// `extern module M() domains(d) = "key" { ... }`. A token other than `module` after `extern`
    /// is `S001` "Extern without module" at that token, also `fn` (F66). A token other than `)`
    /// after the `(` is `S004` "Extern with parameters" at the `(`. The parser reads an attachment
    /// after the `domains` clause, then gives `S004` "Contract on an extern" at its `conforms`
    /// (F60). After the body, the first port
    /// with an index, an `as` key, an array type, or a tuple type is `S004` "Extern port form"
    /// (section 5.6). The parser reads the ports first, so a syntax error or a lexical error in
    /// the body comes before it.
    fn extern_item(&mut self) -> Res {
        self.bump();
        if !self.is(ModuleKw) {
            self.extern_without_module();
            return None;
        }
        self.expect(ModuleKw, "`module`")?;
        self.expect(Ident, "a name")?;
        let open = self.offset();
        self.expect(LParen, "`(`")?;
        if !self.eat(RParen) {
            self.extern_parameters(open);
            return None;
        }
        if self.is(DomainsKw) {
            self.domains_clause()?;
        }
        if self.is(ConformsKw) {
            let at = self.offset();
            self.attachment()?;
            self.contract_on_extern(at);
            return None;
        }
        self.expect(Eq, "`=`")?;
        self.expect(Str, "a string")?;
        let first = self.ports.len();
        let errors = self.errors.len();
        let mark = self.mark();
        self.block()?;
        // The block recovers from an error in a statement, so the error count and the error
        // tokens tell that the body has a syntax error or a lexical error. Lean stops at the
        // first of them, so it comes before a port form.
        if self.errors.len() != errors || self.lexical_error_since(mark) {
            return None;
        }
        let bad = self
            .ports
            .get(first..)
            .and_then(|ports| ports.iter().find(|port| port.1));
        if let Some(&(offset, _)) = bad {
            self.extern_port_form(offset);
            return None;
        }
        Some(())
    }

    /// `struct P(comptime n: Nat) { a: T, }`. Without parentheses and with `()`, a struct has
    /// no parameters. A word type after `:` makes it a layout record (ADR 0057), as Lean
    /// `structItem` reads it.
    fn struct_item(&mut self) -> Res {
        self.bump();
        let name = self.cur_text();
        self.expect(Ident, "a name")?;
        if self.is(LParen) {
            self.param_list(true)?;
        }
        let word = if self.eat(Colon) {
            let start = self.offset();
            self.type_expr()?;
            Some(start)
        } else {
            None
        };
        self.expect(LBrace, "`{`")?;
        while !self.is(RBrace) {
            self.node(StructField, |p| p.member(name, word))?;
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(RBrace, "`,` or `}`")
    }

    /// A member of the struct `s`, as Lean `member`. With the word type at `word`, each member
    /// states its bits: a field `f[hi:lo]: T`, or reserved bits `_[hi:lo]`. Without it, no
    /// member states bits. A member that breaks this rule is `S001` at its name.
    fn member(&mut self, s: &str, word: Option<usize>) -> Res {
        let at = self.offset();
        let f = self.cur_text();
        self.expect(Ident, "a name")?;
        let ranged = self.is(LBracket);
        match word {
            None if ranged => {
                self.syntax_error_at(at, &range_field_text(f, s));
                None
            }
            None => {
                self.expect(Colon, "`:`")?;
                self.type_expr()
            }
            Some(w) if !ranged => {
                self.layout_field(at, w, s, f);
                None
            }
            Some(_) => {
                self.node(BitRange, Self::bit_range)?;
                if f == "_" {
                    return Some(());
                }
                self.expect(Colon, "`:`")?;
                self.type_expr()
            }
        }
    }

    /// The bit range `[hi:lo]` or `[i]` of a member of a layout record, as Lean `bitRange`.
    /// Each bound is an outermost expression.
    fn bit_range(&mut self) -> Res {
        self.bump();
        self.expr()?;
        if self.eat(Colon) {
            self.expr()?;
            self.expect(RBracket, "`]`")
        } else if self.eat(RBracket) {
            Some(())
        } else {
            self.syntax_error("expected `:` or `]`");
            None
        }
    }

    /// `enum E: T { A = 0, B(P, Q) = 1, }`. A `(` after the name is an enum with parameters.
    fn enum_item(&mut self) -> Res {
        self.bump();
        self.expect(Ident, "a name")?;
        if self.is(LParen) {
            self.enum_parameters(self.offset());
            return None;
        }
        self.expect(Colon, "`:`")?;
        self.type_expr()?;
        self.expect(LBrace, "`{`")?;
        while !self.is(RBrace) {
            self.node(EnumVariant, Self::variant)?;
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(RBrace, "`,` or `}`")
    }

    /// `A = 0` or `B(P, Q,) = 1`. The tag value is required.
    fn variant(&mut self) -> Res {
        self.expect(Ident, "a name")?;
        if self.eat(LParen) {
            while !self.is(RParen) {
                self.type_expr()?;
                if !self.eat(Comma) {
                    break;
                }
            }
            self.expect(RParen, "`,` or `)`")?;
        }
        self.expect(Eq, "`=`")?;
        self.expr()
    }

    /// `type N = T;`, at an item and at a statement.
    pub(crate) fn alias_item(&mut self) -> Res {
        self.bump();
        self.expect(Ident, "a name")?;
        self.expect(Eq, "`=`")?;
        self.type_expr()?;
        self.expect(Semi, "`;`")
    }

    /// The parameters. A module parameter and a struct parameter must have `comptime`.
    fn param_list(&mut self, all_comptime: bool) -> Res {
        self.node(ParamList, |p| {
            p.expect(LParen, "`(`")?;
            while !p.is(RParen) {
                p.param(all_comptime)?;
                if !p.eat(Comma) {
                    break;
                }
            }
            p.expect(RParen, "`,` or `)`")
        })
    }

    fn param(&mut self, all_comptime: bool) -> Res {
        self.node(Param, |p| {
            if all_comptime {
                p.expect(ComptimeKw, "`comptime`")?;
            } else if !p.eat(ComptimeKw) {
                p.eat(MutKw);
            }
            p.expect(Ident, "a name")?;
            p.expect(Colon, "`:`")?;
            p.type_expr()
        })
    }

    /// `domains(a, b)`: zero or more names, and a `,` can end the list (slice 6b).
    fn domains_clause(&mut self) -> Res {
        self.node(DomainsClause, |p| {
            p.bump();
            p.expect(LParen, "`(`")?;
            loop {
                if p.eat(RParen) {
                    return Some(());
                }
                p.expect(Ident, "a name")?;
                if p.eat(RParen) {
                    return Some(());
                }
                p.expect(Comma, "`,` or `)`")?;
            }
        })
    }
}
