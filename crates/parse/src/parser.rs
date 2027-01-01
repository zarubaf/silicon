// SPDX-License-Identifier: Apache-2.0
//! The parser state: the cursor over the tokens, the tree builder, and the errors.
//! The grammar is in `item`, `stmt`, and `expr`.

use crate::error::Code;
use crate::tree::{Checkpoint, TreeBuilder};
use rowan::{GreenNode, Language};
use std::collections::BTreeSet;
use syntax::{SiliconLanguage, SyntaxKind, Token};

/// The result of a parse function: `None` means it reported an error and the caller recovers.
pub(crate) type Res = Option<()>;

/// An error before it gets a line and a column.
pub(crate) struct RawError {
    pub code: Code,
    pub offset: usize,
    pub message: String,
    /// The `S001` "Layout field without a range" of ADR 0057 names the word type of its struct
    /// as `Print` writes it. The parse fills the message in from the tree once it is done: the
    /// offset of the word type, the name of the struct, and the name of the member.
    pub word: Option<(usize, String, String)>,
}

/// The form of a type that a statement reads after the type.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum TypeForm {
    /// An array type or a tuple type, with no suffix after it.
    Aggregate,
    /// A call `T(args)`, for the `S001` text of a `reg`.
    Call,
    Other,
}

/// The form in the AST of the last expression, which a group keeps (Lean `Expr.place` and
/// `Expr.isHead`).
#[derive(Clone, Copy, Default)]
pub(crate) struct AstForm {
    /// A place of the AST: a name, or a field, an index, a selector, or an `@field` selection of
    /// a place. A group is transparent here, unlike in `Parser::place`.
    pub place: bool,
    /// A head of a record literal (F85): a name, a path, or an index of a head.
    pub head: bool,
}

pub(crate) struct Parser<'a> {
    input: &'a str,
    tokens: &'a [Token],
    /// The syntax depth: the most height of an outermost expression or type.
    pub(crate) depth: usize,
    /// The most nodes open at once. A tree that passes the checks of the syntax depth is
    /// below it, so only an erroneous input reaches it. Deeper nodes are not made, and their
    /// tokens stay in the node around them.
    node_cap: usize,
    /// The number of nodes open now in the builder.
    nodes: usize,
    /// The number of open nodes that the cap kept out of the builder. They are the innermost.
    skipped: usize,
    /// The index of the next token that the builder has not got.
    at: usize,
    builder: TreeBuilder,
    pub errors: Vec<RawError>,
    /// The offsets with an error, so that one place gets one error.
    reported: BTreeSet<usize>,
    /// The start of the outermost expression or type that is open now: one that is not part
    /// of another.
    top: Option<usize>,
    /// The start of the first outermost expression or type whose height is above the depth.
    high: Option<usize>,
    /// For each opening bracket, whether a `,` comes before its closing bracket.
    comma: Vec<bool>,
    /// For each opening bracket, whether a `;` comes before its closing bracket.
    semi: Vec<bool>,
    /// The height of the last expression or type that a parse function completed.
    pub height: usize,
    /// Whether the last postfix form is a place: a name, or a field, an index, or a selector
    /// of a place.
    pub place: bool,
    /// The form in the AST of the last expression.
    pub ast: AstForm,
    /// The keyword of the last outermost expression when it is an `if` expression or a `match`
    /// expression with no parentheses, for the `S001` text of an operator after it.
    pub conditional: Option<&'static str>,
    /// Whether a `{` after a head starts a record literal (F85, Lean `Ctx.records`). A bound of
    /// a `comptime for` reads none outside a pair of brackets, and `expr` reads one again.
    pub records: bool,
    /// The form of the last type.
    pub type_form: TypeForm,
    /// The ports that the parser has read, in source order: the offset of the declaration, and
    /// whether an extern module cannot have the port (section 5.6).
    pub ports: Vec<(usize, bool)>,
}

impl<'a> Parser<'a> {
    pub(crate) fn new(input: &'a str, tokens: &'a [Token], depth: usize) -> Self {
        let (comma, semi) = bracket_tables(tokens);
        Parser {
            input,
            tokens,
            depth,
            node_cap: depth.saturating_mul(4).saturating_add(16),
            nodes: 0,
            skipped: 0,
            at: 0,
            builder: TreeBuilder::new(SiliconLanguage::kind_to_raw(SyntaxKind::Root)),
            errors: Vec::new(),
            reported: BTreeSet::new(),
            top: None,
            high: None,
            comma,
            semi,
            height: 0,
            place: false,
            ast: AstForm::default(),
            conditional: None,
            records: true,
            type_form: TypeForm::Other,
            ports: Vec::new(),
        }
    }

    /// Parses the whole input into a tree with the node `Root`. The last value is the start
    /// of the first outermost expression or type that is higher than the syntax depth.
    pub(crate) fn finish(mut self) -> (GreenNode, Vec<RawError>, Option<usize>) {
        // The first trivia belong inside the root, which the builder opens.
        self.source();
        self.flush_trivia();
        (self.builder.finish(), self.errors, self.high)
    }

    /// Parses the whole input as one expression, such as the `EXPR` of `eval`. A token after
    /// the expression is `S001`, and the tree keeps it in an error node.
    pub(crate) fn finish_expr(mut self) -> (GreenNode, Vec<RawError>, Option<usize>) {
        if self.expr().is_some() && self.cur().is_some() {
            self.syntax_error("expected the end of the expression");
        }
        if self.cur().is_some() {
            self.start(SyntaxKind::ErrorNode);
            while self.cur().is_some() {
                self.bump();
            }
            self.finish_node();
        }
        self.flush_trivia();
        (self.builder.finish(), self.errors, self.high)
    }

    // The cursor.

    fn significant(&self, n: usize) -> Option<&'a Token> {
        self.tokens[self.at..]
            .iter()
            .filter(|t| !t.kind.is_trivia())
            .nth(n)
    }

    /// The kind of the current token, or `None` at the end of the input.
    pub(crate) fn cur(&self) -> Option<SyntaxKind> {
        self.significant(0).map(|t| t.kind)
    }

    /// The kind of the token after the current one.
    pub(crate) fn next(&self) -> Option<SyntaxKind> {
        self.significant(1).map(|t| t.kind)
    }

    pub(crate) fn is(&self, kind: SyntaxKind) -> bool {
        self.cur() == Some(kind)
    }

    /// The kind of the token two places after the current one.
    pub(crate) fn after_next(&self) -> Option<SyntaxKind> {
        self.significant(2).map(|t| t.kind)
    }

    /// The text of the current token.
    pub(crate) fn cur_text(&self) -> &'a str {
        self.significant(0)
            .map_or("", |t| &self.input[t.range.clone()])
    }

    /// The text of the token after the current one.
    pub(crate) fn next_text(&self) -> &'a str {
        self.significant(1)
            .map_or("", |t| &self.input[t.range.clone()])
    }

    /// The kind and the text of the token `n` places after the current one.
    pub(crate) fn token_at(&self, n: usize) -> Option<(SyntaxKind, &'a str)> {
        self.significant(n)
            .map(|t| (t.kind, &self.input[t.range.clone()]))
    }

    /// The byte offset of the current token, or the end of the input.
    pub(crate) fn offset(&self) -> usize {
        self.offset_of(0)
    }

    /// The byte offset of the token `n` places after the current one.
    pub(crate) fn offset_of(&self, n: usize) -> usize {
        self.significant(n)
            .map_or(self.input.len(), |t| t.range.start)
    }

    // The tree.

    fn flush_trivia(&mut self) {
        while let Some(token) = self.tokens.get(self.at).filter(|t| t.kind.is_trivia()) {
            self.builder.token(
                SiliconLanguage::kind_to_raw(token.kind),
                &self.input[token.range.clone()],
            );
            self.at += 1;
        }
    }

    /// Moves the current token into the tree.
    pub(crate) fn bump(&mut self) {
        self.flush_trivia();
        if let Some(token) = self.tokens.get(self.at) {
            self.builder.token(
                SiliconLanguage::kind_to_raw(token.kind),
                &self.input[token.range.clone()],
            );
            self.at += 1;
        }
    }

    /// The index of the next token, for `lexical_error_since`.
    pub(crate) fn mark(&self) -> usize {
        self.at
    }

    /// Whether the parser moved an error token of the lexer into the tree after the mark.
    /// `report` gives no `S001` at such a token, so the error count does not show it.
    pub(crate) fn lexical_error_since(&self, mark: usize) -> bool {
        self.tokens
            .get(mark..self.at)
            .is_some_and(|tokens| tokens.iter().any(|t| t.kind == SyntaxKind::Error))
    }

    /// Moves the current token into the tree if it has the kind.
    pub(crate) fn eat(&mut self, kind: SyntaxKind) -> bool {
        let found = self.is(kind);
        if found {
            self.bump();
        }
        found
    }

    /// Opens a node. Trivia before the node stay outside of it.
    pub(crate) fn start(&mut self, kind: SyntaxKind) {
        self.flush_trivia();
        if self.nodes < self.node_cap {
            self.nodes += 1;
            self.builder.start_node(SiliconLanguage::kind_to_raw(kind));
        } else {
            self.skipped += 1;
        }
    }

    pub(crate) fn finish_node(&mut self) {
        if self.skipped > 0 {
            self.skipped -= 1;
        } else {
            self.nodes -= 1;
            self.builder.finish_node();
        }
    }

    pub(crate) fn checkpoint(&mut self) -> Checkpoint {
        self.flush_trivia();
        self.builder.checkpoint()
    }

    /// Runs the parts of a node and closes the node also when they fail.
    pub(crate) fn node(&mut self, kind: SyntaxKind, parts: impl FnOnce(&mut Self) -> Res) -> Res {
        self.start(kind);
        let res = parts(self);
        self.finish_node();
        res
    }

    /// Like `node`, but the node starts at the checkpoint and holds what came after it.
    pub(crate) fn node_at(
        &mut self,
        checkpoint: Checkpoint,
        kind: SyntaxKind,
        parts: impl FnOnce(&mut Self) -> Res,
    ) -> Res {
        if self.nodes < self.node_cap {
            self.nodes += 1;
            self.builder
                .start_node_at(checkpoint, SiliconLanguage::kind_to_raw(kind));
        } else {
            self.skipped += 1;
        }
        let res = parts(self);
        self.finish_node();
        res
    }

    /// Like `node_at`, for a node that wraps a chain. A chain that is already higher than the
    /// depth gets no more nodes: the input has a height error, and the nested nodes would make
    /// a deep tree. The tokens stay in the node around the chain.
    pub(crate) fn chain_at(
        &mut self,
        checkpoint: Checkpoint,
        kind: SyntaxKind,
        height: usize,
        parts: impl FnOnce(&mut Self) -> Res,
    ) -> Res {
        if height > self.depth {
            parts(self)
        } else {
            self.node_at(checkpoint, kind, parts)
        }
    }

    /// Runs the parts of an expression or a type. If none is open, this one is the outermost,
    /// and it starts at `start`. The height of a complete outermost one is checked after the
    /// parse, because a height error ranks below every other error.
    pub(crate) fn outermost(&mut self, start: usize, parts: impl FnOnce(&mut Self) -> Res) -> Res {
        if self.top.is_some() {
            return parts(self);
        }
        self.top = Some(start);
        let res = parts(self);
        self.top = None;
        if res.is_some() && self.height > self.depth && self.high.is_none() {
            self.high = Some(start);
        }
        res
    }

    // The look ahead.

    /// The index in the token list of the token `n` places after the current one.
    pub(crate) fn raw_index(&self, n: usize) -> Option<usize> {
        self.tokens[self.at..]
            .iter()
            .enumerate()
            .filter(|(_, t)| !t.kind.is_trivia())
            .nth(n)
            .map(|(i, _)| self.at + i)
    }

    /// The index of the first token from `from` on that is not trivia.
    fn skip_trivia(&self, from: usize) -> usize {
        from + self.tokens[from..]
            .iter()
            .take_while(|t| t.kind.is_trivia())
            .count()
    }

    fn kind_at(&self, index: usize) -> Option<SyntaxKind> {
        self.tokens.get(index).map(|t| t.kind)
    }

    /// Whether the current token is a `(` of a unit or a tuple: the next token is `)`, or a
    /// `,` comes before the matching bracket.
    pub(crate) fn at_unit_or_tuple(&self) -> bool {
        let Some(open) = self.raw_index(0) else {
            return false;
        };
        let next = self.skip_trivia(open + 1);
        self.kind_at(next) == Some(SyntaxKind::RParen) || self.comma[open]
    }

    /// Whether the current token is a `[` of an array type `[T; N]`: a `;` comes before the
    /// matching bracket.
    pub(crate) fn at_array_type(&self) -> bool {
        self.raw_index(0).is_some_and(|open| self.semi[open])
    }

    // The errors.

    fn report(&mut self, code: Code, offset: usize, message: String) {
        // One error for each place is enough, and an error token has its lexical error.
        let on_error_token = code == Code::S001
            && self
                .significant(0)
                .is_some_and(|t| t.range.start == offset && t.kind == SyntaxKind::Error);
        if on_error_token || !self.reported.insert(offset) {
            return;
        }
        self.errors.push(RawError {
            code,
            offset,
            message,
            word: None,
        });
    }

    /// `S001` "Layout field without a range" (ADR 0057) at the member `f` of the struct `s`,
    /// whose word type starts at `word`. The text waits for the tree (`RawError::word`).
    pub(crate) fn layout_field(&mut self, offset: usize, word: usize, s: &str, f: &str) {
        self.report(Code::S001, offset, String::new());
        if let Some(e) = self.errors.last_mut().filter(|e| e.offset == offset) {
            e.word = Some((word, s.to_owned(), f.to_owned()));
        }
    }

    /// A syntax error `S001` at the current token.
    pub(crate) fn syntax_error(&mut self, message: &str) {
        self.report(Code::S001, self.offset(), message.to_owned());
    }

    /// A syntax error `S001` at an offset.
    pub(crate) fn syntax_error_at(&mut self, offset: usize, message: &str) {
        self.report(Code::S001, offset, message.to_owned());
    }

    /// `S004` "Path of four parts" at the third `::` of a path, at an offset.
    pub(crate) fn four_parts(&mut self, offset: usize) {
        self.report(
            Code::S004,
            offset,
            "a path has at most three parts in this slice, for example `a::E::V`; name the item \
             through its import"
                .to_owned(),
        );
    }

    /// `S004` "Import path" for the dependency `a` and the import alias `z`, at the first `::`
    /// of the path of the import.
    pub(crate) fn import_path(&mut self, offset: usize, a: &str, z: &str) {
        self.report(
            Code::S004,
            offset,
            format!(
                "an import names one dependency in this slice, not a path; write the alias of \
                 the dependency, as in `import {a} as {z};`"
            ),
        );
    }

    /// The rest of a path after its first part and its first `::`: one name, or two names with
    /// a `::` between them, as Lean `pathRest`. A third `::` is `S004` "Path of four parts" at
    /// it, before the parser reads the next part.
    pub(crate) fn path_rest(&mut self) -> Res {
        self.expect(SyntaxKind::Ident, "a name")?;
        if self.eat(SyntaxKind::ColonColon) {
            self.expect(SyntaxKind::Ident, "a name")?;
            if self.is(SyntaxKind::ColonColon) {
                self.four_parts(self.offset());
                return None;
            }
        }
        Some(())
    }

    /// `S001` "Extern without module" at the current token, which follows `extern` and is not
    /// `module`. An error token keeps its lexical error.
    pub(crate) fn extern_without_module(&mut self) {
        self.syntax_error("`extern` declares only an extern module; write `extern module`");
    }

    /// An extern module with parameters, `S004` "Extern with parameters", at an offset.
    pub(crate) fn extern_parameters(&mut self, offset: usize) {
        self.report(
            Code::S004,
            offset,
            "an extern module with parameters is not supported yet; remove the parameters, and \
             give each port a fixed type"
                .to_owned(),
        );
    }

    /// A port that an extern module cannot have, `S004` "Extern port form", at an offset.
    pub(crate) fn extern_port_form(&mut self, offset: usize) {
        self.report(
            Code::S004,
            offset,
            "a port of an extern module has a scalar type and no index in this slice; split the \
             port into scalar ports"
                .to_owned(),
        );
    }

    /// An attachment on an extern module, `S004` "Contract on an extern", at the offset of its
    /// `conforms` (F60).
    pub(crate) fn contract_on_extern(&mut self, offset: usize) {
        self.report(
            Code::S004,
            offset,
            "an extern module takes no contract, because a design with an extern gets no \
             certificate; remove the attachment"
                .to_owned(),
        );
    }

    /// An enum with parameters, `S004`, at an offset.
    pub(crate) fn enum_parameters(&mut self, offset: usize) {
        self.report(
            Code::S004,
            offset,
            "an enum has no parameters; remove the parameters, and give each payload a fixed type"
                .to_owned(),
        );
    }

    /// Moves the current token into the tree, or reports that the kind is missing.
    pub(crate) fn expect(&mut self, kind: SyntaxKind, what: &str) -> Res {
        if self.eat(kind) {
            Some(())
        } else {
            self.syntax_error(&format!("expected {what}"));
            None
        }
    }
}

/// For each opening bracket (of the three kinds, as one depth), whether a `,` comes before its
/// closing bracket, and whether a `;` does. The tables end at the first error token, because
/// the token list of the reference lexer ends there.
fn bracket_tables(tokens: &[Token]) -> (Vec<bool>, Vec<bool>) {
    #[allow(clippy::enum_glob_use)]
    use SyntaxKind::*;
    let mut comma = vec![false; tokens.len()];
    let mut semi = vec![false; tokens.len()];
    let mut open: Vec<usize> = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        match token.kind {
            Error => break,
            LParen | LBracket | LBrace => open.push(i),
            RParen | RBracket | RBrace => {
                open.pop();
            }
            Comma => {
                if let Some(&start) = open.last() {
                    comma[start] = true;
                }
            }
            Semi => {
                if let Some(&start) = open.last() {
                    semi[start] = true;
                }
            }
            _ => {}
        }
    }
    (comma, semi)
}
