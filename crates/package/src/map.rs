// SPDX-License-Identifier: Apache-2.0
//! The parser of the dependency map (section 11.6 of the front-end spec), as Lean
//! `Package.parseMap`. The map has its own lexer, because the lexer of the source has no
//! strings in this form. The lexer and the parser take one step for each character and each
//! token. The map has package entries, then `lean` entries (slice 6a), then extern entries (slice
//! 5b).

use syntax::Pos;

use crate::{Code, Crossing, Dep, DomainField, Error, Extern};

/// The tokens of the map. A string without its end is `BadString`.
#[derive(Debug, PartialEq, Eq)]
enum Kind {
    LPar,
    RPar,
    Atom(String),
    Str(String),
    BadString,
}

#[derive(Debug, PartialEq, Eq)]
struct Token {
    pos: Pos,
    kind: Kind,
}

/// The lexer state between two characters, as Lean `MapMode`.
enum Mode {
    Top,
    Comment,
    Atom(Pos, String),
    Str(Pos, String),
}

/// The position after the character `c`, as Lean `Lex.advance`.
fn advance(p: Pos, c: char) -> Pos {
    if c == '\n' {
        Pos {
            line: p.line + 1,
            col: 1,
            ..p
        }
    } else {
        Pos {
            col: p.col + 1,
            ..p
        }
    }
}

/// The Unicode control characters, as Lean `Lex.control`.
fn control(c: char) -> bool {
    let n = u32::from(c);
    n < 0x20 || (0x7F..0xA0).contains(&n)
}

fn whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// Ends an atom in progress.
fn flush(mode: Mode, tokens: &mut Vec<Token>) {
    if let Mode::Atom(pos, text) = mode {
        tokens.push(Token {
            pos,
            kind: Kind::Atom(text),
        });
    }
}

/// The token rules of section 11.6, the rules of the core IR text with strings, as Lean `lexMap`.
/// A string ends at its next `"`, and an LF, a `\`, or another control character before that
/// `"` makes it `BadString`. The lexer stops at a `BadString`. The result is the tokens and the
/// position of the end of the file.
fn lex(text: &str) -> (Vec<Token>, Pos) {
    let mut tokens = Vec::new();
    let mut mode = Mode::Top;
    let mut p = Pos::root(1, 1);
    for c in text.chars() {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Lexed, 1);
        let q = advance(p, c);
        mode = match mode {
            Mode::Comment => {
                if c == '\n' {
                    Mode::Top
                } else {
                    Mode::Comment
                }
            }
            Mode::Str(start, mut acc) => {
                if c == '"' {
                    tokens.push(Token {
                        pos: start,
                        kind: Kind::Str(acc),
                    });
                    Mode::Top
                } else if c == '\\' || control(c) {
                    tokens.push(Token {
                        pos: start,
                        kind: Kind::BadString,
                    });
                    return (tokens, p);
                } else {
                    acc.push(c);
                    Mode::Str(start, acc)
                }
            }
            mode => {
                if c == ';' {
                    flush(mode, &mut tokens);
                    Mode::Comment
                } else if c == '"' {
                    flush(mode, &mut tokens);
                    Mode::Str(p, String::new())
                } else if c == '(' || c == ')' {
                    flush(mode, &mut tokens);
                    let kind = if c == '(' { Kind::LPar } else { Kind::RPar };
                    tokens.push(Token { pos: p, kind });
                    Mode::Top
                } else if whitespace(c) {
                    flush(mode, &mut tokens);
                    Mode::Top
                } else {
                    match mode {
                        Mode::Atom(start, mut acc) => {
                            acc.push(c);
                            Mode::Atom(start, acc)
                        }
                        _ => Mode::Atom(p, c.to_string()),
                    }
                }
            }
        };
        p = q;
    }
    match mode {
        Mode::Str(start, _) => tokens.push(Token {
            pos: start,
            kind: Kind::BadString,
        }),
        mode => flush(mode, &mut tokens),
    }
    (tokens, p)
}

/// An alias of a table: the name and the index, each with the position of its token.
pub(crate) struct Alias {
    pub(crate) name: String,
    pub(crate) name_pos: Pos,
    pub(crate) index: usize,
    pub(crate) index_pos: Pos,
}

/// A package entry of the map, with the positions of the tokens that pass 0 can name.
pub(crate) struct Entry {
    pub(crate) index: usize,
    pub(crate) index_pos: Pos,
    pub(crate) name: String,
    pub(crate) name_pos: Pos,
    pub(crate) version: String,
    pub(crate) version_pos: Pos,
    pub(crate) source: String,
    pub(crate) digest: String,
    pub(crate) digest_pos: Pos,
    pub(crate) path: String,
    pub(crate) path_pos: Pos,
    pub(crate) aliases: Vec<Alias>,
}

/// A Lean module of a `lean` entry, as Lean `Package.LeanModule`: its name, its path, and its
/// digest, with the positions of their tokens.
pub(crate) struct LeanModule {
    pub(crate) name: String,
    pub(crate) name_pos: Pos,
    pub(crate) path: String,
    pub(crate) path_pos: Pos,
    pub(crate) digest: String,
    pub(crate) digest_pos: Pos,
}

/// A `lean` entry of the map (slice 6a), as Lean `Package.LeanEntry`: the index of its package,
/// the Lean namespace, and the Lean modules, with the positions that pass 0 can name.
pub(crate) struct LeanEntry {
    pub(crate) index: usize,
    pub(crate) index_pos: Pos,
    pub(crate) ns: String,
    pub(crate) ns_pos: Pos,
    pub(crate) modules: Vec<LeanModule>,
}

/// A parsed map: the root table, the package entries, the `lean` entries, and the extern entries
/// in file order.
pub(crate) struct Parsed {
    pub(crate) root: Vec<Alias>,
    pub(crate) entries: Vec<Entry>,
    pub(crate) leans: Vec<LeanEntry>,
    pub(crate) externs: Vec<Extern>,
}

/// The `S023` text "Map syntax" (section 6.2) with the expected tokens `e`.
fn map_syntax_text(e: &str) -> String {
    format!("expected {e} in the dependency map; write each entry in the form of section 11.6")
}

/// The parser of the map. The state is the index of the next token.
struct Parser {
    tokens: Vec<Token>,
    eof: Pos,
    next: usize,
}

type Res<T> = Result<T, Error>;

impl Parser {
    /// The next token. A caller compares, checks, or copies its text a fixed number of times,
    /// so the test counters count the read with the bytes of its text.
    fn peek(&self) -> Option<&Token> {
        let t = self.tokens.get(self.next);
        #[cfg(test)]
        crate::counters::add(
            crate::counters::Count::Read,
            1 + t.map_or(0, |t| match &t.kind {
                Kind::Atom(s) | Kind::Str(s) => s.len(),
                _ => 0,
            }),
        );
        t
    }

    /// "Map syntax" at the next token, or at the end of the file. `e` lists the tokens that can
    /// come there. A string without its end expects a string at its `"` (section 11.6).
    fn expected<T>(&self, e: &str) -> Res<T> {
        let (pos, e) = match self.peek() {
            Some(t) if t.kind == Kind::BadString => (t.pos, "a string"),
            Some(t) => (t.pos, e),
            None => (self.eof, e),
        };
        Err(Error {
            code: Code::S023,
            pos,
            message: map_syntax_text(e),
        })
    }

    fn lpar(&mut self) -> Res<()> {
        match self.peek() {
            Some(Token {
                kind: Kind::LPar, ..
            }) => {
                self.next += 1;
                Ok(())
            }
            _ => self.expected("`(`"),
        }
    }

    fn rpar(&mut self) -> Res<()> {
        match self.peek() {
            Some(Token {
                kind: Kind::RPar, ..
            }) => {
                self.next += 1;
                Ok(())
            }
            _ => self.expected("`)`"),
        }
    }

    /// A keyword at its place in the grammar.
    fn keyword(&mut self, k: &str) -> Res<()> {
        match self.peek() {
            Some(Token {
                kind: Kind::Atom(a),
                ..
            }) if a == k => {
                self.next += 1;
                Ok(())
            }
            _ => self.expected(&format!("`{k}`")),
        }
    }

    /// An atom that `ok` accepts, with its position. `e` names its token class.
    /// The value of the next token when it is an atom of the form `form`, else "Map syntax"
    /// with the expected token `e`.
    fn atom<T>(&mut self, form: impl Fn(&str) -> Option<T>, e: &str) -> Res<(T, Pos)> {
        if let Some(Token {
            pos,
            kind: Kind::Atom(a),
        }) = self.peek()
            && let Some(value) = form(a)
        {
            let pos = *pos;
            self.next += 1;
            return Ok((value, pos));
        }
        self.expected(e)
    }

    fn string(&mut self) -> Res<(String, Pos)> {
        match self.peek() {
            Some(Token {
                pos,
                kind: Kind::Str(s),
            }) => {
                let found = (s.clone(), *pos);
                self.next += 1;
                Ok(found)
            }
            _ => self.expected("a string"),
        }
    }

    fn index(&mut self) -> Res<(usize, Pos)> {
        self.atom(index_value, "an index")
    }

    /// The elements of a list until its `)`: `item` reads an element after its `(`. Each
    /// element takes a token, so the loop ends.
    fn elems<T>(&mut self, item: impl Fn(&mut Parser) -> Res<T>) -> Res<Vec<T>> {
        let mut out = Vec::new();
        loop {
            match self.peek().map(|t| &t.kind) {
                Some(Kind::LPar) => {
                    self.next += 1;
                    out.push(item(self)?);
                }
                Some(Kind::RPar) => {
                    self.next += 1;
                    return Ok(out);
                }
                _ => return self.expected("`(` or `)`"),
            }
        }
    }

    /// `aliases ::= "(" "aliases" alias* ")"` and `alias ::= "(" NAME INDEX ")"`.
    fn alias_table(&mut self) -> Res<Vec<Alias>> {
        self.lpar()?;
        self.keyword("aliases")?;
        self.elems(|p| {
            let (name, name_pos) =
                p.atom(|s| syntax::is_identifier(s).then(|| s.to_owned()), "a name")?;
            let (index, index_pos) = p.index()?;
            p.rpar()?;
            Ok(Alias {
                name,
                name_pos,
                index,
                index_pos,
            })
        })
    }

    /// `package ::= "(" "package" INDEX STRING STRING STRING DIGEST STRING aliases ")"`.
    fn package_entry(&mut self) -> Res<Entry> {
        self.keyword("package")?;
        let (index, index_pos) = self.index()?;
        let (name, name_pos) = self.string()?;
        let (version, version_pos) = self.string()?;
        let (source, _) = self.string()?;
        let (digest, digest_pos) =
            self.atom(|s| digest_form(s).then(|| s.to_owned()), "a digest")?;
        let (path, path_pos) = self.string()?;
        let aliases = self.alias_table()?;
        self.rpar()?;
        Ok(Entry {
            index,
            index_pos,
            name,
            name_pos,
            version,
            version_pos,
            source,
            digest,
            digest_pos,
            path,
            path_pos,
            aliases,
        })
    }

    /// `lean ::= "(" "lean" INDEX NAME module* ")"` and
    /// `module ::= "(" "module" STRING STRING DIGEST ")"`, after its `(` (slice 6a).
    fn lean_entry(&mut self) -> Res<LeanEntry> {
        self.keyword("lean")?;
        let (index, index_pos) = self.index()?;
        let (ns, ns_pos) =
            self.atom(|s| syntax::is_identifier(s).then(|| s.to_owned()), "a name")?;
        let modules = self.elems(|p| {
            p.keyword("module")?;
            let (name, name_pos) = p.string()?;
            let (path, path_pos) = p.string()?;
            let (digest, digest_pos) =
                p.atom(|s| digest_form(s).then(|| s.to_owned()), "a digest")?;
            p.rpar()?;
            Ok(LeanModule {
                name,
                name_pos,
                path,
                path_pos,
                digest,
                digest_pos,
            })
        })?;
        Ok(LeanEntry {
            index,
            index_pos,
            ns,
            ns_pos,
            modules,
        })
    }

    /// `clock ::= "(" "clock" NAME? ")"` and `reset ::= "(" "reset" NAME? ")"`: the port name of
    /// the field `k`, if it has one.
    fn port_field(&mut self, k: &str) -> Res<Option<(String, Pos)>> {
        self.lpar()?;
        self.keyword(k)?;
        self.port_name()
    }

    /// The port name of a `clock` or `reset` field after its keyword, up to its `)`.
    fn port_name(&mut self) -> Res<Option<(String, Pos)>> {
        match self.peek() {
            Some(Token {
                kind: Kind::RPar, ..
            }) => {
                self.next += 1;
                Ok(None)
            }
            Some(Token {
                pos,
                kind: Kind::Atom(a),
            }) if syntax::is_identifier(a) => {
                let name = (a.clone(), *pos);
                self.next += 1;
                self.rpar()?;
                Ok(Some(name))
            }
            _ => self.expected("a name or `)`"),
        }
    }

    /// The names of the inner list of a `dep` after its `(`, up to `)`. Each name takes a token.
    fn dep_inputs(&mut self) -> Res<Vec<(String, Pos)>> {
        let mut out = Vec::new();
        loop {
            match self.peek() {
                Some(Token {
                    kind: Kind::RPar, ..
                }) => {
                    self.next += 1;
                    return Ok(out);
                }
                Some(Token {
                    pos,
                    kind: Kind::Atom(a),
                }) if syntax::is_identifier(a) => {
                    out.push((a.clone(), *pos));
                    self.next += 1;
                }
                _ => return self.expected("a name or `)`"),
            }
        }
    }

    /// `dep ::= "(" NAME "(" NAME* ")" ")"`, after its `(`.
    fn dep_entry(&mut self) -> Res<Dep> {
        let (output, output_pos) =
            self.atom(|s| syntax::is_identifier(s).then(|| s.to_owned()), "a name")?;
        self.lpar()?;
        let inputs = self.dep_inputs()?;
        self.rpar()?;
        Ok(Dep {
            output,
            output_pos,
            inputs,
        })
    }

    /// A name of the grammar with the position of its token.
    fn name(&mut self) -> Res<(String, Pos)> {
        self.atom(|s| syntax::is_identifier(s).then(|| s.to_owned()), "a name")
    }

    /// The keyword at the next token, if it is an atom.
    fn head(&self) -> Option<&str> {
        match self.peek().map(|t| &t.kind) {
            Some(Kind::Atom(a)) => Some(a.as_str()),
            _ => None,
        }
    }

    /// `domain ::= "(" "domain" NAME clock reset ")"` (slice 6b), after its keyword.
    fn domain_field(&mut self) -> Res<DomainField> {
        let (name, name_pos) = self.name()?;
        let clock = self.port_field("clock")?;
        let reset = self.port_field("reset")?;
        self.rpar()?;
        Ok(DomainField {
            name,
            name_pos,
            clock,
            reset,
        })
    }

    /// The `domain` fields of an extern entry after the `(` and the keyword of the first one, up
    /// to the keyword `deps`, which the loop takes, as Lean `Package.domainFields`. Each field
    /// takes tokens, so the loop ends.
    fn domain_fields(&mut self) -> Res<Vec<DomainField>> {
        let mut out = vec![self.domain_field()?];
        loop {
            self.lpar()?;
            match self.head() {
                Some("domain") => {
                    self.next += 1;
                    out.push(self.domain_field()?);
                }
                Some("deps") => {
                    self.next += 1;
                    return Ok(out);
                }
                _ => return self.expected("`domain` or `deps`"),
            }
        }
    }

    /// `crossing ::= "(" "crossing" NAME NAME NAME ")"` (slice 6b), after its `(`.
    fn crossing_entry(&mut self) -> Res<Crossing> {
        self.keyword("crossing")?;
        let (input, input_pos) = self.name()?;
        let (src, src_pos) = self.name()?;
        let (dst, dst_pos) = self.name()?;
        self.rpar()?;
        Ok(Crossing {
            input,
            input_pos,
            src,
            src_pos,
            dst,
            dst_pos,
        })
    }

    /// `extern ::= "(" "extern" STRING NAME clocks deps crossing* ")"`,
    /// `clocks ::= clock reset | domain+`, and `deps ::= "(" "deps" dep* ")"`, after its `(`.
    fn extern_entry(&mut self) -> Res<Extern> {
        self.keyword("extern")?;
        let (key, key_pos) = self.string()?;
        let (name, name_pos) = self.name()?;
        self.lpar()?;
        let (clock, reset, domains) = match self.head() {
            Some("clock") => {
                self.next += 1;
                let clock = self.port_name()?;
                let reset = self.port_field("reset")?;
                self.lpar()?;
                self.keyword("deps")?;
                (clock, reset, Vec::new())
            }
            Some("domain") => {
                self.next += 1;
                (None, None, self.domain_fields()?)
            }
            _ => return self.expected("`clock` or `domain`"),
        };
        let deps = self.elems(Parser::dep_entry)?;
        let crossings = self.elems(Parser::crossing_entry)?;
        Ok(Extern {
            key,
            key_pos,
            name,
            name_pos,
            clock,
            reset,
            deps,
            domains,
            crossings,
        })
    }

    /// `package* lean* extern* ")"` after the root entry: the package entries, then the `lean`
    /// entries, then the extern entries, as Lean `Package.entryList`. An entry of an earlier kind
    /// after an entry of a later kind is "Map syntax" at its keyword. Each entry takes tokens, so
    /// the loop ends.
    fn entry_list(&mut self) -> Res<(Vec<Entry>, Vec<LeanEntry>, Vec<Extern>)> {
        let mut packages = Vec::new();
        let mut leans = Vec::new();
        let mut externs = Vec::new();
        loop {
            match self.peek().map(|t| &t.kind) {
                Some(Kind::LPar) => {
                    self.next += 1;
                    let head = match self.peek().map(|t| &t.kind) {
                        Some(Kind::Atom(a)) => a.clone(),
                        _ => String::new(),
                    };
                    if head == "package" && leans.is_empty() && externs.is_empty() {
                        packages.push(self.package_entry()?);
                    } else if head == "lean" && externs.is_empty() {
                        leans.push(self.lean_entry()?);
                    } else if head == "extern" {
                        externs.push(self.extern_entry()?);
                    } else {
                        return self.expected(entry_kinds(&leans, &externs));
                    }
                }
                Some(Kind::RPar) => {
                    self.next += 1;
                    return Ok((packages, leans, externs));
                }
                _ => return self.expected("`(` or `)`"),
            }
        }
    }

    /// `map ::= "(" "deps" root package* lean* extern* ")"` and `root ::= "(" "root" aliases ")"`. A
    /// token after the map expects the end of the file.
    fn map(&mut self) -> Res<Parsed> {
        self.lpar()?;
        self.keyword("deps")?;
        self.lpar()?;
        self.keyword("root")?;
        let root = self.alias_table()?;
        self.rpar()?;
        let (entries, leans, externs) = self.entry_list()?;
        match self.peek() {
            Some(_) => self.expected("the end of the file"),
            None => Ok(Parsed {
                root,
                entries,
                leans,
                externs,
            }),
        }
    }
}

/// The entry keywords that can come after the `lean` entries `leans` and the extern entries
/// `externs` read so far, in the order of the grammar, as Lean `Package.entryKinds`.
fn entry_kinds(leans: &[LeanEntry], externs: &[Extern]) -> &'static str {
    if !externs.is_empty() {
        "`extern`"
    } else if !leans.is_empty() {
        "`lean` or `extern`"
    } else {
        "`package` or `lean` or `extern`"
    }
}

/// The value of an index: `0`, or a decimal number without a leading zero, at most 4294967295.
/// This bound fits `usize` on each target of 32 bits or more.
fn index_value(s: &str) -> Option<usize> {
    let form = !s.is_empty()
        && s.bytes().all(|b| b.is_ascii_digit())
        && (s == "0" || !s.starts_with('0'))
        && s.len() <= 10;
    s.parse::<usize>()
        .ok()
        .filter(|&n| form && n <= 4_294_967_295)
}

/// A digest: exactly 64 lowercase hexadecimal digits.
fn digest_form(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Step 2 of pass 0 (section 6.2): the map text parses, else the first "Map syntax".
pub(crate) fn parse_map(text: &str) -> Res<Parsed> {
    let (tokens, eof) = lex(text);
    Parser {
        tokens,
        eof,
        next: 0,
    }
    .map()
}
