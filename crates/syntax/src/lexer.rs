// SPDX-License-Identifier: Apache-2.0
//! The lexer: text to tokens with byte ranges, lossless for every input.

use crate::SyntaxKind;
use std::borrow::Cow;
use std::ops::Range;

/// The code of every lexical error.
const LEX_CODE: &str = "S001";

/// A token: its kind and its byte range in the input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: SyntaxKind,
    pub range: Range<usize>,
}

/// A lexical error as data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexError {
    /// The error code, `S001`.
    pub code: &'static str,
    /// The byte offset of the start of the offending token.
    pub offset: usize,
    pub message: Cow<'static, str>,
}

/// The result of lexing: the tokens cover the input without gap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lexed {
    pub tokens: Vec<Token>,
    pub errors: Vec<LexError>,
}

/// Splits the input into tokens. The texts of the tokens, joined, equal the input.
///
/// Brackets of the three kinds nest at most `depth` deep. A bracket that opens at the depth
/// `depth + 1` is an error token, and only the first one is a lexical error. A closing
/// bracket closes the innermost open bracket if the kinds match, and it is ignored otherwise.
/// Thus the open brackets that a parser can have are at most `depth`, for every input.
#[must_use]
pub fn lex(input: &str, depth: usize) -> Lexed {
    let mut lexer = Lexer {
        input,
        pos: 0,
        depth,
        open: Vec::new(),
        too_deep: false,
    };
    let mut out = Lexed {
        tokens: Vec::new(),
        errors: Vec::new(),
    };
    while lexer.pos < input.len() {
        let start = lexer.pos;
        let (kind, message) = lexer.next_token();
        debug_assert!(lexer.pos > start && input.is_char_boundary(lexer.pos));
        if let Some(message) = message {
            out.errors.push(LexError {
                code: LEX_CODE,
                offset: start,
                message,
            });
        }
        out.tokens.push(Token {
            kind,
            range: start..lexer.pos,
        });
    }
    out
}

/// The text of a character that starts no token (front-end spec, section 6.2).
const INVALID_CHAR: &str = "invalid character; outside a string or a comment, the source has only \
     names, numbers, and symbols, and a name has only ASCII letters, digits, and `_`; remove the \
     character";

/// Whitespace is space, tab, CR, and LF only. Every other character, also U+FEFF and
/// Unicode whitespace, is an invalid character, as in the Lean lexer.
fn is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

struct Lexer<'a> {
    input: &'a str,
    pos: usize,
    /// The most open brackets.
    depth: usize,
    /// The kinds of the open brackets, the innermost last.
    open: Vec<SyntaxKind>,
    /// Whether a bracket above the depth has its lexical error.
    too_deep: bool,
}

fn ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// Whether the text lexes as one word: an ASCII letter or `_`, then ASCII letters, digits, or
/// `_`. A keyword passes (`SyntaxKind::keyword`). The elaborator checks a computed name with it.
#[must_use]
pub fn is_identifier(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(ident_start) && chars.all(ident_char)
}

/// Operators, longest first within the same first character.
const OPERATORS: &[(&str, SyntaxKind)] = &[
    (":=", SyntaxKind::ColonEq),
    ("::", SyntaxKind::ColonColon),
    ("->", SyntaxKind::Arrow),
    ("=>", SyntaxKind::FatArrow),
    ("..", SyntaxKind::DotDot),
    ("+%", SyntaxKind::PlusPercent),
    ("-%", SyntaxKind::MinusPercent),
    ("*%", SyntaxKind::StarPercent),
    ("==", SyntaxKind::EqEq),
    ("!=", SyntaxKind::BangEq),
    ("<=", SyntaxKind::LtEq),
    (">=", SyntaxKind::GtEq),
    ("<<", SyntaxKind::Shl),
    (">>", SyntaxKind::Shr),
    ("&&", SyntaxKind::AmpAmp),
    ("||", SyntaxKind::PipePipe),
    ("##", SyntaxKind::HashHash),
    ("(", SyntaxKind::LParen),
    (")", SyntaxKind::RParen),
    ("{", SyntaxKind::LBrace),
    ("}", SyntaxKind::RBrace),
    ("[", SyntaxKind::LBracket),
    ("]", SyntaxKind::RBracket),
    (",", SyntaxKind::Comma),
    (";", SyntaxKind::Semi),
    (":", SyntaxKind::Colon),
    (".", SyntaxKind::Dot),
    ("=", SyntaxKind::Eq),
    ("<", SyntaxKind::Lt),
    (">", SyntaxKind::Gt),
    ("+", SyntaxKind::Plus),
    ("-", SyntaxKind::Minus),
    ("*", SyntaxKind::Star),
    ("/", SyntaxKind::Slash),
    ("%", SyntaxKind::Percent),
    ("&", SyntaxKind::Amp),
    ("|", SyntaxKind::Pipe),
    ("^", SyntaxKind::Caret),
    ("~", SyntaxKind::Tilde),
    ("!", SyntaxKind::Bang),
    ("@", SyntaxKind::At),
];

type Scanned = (SyntaxKind, Option<Cow<'static, str>>);

impl Lexer<'_> {
    fn rest(&self) -> &str {
        &self.input[self.pos..]
    }

    /// Advances over the longest prefix of the rest whose characters satisfy `pred`.
    fn eat_while(&mut self, pred: impl Fn(char) -> bool) {
        let len = self.rest().find(|c| !pred(c)).unwrap_or(self.rest().len());
        self.pos += len;
    }

    fn next_token(&mut self) -> Scanned {
        let rest = self.rest();
        let Some(first) = rest.chars().next() else {
            return (SyntaxKind::Error, None);
        };
        if is_whitespace(first) {
            self.eat_while(is_whitespace);
            return (SyntaxKind::Whitespace, None);
        }
        if rest.starts_with("//") {
            self.eat_while(|c| c != '\n');
            return (SyntaxKind::LineComment, None);
        }
        if rest.starts_with("/*") {
            return self.block_comment();
        }
        if first == '"' {
            return self.string();
        }
        if first.is_ascii_digit() {
            return self.bounded_number();
        }
        if ident_start(first) {
            let start = self.pos;
            self.eat_while(ident_char);
            let text = &self.input[start..self.pos];
            return (SyntaxKind::keyword(text).unwrap_or(SyntaxKind::Ident), None);
        }
        if let Some((text, kind)) = OPERATORS.iter().find(|(text, _)| rest.starts_with(text)) {
            self.pos += text.len();
            return self.bracket(*kind);
        }
        self.pos += first.len_utf8();
        (SyntaxKind::Error, Some(INVALID_CHAR.into()))
    }

    /// Tracks the open brackets. A token that is not a bracket passes unchanged.
    fn bracket(&mut self, kind: SyntaxKind) -> Scanned {
        use SyntaxKind::{LBrace, LBracket, LParen, RBrace, RBracket, RParen};
        let opened = match kind {
            RParen => LParen,
            RBracket => LBracket,
            RBrace => LBrace,
            LParen | LBracket | LBrace => {
                if self.open.len() < self.depth {
                    self.open.push(kind);
                    return (kind, None);
                }
                let first = !std::mem::replace(&mut self.too_deep, true);
                return (
                    SyntaxKind::Error,
                    first.then(|| {
                        format!(
                            "brackets nest deeper than {} levels; raise --syntax-depth",
                            self.depth
                        )
                        .into()
                    }),
                );
            }
            _ => return (kind, None),
        };
        if self.open.last() == Some(&opened) {
            self.open.pop();
        }
        (kind, None)
    }

    fn block_comment(&mut self) -> Scanned {
        if let Some(end) = self.rest()[2..].find("*/") {
            self.pos += 2 + end + 2;
            (SyntaxKind::BlockComment, None)
        } else {
            self.pos = self.input.len();
            (SyntaxKind::Error, Some("unterminated comment".into()))
        }
    }

    fn number(&mut self) -> Scanned {
        let rest = self.rest();
        let radix = |prefix: &str, digit: fn(u8) -> bool| {
            let len = digits_len(rest.strip_prefix(prefix)?, digit);
            (len > 0).then_some(prefix.len() + len)
        };
        if let Some(len) = radix("0x", |b| b.is_ascii_hexdigit()) {
            self.pos += len;
            return (SyntaxKind::Hex, None);
        }
        if let Some(len) = radix("0b", |b| matches!(b, b'0' | b'1')) {
            self.pos += len;
            return (SyntaxKind::Bin, None);
        }
        self.pos += digits_len(rest, |b| b.is_ascii_digit());
        (SyntaxKind::Dec, None)
    }

    /// A number token, or an error token if the value is not below 2^65536.
    fn bounded_number(&mut self) -> Scanned {
        let start = self.pos;
        let scanned = self.number();
        if crate::number::literal_in_bounds(&self.input[start..self.pos]) {
            scanned
        } else {
            (
                SyntaxKind::Error,
                Some("number literal is not below 2^65536".into()),
            )
        }
    }

    /// A string ends at its closing quote. An invalid escape or a control character makes
    /// the token an error. A string stops at a line feed, which no string can contain. The first
    /// fault gives the text, as in the Lean lexer, which stops there.
    fn string(&mut self) -> Scanned {
        let mut chars = self.rest().char_indices().skip(1);
        let mut fault = None;
        while let Some((i, c)) = chars.next() {
            match c {
                '"' => {
                    self.pos += i + 1;
                    return match fault {
                        None => (SyntaxKind::Str, None),
                        Some(f) => (SyntaxKind::Error, Some(fault_text(f).into())),
                    };
                }
                '\\' => match chars.next() {
                    Some((_, '"' | '\\' | 'n' | 'r' | 't')) => {}
                    Some((_, '\n')) => {
                        self.pos += i + 1;
                        let f = *fault.get_or_insert(Fault::Escape);
                        return (SyntaxKind::Error, Some(fault_text(f).into()));
                    }
                    None => {
                        self.pos += i + 1;
                        return unterminated(fault);
                    }
                    Some(_) => {
                        fault.get_or_insert(Fault::Escape);
                    }
                },
                '\n' => {
                    self.pos += i;
                    return unterminated(fault);
                }
                c if c.is_control() => {
                    fault.get_or_insert(Fault::Control);
                }
                _ => {}
            }
        }
        self.pos = self.input.len();
        unterminated(fault)
    }
}

/// A fault inside a string.
#[derive(Clone, Copy)]
enum Fault {
    Escape,
    Control,
}

fn fault_text(fault: Fault) -> &'static str {
    match fault {
        Fault::Escape => "invalid escape",
        Fault::Control => "control character",
    }
}

/// The length of the digits at the start of `body`, with each separator `_` that stands between
/// two digits (F87). A `_` that no digit follows ends the number, as in the Lean lexer.
fn digits_len(body: &str, digit: fn(u8) -> bool) -> usize {
    let bytes = body.as_bytes();
    let is_digit = |i: usize| bytes.get(i).copied().is_some_and(digit);
    let mut len = 0;
    loop {
        if is_digit(len) {
            len += 1;
        } else if len > 0 && bytes.get(len) == Some(&b'_') && is_digit(len + 1) {
            len += 2;
        } else {
            return len;
        }
    }
}

/// A string with no closing quote: its first fault, else the missing quote.
fn unterminated(fault: Option<Fault>) -> Scanned {
    match fault {
        Some(f) => (SyntaxKind::Error, Some(fault_text(f).into())),
        None => (SyntaxKind::Error, Some("unterminated string".into())),
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::enum_glob_use)]
    use super::*;
    use proptest::prelude::*;

    const DEPTH: usize = 4096;

    fn kinds(input: &str) -> Vec<SyntaxKind> {
        lex(input, DEPTH)
            .tokens
            .iter()
            .map(|t| t.kind)
            .filter(|k| *k != SyntaxKind::Whitespace)
            .collect()
    }

    #[test]
    fn a_text_is_an_identifier_when_it_lexes_as_one_word() {
        for word in ["a", "_", "_a1", "Req_0", "module"] {
            assert!(is_identifier(word), "{word}");
            assert_eq!(kinds(word).len(), 1, "{word}");
        }
        for text in ["", "1a", "a b", "a-b", "é", "a\u{301}", "a.b"] {
            assert!(!is_identifier(text), "{text:?}");
        }
    }

    #[test]
    fn keywords_and_identifiers() {
        assert_eq!(kinds("module"), [SyntaxKind::ModuleKw]);
        assert_eq!(kinds("modules _a1"), [SyntaxKind::Ident, SyntaxKind::Ident]);
        assert_eq!(
            kinds("true false"),
            [SyntaxKind::TrueKw, SyntaxKind::FalseKw]
        );
    }

    #[test]
    fn every_keyword_of_the_grammar() {
        let words = "import as pub const type struct comptime fn module extern let mut return \
                     if else for in conforms using true false reg wire mem input output \
                     instance domains with enum match";
        let lexed = kinds(words);
        assert_eq!(lexed.len(), 31);
        assert!(lexed.iter().all(|k| format!("{k:?}").ends_with("Kw")));
    }

    #[test]
    fn only_four_characters_are_whitespace() {
        assert_eq!(kinds(" \t\r\n1 \n"), [SyntaxKind::Dec]);
        for c in ['\u{feff}', '\u{a0}', '\u{85}', '\u{2003}', '\u{b}', '\u{c}'] {
            let input = format!("1{c}2");
            let lexed = lex(&input, DEPTH);
            assert_eq!(
                lexed.tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
                [SyntaxKind::Dec, SyntaxKind::Error, SyntaxKind::Dec],
                "{c:?}"
            );
            assert_eq!(lexed.errors.len(), 1);
            assert_eq!((lexed.errors[0].code, lexed.errors[0].offset), ("S001", 1));
        }
    }

    #[test]
    fn numbers() {
        assert_eq!(kinds("42"), [SyntaxKind::Dec]);
        assert_eq!(kinds("0xFf09"), [SyntaxKind::Hex]);
        assert_eq!(kinds("0b101"), [SyntaxKind::Bin]);
        // No digits after the prefix: a number, then a name.
        assert_eq!(kinds("0x"), [SyntaxKind::Dec, SyntaxKind::Ident]);
        assert_eq!(kinds("0b2"), [SyntaxKind::Dec, SyntaxKind::Ident]);
    }

    /// The kinds and texts of the tokens, without white space.
    fn texts(input: &str) -> Vec<(SyntaxKind, &str)> {
        lex(input, DEPTH)
            .tokens
            .iter()
            .filter(|t| t.kind != SyntaxKind::Whitespace)
            .map(|t| (t.kind, &input[t.range.clone()]))
            .collect()
    }

    #[test]
    fn a_separator_stands_between_two_digits() {
        use SyntaxKind::*;
        assert_eq!(
            texts("1_000 0_8 0xFFFF_F000 0xE_1 0b0110_0011"),
            [
                (Dec, "1_000"),
                (Dec, "0_8"),
                (Hex, "0xFFFF_F000"),
                (Hex, "0xE_1"),
                (Bin, "0b0110_0011")
            ]
        );
        assert_eq!(texts("t.1_0"), [(Ident, "t"), (Dot, "."), (Dec, "1_0")]);
        // A `_` with no digit of the radix after it ends the number, and a name starts.
        let cases: [(&str, &[(SyntaxKind, &str)]); 10] = [
            ("1__0", &[(Dec, "1"), (Ident, "__0")]),
            ("1_", &[(Dec, "1"), (Ident, "_")]),
            ("_1", &[(Ident, "_1")]),
            ("0x_FF", &[(Dec, "0"), (Ident, "x_FF")]),
            ("0b_1", &[(Dec, "0"), (Ident, "b_1")]),
            ("0xFF_", &[(Hex, "0xFF"), (Ident, "_")]),
            ("0b1_2", &[(Bin, "0b1"), (Ident, "_2")]),
            ("1_a", &[(Dec, "1"), (Ident, "_a")]),
            ("0x13_u7", &[(Hex, "0x13"), (Ident, "_u7")]),
            ("1_0x5", &[(Dec, "1_0"), (Ident, "x5")]),
        ];
        for (input, want) in cases {
            assert_eq!(texts(input), want, "{input}");
        }
        assert_eq!(
            texts("1_.u"),
            [(Dec, "1"), (Ident, "_"), (Dot, "."), (Ident, "u")]
        );
    }

    #[test]
    fn a_separator_counts_for_no_digit_of_the_bound() {
        let top = format!("0b{}1", "1_".repeat(65535));
        assert_eq!(kinds(&top), [SyntaxKind::Bin]);
        let over = format!("0b{}1", "1_".repeat(65536));
        assert_eq!(kinds(&over), [SyntaxKind::Error]);
        let hex = format!("0x{}f", "f_".repeat(16383));
        assert_eq!(kinds(&hex), [SyntaxKind::Hex]);
        assert_eq!(
            kinds(&format!("0x0_0{hex}", hex = &hex[2..])),
            [SyntaxKind::Hex]
        );
    }

    #[test]
    fn strings() {
        assert_eq!(kinds(r#""a\n\"\\b""#), [SyntaxKind::Str]);
        let bad = lex(r#""a\qb""#, DEPTH);
        assert_eq!(bad.tokens.len(), 1);
        assert_eq!(bad.tokens[0].kind, SyntaxKind::Error);
    }

    #[test]
    fn the_first_fault_of_a_string_gives_its_text() {
        let text = |input: &str| lex(input, DEPTH).errors[0].message.to_string();
        assert_eq!(text("\"a\\qb\""), "invalid escape");
        assert_eq!(text("\"a\tb\""), "control character");
        assert_eq!(text("\"a\t\\qb\""), "control character");
        assert_eq!(text("\"a\\q\t\""), "invalid escape");
        assert_eq!(text("\"a\\qb\n\""), "invalid escape");
        assert_eq!(text("\"a\\\nb\""), "invalid escape");
        assert_eq!(text("\"ab\n\""), "unterminated string");
        assert_eq!(text("\"ab\\"), "unterminated string");
        assert_eq!(text("\"a\tb"), "control character");
    }

    #[test]
    fn comments() {
        assert_eq!(kinds("// x\n1"), [SyntaxKind::LineComment, SyntaxKind::Dec]);
        assert_eq!(
            kinds("/* a * / */1"),
            [SyntaxKind::BlockComment, SyntaxKind::Dec]
        );
        assert_eq!(
            kinds("/* a /* b */ c */"),
            [
                SyntaxKind::BlockComment,
                SyntaxKind::Ident,
                SyntaxKind::Star,
                SyntaxKind::Slash
            ]
        );
    }

    #[test]
    fn longest_match() {
        use SyntaxKind::*;
        assert_eq!(kinds(">>"), [Shr]);
        assert_eq!(kinds(":="), [ColonEq]);
        assert_eq!(kinds("+%"), [PlusPercent]);
        assert_eq!(kinds(".."), [DotDot]);
        assert_eq!(kinds("::"), [ColonColon]);
        assert_eq!(kinds("->"), [Arrow]);
        assert_eq!(kinds("=>"), [FatArrow]);
        assert_eq!(kinds("==>"), [EqEq, Gt]);
        assert_eq!(kinds("Op::Add"), [Ident, ColonColon, Ident]);
        assert_eq!(kinds(">>>"), [Shr, Gt]);
        assert_eq!(kinds("a.b"), [Ident, Dot, Ident]);
        assert_eq!(kinds("<<= "), [Shl, Eq]);
        assert_eq!(kinds("@TypeOf"), [At, Ident]);
        assert_eq!(kinds("a##b"), [Ident, HashHash, Ident]);
    }

    #[test]
    fn a_single_hash_is_an_error() {
        let offsets =
            |s: &str| -> Vec<usize> { lex(s, DEPTH).errors.iter().map(|e| e.offset).collect() };
        assert_eq!(offsets("a ### b"), [4]);
        assert_eq!(offsets("a # # b"), [2, 4]);
        assert_eq!(offsets("a ## b"), Vec::<usize>::new());
    }

    #[test]
    fn errors_are_data() {
        let lexed = lex("a $ \"x\n/* y", DEPTH);
        let found: Vec<_> = lexed.errors.iter().map(|e| (e.code, e.offset)).collect();
        assert_eq!(found, [("S001", 2), ("S001", 4), ("S001", 7)]);
        let joined: String = lexed
            .tokens
            .iter()
            .map(|t| &"a $ \"x\n/* y"[t.range.clone()])
            .collect();
        assert_eq!(joined, "a $ \"x\n/* y");
    }

    /// The offsets of the lexical errors with the syntax depth 3.
    fn errors_at_depth_3(input: &str) -> Vec<usize> {
        lex(input, 3).errors.iter().map(|e| e.offset).collect()
    }

    #[test]
    fn brackets_nest_at_most_the_depth() {
        assert!(errors_at_depth_3("([{}])").is_empty());
        assert!(errors_at_depth_3("(((  ))) (((  )))").is_empty());
        // The 4th bracket is the first above the depth, for each mix of kinds.
        assert_eq!(errors_at_depth_3("((((  ))))"), [3]);
        assert_eq!(errors_at_depth_3("[{(["), [3]);
        let lexed = lex("{{{{", 3);
        assert_eq!(lexed.tokens[3].kind, SyntaxKind::Error);
    }

    #[test]
    fn only_the_first_bracket_above_the_depth_is_an_error() {
        let lexed = lex("(((((((", 3);
        assert_eq!(lexed.errors.len(), 1);
        let error_tokens = lexed.tokens.iter().filter(|t| t.kind == SyntaxKind::Error);
        assert_eq!(error_tokens.count(), 4);
    }

    #[test]
    fn a_closing_bracket_without_an_opener_does_not_hide_an_excess() {
        assert_eq!(errors_at_depth_3(")))] (((("), [8]);
        // A closer of another kind closes nothing, so the excess stays visible.
        assert_eq!(errors_at_depth_3("{ ) { ) { ) {"), [12]);
        assert_eq!(errors_at_depth_3("( ] ( ] ( ] ("), [12]);
        // Closing the innermost bracket makes room.
        assert!(errors_at_depth_3("((()))((()))").is_empty());
    }

    #[test]
    fn a_million_open_brackets_lex_in_linear_time() {
        let lexed = lex(&"(".repeat(1_000_000), DEPTH);
        assert_eq!(lexed.errors.len(), 1);
        assert_eq!(lexed.errors[0].offset, DEPTH);
    }

    proptest! {
        #[test]
        fn lossless_and_total(input in any::<String>()) {
            let lexed = lex(&input, DEPTH);
            let mut end = 0;
            for token in &lexed.tokens {
                prop_assert_eq!(token.range.start, end);
                prop_assert!(token.range.end > end);
                end = token.range.end;
            }
            prop_assert_eq!(end, input.len());
            let joined: String = lexed.tokens.iter().map(|t| &input[t.range.clone()]).collect();
            prop_assert_eq!(joined, input);
        }

        #[test]
        fn lossless_on_source_like_text(input in "[a-z0-9_ \\n\"/*\\\\@:=<>+%.&|!{}()\\[\\]-]{0,80}") {
            let lexed = lex(&input, DEPTH);
            let joined: String = lexed.tokens.iter().map(|t| &input[t.range.clone()]).collect();
            prop_assert_eq!(joined, input);
        }

        #[test]
        fn digits_with_separators_are_one_number(
            body in "(([0-9]_?)*[0-9])|(0x([0-9a-fA-F]_?)*[0-9a-fA-F])|(0b([01]_?)*[01])",
        ) {
            let lexed = lex(&body, DEPTH);
            prop_assert_eq!(lexed.tokens.len(), 1);
            prop_assert!(lexed.errors.is_empty());
        }
    }
}
