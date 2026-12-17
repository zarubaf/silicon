// SPDX-License-Identifier: Apache-2.0
//! The error sites of the front ends: the places that build a diagnostic with a code.
//!
//! A Lean site is a `fail` or `report` call, a `typeError` call, a `(.Sxxx, "...")` pair,
//! `⟨.Sxxx, ...⟩`, a `code := ...` field, an `Error.mk` call, or a lexer `⟨pos, .error ...⟩` token.
//! A Rust site is a `type_error(...)`, `syntax_error(...)` or `syntax_error_at(...)` call, a
//! `fail(...)` or `report(...)` call, the message of a lexer `SyntaxKind::Error`, an
//! `Error { ... }` literal, or the bracket group that holds a `Code::Sxxx,` argument or field. A
//! `fn` definition of one of these names is no call. A site whose code is a variable has the code
//! `Sxxx`.
//!
//! A site that has no literal and no message helper is reported: only an inventory line silences
//! it. The text of such a Lean site is read only when its message argument is one plain name that
//! a `let` of the same block binds just above the site (`bound_span`). A Rust site whose message
//! argument is a constant (`constant_name`) takes the constant as its one message helper: a
//! `const` or `static` in upper case, which the compiler keeps apart from the local names. Each
//! doubt reports the site. The message literals of a site are the string literals in its span.
//!
//! A message helper is a function named `…Text` in Lean or `…_text` in Rust that `VALUES` does not
//! list. The scanner finds a helper by its name anywhere in a span, also in a comment or a string:
//! such a name can only make a site unscannable. `resolve` gives a site with no literal the texts
//! of a helper when the span names exactly one message helper, the front end has exactly one
//! definition of it, and its body has a message literal. Each message helper that the body names
//! must have exactly one definition and a message literal, and must name no message helper. Then
//! the texts are the message literals of these bodies. Each other site with a message helper is
//! unscannable, also a site with a literal.

use std::collections::BTreeMap;

use anyhow::Result;
use regex::Regex;

use super::scan::{Lang, runs};

/// A name alone cannot tell a helper that formats a value for a message from a message helper.
/// Lean `partText`, `kindText`, and `patternText` each also name a message helper in another
/// namespace (`Elab.partText`, `Elab.kindText`, `Parse.patternText`), so they are in `SHARED`.
const VALUES: [(Lang, &str); 25] = [
    (Lang::Lean, "strText"),
    (Lang::Lean, "intText"),
    (Lang::Lean, "entryText"),
    (Lang::Lean, "atText"),
    (Lang::Lean, "keyText"),
    (Lang::Lean, "sideText"),
    (Lang::Lean, "partText"),
    (Lang::Lean, "kindText"),
    (Lang::Lean, "patternText"),
    (Lang::Rust, "pattern_text"),
    (Lang::Rust, "str_text"),
    (Lang::Rust, "int_text"),
    (Lang::Rust, "entry_text"),
    (Lang::Rust, "at_text"),
    (Lang::Rust, "key_text"),
    (Lang::Rust, "name_text"),
    (Lang::Rust, "sym_text"),
    (Lang::Rust, "port_text"),
    (Lang::Rust, "selector_text"),
    (Lang::Rust, "side_text"),
    (Lang::Rust, "type_text"),
    (Lang::Rust, "opnd_text"),
    (Lang::Rust, "query_part_text"),
    (Lang::Rust, "unop_text"),
    (Lang::Rust, "binop_text"),
];

/// The Lean value helpers of `VALUES` whose names a message helper of another namespace shares.
/// The scanner takes each qualified use, as in `Elab.partText` (or `Reflect.partText`), for the
/// message helper, and an unqualified use for the value helper. A site with a qualified use thus
/// names a message helper of two definitions and stays unscannable, also with a literal. The
/// residue: the text cannot tell an unqualified use of the message helper inside its own namespace
/// (`partText` in `namespace Elab`) from the value helper. No such use exists now. A new one at a
/// site with a literal reads only the literal, and one at a site with no literal stays
/// unscannable.
const SHARED: [&str; 3] = ["partText", "kindText", "patternText"];

/// A message literal at an error site, or the site itself when it has none.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Site {
    pub path: String,
    pub line: usize,
    pub code: String,
    /// The text with `{}` for each hole, or `None` when the site has no scannable literal.
    pub text: Option<String>,
    /// The message helpers that a site with no literal names, or the constant that is its message.
    pub helpers: Vec<String>,
}

/// The body of a definition of a message helper: its message literals and the message helpers
/// that it names.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Helper {
    pub texts: Vec<String>,
    pub helpers: Vec<String>,
}

/// The message helpers and the Rust constants of one front end, by name: one entry for each
/// definition of the name.
pub type Helpers = BTreeMap<String, Vec<Helper>>;

/// True when `name` is the name of a helper, of a message or of a value.
fn is_helper(name: &str, lang: Lang) -> bool {
    let suffix = match lang {
        Lang::Lean => "Text",
        Lang::Rust => "_text",
    };
    name.starts_with(|c: char| c.is_ascii_lowercase())
        && name.len() > suffix.len()
        && name.ends_with(suffix)
}

/// The message helpers that `span` names, each once, in order, without `own`.
fn helper_names(span: &str, lang: Lang, own: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    // A name after `X.` is qualified: a namespace, or a field of a structure.
    let qualified = |name: &str| {
        lang == Lang::Lean
            && SHARED.contains(&name)
            && Regex::new(&format!(r"[\w']\.{name}\b")).is_ok_and(|re| re.is_match(span))
    };
    for name in span.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
        if is_helper(name, lang)
            && name != own
            && (!VALUES.contains(&(lang, name)) || qualified(name))
            && !out.iter().any(|n| n == name)
        {
            out.push(name.to_owned());
        }
    }
    out
}

/// True when `span` names a helper, of a message or of a value.
fn names_a_helper(span: &str, lang: Lang) -> bool {
    span.split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .any(|name| is_helper(name, lang))
}

/// The texts of a span that read as a message: at least two words, not counting the holes.
fn messages(span: &str, lang: Lang) -> Vec<String> {
    runs(span, lang)
        .into_iter()
        .filter(|t| t.replace("{}", "").split_whitespace().count() >= 2)
        .collect()
}

fn sites_of(
    path: &str,
    line: usize,
    code: &str,
    span: &str,
    lang: Lang,
    report_bare: bool,
) -> Vec<Site> {
    let found = messages(span, lang);
    let helpers = helper_names(span, lang, "");
    let make = |text, helpers| Site {
        path: path.to_owned(),
        line,
        code: code.to_owned(),
        text,
        helpers,
    };
    if found.is_empty() || !helpers.is_empty() {
        // Only a site with no literal can take the texts of a helper.
        let helpers = if runs(span, lang).is_empty() {
            helpers
        } else {
            Vec::new()
        };
        return if report_bare || names_a_helper(span, lang) {
            vec![make(None, helpers)]
        } else {
            vec![]
        };
    }
    found
        .into_iter()
        .map(|t| make(Some(t), Vec::new()))
        .collect()
}

/// The texts of a site with no literal, or `None` when the site is unscannable.
fn texts_of(site: &Site, helpers: &Helpers) -> Option<Vec<String>> {
    // The one definition of `name`, when it has a message literal.
    let read = |name: &String| match helpers.get(name).map(Vec::as_slice) {
        Some([h]) if !h.texts.is_empty() => Some(h),
        _ => None,
    };
    let [name] = site.helpers.as_slice() else {
        return None;
    };
    let helper = read(name)?;
    let mut texts = helper.texts.clone();
    for inner in &helper.helpers {
        let callee = read(inner)?;
        if !callee.helpers.is_empty() {
            return None;
        }
        texts.extend(callee.texts.iter().cloned());
    }
    Some(texts)
}

/// Replaces each site with no literal that `texts_of` reads with one site for each of its texts.
pub fn resolve(sites: Vec<Site>, helpers: &Helpers) -> Vec<Site> {
    let mut out = Vec::new();
    for site in sites {
        match texts_of(&site, helpers) {
            Some(texts) => out.extend(texts.into_iter().map(|t| Site {
                text: Some(t),
                helpers: Vec::new(),
                ..site.clone()
            })),
            None => out.push(site),
        }
    }
    out
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// The span of a Lean construct that starts at the byte `at` of the line `i`: the line from `at`,
/// and the lines below up to the next line that is not blank and not deeper.
fn lean_span(src: &str, lines: &[&str], i: usize, at: usize) -> String {
    let line = lines[i];
    let from = src[..at].rfind('\n').map_or(0, |n| n + 1);
    let mut span = line[at - from..].to_owned();
    let floor = indent(line);
    for next in &lines[i + 1..] {
        if !next.trim().is_empty() && indent(next) <= floor {
            break;
        }
        span.push('\n');
        span.push_str(next);
    }
    span.truncate(span.trim_end().len());
    span
}

/// The message helpers that a Lean file defines. The body of each has its `where` block.
pub fn lean_helpers(src: &str, out: &mut Helpers) -> Result<()> {
    let def = Regex::new(r"\bdef\s+(?:[\w.']*\.)?(\w+)")?;
    let lines: Vec<&str> = src.lines().collect();
    for m in def.captures_iter(src) {
        let name = &m[1];
        let at = m.get(0).map_or(0, |x| x.start());
        let i = src[..at].matches('\n').count();
        if !is_helper(name, Lang::Lean) || lines[i].trim_start().starts_with("--") {
            continue;
        }
        let mut span = lean_span(src, &lines, i, at);
        // A `where` block below the body defines local functions of the body.
        let below = (i + span.lines().count()..lines.len()).find(|&k| !lines[k].trim().is_empty());
        if let Some(k) = below.filter(|&k| {
            lines[k].trim_start().starts_with("where") && indent(lines[k]) == indent(lines[i])
        }) {
            span.push('\n');
            span.push_str(&lean_span(src, &lines, k, line_start(src, k)));
        }
        out.entry(name.to_owned()).or_default().push(Helper {
            texts: messages(&span, Lang::Lean),
            helpers: helper_names(&span, Lang::Lean, name),
        });
    }
    Ok(())
}

/// The byte where the line `i` of `src` starts.
fn line_start(src: &str, i: usize) -> usize {
    src.split_inclusive('\n').take(i).map(str::len).sum()
}

/// The message helpers that a Rust file defines. A declaration with no body has no text.
pub fn rust_helpers(src: &str, out: &mut Helpers) -> Result<()> {
    let def = Regex::new(r"\bfn\s+(\w+)")?;
    let c: Vec<char> = src.chars().collect();
    let (_, ends) = rust_triggers(&c);
    for m in def.captures_iter(src) {
        let name = &m[1];
        let start = m.get(0).map_or(0, |x| x.start());
        let line = &src[src[..start].rfind('\n').map_or(0, |n| n + 1)..start];
        if !is_helper(name, Lang::Rust) || line.contains("//") {
            continue;
        }
        let at = src[..m.get(0).map_or(0, |x| x.end())].chars().count();
        let helper = match body_open(&c, at).and_then(|open| Some((open, *ends.get(&open)?))) {
            Some((open, end)) => {
                let body: String = c[open..=end].iter().collect();
                Helper {
                    texts: messages(&body, Lang::Rust),
                    helpers: helper_names(&body, Lang::Rust, name),
                }
            }
            None => Helper::default(),
        };
        out.entry(name.to_owned()).or_default().push(helper);
    }
    rust_constants(src, out)
}

/// The constants of a Rust file, by name, as message helpers. A `const` or `static` of the type
/// `&str` has the message literals of its value. One of another type has no text, so a site that
/// names it stays unscannable.
fn rust_constants(src: &str, out: &mut Helpers) -> Result<()> {
    let def = Regex::new(r"\b(?:const|static)\s+([A-Z][A-Z0-9_]*)\s*:\s*([^=;]+?)\s*=")?;
    let c: Vec<char> = src.chars().collect();
    for m in def.captures_iter(src) {
        let start = m.get(0).map_or(0, |x| x.start());
        if src[src[..start].rfind('\n').map_or(0, |n| n + 1)..start].contains("//") {
            continue;
        }
        let helper = if matches!(&m[2], "&str" | "&'static str") {
            let from = src[..m.get(0).map_or(0, |x| x.end())].chars().count();
            let value: String = c[from..value_end(&c, from)].iter().collect();
            Helper {
                texts: messages(&value, Lang::Rust),
                helpers: helper_names(&value, Lang::Rust, ""),
            }
        } else {
            Helper::default()
        };
        out.entry(m[1].to_owned()).or_default().push(helper);
    }
    Ok(())
}

/// The index of the `;` that ends the Rust item whose value starts at `from`, outside strings and
/// brackets, or the end of `c`.
fn value_end(c: &[char], from: usize) -> usize {
    let mut depth = 0usize;
    let mut i = from;
    while i < c.len() {
        match c[i] {
            '"' => {
                i = skip_quoted(c, i);
                continue;
            }
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ';' if depth == 0 => return i,
            _ => {}
        }
        i += 1;
    }
    c.len()
}

/// The name of the call whose bracket opens at `open`, `Some("")` for a bracket that is a tuple,
/// or `None` for another bracket, such as a generic call `f::<T>(` or a macro `m!(`.
fn callee(c: &[char], open: usize) -> Option<String> {
    let end = c[..open]
        .iter()
        .rposition(|ch| !ch.is_whitespace())
        .map_or(0, |k| k + 1);
    let start = c[..end]
        .iter()
        .rposition(|ch| !ident_char(*ch))
        .map_or(0, |k| k + 1);
    if start < end {
        return Some(c[start..end].iter().collect());
    }
    let arm = end >= 2 && c[end - 2] == '=' && c[end - 1] == '>';
    match end.checked_sub(1).map(|k| c[k]) {
        Some('>' | '!' | ')' | ']') if !arm => None,
        _ => Some(String::new()),
    }
}

/// The constant that is the message of a Rust site with no literal. The message slot depends on
/// the reporter that the bracket group belongs to (`callee`): the third value of `fail(...)` and
/// `report(...)`, the one value of `syntax_error(...)` and `type_error(...)`, the second value of
/// `syntax_error_at(...)`, and the second value of a tuple `(Code::Sxxx, ...)` or
/// `(SyntaxKind::Error, ...)`. A bracket of another call, as in `reject_with(Code::S003, msg,
/// HINT)`, has no message slot. The value in the slot is a name in upper case, alone or in
/// `Some(...)`, with at most one `.to_owned()`, `.to_string()`, or `.into()`. So
/// `fail(Code::S017, pos, PART_TEXT.to_owned())` and `(SyntaxKind::Error,
/// Some(INVALID_CHAR.into()))` name a constant.
fn constant_name(span: &str, callee: &str) -> Option<String> {
    let inner = span.trim().strip_prefix('(')?.strip_suffix(')')?;
    let mut depth = 0usize;
    let mut cut = 0;
    let mut values = Vec::new();
    for (k, ch) in inner.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                values.push(&inner[cut..k]);
                cut = k + 1;
            }
            _ => {}
        }
    }
    values.push(&inner[cut..]);
    let mut values: Vec<&str> = values.into_iter().map(str::trim).collect();
    if values.len() > 1 && values.last() == Some(&"") {
        values.pop();
    }
    let last = match (callee, values.as_slice()) {
        ("fail" | "report", [_, _, m])
        | ("syntax_error" | "type_error", [m])
        | ("syntax_error_at", [_, m]) => *m,
        ("", [code, m]) if code.starts_with("Code::S") || *code == "SyntaxKind::Error" => *m,
        _ => return None,
    };
    let last = last
        .strip_prefix("Some(")
        .and_then(|v| v.strip_suffix(')'))
        .map_or(last, str::trim);
    let name = [".to_owned()", ".to_string()", ".into()"]
        .iter()
        .find_map(|s| last.strip_suffix(s))
        .unwrap_or(last);
    let upper = |ch: char| ch.is_ascii_uppercase() || ch.is_ascii_digit() || ch == '_';
    (name.starts_with(|ch: char| ch.is_ascii_uppercase()) && name.chars().all(upper))
        .then(|| name.to_owned())
}

/// The `{` of the body of the Rust function whose signature starts at `at`, or `None` for a
/// declaration with no body, which a `;` ends. A `;` or `{` in brackets, as in `[u8; 4]`, is part
/// of the signature.
fn body_open(c: &[char], at: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (k, ch) in c.iter().enumerate().skip(at) {
        match ch {
            '(' | '[' | '<' => depth += 1,
            ')' | ']' | '>' if c.get(k.wrapping_sub(1)) != Some(&'-') => {
                depth = depth.saturating_sub(1);
            }
            '{' if depth == 0 => return Some(k),
            ';' if depth == 0 => return None,
            _ => {}
        }
    }
    None
}

/// True when `text` has `name` as a whole identifier.
fn has_token(text: &str, name: &str) -> bool {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))
        .any(|t| t == name)
}

/// The name that is the message argument of a Lean site, when the argument is one plain name.
/// `span` starts at the trigger, and only its first line counts.
fn message_name(span: &str) -> Result<Option<String>> {
    let first = span.lines().next().unwrap_or_default();
    let name = r"([a-z][\w']*)";
    let forms = [
        // `fail code pos msg`, `report code pos msg`
        format!(r"^(?:fail|report)\s+\S+\s+(?:[\w.']+|\([^()]*\))\s+{name}\s*(?:$|[)⟩,])"),
        // `(.Sxxx, msg)`, `⟨.Sxxx, pos, msg⟩`
        format!(r"^[(⟨]\s*\.S\d{{3}}\s*,\s*(?:(?:⟨[^⟨⟩]*⟩|[^,⟨⟩()]*),\s*)?{name}\s*[⟩)]"),
        // `⟨pos, .error msg⟩`
        format!(r"^⟨[^⟨⟩,]*,\s*\.error\s+{name}\s*⟩"),
        format!(r"^typeError\s+{name}\s*(?:$|\))"),
    ];
    for form in forms {
        if let Some(m) = Regex::new(&form)?.captures(first) {
            return Ok(Some(m[1].to_owned()));
        }
    }
    Ok(None)
}

/// The span of the `let name := ...` that binds the message `name` of the site on the line `i`, or
/// `None` when the scanner cannot be sure of it. The binding must be the nearest mention of the
/// name above the site, in the same block (the same indent, no line between that is less deep),
/// and no definition, `where`, match arm, or block comment may lie between. A `let mut` is no
/// binding, so a later assignment cannot change the text. The name must not occur in the line of
/// the site before the trigger, as in `fun name =>`.
fn bound_span(
    src: &str,
    lines: &[&str],
    comment: &[bool],
    i: usize,
    at: usize,
    name: &str,
) -> Result<Option<String>> {
    let prefix = &lines[i][..at - line_start(src, i)];
    if has_token(prefix, name) {
        return Ok(None);
    }
    let stop = Regex::new(
        r"^(?:\||@\[|(?:(?:private|protected|partial|unsafe|noncomputable|nonrec)\s+)*(?:def|theorem|lemma|instance|abbrev|example|mutual|end|namespace|section|where|structure|inductive|class|opaque|termination_by|decreasing_by)\b)",
    )?;
    let bind = Regex::new(&format!(
        r"^\s*let\s+{}(?:\s*:[^=]*)?\s*:=(.*)$",
        regex::escape(name)
    ))?;
    let floor = indent(lines[i]);
    for k in (0..i).rev() {
        let (line, trimmed) = (lines[k], lines[k].trim());
        if trimmed.is_empty() || trimmed.starts_with("--") {
            continue;
        }
        if comment[k] || stop.is_match(trimmed) || indent(line) < floor {
            return Ok(None);
        }
        if has_token(line, name) {
            let Some(m) = bind.captures(line) else {
                return Ok(None);
            };
            if indent(line) != floor || has_token(&m[1], name) {
                return Ok(None);
            }
            return Ok(Some(lean_span(src, lines, k, line_start(src, k))));
        }
    }
    Ok(None)
}

/// The lines of a Lean file that a block comment `/- ... -/` holds.
fn comment_lines(lines: &[&str]) -> Vec<bool> {
    let mut depth = 0usize;
    lines
        .iter()
        .map(|line| {
            let inside = depth > 0 || line.trim_start().starts_with("/-");
            depth = (depth + line.matches("/-").count()).saturating_sub(line.matches("-/").count());
            inside
        })
        .collect()
}

/// True when the end of `before`, the part of a line before a word, is inside a string literal or
/// after a `--` comment.
fn in_string_or_comment(before: &str) -> bool {
    let mut quoted = false;
    let mut chars = before.chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            '\\' if quoted => {
                chars.next();
            }
            '"' => quoted = !quoted,
            '-' if !quoted && chars.peek() == Some(&'-') => return true,
            _ => {}
        }
    }
    quoted
}

/// The triggers of the Lean sites in `src`: the byte, the code, and whether the site is reported
/// when it has no literal. A trigger of a comment line or of `def typeError` is no site.
fn lean_starts(src: &str, lines: &[&str]) -> Result<Vec<(usize, String, bool)>> {
    let fail = Regex::new(r"\b(?:fail|report)\s+\.(S\d{3})\b")?;
    let fail_var = Regex::new(r"\b(?:fail|report)\s+[a-z][\w']*\b")?;
    let ctor = Regex::new(r"\b(?:code\s*:=|Error\.mk)\s*\.(S\d{3})\b")?;
    let ctor_var = Regex::new(r"\b(?:code\s*:=|Error\.mk)\s*[a-z][\w']*\b")?;
    let pair = Regex::new(r"[(⟨]\s*\.(S\d{3})\s*,")?;
    let pair_var = Regex::new(r"[(⟨]\s*code\s*,")?;
    let token = Regex::new(r#"⟨[^⟨⟩]*,\s*\.error\s+""#)?;
    let token_name = Regex::new(r#"⟨[^⟨⟩\n]*,\s*\.error\s+([^\s"][^\s⟩]*)"#)?;
    let type_error = Regex::new(r"\btypeError\b")?;
    let comment = comment_lines(lines);
    let line_of = |at: usize| src[..at].matches('\n').count();
    let mut starts: Vec<(usize, String, bool)> = Vec::new();
    for re in [&fail, &ctor, &pair] {
        for m in re.captures_iter(src) {
            starts.push((m.get(0).map_or(0, |x| x.start()), m[1].to_owned(), true));
        }
    }
    // A trigger that a name makes can be a word of a comment or of a string.
    let prose = |at: usize| {
        let from = src[..at].rfind('\n').map_or(0, |n| n + 1);
        comment[line_of(at)] || in_string_or_comment(&src[from..at])
    };
    for re in [&fail_var, &ctor_var] {
        for m in re.find_iter(src) {
            // A definition is no call.
            let head = &src[src[..m.start()].rfind('\n').map_or(0, |n| n + 1)..m.start()];
            if !prose(m.start()) && !head.trim_end().ends_with("def") {
                starts.push((m.start(), "Sxxx".to_owned(), true));
            }
        }
    }
    for m in pair_var.find_iter(src) {
        if !prose(m.start()) {
            starts.push((m.start(), "Sxxx".to_owned(), true));
        }
    }
    for m in token.find_iter(src) {
        starts.push((m.start(), "S001".to_owned(), false));
    }
    for m in token_name.captures_iter(src) {
        // `.error _` and a match arm `⟨p, .error msg⟩ => ...` are patterns.
        let rest = src[m.get(0).map_or(0, |x| x.end())..].trim_start();
        let arm = rest
            .strip_prefix('⟩')
            .is_some_and(|r| r.trim_start().starts_with("=>"));
        if &m[1] != "_" && !arm {
            starts.push((m.get(0).map_or(0, |x| x.start()), "S001".to_owned(), true));
        }
    }
    for m in type_error.find_iter(src) {
        starts.push((m.start(), "S010".to_owned(), true));
    }
    starts.sort();
    starts.dedup_by_key(|s| s.0);
    starts.retain(|(at, ..)| {
        let line = lines[line_of(*at)].trim_start();
        !(line.starts_with("--") || line.starts_with("def typeError"))
    });
    Ok(starts)
}

/// The sites of a Lean file. A site spans its `lean_span` from the trigger, up to the next trigger.
pub fn lean_sites(path: &str, src: &str) -> Result<Vec<Site>> {
    let lines: Vec<&str> = src.lines().collect();
    let comment = comment_lines(&lines);
    let starts = lean_starts(src, &lines)?;
    let mut out = Vec::new();
    for (k, (at, code, bare)) in starts.iter().enumerate() {
        let i = src[..*at].matches('\n').count();
        let mut span = lean_span(src, &lines, i, *at);
        if let Some((next, ..)) = starts.get(k + 1)
            && next - at < span.len()
        {
            span.truncate(next - at);
            span.truncate(span.trim_end().len());
        }
        if runs(&span, Lang::Lean).is_empty() && helper_names(&span, Lang::Lean, "").is_empty() {
            let bound = match message_name(&span)? {
                Some(name) => bound_span(src, &lines, &comment, i, *at, &name)?,
                None => None,
            };
            if let Some(bound) = bound {
                span.push('\n');
                span.push_str(&bound);
            }
        }
        out.extend(sites_of(path, i + 1, code, &span, Lang::Lean, *bare));
    }
    Ok(out)
}

/// A trigger of a Rust site: where it is, the bracket that holds it, and the code.
struct Trigger {
    at: usize,
    open: usize,
    code: String,
}

fn ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn skip_quoted(c: &[char], mut i: usize) -> usize {
    i += 1;
    while i < c.len() && c[i] != '"' {
        i += if c[i] == '\\' { 2 } else { 1 };
    }
    i + 1
}

fn prev_char(c: &[char], i: usize) -> Option<char> {
    c[..i].iter().rev().find(|ch| !ch.is_whitespace()).copied()
}

fn next_char(c: &[char], i: usize) -> Option<char> {
    c[i..].iter().find(|ch| !ch.is_whitespace()).copied()
}

fn starts(c: &[char], i: usize, s: &str) -> bool {
    s.chars()
        .enumerate()
        .all(|(k, ch)| c.get(i + k) == Some(&ch))
}

/// The index of the `(` of a call to `name` at `i`, with any whitespace before the `(`.
fn call_open(c: &[char], i: usize, name: &str) -> Option<usize> {
    if (i > 0 && ident_char(c[i - 1])) || !starts(c, i, name) {
        return None;
    }
    let after = i + name.chars().count();
    let skip = c[after..].iter().take_while(|x| x.is_whitespace()).count();
    (c.get(after + skip) == Some(&'(')).then_some(after + skip)
}

/// True when `SyntaxKind::Error,` at `i` has a message expression after it, which is `None`
/// for a token that needs no message.
fn lexer_error_message(c: &[char], i: usize) -> bool {
    let name = "SyntaxKind::Error";
    if (i > 0 && ident_char(c[i - 1])) || !starts(c, i, name) {
        return false;
    }
    let j = i + name.len();
    let mut rest = c[j..].iter().skip_while(|x| x.is_whitespace());
    if rest.next() != Some(&',') {
        return false;
    }
    let tail: String = rest.skip_while(|x| x.is_whitespace()).take(4).collect();
    !tail.is_empty() && tail != "None"
}

/// True when the word before `i` is `word`.
fn after_word(c: &[char], i: usize, word: &str) -> bool {
    let before: String = c[..i].iter().collect();
    let before = before.trim_end();
    before.ends_with(word)
        && !before[..before.len() - word.len()]
            .chars()
            .next_back()
            .is_some_and(ident_char)
}

/// The code of the `Error { ... }` literal that `span` is, when it is no literal `Code::Sxxx`. A
/// `code` field with no value, or with a value that is not `Code::...`, is a variable code.
fn variable_code_field(span: &str) -> Result<bool> {
    let field = Regex::new(r"\bcode\b\s*(?:(,|\})|:\s*(\S+))")?;
    Ok(field
        .captures_iter(span)
        .any(|m| m.get(1).is_some() || m.get(2).is_some_and(|v| !v.as_str().starts_with("Code::"))))
}

/// True when the text from `i` starts with `Code::`, after any whitespace.
fn starts_with_code(c: &[char], i: usize) -> bool {
    let skip = c[i..].iter().take_while(|x| x.is_whitespace()).count();
    starts(c, i + skip, "Code::")
}

/// True when the `Code::Sxxx` at `i` is an argument or a field of the group at `open`: after `(` or
/// `:`, or after `,` in a tuple. A call with the code as an argument, such as `place_at(pos,
/// Code::S008, x)`, passes the code on and is no site.
fn code_in_group(c: &[char], i: usize, open: usize) -> bool {
    match prev_char(c, i) {
        Some('(' | ':') => true,
        Some(',') => {
            c[open] == '('
                && !prev_char(c, open).is_some_and(|p| ident_char(p) || p == '>' || p == '!')
        }
        _ => false,
    }
}

/// A `fail(...)` or `report(...)` call, or an `Error { ... }` literal, at `i`, and the index where
/// the scan goes on. `rust_sites` keeps a literal only when its code is a variable. The call of a
/// `Code::Sxxx` argument is a trigger of its own, and a definition is no call.
fn variable_code_trigger(c: &[char], i: usize) -> Option<(Trigger, usize)> {
    if let Some(open) = call_open(c, i, "fail").or_else(|| call_open(c, i, "report"))
        && !after_word(c, i, "fn")
        && !starts_with_code(c, open + 1)
    {
        let code = "Sxxx".to_owned();
        return Some((Trigger { at: i, open, code }, open));
    }
    let literal = starts(c, i, "Error")
        && (i == 0 || !ident_char(c[i - 1]))
        && !c.get(i + 5).copied().is_some_and(ident_char)
        && next_char(c, i + 5) == Some('{')
        && ![
            "struct", "enum", "impl", "for", "trait", "type", "use", "->",
        ]
        .iter()
        .any(|w| after_word(c, i, w));
    literal.then(|| {
        let open = i + 5 + c[i + 5..].iter().take_while(|x| x.is_whitespace()).count();
        let code = "?".to_owned();
        (Trigger { at: i, open, code }, i + 5)
    })
}

/// The triggers of a Rust file, and the end of each bracket that is open at a trigger.
fn rust_triggers(c: &[char]) -> (Vec<Trigger>, std::collections::HashMap<usize, usize>) {
    let mut triggers = Vec::new();
    let mut ends = std::collections::HashMap::new();
    let mut stack: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < c.len() {
        let ch = c[i];
        if starts(c, i, "//") {
            while i < c.len() && c[i] != '\n' {
                i += 1;
            }
        } else if starts(c, i, "/*") {
            while i < c.len() && !starts(c, i, "*/") {
                i += 1;
            }
            i += 2;
        } else if ch == '"' {
            i = skip_quoted(c, i);
        } else if ch == '\'' {
            i += if c.get(i + 1) == Some(&'\\') {
                c[i + 2..]
                    .iter()
                    .position(|x| *x == '\'')
                    .map_or(1, |n| n + 3)
            } else if c.get(i + 2) == Some(&'\'') {
                3
            } else {
                1
            };
        } else if matches!(ch, '(' | '[' | '{') {
            stack.push(i);
            i += 1;
        } else if matches!(ch, ')' | ']' | '}') {
            if let Some(open) = stack.pop() {
                ends.insert(open, i);
            }
            i += 1;
        } else if let Some((trigger, next)) = variable_code_trigger(c, i) {
            triggers.push(trigger);
            i = next;
        } else if let Some(open) = call_open(c, i, "type_error").filter(|_| !after_word(c, i, "fn"))
        {
            triggers.push(Trigger {
                at: i,
                open,
                code: "S010".to_owned(),
            });
            i = open;
        } else if let Some(open) = call_open(c, i, "syntax_error_at")
            .or_else(|| call_open(c, i, "syntax_error"))
            .filter(|_| !after_word(c, i, "fn"))
        {
            triggers.push(Trigger {
                at: i,
                open,
                code: "S001".to_owned(),
            });
            i = open;
        } else if lexer_error_message(c, i)
            && let Some(&open) = stack.last()
        {
            triggers.push(Trigger {
                at: i,
                open,
                code: "S001".to_owned(),
            });
            i += "SyntaxKind::Error".len();
        } else if (i == 0 || !ident_char(c[i - 1])) && starts(c, i, "Code::S") {
            let digits: String = c[i + 7..].iter().take(3).collect();
            let after = i + 7 + 3;
            if digits.len() == 3
                && digits.chars().all(|d| d.is_ascii_digit())
                && matches!(next_char(c, after), Some(',' | '}' | ')'))
                && let Some(&open) = stack.last()
                && code_in_group(c, i, open)
            {
                triggers.push(Trigger {
                    at: i,
                    open,
                    code: format!("S{digits}"),
                });
            }
            i += 7;
        } else {
            i += 1;
        }
    }
    (triggers, ends)
}

/// The sites of the non-test code of a Rust file. The span of a site leaves out the bracket group
/// of each site inside it, so that a site never takes the literal of another one.
pub fn rust_sites(path: &str, src: &str) -> Vec<Site> {
    let c: Vec<char> = src.chars().collect();
    let (triggers, ends) = rust_triggers(&c);
    let mut seen = std::collections::HashSet::new();
    let mut kept: Vec<(Trigger, usize)> = Vec::new();
    for mut t in triggers {
        let Some(&end) = ends.get(&t.open) else {
            continue;
        };
        if t.code == "?" {
            let span: String = c[t.open..=end].iter().collect();
            if !variable_code_field(&span).unwrap_or(true) {
                continue;
            }
            "Sxxx".clone_into(&mut t.code);
        }
        if seen.insert(t.open) {
            kept.push((t, end));
        }
    }
    let mut out = Vec::new();
    for (t, end) in &kept {
        let span: String = (t.open..=*end)
            .map(|k| {
                let inside = kept
                    .iter()
                    .any(|(o, e)| o.open > t.open && k >= o.open && k <= *e);
                if inside && c[k] != '\n' { ' ' } else { c[k] }
            })
            .collect();
        let line = 1 + c[..t.at].iter().filter(|x| **x == '\n').count();
        let mut found = sites_of(path, line, &t.code, &span, Lang::Rust, true);
        if let [site] = found.as_mut_slice()
            && site.text.is_none()
            && site.helpers.is_empty()
            && runs(&span, Lang::Rust).is_empty()
            && !names_a_helper(&span, Lang::Rust)
            && let Some(name) = callee(&c, t.open).and_then(|f| constant_name(&span, &f))
        {
            site.helpers = vec![name];
        }
        out.extend(found);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn texts(sites: &[Site]) -> Vec<(String, Option<String>)> {
        sites
            .iter()
            .map(|s| (s.code.clone(), s.text.clone()))
            .collect()
    }

    #[test]
    fn a_lean_site_spans_its_continuation_lines() {
        let src = "def f :=\n  if a then fail .S010 p s!\"`{x}` is a memory, \" ++\n    \"not data\"\n  else fail .S017 s partText\n  -- fail .S001 p \"no\"\n  x\n";
        let got = lean_sites("a.lean", src).unwrap();
        assert_eq!(
            texts(&got),
            [
                (
                    "S010".to_owned(),
                    Some("`{}` is a memory, not data".to_owned())
                ),
                ("S017".to_owned(), None),
            ]
        );
        assert_eq!((got[0].line, got[1].line), (2, 4));
    }

    #[test]
    fn a_trigger_split_over_lines_is_a_site() {
        let rs = "fn f() {\n    (\n        SyntaxKind::Error,\n        Some(\"invalid character in string\".into()),\n    )\n}\n";
        let got = rust_sites("lexer.rs", rs);
        assert_eq!(
            texts(&got),
            [(
                "S001".to_owned(),
                Some("invalid character in string".to_owned())
            )]
        );
        let rs = "x(\n  SyntaxKind::Error,\n  first.then(|| Some(\"two words\".into())),\n)\n";
        assert_eq!(
            texts(&rust_sites("l.rs", rs)),
            [("S001".to_owned(), Some("two words".to_owned()))]
        );
        assert!(rust_sites("l.rs", "x(SyntaxKind::Error, None)").is_empty());
        let rs = "syntax_error\n(\"expected a type\")";
        assert_eq!(rust_sites("p.rs", rs).len(), 1);
        let lean = "def f :=\n  fail\n    .S010 p \"two words here\"\n";
        assert_eq!(
            texts(&lean_sites("a.lean", lean).unwrap()),
            [("S010".to_owned(), Some("two words here".to_owned()))]
        );
    }

    #[test]
    fn a_site_has_the_texts_of_its_message_helper() {
        let defs = "def nameText (s : String) : String :=\n  s!\"`{strText s}` is bad; \" ++\n    \"rename it\"\n\ndef strText (s : String) : String :=\n  s!\"{s.take 64}...\"\n";
        let mut helpers = Helpers::new();
        lean_helpers(defs, &mut helpers).unwrap();
        let twice = "def twoText := \"one text\"\ndef twoText := \"another text\"\n";
        lean_helpers(twice, &mut helpers).unwrap();
        let src = "def f :=\n  fail .S022 p (nameText (strText x))\n  else fail .S016 p (g.change x)\n  .error (.S015, otherText)\n  fail .S014 p s!\"error: {strText m}\"\n  fail .S017 p (A.twoText x)\n";
        let got = resolve(lean_sites("a.lean", src).unwrap(), &helpers);
        assert_eq!(
            texts(&got),
            [
                ("S022".to_owned(), Some("`{}` is bad; rename it".to_owned())),
                ("S016".to_owned(), None),
                ("S015".to_owned(), None),
                ("S014".to_owned(), None),
                ("S017".to_owned(), None),
            ]
        );
        assert_eq!(got[2].helpers, ["otherText"]);
        assert!(got[3].helpers.is_empty());
        assert_eq!(got[4].helpers, ["twoText"]);
        let rs = "pub(crate) fn fit_text(t: &Ty, n: &Int) -> String {\n    if t.nat() {\n        format!(\"{} is not a Nat\", int_text(n))\n    } else {\n        format!(\"{n} does not fit {t}\")\n    }\n}\n";
        let mut helpers = Helpers::new();
        rust_helpers(rs, &mut helpers).unwrap();
        let src = "fn f() {\n    fail(Code::S012, kp, ops::fit_text(&Ty::Nat, i))\n}\n";
        let got = resolve(rust_sites("b.rs", src), &helpers);
        assert_eq!(
            texts(&got),
            [
                ("S012".to_owned(), Some("{} is not a Nat".to_owned())),
                ("S012".to_owned(), Some("{} does not fit {}".to_owned())),
            ]
        );
        assert_eq!(got[1].line, 2);
    }

    fn lean_texts(src: &str) -> Vec<(String, Option<String>)> {
        texts(&lean_sites("a.lean", src).unwrap())
    }

    #[test]
    fn a_bare_site_reads_the_let_binding_just_above_it() {
        let src = "def a :=\n  let msg := s!\"the top takes {n} argument(s), but it has {m}\"\n  (#[], .error ⟨.S007, p, msg⟩)\n\ndef b :=\n  let text : String :=\n    s!\"`{n}` is not declared; \" ++\n      \"declare it\"\n  recordUnknown ⟨.S003, pos, text⟩\n\ndef c (pos : Pos) : M Unit :=\n  let msg := \"a `comptime fn` has no port\"\n  report .S006 pos msg\n\ndef d (t : Token) :=\n  let msg := \"brackets nest too deep\"\n  (some ⟨t.pos, .error msg⟩, d)\n\ndef e :=\n  let msg := \"the name is bad\"\n  typeError msg\n\ndef f :=\n  let msg := \"the design is cyclic\"\n  .error (.source ⟨.S020, ⟨e.pos.line, e.pos.col⟩, msg⟩)\n";
        assert_eq!(
            lean_texts(src),
            [
                (
                    "S007".to_owned(),
                    Some("the top takes {} argument(s), but it has {}".to_owned())
                ),
                (
                    "S003".to_owned(),
                    Some("`{}` is not declared; declare it".to_owned())
                ),
                (
                    "S006".to_owned(),
                    Some("a `comptime fn` has no port".to_owned())
                ),
                ("S001".to_owned(), Some("brackets nest too deep".to_owned())),
                ("S010".to_owned(), Some("the name is bad".to_owned())),
                ("S020".to_owned(), Some("the design is cyclic".to_owned())),
            ]
        );
        let helper = "def domainText : String := \"the domain is not a value; name a type\"\n";
        let src = "def a :=\n  let msg := domainText\n  recordUnknown ⟨.S003, pos, msg⟩\n";
        assert_eq!(
            lean_resolved(helper, src),
            found(&["the domain is not a value; name a type"], "S003")
        );
    }

    /// Each source has a binding with a literal that the site must not take.
    fn assert_reported(sources: &[&str]) {
        for (n, src) in sources.iter().enumerate() {
            let got = lean_texts(src);
            assert_eq!(got.len(), 1, "{n}: {got:?}");
            assert_eq!(got[0].1, None, "{n}: {got:?}");
        }
    }

    #[test]
    fn a_binding_in_another_match_arm_is_no_binding() {
        assert_reported(&[
            "def f :=\n  match x with\n  | .a =>\n    let msg := \"two words here\"\n    g msg\n  | .b msg =>\n    report .S003 pos msg\n",
            "def f :=\n  match x with\n  | .a =>\n    let msg := \"two words here\"\n    g msg\n  | .b msg => report .S003 pos msg\n",
        ]);
    }

    #[test]
    fn a_name_that_a_binder_shadows_is_no_binding() {
        assert_reported(&[
            "def f :=\n  let msg := \"two words here\"\n  xs.map fun msg => report .S003 pos msg\n",
            "def f :=\n  let msg := \"two words here\"\n  xs.map fun msg =>\n    report .S003 pos msg\n",
            "def f :=\n  let msg := \"two words here\"\n  let msg := describe msg\n  report .S003 pos msg\n",
            "def f :=\n  let msg := \"two words here\"\n  let ⟨msg, _⟩ := g x\n  report .S003 pos msg\n",
        ]);
    }

    #[test]
    fn a_let_mut_is_no_binding() {
        assert_reported(&[
            "def f :=\n  let mut msg := \"one text here\"\n  if c then\n    msg := s!\"{x} is another text\"\n  report .S003 pos msg\n",
            "def f :=\n  let mut msg := \"one text here\"\n  report .S003 pos msg\n",
        ]);
    }

    #[test]
    fn a_binding_of_a_neighbour_definition_is_no_binding() {
        assert_reported(&[
            "mutual\n  def a :=\n    let msg := \"two words here\"\n    msg\n  def b (msg : String) :=\n    report .S003 pos msg\nend\n",
            "mutual\n  def a :=\n    let msg := \"two words here\"\n    msg\n  def b (msg : String) := report .S003 pos msg\nend\n",
            "def a :=\n  let msg := \"two words here\"\n  g msg\nwhere h (msg : String) :=\n  report .S003 pos msg\n",
        ]);
    }

    #[test]
    fn a_binding_of_a_closed_block_is_no_binding() {
        assert_reported(&[
            "def f :=\n  if c then\n    let msg := \"two words here\"\n    g msg\n  else\n    report .S003 pos msg\n",
            "def f :=\n  if c then\n    let msg := \"two words here\"\n    g msg\n  else report .S003 pos msg\n",
        ]);
    }

    #[test]
    fn a_site_reads_only_the_binding_of_its_message() {
        assert_reported(&[
            "def f (msg : String) :=\n  let note := \"two words here\"\n  report .S003 pos msg\n",
            "def f (msg : String) :=\n  let pos := mk \"two words here\"\n  recordUnknown ⟨.S003, pos, msg⟩\n",
            "def f (msg : String) :=\n  let pos := mk \"two words here\"\n  fail .S003 pos msg\n",
            "def f :=\n  let msg := \"two words here\"\n  report .S003 pos (g msg)\n",
        ]);
        let src = "def f :=\n  let msg := \"two words here\"\n  let pos := g x\n  recordUnknown ⟨.S003, pos, msg⟩\n";
        assert_eq!(
            lean_texts(src),
            [("S003".to_owned(), Some("two words here".to_owned()))]
        );
    }

    #[test]
    fn a_bare_site_that_the_scanner_cannot_follow_is_reported() {
        assert_reported(&[
            "def a (msg : String) :=\n  recordUnknown ⟨.S003, pos, msg⟩\n",
            "def a :=\n  report .S007 pos (structArity k got)\n",
            "def a :=\n  let msg := describe x\n  report .S008 pos msg\n",
            "def a :=\n  let msg := if c then domainText else \"two words here\"\n  recordUnknown ⟨.S003, pos, msg⟩\n",
            "def a :=\n  | some ⟨p, .error msg⟩ => some ⟨.S001, p, msg⟩\n",
        ]);
    }

    #[test]
    fn a_site_with_a_variable_code_is_reported_or_read() {
        let src = "def f :=\n  fail code p \"the root of a place is a `let mut` local\"\n  report c p msg\n  fail .S010 p \"two words here\"\n";
        assert_eq!(
            lean_texts(src),
            [
                (
                    "Sxxx".to_owned(),
                    Some("the root of a place is a `let mut` local".to_owned())
                ),
                ("Sxxx".to_owned(), None),
                ("S010".to_owned(), Some("two words here".to_owned())),
            ]
        );
        // A definition, a comment, and a docstring are no call.
        let src = "def fail (code : ErrorCode) (pos : Pos) (msg : String) : M α := x\n-- fail code p msg\n/-! A call `fail code p msg` stops.\nit does fail code here -/\ndef g := 1\n";
        assert!(lean_texts(src).is_empty());
    }

    #[test]
    fn a_site_with_a_break_or_a_field_form_is_visible() {
        let src = "def f :=\n  .error ⟨\n    .S010, p, \"two words here\"⟩\n  .error (\n    .S011, \"three words here\")\n  .error ⟨ .S012, p, \"four words here\"⟩\n  { e with code := .S013, msg := \"five words here\" }\n  Error.mk .S014 p \"six words here\"\n  { e with code := c, msg := m }\n  Error.mk c p m\n";
        assert_eq!(
            lean_texts(src),
            [
                ("S010".to_owned(), Some("two words here".to_owned())),
                ("S011".to_owned(), Some("three words here".to_owned())),
                ("S012".to_owned(), Some("four words here".to_owned())),
                ("S013".to_owned(), Some("five words here".to_owned())),
                ("S014".to_owned(), Some("six words here".to_owned())),
                ("Sxxx".to_owned(), None),
                ("Sxxx".to_owned(), None),
            ]
        );
    }

    #[test]
    fn a_lexer_token_with_a_name_or_an_expression_is_visible() {
        let src = "def f :=\n  some ⟨p, .error invalidChar⟩\n  ⟨s, .error (if c then \"unterminated string\" else \"control character\")⟩\n  | some t@⟨_, .error _⟩ => t\n";
        assert_eq!(
            lean_texts(src),
            [
                ("S001".to_owned(), None),
                ("S001".to_owned(), Some("unterminated string".to_owned())),
                ("S001".to_owned(), Some("control character".to_owned())),
            ]
        );
    }

    #[test]
    fn a_rust_site_with_a_variable_code_is_visible() {
        let rs = "fn place_at(code: Code) -> Res {\n    let bad = || fail(code, pos, \"the root of a place is a `let mut` local\".to_owned());\n    self.report(c, off, msg);\n    fail(Code::S010, pos, \"two words here\".into());\n    Err(Error { code, pos, message })\n    Err(Error { code: Code::S011, pos, message: \"three words here\".into() })\n    Err(Error { pos, code: kind, message })\n}\nfn fail(code: Code, pos: Pos) -> Res {}\nfn report(&mut self, code: Code) {}\npub struct Error {\n    pub code: Code,\n}\nimpl Error {\n    fn new() {}\n}\n";
        let got = rust_sites("a.rs", rs);
        assert_eq!(
            texts(&got),
            [
                (
                    "Sxxx".to_owned(),
                    Some("the root of a place is a `let mut` local".to_owned())
                ),
                ("Sxxx".to_owned(), None),
                ("S010".to_owned(), Some("two words here".to_owned())),
                ("Sxxx".to_owned(), None),
                ("S011".to_owned(), Some("three words here".to_owned())),
                ("Sxxx".to_owned(), None),
            ]
        );
    }

    #[test]
    fn two_sites_on_one_line_each_have_their_own_span() {
        let src = "def f :=\n  if a then report .S003 p msg else report .S007 p \"two words here\"\n  if a then fail .S003 p msg else fail .S004 p \"three words here\"\n  if a then (.S003, msg) else (.S005, \"four words here\")\n  if a then ⟨.S003, p, msg⟩ else ⟨.S006, p, \"five words here\"⟩\n";
        assert_eq!(
            lean_texts(src),
            [
                ("S003".to_owned(), None),
                ("S007".to_owned(), Some("two words here".to_owned())),
                ("S003".to_owned(), None),
                ("S004".to_owned(), Some("three words here".to_owned())),
                ("S003".to_owned(), None),
                ("S005".to_owned(), Some("four words here".to_owned())),
                ("S003".to_owned(), None),
                ("S006".to_owned(), Some("five words here".to_owned())),
            ]
        );
    }

    #[test]
    fn a_binding_in_a_block_comment_is_no_binding() {
        assert_reported(&[
            "def f :=\n  /- let msg := \"old text here\" -/\n  report .S003 pos msg\n",
            "def f :=\n  /-\n  let msg := \"old text here\"\n  -/\n  report .S003 pos msg\n",
        ]);
    }

    #[test]
    fn an_anonymous_constructor_with_a_variable_code_is_reported() {
        let src = "def report (code : ErrorCode) (pos : Pos) (msg : String) : M Unit :=\n  modify fun s => { s with err := earlier s.err ⟨code, pos, msg⟩ }\n";
        assert_eq!(lean_texts(src), [("Sxxx".to_owned(), None)]);
    }

    #[test]
    fn a_rust_error_literal_that_ends_with_its_code_and_a_tuple_with_a_code_are_sites() {
        let rs = "fn f() {\n    Err(Error { pos, message: m, code: Code::S011 })\n    raw.push((offset, Code::S001, message));\n    raw.map(|e| (e.offset, Code::S002, \"two words here\".to_owned()));\n    self.place_at(pos, Code::S008, x);\n}\n";
        assert_eq!(
            texts(&rust_sites("a.rs", rs)),
            [
                ("S011".to_owned(), None),
                ("S001".to_owned(), None),
                ("S002".to_owned(), Some("two words here".to_owned())),
            ]
        );
    }

    #[test]
    fn a_rust_definition_of_a_reporter_is_no_call() {
        let rs = "pub(crate) fn syntax_error(&mut self, message: &str) {\n    self.report(Code::S001, self.offset(), message.to_owned());\n}\nfn syntax_error_at(&mut self, offset: usize, message: &str) {}\nfn type_error(message: String) -> R {}\n";
        assert_eq!(texts(&rust_sites("p.rs", rs)), unscannable("S001"));
        // A call in the body of a `fn`, also on the line of its signature, is still a site.
        let rs = "fn f() -> u8 {\n    syntax_error(\"expected a type here\")\n}\nfn g() { type_error(\"two words here\".into()) }\n";
        assert_eq!(
            texts(&rust_sites("p.rs", rs)),
            [
                ("S001".to_owned(), Some("expected a type here".to_owned())),
                ("S010".to_owned(), Some("two words here".to_owned())),
            ]
        );
    }

    #[test]
    fn a_site_with_a_literal_reads_it_past_the_value_helpers_of_parts_and_patterns() {
        let lean = "def partText (t : Ty) : String := if c then t.text else s!\"hardware {t.text}\"\n\nnamespace Elab\ndef partText : String := \"a target is a whole resource; bind it\"\nend Elab\n";
        let src = "def f :=\n  fail .S010 q s!\"{partText t} has no field `{x}`\"\n  fail .S011 p (s!\"a static part: {sideText x} and \" ++\n    s!\"{sideText y}; give the part one value\")\n  fail .S010 qp s!\"a pattern is {kindText t}, not `{patternText q}`; write it\"\n";
        assert_eq!(
            lean_resolved(lean, src),
            [
                ("S010".to_owned(), Some("{} has no field `{}`".to_owned())),
                (
                    "S011".to_owned(),
                    Some("a static part: {} and {}; give the part one value".to_owned())
                ),
                (
                    "S010".to_owned(),
                    Some("a pattern is {}, not `{}`; write it".to_owned())
                ),
            ]
        );
        // A value name is never the message: a site with only the name stays unscannable, also
        // when one definition of the name gives a whole message.
        let src = "def f :=\n  unless t do fail .S017 s Elab.partText\n";
        assert_eq!(lean_resolved(lean, src), unscannable("S017"));
        // A qualified name is the message helper, so a site with a literal and the qualified name,
        // or with a message helper that names it, is unscannable.
        let src = "def f :=\n  fail .S017 s (s!\"two words {x}; \" ++ Elab.partText)\n";
        assert_eq!(lean_resolved(lean, src), unscannable("S017"));
        let src = "def f :=\n  fail .S010 q s!\"{Reflect.partText t} has no field `{x}`\"\n";
        assert_eq!(lean_resolved(lean, src), unscannable("S010"));
        let defs = "def aText : String := if c then \"a b\" else Elab.partText\n";
        let defs = format!("{lean}\n{defs}");
        let src = "def f :=\n  fail .S017 s aText\n";
        assert_eq!(lean_resolved(&defs, src), unscannable("S017"));
        let rs = "fn pattern_text(p: &Pattern) -> String {\n    format!(\"the pattern {p}\")\n}\n";
        let site = "fn f() {\n    fail(Code::S010, qp, format!(\"a pattern is {kind}, not `{}`; write it\", pattern_text(p)))\n}\n";
        assert_eq!(
            rust_resolved(rs, site),
            found(&["a pattern is {}, not `{}`; write it"], "S010")
        );
        let site = "fn f() {\n    fail(Code::S010, qp, pattern_text(p))\n}\n";
        assert_eq!(rust_resolved(rs, site), unscannable("S010"));
    }

    const CONSTANTS: &str = "/// The part text.\nconst PART_TEXT: &str = \"a target is a whole resource; bind the \\\n    whole resource\";\npub(crate) static WORD: &'static str = \"one; two words\";\nconst LIMIT: u32 = 4;\nconst SHORT: &str = \"word\";\n";

    #[test]
    fn a_rust_site_reads_the_string_constant_that_is_its_message() {
        let part = "a target is a whole resource; bind the whole resource";
        for site in [
            "fn f() {\n    fail(Code::S017, start, PART_TEXT.to_owned())\n}\n",
            "fn f() {\n    fail(\n        Code::S017,\n        start,\n        PART_TEXT.into(),\n    )\n}\n",
            "fn f() {\n    Err((Code::S017, PART_TEXT.to_string()))\n}\n",
        ] {
            assert_eq!(rust_resolved(CONSTANTS, site), found(&[part], "S017"));
        }
        let site = "fn f() {\n    (SyntaxKind::Error, Some(WORD.into()))\n}\n";
        assert_eq!(
            rust_resolved(CONSTANTS, site),
            found(&["one; two words"], "S001")
        );
        let site = "fn f() {\n    self.syntax_error(WORD)\n}\n";
        assert_eq!(
            rust_resolved(CONSTANTS, site),
            found(&["one; two words"], "S001")
        );
    }

    #[test]
    fn a_rust_constant_that_the_scanner_cannot_read_is_unscannable() {
        let site = |m: &str| format!("fn f() {{\n    fail(Code::S010, pos, {m})\n}}\n");
        for m in [
            // Not a `&str`, no message literal, defined nowhere.
            "LIMIT.to_string()",
            "SHORT.to_owned()",
            "OTHER.to_owned()",
            // Not the whole message: a call, a method, a field, a lower case name.
            "describe(PART_TEXT)",
            "PART_TEXT.to_uppercase()",
            "self.PART_TEXT.into()",
            "part_text_value",
        ] {
            assert_eq!(
                rust_resolved(CONSTANTS, &site(m)),
                unscannable("S010"),
                "{m}"
            );
        }
        // A constant of two definitions, and a definition in a comment that hides none.
        let twice = format!(
            "{CONSTANTS}mod m {{\n    const PART_TEXT: &str = \"another text here\";\n}}\n"
        );
        let part = site("PART_TEXT.to_owned()");
        assert_eq!(rust_resolved(&twice, &part), unscannable("S010"));
        let commented = format!("{CONSTANTS}// const PART_TEXT: &str = \"another text here\";\n");
        assert_eq!(
            rust_resolved(&commented, &part),
            found(
                &["a target is a whole resource; bind the whole resource"],
                "S010"
            )
        );
        // A constant outside the message slot of a reporter is no message.
        for other in [
            "fn f() {\n    self.reject_with(Code::S010, msg, PART_TEXT)\n}\n",
            "fn f() {\n    fail(Code::S010, PART_TEXT, msg)\n}\n",
            "fn f() {\n    Err((Code::S010, msg, PART_TEXT))\n}\n",
            "fn f() {\n    Err(wrap::<T>(Code::S010, PART_TEXT))\n}\n",
        ] {
            assert_eq!(
                rust_resolved(CONSTANTS, other),
                unscannable("S010"),
                "{other}"
            );
        }
        let arm =
            "fn f() {\n    match x {\n        _ => (Code::S010, PART_TEXT.into()),\n    }\n}\n";
        assert_eq!(
            rust_resolved(CONSTANTS, arm),
            found(
                &["a target is a whole resource; bind the whole resource"],
                "S010"
            )
        );
        // A constant in a bracket of its own is no plain message argument.
        let inner = "fn f() {\n    fail(Code::S010, pos, (PART_TEXT))\n}\n";
        assert_eq!(rust_resolved(CONSTANTS, inner), unscannable("S010"));
    }

    #[test]
    fn a_rust_site_never_takes_the_literal_of_a_site_inside_it() {
        let rs =
            "fn f() {\n    syntax_error(self.describe(fail(code, p, \"two words here\")))\n}\n";
        assert_eq!(
            texts(&rust_sites("a.rs", rs)),
            [
                ("S001".to_owned(), None),
                ("Sxxx".to_owned(), Some("two words here".to_owned())),
            ]
        );
    }

    #[test]
    fn a_name_in_a_string_or_after_a_line_comment_is_no_trigger() {
        let src = "def f :=\n  throw \"cannot report a value\"\n  s!\"we fail code here, (code, b)\"\n  g x -- report c p msg\n  g \"a \\\" fail c\" x\n";
        assert!(lean_texts(src).is_empty(), "{:?}", lean_texts(src));
        let src = "def f :=\n  g \"a\" <| fail c p \"two words here\" -- fail d p x\n";
        assert_eq!(
            lean_texts(src),
            [("Sxxx".to_owned(), Some("two words here".to_owned()))]
        );
    }

    fn rust_resolved(defs: &str, site: &str) -> Vec<(String, Option<String>)> {
        let mut helpers = Helpers::new();
        rust_helpers(defs, &mut helpers).unwrap();
        texts(&resolve(rust_sites("s.rs", site), &helpers))
    }

    fn lean_resolved(defs: &str, site: &str) -> Vec<(String, Option<String>)> {
        let mut helpers = Helpers::new();
        lean_helpers(defs, &mut helpers).unwrap();
        texts(&resolve(lean_sites("s.lean", site).unwrap(), &helpers))
    }

    fn unscannable(code: &str) -> Vec<(String, Option<String>)> {
        vec![(code.to_owned(), None)]
    }

    const RUST_VALUES: &str = "fn str_text(m: &str) -> String {\n    format!(\"{}... ({} characters)\", m, 1)\n}\nfn entry_text(x: &str, k: u32) -> String {\n    format!(\"{x}[{k}]\")\n}\n";

    #[test]
    fn a_helper_has_the_texts_of_a_helper_that_gives_its_message() {
        let rs = format!(
            "{RUST_VALUES}fn breach_text(&self, x: B) -> String {{\n    let subject = |r| match r {{\n        S::Own(s) => str_text(&entry_text(sym_text(s), 1)),\n        S::Key(s) => entry_text(sym_text(s), 2),\n    }};\n    let text = match x {{\n        B::Second(r) => format!(\"`{{}}` has a second binding; remove one\", subject(r)),\n        B::Input(k) => self.free_input_text(k),\n    }};\n    text\n}}\nfn free_input_text(&self, k: usize) -> String {{\n    let name = port.map_or_else(String::new, |q| str_text(&entry_text(q, 1)));\n    format!(\"the input `{{name}}` has no binding; bind it\")\n}}\n"
        );
        let site = "fn f() {\n    fail(Code::S018, pos, self.breach_text(x))\n}\n";
        let both = vec![
            (
                "S018".to_owned(),
                Some("`{}` has a second binding; remove one".to_owned()),
            ),
            (
                "S018".to_owned(),
                Some("the input `{}` has no binding; bind it".to_owned()),
            ),
        ];
        assert_eq!(rust_resolved(&rs, site), both);
        let lean = "def strText (m : String) : String :=\n  s!\"{m.take 64}... ({m.length} characters)\"\n\ndef breachText : Breach → String\n  | .second r => s!\"`{strText r}` has a second binding; remove one\"\n  | .input k => freeInputText k\n\ndef freeInputText (k : String) : String :=\n  let k := strText k\n  s!\"the input `{k}` has no binding; bind it\"\n";
        assert_eq!(
            lean_resolved(lean, "def f :=\n  fail .S018 p (breachText x)\n"),
            both
        );
    }

    #[test]
    fn a_helper_that_gives_an_unread_message_is_unscannable() {
        // The helper gives the text of a helper that gives the text of a third helper.
        let rs = format!(
            "{RUST_VALUES}fn a_text() -> String {{\n    match x {{\n        0 => \"one message text\".into(),\n        _ => b_text(),\n    }}\n}}\nfn b_text() -> String {{\n    if y {{ \"two message text\".into() }} else {{ c_text() }}\n}}\nfn c_text() -> String {{\n    \"three message text\".into()\n}}\n"
        );
        let site = "fn f() {\n    fail(Code::S010, pos, a_text())\n}\n";
        assert_eq!(rust_resolved(&rs, site), unscannable("S010"));
        // The helper gives the text of a helper of two definitions, or of no definition.
        let twice = "fn a_text() -> String {\n    if y { \"one message text\".into() } else { b_text() }\n}\nfn b_text() -> String {\n    \"two message text\".into()\n}\nmod m {\n    fn b_text() -> String {\n        \"another message text\".into()\n    }\n}\n";
        assert_eq!(rust_resolved(twice, site), unscannable("S010"));
        let unknown = "fn a_text() -> String {\n    if y { \"one message text\".into() } else { b_text() }\n}\n";
        assert_eq!(rust_resolved(unknown, site), unscannable("S010"));
        let lean = "def aText : Nat → String\n  | 0 => \"one message text\"\n  | _ => bText\n\ndef bText : String := if y then \"two message text\" else cText\n\ndef cText : String := \"three message text\"\n";
        assert_eq!(
            lean_resolved(lean, "def f :=\n  fail .S010 p aText\n"),
            unscannable("S010")
        );
    }

    #[test]
    fn a_rust_helper_of_two_definitions_or_no_message_is_unscannable() {
        let site = "fn f() {\n    fail(Code::S010, pos, self.a_text())\n}\n";
        let twice = "fn a_text() -> String {\n    \"one message text\".into()\n}\nmod m {\n    fn a_text() -> String {\n        \"another message text\".into()\n    }\n}\n";
        assert_eq!(rust_resolved(twice, site), unscannable("S010"));
        let bare = "fn a_text() -> String {\n    self.describe(\"word\")\n}\n";
        assert_eq!(rust_resolved(bare, site), unscannable("S010"));
    }

    #[test]
    fn a_site_that_names_two_message_helpers_is_unscannable() {
        let defs = "def aText (x : String) : String := s!\"`{x}` is one message\"\n\ndef bText (x : String) : String := s!\"`{x}` is another message\"\n\ndef entryText (x : String) : Nat → String\n  | k => s!\"{x}[{k}]\"\n";
        let src = "def f :=\n  if c then fail .S010 p (if d then aText x else bText x)\n  else fail .S011 p (bText (aText x))\n";
        assert_eq!(
            lean_resolved(defs, src),
            [("S010".to_owned(), None), ("S011".to_owned(), None)]
        );
        // A value helper is no second one, but a name in a comment is.
        let src = "def f :=\n  fail .S012 p\n    (bText (entryText x 1))\n";
        assert_eq!(
            lean_resolved(defs, src),
            found(&["`{}` is another message"], "S012")
        );
        let src = "def f :=\n  fail .S012 p\n    -- not aText\n    (bText (entryText x 1))\n";
        assert_eq!(lean_resolved(defs, src), unscannable("S012"));
        let rs = "fn a_text() -> String {\n    \"one message text\".into()\n}\nfn b_text() -> String {\n    \"two message text\".into()\n}\n";
        let site = "fn f() {\n    fail(Code::S010, pos, if c { a_text() } else { b_text() })\n}\n";
        assert_eq!(rust_resolved(rs, site), unscannable("S010"));
        let site = "fn f() {\n    fail(\n        Code::S010,\n        pos,\n        // not a_text()\n        b_text(),\n    )\n}\n";
        assert_eq!(rust_resolved(rs, site), unscannable("S010"));
    }

    #[test]
    fn a_rust_declaration_with_no_body_has_no_text() {
        let rs = "trait T {\n    fn a_text(&self) -> String;\n}\nfn other() -> String {\n    \"an unrelated text\".into()\n}\nfn b_text(a: [u8; 4]) -> String {\n    \"an array text\".into()\n}\n";
        let site = "fn f() {\n    fail(Code::S010, pos, self.a_text())\n}\n";
        assert_eq!(rust_resolved(rs, site), unscannable("S010"));
        let site = "fn f() {\n    fail(Code::S010, pos, b_text(a))\n}\n";
        assert_eq!(
            rust_resolved(rs, site),
            [("S010".to_owned(), Some("an array text".to_owned()))]
        );
    }

    fn found(texts: &[&str], code: &str) -> Vec<(String, Option<String>)> {
        texts
            .iter()
            .map(|t| (code.to_owned(), Some((*t).to_owned())))
            .collect()
    }

    #[test]
    fn a_callee_with_no_message_literal_is_unscannable() {
        let rs = r#"fn a_text() -> String {
    if y { "one message text".into() } else { b_text() }
}
fn b_text() -> String {
    self.describe(x)
}
"#;
        let site = "fn f() {\n    fail(Code::S010, pos, a_text())\n}\n";
        assert_eq!(rust_resolved(rs, site), unscannable("S010"));
        let lean = "def aText : String := if y then \"one message text\" else bText\n\ndef bText : String := describe x\n";
        assert_eq!(
            lean_resolved(lean, "def f :=\n  fail .S010 p aText\n"),
            unscannable("S010")
        );
    }

    #[test]
    fn an_unknown_helper_next_to_a_known_one_is_unscannable() {
        let rs = r#"trait T {
    fn z_text(&self) -> String;
}
fn a_text() -> String {
    "one message text".into()
}
"#;
        for other in ["y_text", "z_text"] {
            let site = format!(
                "fn f() {{\n    fail(Code::S010, pos, if c {{ a_text() }} else {{ self.{other}() }})\n}}\n"
            );
            assert_eq!(rust_resolved(rs, &site), unscannable("S010"));
        }
        let lean = "def aText : String := \"one message text\"\n";
        assert_eq!(
            lean_resolved(
                lean,
                "def f :=\n  fail .S010 p (if c then aText else yText)\n"
            ),
            unscannable("S010")
        );
    }

    #[test]
    fn a_site_with_only_value_helpers_and_no_literal_is_unscannable() {
        let rs = r#"fn int_text(n: &Int) -> String {
    if n.small() { n.to_string() } else { format!("an integer of {} bits", n.bits()) }
}
"#;
        let site = "fn f() {\n    fail(Code::S012, pos, self.describe(int_text(n)))\n}\n";
        assert_eq!(rust_resolved(rs, site), unscannable("S012"));
        let lean = "def intText (n : Int) : String :=\n  if n < 9 then toString n else s!\"an integer of {n.log2} bits\"\n";
        assert_eq!(
            lean_resolved(lean, "def f :=\n  fail .S012 p (describe (intText n))\n"),
            unscannable("S012")
        );
    }

    #[test]
    fn a_helper_in_any_position_of_a_body_is_a_message_call() {
        let rs = r#"fn a_text(k: u8) -> String {
    match k {
        0 => "one message text".into(),
        1 => format!("{}", b_text()),
        2 => String::from(c_text()),
        3 => x.map_or_else(String::new, |k| d_text(k)),
        _ => {
            let m = e_text();
            if c { m } else { format!("{m}") }
        }
    }
}
fn b_text() -> String { "the b text".into() }
fn c_text() -> String { "the c text".into() }
fn d_text(k: u8) -> String { "the d text".into() }
fn e_text() -> String { "the e text".into() }
"#;
        let site = "fn f() {\n    fail(Code::S010, pos, a_text(k))\n}\n";
        let all = [
            "one message text",
            "the b text",
            "the c text",
            "the d text",
            "the e text",
        ];
        assert_eq!(rust_resolved(rs, site), found(&all, "S010"));
        let lean = r#"def aText (k : Nat) : String :=
  match k with
  | 0 => "one message text"
  | 1 => s!"{bText}"
  | _ => (some (cText k)).getD ""

def bText : String := "the b text"

def cText (k : Nat) : String := "the c text"
"#;
        assert_eq!(
            lean_resolved(lean, "def f :=\n  fail .S010 p (aText k)\n"),
            found(&all[..3], "S010")
        );
    }

    #[test]
    fn a_lean_helper_spans_a_blank_line() {
        let lean = "def aText (c : Bool) : String :=\n  if c then \"one message text\"\n\n  else \"two message text\"\n\ndef g := 1\n";
        assert_eq!(
            lean_resolved(lean, "def f :=\n  fail .S010 p (aText c)\n"),
            found(&["one message text", "two message text"], "S010")
        );
    }

    #[test]
    fn a_lean_helper_has_the_texts_of_its_where_block() {
        let lean = r#"def Handle.aText (s : String) : Handle → String
  | .reg path => held "register" (sourceOf path)
  | .domain x =>
    s!"{s} holds the domain `{x}`, but a domain is never static; remove it from this static " ++
      "position"
where held (k r : String) : String :=
  s!"{s} holds the {k} `{r}`, but it takes only static values; pass the data through a port, " ++
    "or use it in the module that declares it"
"#;
        let site = "def f :=\n  fail .S011 p (h.aText s)\n";
        assert_eq!(
            lean_resolved(lean, site),
            found(
                &[
                    "{} holds the domain `{}`, but a domain is never static; remove it from this static position",
                    "{} holds the {} `{}`, but it takes only static values; pass the data through a port, or use it in the module that declares it",
                ],
                "S011"
            )
        );
        let other = "def aText (c : Bool) : String :=\n  if c then \"one message text\" else held\n\ndef g := held\nwhere held : String := \"two message text\"\n";
        assert_eq!(
            lean_resolved(other, site),
            found(&["one message text"], "S011")
        );
    }

    #[test]
    fn a_site_with_a_literal_and_a_message_helper_is_unscannable() {
        let rs = "fn a_text() -> String {\n    \"one message text\".into()\n}\n";
        let site = "fn f() {\n    fail(Code::S010, pos, format!(\"two words {}\", a_text()))\n}\n";
        assert_eq!(rust_resolved(rs, site), unscannable("S010"));
        let lean = "def aText : String := \"one message text\"\n";
        assert_eq!(
            lean_resolved(lean, "def f :=\n  fail .S010 p (\"two words \" ++ aText)\n"),
            unscannable("S010")
        );
    }

    #[test]
    fn a_declaration_with_no_body_counts_as_a_definition() {
        let rs = r#"trait T {
    fn a_text(&self) -> String;
}
impl T for X {
    fn a_text(&self) -> String {
        "one message text".into()
    }
}
"#;
        let site = "fn f() {\n    fail(Code::S010, pos, self.a_text())\n}\n";
        assert_eq!(rust_resolved(rs, site), unscannable("S010"));
    }

    #[test]
    fn a_rust_site_is_the_bracket_group_of_a_code_argument() {
        let src = "fn f() {\n    fail(\n        Code::S010,\n        pos,\n        format!(\"a port has {n} bits; \\\n            widen it\"),\n    );\n    let ok = code == Code::S001;\n    Err(type_error(format!(\"two words {x}\")));\n    Err((Code::S013, msg()))\n}\n";
        let got = rust_sites("a.rs", src);
        assert_eq!(
            texts(&got),
            [
                (
                    "S010".to_owned(),
                    Some("a port has {} bits; widen it".to_owned())
                ),
                ("S010".to_owned(), Some("two words {}".to_owned())),
                ("S013".to_owned(), None),
            ]
        );
        assert_eq!(got[0].line, 3);
    }
}
