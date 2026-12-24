// SPDX-License-Identifier: Apache-2.0
//! The names of section 7 of the front-end spec, as Lean `Source.Names` defines them: the core
//! name of a structural path, and the emitted module name of an `InstantiationId`.
//!
//! A name is a list of fields. The first field is a user field: a source name unchanged. Each
//! other field is a user field or a made field. `encode` joins the fields with one `$`. A made
//! field starts with a digit, so it never equals a user field. `decode` splits at each `$` and
//! reads the kind of each field from its first character. Thus `decode(encode(p)) == Some(p)`
//! for each valid name `p`.
//!
//! A call site, a version, and a temporary are `u64` values here: an elaboration within a
//! `u64` fuel makes no larger one. `decode` gives `None` for a larger number. The same holds
//! for the three numbers of the version field of a package prefix: pass 0 bounds them below
//! `2^64`. An element is a
//! natural number as in Lean, so it has no bound. A family key is a `u32`: the evaluator rejects
//! a larger key with `S012`, so `decode` gives `None` for a larger number.

use crate::int::Int;
use crate::value::{InstantiationId, Value, copy_text};
use package::sha256;

/// The roles of section 7.2: clock, reset, call result, memory response, and memory request.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Role {
    Clk,
    Rst,
    Ret,
    Rdata,
    Rvalid,
    Ren,
    Raddr,
}

const ROLES: [Role; 7] = [
    Role::Clk,
    Role::Rst,
    Role::Ret,
    Role::Rdata,
    Role::Rvalid,
    Role::Ren,
    Role::Raddr,
];

impl Role {
    #[must_use]
    pub fn text(self) -> &'static str {
        match self {
            Role::Clk => "0clk",
            Role::Rst => "0rst",
            Role::Ret => "0ret",
            Role::Rdata => "0rdata",
            Role::Rvalid => "0rvalid",
            Role::Ren => "0ren",
            Role::Raddr => "0raddr",
        }
    }
}

/// A field of a name. Each variant except `User` is a made field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Field {
    User(String),
    Int(Int),
    Call(u64),
    Version(u64),
    Bool(bool),
    Digest(String),
    Temp(u64),
    Role(Role),
    /// An array or tuple element `<k>e`. Its index is never negative.
    Elem(Int),
    /// The key of a port family entry `<k>f` (section 7.2).
    Family(u32),
    /// The version field `<M>_<m>_<p>r` of a package prefix (section 7.1): `1_8_0r` for the
    /// version `1.8.0`.
    Release(u64, u64, u64),
}

/// A name: a first user field, then the other fields in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Name {
    pub head: String,
    pub rest: Vec<Field>,
}

/// A user field is a source identifier: `[A-Za-z_][A-Za-z0-9_]*`.
#[must_use]
pub fn user_field(s: &str) -> bool {
    let mut chars = s.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn hex_digit(c: char) -> bool {
    c.is_ascii_digit() || ('a'..='f').contains(&c)
}

impl Field {
    #[must_use]
    pub fn valid(&self) -> bool {
        match self {
            Field::User(s) => user_field(s),
            Field::Digest(h) => !h.is_empty() && h.chars().all(hex_digit),
            Field::Elem(k) => !k.is_negative(),
            _ => true,
        }
    }

    #[must_use]
    pub fn encode(&self) -> String {
        match self {
            Field::User(s) => copy_text(s),
            Field::Int(n) if n.is_negative() => format!("{}n", n.neg()),
            Field::Int(n) => n.to_string(),
            Field::Call(k) => format!("{k}c"),
            Field::Version(k) => format!("{k}v"),
            Field::Bool(b) => if *b { "1b" } else { "0b" }.to_owned(),
            Field::Digest(h) => format!("0h{h}"),
            Field::Temp(k) => format!("{k}t"),
            Field::Role(r) => r.text().to_owned(),
            Field::Elem(k) => format!("{k}e"),
            Field::Family(k) => format!("{k}f"),
            Field::Release(a, b, c) => format!("{a}_{b}_{c}r"),
        }
    }
}

impl Name {
    /// A valid name has only valid fields. Only a valid name has the round trip.
    #[must_use]
    pub fn valid(&self) -> bool {
        user_field(&self.head) && self.rest.iter().all(Field::valid)
    }

    /// True for a name with one field that equals a core keyword. It gets the field `0k`.
    #[must_use]
    pub fn keyword(&self) -> bool {
        self.rest.is_empty() && core_ir::text::is_keyword(&self.head)
    }

    /// The byte length of `encode`, known in time linear in the number of fields.
    #[must_use]
    pub fn byte_size(&self) -> u64 {
        if self.keyword() {
            return self.head.len() as u64 + 3;
        }
        let mut n = self.head.len() as u64;
        for f in &self.rest {
            n += 1 + f.encode().len() as u64;
        }
        n
    }
}

/// The core name: the fields joined with `$`, and `0k` after a keyword alone.
#[must_use]
pub fn encode(p: &Name) -> String {
    let mut out = String::new();
    write_encoded(p, &mut out).unwrap_or_default();
    out
}

/// Writes `encode(p)` into `out`.
pub(crate) fn write_encoded(p: &Name, out: &mut impl std::fmt::Write) -> std::fmt::Result {
    out.write_str(&p.head)?;
    if p.keyword() {
        return out.write_str("$0k");
    }
    for f in &p.rest {
        out.write_char('$')?;
        out.write_str(&f.encode())?;
    }
    Ok(())
}

/// A decimal number without leading zeros.
fn decimal(ds: &str) -> Option<&str> {
    match ds.as_bytes() {
        [] | [b'0', _, ..] => None,
        _ => Some(ds),
    }
}

/// The rest `<m>_<p>r` of a version field after its major number `a` and its first `_`. Each
/// number is decimal without leading zeros.
fn release(a: u64, rest: &str) -> Option<Field> {
    let (b, rest) = rest.split_once('_')?;
    let c = rest.strip_suffix('r')?;
    let number = |ds: &str| {
        decimal(ds)
            .filter(|d| d.bytes().all(|x| x.is_ascii_digit()))?
            .parse::<u64>()
            .ok()
    };
    Some(Field::Release(a, number(b)?, number(c)?))
}

/// A made field: digits and one suffix letter, a version field, a role, or a digest.
fn made_field(s: &str) -> Option<Field> {
    if let Some(r) = ROLES.iter().find(|r| r.text() == s) {
        return Some(Field::Role(*r));
    }
    if let Some(h) = s.strip_prefix("0h") {
        let f = Field::Digest(h.to_owned());
        return f.valid().then_some(f);
    }
    let cut = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
    let (ds, suffix) = s.split_at(cut);
    let n = decimal(ds);
    let small = || n.and_then(|d| d.parse::<u64>().ok());
    if let Some(rest) = suffix.strip_prefix('_') {
        return release(small()?, rest);
    }
    match suffix {
        "" => n.and_then(Int::from_decimal).map(Field::Int),
        "n" => n
            .and_then(Int::from_decimal)
            .filter(|k| !k.is_zero())
            .map(|k| Field::Int(k.neg())),
        "c" => small().map(Field::Call),
        "v" => small().map(Field::Version),
        "t" => small().map(Field::Temp),
        "e" => n.and_then(Int::from_decimal).map(Field::Elem),
        "f" => small()
            .and_then(|k| u32::try_from(k).ok())
            .map(Field::Family),
        "b" => match n {
            Some("0") => Some(Field::Bool(false)),
            Some("1") => Some(Field::Bool(true)),
            _ => None,
        },
        _ => None,
    }
}

fn decode_field(s: &str) -> Option<Field> {
    if user_field(s) {
        Some(Field::User(s.to_owned()))
    } else {
        made_field(s)
    }
}

/// The inverse of `encode` on valid names. Any other text gives `None`.
#[must_use]
pub fn decode(s: &str) -> Option<Name> {
    let parts: Vec<&str> = s.split('$').collect();
    if let [h, "0k"] = parts.as_slice() {
        return core_ir::text::is_keyword(h).then(|| Name {
            head: (*h).to_owned(),
            rest: Vec::new(),
        });
    }
    let (h, rest) = parts.split_first()?;
    let mut fields = Vec::with_capacity(rest.len());
    for f in rest {
        fields.push(decode_field(f)?);
    }
    let p = Name {
        head: (*h).to_owned(),
        rest: fields,
    };
    (user_field(h) && !p.keyword()).then_some(p)
}

/// The first 16 hexadecimal digits of the SHA-256 of `s`: the digest of section 7.1.
#[must_use]
pub fn sha16(s: &str) -> String {
    let mut hex = sha256::hex(&sha256::hash(s.as_bytes()));
    hex.truncate(16);
    hex
}

/// The readable token of an integer. An integer above 256 bits has more than 64 digits.
fn int_token(n: Int) -> Option<Field> {
    (n.log2() < 256).then_some(Field::Int(n))
}

/// The readable token of an argument. A finite integer gives the token of its integer value.
/// Each parameter type follows from the module and the earlier arguments, so the name stays
/// injective for one module.
fn readable(v: &Value) -> Option<Field> {
    match v {
        Value::Int(n) => int_token(n.clone()),
        Value::UInt(x) => int_token(Int::from_unsigned(x)),
        Value::SInt(x) => int_token(Int::from_signed(x, x.width())),
        Value::Bool(b) => Some(Field::Bool(*b)),
        _ => None,
    }
}

/// The package prefix of section 7.1, as Lean `Names.Prefix`: the package name, the version
/// field, and the digest field. The front ends make it once for each package.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Prefix {
    pub(crate) name: String,
    pub(crate) fields: Vec<Field>,
}

impl Prefix {
    /// The prefix of the package `p` with the digest function `digest`, as Lean `Prefix.of`.
    /// Pass 0 checked the version form, so its first three parts are decimal numbers below
    /// `2^64`. A suffix goes only into the digest, through the serialization of `p`.
    #[must_use]
    pub(crate) fn of(digest: fn(&str) -> String, p: &package::PackageId) -> Prefix {
        let num = |s: &str| {
            let cut = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
            s[..cut].parse::<u64>().unwrap_or(0)
        };
        let mut parts = p.version.split('.');
        let (a, b, c) = match (parts.next(), parts.next(), parts.next()) {
            (Some(x), Some(y), Some(z)) => (num(x), num(y), num(z)),
            _ => (0, 0, 0),
        };
        Prefix {
            name: copy_text(&p.name),
            fields: vec![
                Field::Release(a, b, c),
                Field::Digest(digest(&p.serialize())),
            ],
        }
    }

    /// The emitted name of a module of the package of this prefix, from its name `bare`
    /// without a prefix, as Lean `moduleName` with a prefix: the package name, the version
    /// field, the digest field, then the fields of `bare`.
    #[must_use]
    pub(crate) fn before(&self, bare: Name) -> Name {
        #[cfg(test)]
        crate::counters::copied(self.fields.len() as u64);
        let mut rest = self.fields.clone();
        rest.push(Field::User(bare.head));
        rest.extend(bare.rest);
        Name {
            head: copy_text(&self.name),
            rest,
        }
    }
}

/// The emitted module name of section 7.1 with the digest function `digest`. `serial` is the
/// serialization of `id`. A module of a dependency then gets the prefix of its package
/// (`Prefix::before`), so the limit of 64 bytes applies to the module name and its arguments
/// without the prefix.
#[must_use]
pub fn module_name(digest: fn(&str) -> String, id: &InstantiationId, serial: &str) -> Name {
    let fields: Option<Vec<Field>> = id.args.iter().map(readable).collect();
    if let Some(rest) = fields {
        let p = Name {
            head: copy_text(&id.module),
            rest,
        };
        if p.byte_size() <= 64 {
            return p;
        }
    }
    Name {
        head: copy_text(&id.module),
        rest: vec![Field::Digest(digest(serial))],
    }
}

/// The symbol of a source name: its number in the text table of an elaboration.
pub(crate) type Sym = usize;

/// A field of a structural path. A user field holds the symbol of its source name, so a new
/// path copies no text.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Step {
    User(Sym),
    Int(Int),
    Call(u64),
    Version(u64),
    Role(Role),
    /// An array or tuple element `<k>e`.
    Elem(u64),
    /// The key of a port family entry `<k>f`.
    Family(u32),
}

impl Step {
    /// The field of a name that the step makes, with the text of each symbol from `texts`.
    pub(crate) fn field(&self, texts: &[String]) -> Field {
        match self {
            Step::User(s) => Field::User(texts.get(*s).map(|t| copy_text(t)).unwrap_or_default()),
            Step::Int(n) => Field::Int(n.clone()),
            Step::Call(k) => Field::Call(*k),
            Step::Version(k) => Field::Version(*k),
            Step::Role(r) => Field::Role(*r),
            Step::Elem(k) => Field::Elem(Int::from_u64(*k)),
            Step::Family(k) => Field::Family(*k),
        }
    }
}

/// The public name of the port `x` with the family key `key` in a message: `x`, or the entry
/// `x[k]` (section 6.2). Only an error renders it.
pub(crate) fn entry_text(x: &str, key: Option<u32>) -> String {
    match key {
        Some(k) => format!("{x}[{k}]"),
        None => copy_text(x),
    }
}

/// A structural path: an index into the paths of an elaboration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PathId(usize);

/// A path is its first user field, or a field after a shorter path. A frame and each name
/// inside it thus share their fields, so a new name costs one step and no copy.
enum PathNode {
    Outer(Sym),
    Push(PathId, Step),
}

/// The paths of an elaboration. Each grows only with a charged statement or call.
#[derive(Default)]
pub(crate) struct Paths {
    nodes: Vec<PathNode>,
}

impl Paths {
    fn add(&mut self, node: PathNode) -> PathId {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::Paths, 1);
        self.nodes.push(node);
        PathId(self.nodes.len() - 1)
    }

    /// The path of the user field `u` in the frame `frame`. The root frame is `None`.
    pub(crate) fn child(&mut self, frame: Option<PathId>, u: Sym) -> PathId {
        match frame {
            None => self.add(PathNode::Outer(u)),
            Some(p) => self.push(p, Step::User(u)),
        }
    }

    pub(crate) fn push(&mut self, p: PathId, step: Step) -> PathId {
        self.add(PathNode::Push(p, step))
    }

    /// Writes the encoded name of the path `p` into `out`, equal to `encode(&self.name(p,
    /// texts))`. A user field is written from `texts` with no copy.
    pub(crate) fn write_name(
        &self,
        p: PathId,
        texts: &[String],
        out: &mut impl std::fmt::Write,
    ) -> std::fmt::Result {
        let text = |s: Sym| texts.get(s).map_or("", String::as_str);
        let mut steps = Vec::new();
        let mut at = p;
        let head = loop {
            match self.nodes.get(at.0) {
                Some(PathNode::Push(parent, step)) => {
                    steps.push(step);
                    at = *parent;
                }
                Some(PathNode::Outer(s)) => break text(*s),
                None => break "",
            }
        };
        out.write_str(head)?;
        if steps.is_empty() && core_ir::text::is_keyword(head) {
            return out.write_str("$0k");
        }
        for step in steps.into_iter().rev() {
            out.write_char('$')?;
            match step {
                Step::User(s) => out.write_str(text(*s))?,
                other => out.write_str(&other.field(texts).encode())?,
            }
        }
        Ok(())
    }

    /// The source name of a resource at the path `p`: the innermost user field of the path, else
    /// its outer name (Lean `sourceOf`).
    pub(crate) fn source(&self, p: PathId, texts: &[String]) -> String {
        let out = self.source_text(p, texts);
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::TextBytes, out.len() as u64);
        out
    }

    fn source_text(&self, p: PathId, texts: &[String]) -> String {
        let text = |s: Sym| texts.get(s).map(|t| copy_text(t)).unwrap_or_default();
        let mut first = None;
        let mut at = p;
        loop {
            match self.nodes.get(at.0) {
                Some(PathNode::Push(parent, step)) => {
                    // A port family entry is the outer name and one key (Lean `sourceOf`).
                    if at == p
                        && let (Step::Family(k), Some(PathNode::Outer(s))) =
                            (step, self.nodes.get(parent.0))
                    {
                        return entry_text(texts.get(*s).map_or("", String::as_str), Some(*k));
                    }
                    if let Step::User(s) = step
                        && first.is_none()
                    {
                        first = Some(*s);
                    }
                    at = *parent;
                }
                Some(PathNode::Outer(s)) => return text(first.unwrap_or(*s)),
                None => return first.map_or_else(String::new, text),
            }
        }
    }

    /// The name of a path, with the text of each symbol from `texts`.
    pub(crate) fn name(&self, p: PathId, texts: &[String]) -> Name {
        let text = |s: Sym| texts.get(s).map(|t| copy_text(t)).unwrap_or_default();
        let mut rest = Vec::new();
        let mut at = p;
        loop {
            match self.nodes.get(at.0) {
                Some(PathNode::Push(parent, step)) => {
                    rest.push(step.field(texts));
                    at = *parent;
                }
                Some(PathNode::Outer(s)) => {
                    rest.reverse();
                    return Name {
                        head: text(*s),
                        rest,
                    };
                }
                None => {
                    rest.reverse();
                    return Name {
                        head: String::new(),
                        rest,
                    };
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;
