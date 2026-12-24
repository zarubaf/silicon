// SPDX-License-Identifier: Apache-2.0
//! The source form of a type or a value in a message. The walk keeps its own stack and stops
//! after `TEXT_LIMIT` bytes, so no message grows with the size of a type or a value.

use crate::int::Int;
use crate::ops::{int_text, str_text};
use crate::types::{Generated, Origin, Ty, TyId, TyParam, Types};
use crate::value::Value;
use std::fmt::Write;

/// The longest text of a type or a value in a message, before `...`.
pub(crate) const TEXT_LIMIT: usize = 1024;

/// A piece of the source form of a value or a type.
pub(crate) enum Piece<'a> {
    /// The type of a value, which has one.
    Value(&'a Value),
    /// The literal form of a static argument.
    Lit(&'a Value),
    Ty(TyId),
    /// The types of a list, with `, ` between them. A step takes the first and keeps the rest,
    /// so the walk of a list with `2^20` parts stops soon after the bound (Lean `Ty.putAll`).
    Tys(&'a [TyId]),
    /// The parameter types of a function type, with `, ` between them.
    Params(&'a [TyParam]),
    /// The names and the types of the fields of a generated record type, as `a: UInt[8]`, with
    /// `, ` between them.
    Fields(&'a [String], &'a [TyId]),
    /// The types of the values of a list, with `, ` between them.
    Values(&'a [Value]),
    /// The literal forms of a list of static arguments, with `, ` between them.
    Lits(&'a [Value]),
    /// A parameter type of a function type, with `mut ` before it if it has the mark.
    Param(TyParam),
    Text(&'static str),
    Owned(String),
}

/// The source form of a type or of the type of a value, for a message. The walk keeps its
/// own stack and stops after `TEXT_LIMIT` bytes.
#[derive(Default)]
pub(crate) struct Text<'a> {
    pub(crate) out: String,
    pub(crate) work: Vec<Piece<'a>>,
}

impl<'a> Text<'a> {
    /// Pushes the rest of a list behind its first part, with `, ` between them.
    fn rest<T>(&mut self, rest: &'a [T], piece: fn(&'a [T]) -> Piece<'a>) {
        if !rest.is_empty() {
            self.work.push(piece(rest));
            self.work.push(Piece::Text(", "));
        }
    }

    /// The node `ty`. Its parts wait on the stack.
    pub(crate) fn ty_node(&mut self, tys: &'a Types, ty: &'a Ty) {
        #[cfg(test)]
        crate::counters::add(crate::counters::Count::TypeNodes, 1);
        match ty {
            Ty::Bool => self.out.push_str("Bool"),
            Ty::Nat => self.out.push_str("Nat"),
            Ty::Int => self.out.push_str("Int"),
            Ty::Unit => self.out.push_str("Unit"),
            Ty::Type => self.out.push_str("Type"),
            Ty::String => self.out.push_str("String"),
            Ty::Domain => self.out.push_str("Domain"),
            Ty::UInt(w) => write!(self.out, "UInt[{w}]").unwrap_or_default(),
            Ty::SInt(w) => write!(self.out, "SInt[{w}]").unwrap_or_default(),
            Ty::Array(elem, len) => {
                self.out.push('[');
                self.work
                    .push(Piece::Owned(format!("; {}]", int_text(len))));
                self.work.push(Piece::Ty(*elem));
            }
            Ty::List(elem) => {
                self.out.push_str("List[");
                self.work.push(Piece::Text("]"));
                self.work.push(Piece::Ty(*elem));
            }
            Ty::Tuple(parts) => {
                self.out.push('(');
                self.work
                    .push(Piece::Text(if parts.len() == 1 { ",)" } else { ")" }));
                self.work.push(Piece::Tys(parts));
            }
            Ty::Fn(params, ret) => {
                self.out.push_str("fn (");
                self.work.push(Piece::Ty(*ret));
                self.work.push(Piece::Text(") -> "));
                self.work.push(Piece::Params(params));
            }
            Ty::Reg(t) => self.handle("Reg[", *t),
            Ty::Wire(t) => self.handle("Wire[", *t),
            Ty::Input(t) => self.handle("Input[", *t),
            Ty::Mem(t, depth) => {
                self.out.push_str("Mem[");
                self.work
                    .push(Piece::Owned(format!(", {}]", int_text(depth))));
                self.work.push(Piece::Ty(*t));
            }
            Ty::Instance(i) => {
                let inst = tys.inst(*i);
                self.out.push_str("Instance[");
                self.out.push_str(tys.inst_name(*i));
                if inst.args().is_empty() {
                    self.out.push(']');
                } else {
                    self.out.push_str(", ");
                    self.work.push(Piece::Text("]"));
                    self.work.push(Piece::Lits(inst.args()));
                }
            }
            Ty::Enum(e) => self.item_name(tys.enum_name(*e), Origin::User),
            Ty::Struct(s) if tys.spec(*s).generated().is_some() => {
                let spec = tys.spec(*s);
                let names = spec.generated().map_or(&[][..], Generated::names);
                if names.is_empty() {
                    self.out.push_str("@Struct {}");
                } else {
                    self.out.push_str("@Struct { ");
                    self.work.push(Piece::Text(" }"));
                    self.work.push(Piece::Fields(names, spec.field_types()));
                }
            }
            Ty::Struct(s) => {
                let spec = tys.spec(*s);
                self.item_name(tys.spec_name(*s), spec.origin());
                if !spec.args().is_empty() {
                    self.out.push('[');
                    self.work.push(Piece::Text("]"));
                    self.work.push(Piece::Lits(spec.args()));
                }
            }
        }
    }

    /// The name of a struct or enum item. A user item with the name of a prelude type is
    /// `crate::X`, so it never reads as the prelude type (design section 5.6).
    fn item_name(&mut self, name: &str, origin: Origin) {
        if origin == Origin::User && resolve::TYPE_NAMES.contains(&name) {
            self.out.push_str("crate::");
        }
        self.out.push_str(name);
    }

    /// A handle type with one part: `form`, the part, and `]`.
    fn handle(&mut self, form: &'static str, t: TyId) {
        self.out.push_str(form);
        self.work.push(Piece::Text("]"));
        self.work.push(Piece::Ty(t));
    }

    /// The type of the value `v`. Its elements wait on the stack.
    pub(crate) fn value(&mut self, v: &'a Value) {
        match v {
            Value::Int(_) => self.out.push_str("Int"),
            Value::Bool(_) => self.out.push_str("Bool"),
            Value::UInt(x) => write!(self.out, "UInt[{}]", x.width()).unwrap_or_default(),
            Value::SInt(x) => write!(self.out, "SInt[{}]", x.width()).unwrap_or_default(),
            Value::Unit => self.out.push_str("Unit"),
            Value::Type(_) => self.out.push_str("Type"),
            Value::Array(elem, xs) => {
                self.out.push('[');
                self.work.push(Piece::Owned(format!("; {}]", xs.len())));
                self.work.push(Piece::Ty(*elem));
            }
            Value::Record(t, _) | Value::Function(_, t) | Value::Enum(t, ..) => {
                self.work.push(Piece::Ty(*t));
            }
            Value::List(elem, _) => {
                self.out.push_str("List[");
                self.work.push(Piece::Text("]"));
                self.work.push(Piece::Ty(*elem));
            }
            Value::Tuple(_, xs) => {
                self.out.push('(');
                self.work
                    .push(Piece::Text(if xs.len() == 1 { ",)" } else { ")" }));
                self.work.push(Piece::Values(xs));
            }
            Value::Str(_) => self.out.push_str("String"),
        }
    }

    /// The literal form of the static argument `v`, as Lean `Value.literal` prints it.
    fn lit(&mut self, tys: &Types, v: &'a Value) {
        match v {
            Value::Int(n) => self.out.push_str(&int_text(n)),
            Value::Bool(b) => write!(self.out, "{b}").unwrap_or_default(),
            Value::Str(s) => {
                // A string has the limit of a string in a message (design section 5.5).
                let text = str_text(s);
                #[cfg(test)]
                crate::counters::add(crate::counters::Count::TextBytes, text.len() as u64);
                parse::quote(&text, &mut self.out);
            }
            Value::UInt(x) => self.out.push_str(&int_text(&Int::from_unsigned(x))),
            Value::SInt(x) => self
                .out
                .push_str(&int_text(&Int::from_signed(x, x.width()))),
            Value::Type(t) => self.work.push(Piece::Ty(*t)),
            Value::Unit => self.out.push_str("()"),
            Value::Function(item, _) => self.out.push_str(tys.fn_name(*item)),
            Value::Enum(_, tag, _) => self.out.push_str(&int_text(&Int::from_unsigned(tag))),
            Value::List(t, xs) if xs.is_empty() => {
                self.out.push_str("list(");
                self.work.push(Piece::Text(")"));
                self.work.push(Piece::Ty(*t));
            }
            Value::Array(_, xs) | Value::List(_, xs) => {
                self.out.push('[');
                self.work.push(Piece::Text("]"));
                self.work.push(Piece::Lits(xs));
            }
            Value::Tuple(_, xs) => {
                self.out.push('(');
                self.work
                    .push(Piece::Text(if xs.len() == 1 { ",)" } else { ")" }));
                self.work.push(Piece::Lits(xs));
            }
            Value::Record(t, xs) => {
                self.work.push(Piece::Text(")"));
                self.work.push(Piece::Lits(xs));
                self.work.push(Piece::Text("("));
                self.work.push(Piece::Ty(*t));
            }
        }
    }

    /// The text after the walk of each piece on the stack, or its first `TEXT_LIMIT` bytes.
    /// A length prints at most 256 bits, so each piece is short and the walk stops soon after
    /// the limit.
    pub(crate) fn finish(mut self, tys: &'a Types) -> String {
        while self.out.len() <= TEXT_LIMIT
            && let Some(piece) = self.work.pop()
        {
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Texted, 1);
            match piece {
                Piece::Value(v) => self.value(v),
                Piece::Lit(v) => self.lit(tys, v),
                Piece::Ty(t) => self.ty_node(tys, tys.get(t)),
                Piece::Tys(xs) => {
                    if let Some((first, rest)) = xs.split_first() {
                        self.rest(rest, Piece::Tys);
                        self.work.push(Piece::Ty(*first));
                    }
                }
                Piece::Params(xs) => {
                    if let Some((first, rest)) = xs.split_first() {
                        self.rest(rest, Piece::Params);
                        self.work.push(Piece::Param(*first));
                    }
                }
                Piece::Fields(names, types) => {
                    if let (Some((name, names)), Some((t, types))) =
                        (names.split_first(), types.split_first())
                    {
                        if !names.is_empty() {
                            self.work.push(Piece::Fields(names, types));
                            self.work.push(Piece::Text(", "));
                        }
                        self.work.push(Piece::Ty(*t));
                        let head = format!("{}: ", str_text(name));
                        #[cfg(test)]
                        crate::counters::add(crate::counters::Count::TextBytes, head.len() as u64);
                        self.work.push(Piece::Owned(head));
                    }
                }
                Piece::Values(xs) => {
                    if let Some((first, rest)) = xs.split_first() {
                        self.rest(rest, Piece::Values);
                        self.work.push(Piece::Value(first));
                    }
                }
                Piece::Lits(xs) => {
                    if let Some((first, rest)) = xs.split_first() {
                        self.rest(rest, Piece::Lits);
                        self.work.push(Piece::Lit(first));
                    }
                }
                Piece::Param(p) => {
                    if p.mutable {
                        self.out.push_str("mut ");
                    }
                    self.work.push(Piece::Ty(p.ty));
                }
                Piece::Text(text) => self.out.push_str(text),
                Piece::Owned(text) => self.out.push_str(&text),
            }
        }
        if self.out.len() > TEXT_LIMIT {
            let mut cut = TEXT_LIMIT;
            while !self.out.is_char_boundary(cut) {
                cut -= 1;
            }
            self.out.truncate(cut);
            self.out.push_str("...");
        }
        self.out
    }
}

/// The literal form of the static argument `v` in a message, at most `TEXT_LIMIT` bytes and
/// `...` (Lean `Value.literal`).
pub(crate) fn literal(tys: &Types, v: &Value) -> String {
    let mut text = Text::default();
    text.work.push(Piece::Lit(v));
    text.finish(tys)
}
