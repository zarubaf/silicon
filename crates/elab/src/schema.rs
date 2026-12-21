// SPDX-License-Identifier: Apache-2.0
//! The binding schema of the top (contracts spec, section 4), as Lean `Source.Schema` defines
//! it: the text of `silicon schema`, and the Lean schema of the actual module (`actual`). Both
//! walk the ports of the top in the order of the port layout (`layout::order`). An empty port
//! keeps its place, unlike in the port schema of the source vectors (`vectors`).
//!
//! A schema type follows the source type. A struct lists each of its fields in field order (a
//! record), also a field without a leaf. An enum gives the width of its tag and of its payload,
//! 0 for an empty payload.

use crate::Design;
use crate::eval::Inst;
use crate::layout;
use crate::names::{Sym, encode};
use crate::types::{Ty, TyId};
use std::fmt::Write as _;

/// A string in double quotes, with the escapes of the grammar (Lean `Print.quote`).
pub(crate) fn quote(text: &str) -> String {
    let mut out = String::new();
    parse::quote(text, &mut out);
    out
}

impl Design {
    /// The named parts of the struct type `t`: the name and the type of each field, in field
    /// order, also a field without a leaf.
    fn fields(&self, t: TyId) -> Vec<(String, TyId)> {
        let Some(parts) = self.tys.parts(t) else {
            return Vec::new();
        };
        let names = parts.names.order(&self.field_order).unwrap_or(&[]);
        parts
            .types
            .iter()
            .enumerate()
            .map(|(k, u)| {
                let name = names
                    .get(k)
                    .and_then(|s| self.texts.get(*s))
                    .cloned()
                    .unwrap_or_default();
                (name, *u)
            })
            .collect()
    }

    /// The widths of the tag and of the payload of the enum type `t`.
    fn enum_widths(&self, t: TyId) -> (u32, u32) {
        self.tys.widths(t).map_or((0, 0), |w| (w.tag, w.payload))
    }

    /// The schema type of the type `t`: in the text form of section 4.1 as Lean `Schema.form`,
    /// or with `lean` as a Lean term of `Silicon.Contract.Ty` (section 5.1) as Lean
    /// `Schema.leanForm`, where a record is the tuple of its field types. A type that is not
    /// hardware data does not occur in a port, and it gives the empty tuple. The walk keeps its
    /// own stack, so a type of any depth is safe.
    fn form(&self, root: TyId, lean: bool) -> String {
        let mut out = String::new();
        let mut stack = vec![Step::Ty(root)];
        while let Some(step) = stack.pop() {
            #[cfg(test)]
            crate::counters::add(crate::counters::Count::Actual, 1);
            let t = match step {
                Step::Text(text) => {
                    out.push_str(&text);
                    continue;
                }
                Step::Ty(t) => t,
            };
            // The parts of a container push in reverse order, each after its separator.
            let mut parts: Vec<Step> = Vec::new();
            match (self.tys.get(t), lean) {
                (Ty::Bool, false) => out.push_str("bool"),
                (Ty::Bool, true) => out.push_str(".bool"),
                (Ty::UInt(w), false) => {
                    let _ = write!(out, "(uint {w})");
                }
                (Ty::UInt(w), true) => {
                    let _ = write!(out, "(.uint {w})");
                }
                (Ty::SInt(w), false) => {
                    let _ = write!(out, "(sint {w})");
                }
                (Ty::SInt(w), true) => {
                    let _ = write!(out, "(.sint {w})");
                }
                (Ty::Array(e, n), _) => {
                    out.push_str(if lean { "(.array " } else { "(array " });
                    parts.push(Step::Ty(*e));
                    parts.push(Step::Text(format!(" {n})")));
                }
                (Ty::Enum(_), _) => {
                    let (w, p) = self.enum_widths(t);
                    let dot = if lean { "." } else { "" };
                    {
                        let _ = write!(out, "({dot}enum {w} {p})");
                    };
                }
                (Ty::Tuple(ts), _) => {
                    let elems: Vec<(Option<String>, TyId)> =
                        ts.iter().map(|u| (None, *u)).collect();
                    container(&mut out, &mut parts, "tuple", elems, lean);
                }
                (Ty::Struct(_), _) => {
                    let elems = self
                        .fields(t)
                        .into_iter()
                        .map(|(x, u)| ((!lean).then_some(x), u))
                        .collect();
                    container(&mut out, &mut parts, "record", elems, lean);
                }
                (_, false) => out.push_str("(tuple)"),
                (_, true) => out.push_str("(.tuple [])"),
            }
            stack.extend(parts.into_iter().rev());
        }
        out
    }

    /// The top and its ports in layout order: the inputs, then the outputs. `None` without a
    /// done top.
    fn layout_ports(&self) -> Option<(&Inst, Vec<Port>, Vec<Port>)> {
        let top = self.insts.get(self.top)?;
        let declared = top
            .body
            .ports
            .iter()
            .map(|q| layout::Declared {
                sym: q.sym,
                key: q.key,
                input: q.input,
                leaves: vec![(q.sym, q.key, q.tid, q.domain)],
            })
            .collect();
        let ordered = layout::order(declared, &self.texts);
        let flat = |ports: Vec<layout::Declared<Port>>| -> Vec<Port> {
            ports.into_iter().flat_map(|p| p.leaves).collect()
        };
        Some((top, flat(ordered.inputs), flat(ordered.outputs)))
    }

    /// The text of the binding schema of the top (contracts spec, section 4.1), with its final
    /// LF, as Lean `Schema.text`. `None` when the top is not a done instantiation.
    #[must_use]
    pub fn binding_schema(&self) -> Option<String> {
        let (top, inputs, outputs) = self.layout_ports()?;
        let domains: Vec<&str> = top
            .body
            .domains
            .iter()
            .filter_map(|&d| self.texts.get(d).map(String::as_str))
            .collect();
        // Each port has the place of its declared domain (contracts spec, section 11).
        let port = |(sym, key, t, domain): Port| {
            let source = self.texts.get(sym).map_or("", String::as_str);
            let place = match domain.and_then(|j| domains.get(j)) {
                Some(d) => format!("(in {})", quote(d)),
                None => "(comb)".to_owned(),
            };
            format!(
                "(port {} {} {place})",
                quote(&layout::port_entry(source, key)),
                self.form(t, false)
            )
        };
        let mut ins: Vec<String> = domains
            .iter()
            .map(|d| format!("(reset {})", quote(d)))
            .collect();
        ins.extend(inputs.into_iter().map(port));
        let outs: Vec<String> = outputs.into_iter().map(port).collect();
        let mut node = "(domains".to_owned();
        for d in &domains {
            node.push(' ');
            node.push_str(&quote(d));
        }
        node.push(')');
        // A top with two or more domains has one event for each domain (F76).
        let mut events = "(events".to_owned();
        if domains.len() >= 2 {
            for d in &domains {
                events.push(' ');
                events.push_str(&quote(d));
            }
        }
        events.push(')');
        let lines = [
            "(schema 1".to_owned(),
            format!("  (top {})", quote(&encode(&top.iface.name))),
            format!("  {node}"),
            format!("  {events}"),
            "  (timing before-edge)".to_owned(),
            group("input", &ins),
            group("output", &outs),
        ];
        Some(lines.join("\n") + ")\n")
    }

    /// The Lean schema of the top as a term of `Silicon.Contract.Schema`, on the line after
    /// `def schema ... :=` (contracts spec, section 5.1), as Lean `Schema.lean`. No final LF.
    pub(crate) fn lean_schema(&self) -> Option<String> {
        let (top, inputs, outputs) = self.layout_ports()?;
        let n = top.body.domains.len();
        // Each port has the index of its declared domain, or `comb` in a top without a domain
        // (contracts spec, section 11).
        let port = |(_, _, t, domain): Port| {
            let place = if n == 0 {
                ".comb".to_owned()
            } else {
                format!("(.domain {})", domain.unwrap_or(0))
            };
            format!("⟨{}, {place}⟩", self.form(t, true))
        };
        let ins: Vec<String> = inputs.into_iter().map(port).collect();
        let outs: Vec<String> = outputs.into_iter().map(port).collect();
        // A top with two or more domains has one event for each domain (F76).
        let events = if n >= 2 { n } else { 0 };
        Some(format!(
            "  ⟨{n}, {events}, {}, {}⟩",
            lean_list(4, &ins),
            lean_list(4, &outs)
        ))
    }
}

/// A port of the top: the symbol of its public name, its family key, and its type.
type Port = (Sym, Option<u32>, TyId, Option<usize>);

/// A step of the walk of `Design::form`: a type to print, or a text.
enum Step {
    Ty(TyId),
    Text(String),
}

/// Starts a tuple or a record in `out` and puts its elements into `parts` in order. In the text
/// form, a tuple is `(tuple T ...)` and a record `(record ("a" T) ...)`. In the Lean form, both
/// are `(.tuple [T, ...])`.
fn container(
    out: &mut String,
    parts: &mut Vec<Step>,
    name: &str,
    elems: Vec<(Option<String>, TyId)>,
    lean: bool,
) {
    if lean {
        out.push_str("(.tuple [");
        for (k, (_, u)) in elems.into_iter().enumerate() {
            if k > 0 {
                parts.push(Step::Text(", ".to_owned()));
            }
            parts.push(Step::Ty(u));
        }
        parts.push(Step::Text("])".to_owned()));
        return;
    }
    out.push('(');
    out.push_str(name);
    for (x, u) in elems {
        if let Some(x) = x {
            parts.push(Step::Text(format!(" ({} ", quote(&x))));
            parts.push(Step::Ty(u));
            parts.push(Step::Text(")".to_owned()));
        } else {
            parts.push(Step::Text(" ".to_owned()));
            parts.push(Step::Ty(u));
        }
    }
    parts.push(Step::Text(")".to_owned()));
}

/// A field of the schema text: its name alone, `(input)`, or its name and its entries, each on
/// its own line with an indent of 4 spaces (Lean `Schema.group`).
fn group(name: &str, entries: &[String]) -> String {
    let mut out = format!("  ({name}");
    for e in entries {
        out.push_str("\n    ");
        out.push_str(e);
    }
    out + ")"
}

/// A list of the actual module at the indent `k` (contracts spec, section 5.1, Lean
/// `Schema.leanList`).
pub(crate) fn lean_list(k: usize, elems: &[String]) -> String {
    if elems.is_empty() {
        return "[]".to_owned();
    }
    let indent = " ".repeat(k);
    let lines: Vec<String> = elems.iter().map(|e| format!("\n{indent}{e}")).collect();
    format!("[{}]", lines.join(","))
}
