// SPDX-License-Identifier: Apache-2.0
//! The mutants of `S024` of a top with domains (front-end spec 11.4, slice
//! 6b). Each one changes a statement of the top frame of `Doms`, which always
//! runs, and the program has no other error. Thus the first report line is
//! certain: the code, the position of section 6.2, and the text.
//!
//! - `Annotation` takes `in d` from an input, an output, or a register:
//!   "Declaration without a domain" at the statement.
//! - `Unknown` adds the entry `ez = ea` to a map: "Unknown domain of the
//!   child" at `ez`. The other entries are valid, and the check of an entry
//!   comes before the check of the missing formals.
//! - `Missing` takes one entry from a complete map: "Missing domain map
//!   entry" at the `instance` statement, for the formal of that entry.
//! - `Crossing` gives a register, an output, or an input of `Ek0` an input of
//!   another domain as its whole value: "Crossing" at the `:=` statement. A
//!   register, an output, and a child output keep their own domain, so no
//!   other target reads the new value and no node mixes. A wire and an input
//!   of the combinational child pass their value on, so they are no site.

use super::Mutant;
use crate::build::domains::TOP;
use crate::package::Prediction;
use crate::program::{Dom, HExpr, Item, Place, Program, Stmt, render_items};

/// A mutation of `S024` of the top `Doms`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DomainMutation {
    /// A declaration loses its annotation.
    Annotation,
    /// A map gets an entry of a formal that the child does not have.
    Unknown,
    /// A map loses an entry.
    Missing,
    /// A target gets a value of another domain.
    Crossing,
}

const KINDS: [DomainMutation; 4] = [
    DomainMutation::Annotation,
    DomainMutation::Unknown,
    DomainMutation::Missing,
    DomainMutation::Crossing,
];

/// The mutant `kind` of the top `Doms` of `program` at the site `site`, and
/// its first report line. A kind without a site gives way to the next kind in
/// cyclic order. A program whose top has no domains has no mutant.
#[must_use]
pub fn mutate_domain(
    program: &Program,
    kind: DomainMutation,
    site: u32,
) -> Option<(Mutant, Prediction, DomainMutation)> {
    let at = KINDS.iter().position(|k| *k == kind)?;
    (0..KINDS.len()).find_map(|i| {
        let kind = KINDS[(at + i) % KINDS.len()];
        let mut items = program.items.clone();
        let (body, count) = items.iter_mut().find_map(|item| match item {
            Item::Module {
                name,
                domains,
                body,
                ..
            } if name == TOP => Some((body, domains.len())),
            _ => None,
        })?;
        let (what, start, text) = apply(kind, body, count, site as usize)?;
        let text_of = render_items(&items);
        let (line, col) = position(&text_of, &start)?;
        let report = format!("error[S024]: {line}:{col}: {text}");
        let mutant = Mutant {
            text: text_of,
            what,
            expect: Some("S024"),
        };
        Some((mutant, Prediction::Line(report), kind))
    })
}

/// The line and the column of the first text `start` after the header of
/// `Doms`: the start of a statement, or the name of an entry after `|`.
fn position(text: &str, start: &str) -> Option<(usize, usize)> {
    let (head, entry) = start.split_once('|').unwrap_or((start, ""));
    let from = text
        .lines()
        .position(|l| l.starts_with(&format!("module {TOP}(")))?;
    text.lines().enumerate().skip(from).find_map(|(n, l)| {
        let trimmed = l.trim_start();
        trimmed.starts_with(head).then(|| {
            let col = if entry.is_empty() {
                l.len() - trimmed.len()
            } else {
                l.find(entry).unwrap_or(0)
            };
            (n + 1, col + 1)
        })
    })
}

/// The domain that the name `d` holds in `body`: a formal, or a local.
fn formal(body: &[Stmt], d: &str) -> String {
    let local = body.iter().find_map(|s| match s {
        Stmt::Let {
            name,
            value: HExpr::Name(f),
            ..
        } if name == d => Some(f.clone()),
        _ => None,
    });
    local.unwrap_or_else(|| d.to_owned())
}

/// The domain of the declaration `x` of `body` with `in d`.
fn declared(body: &[Stmt], x: &str) -> Option<String> {
    body.iter().find_map(|s| match s {
        Stmt::Dom(Dom::In(d), inner) => match &**inner {
            Stmt::Input(n, _) | Stmt::Output(n, _) | Stmt::Reg(n, ..) if n == x => {
                Some(formal(body, d))
            }
            _ => None,
        },
        _ => None,
    })
}

/// The map entry of the instance `u` for the formal `c`.
fn mapped(body: &[Stmt], u: &str, c: &str) -> Option<String> {
    body.iter().find_map(|s| match s {
        Stmt::Dom(Dom::With(map), inner) if matches!(&**inner, Stmt::Instance(v, ..) if v == u) => {
            map.iter()
                .find(|(f, _)| f == c)
                .map(|(_, p)| formal(body, p))
        }
        _ => None,
    })
}

/// Applies `kind` at the site `site % count` of `body` with `domains` domains. It
/// gives what it did, the start of the reported text, and the text.
fn apply(
    kind: DomainMutation,
    body: &mut [Stmt],
    domains: usize,
    site: usize,
) -> Option<(String, String, String)> {
    let sites: Vec<usize> = (0..body.len())
        .filter(|&at| is_site(kind, body, at))
        .collect();
    let at = *sites.get(site % sites.len().max(1))?;
    match kind {
        DomainMutation::Annotation => {
            let Stmt::Dom(_, inner) = body[at].clone() else {
                return None;
            };
            let (what, name, word) = match &*inner {
                Stmt::Input(name, _) => ("input", name, "input"),
                Stmt::Output(name, _) => ("output", name, "output"),
                Stmt::Reg(name, ..) => ("register", name, "reg"),
                _ => return None,
            };
            let text = format!(
                "the module `{TOP}` has {domains} domains and no default, so the {what} `{name}` needs a domain; add `in d` with a domain `d` of the `domains` clause"
            );
            let out = (
                format!("the {what} `{name}` has no annotation"),
                format!("{word} {name}:"),
                text,
            );
            body[at] = *inner;
            Some(out)
        }
        DomainMutation::Unknown | DomainMutation::Missing => {
            let Stmt::Dom(Dom::With(map), inner) = &mut body[at] else {
                return None;
            };
            let Stmt::Instance(inst, child, _) = &**inner else {
                return None;
            };
            let start = format!("instance {inst} = ");
            if kind == DomainMutation::Unknown {
                map.push(("ez".to_owned(), "ea".to_owned()));
                let text = format!(
                    "the module `{child}` has no domain `ez`; map only the domains of the `domains` clause of `{child}`"
                );
                return Some((
                    format!("the map of `{inst}` names the domain `ez`"),
                    format!("{start}|ez = "),
                    text,
                ));
            }
            let (formal, _) = map.remove(site / sites.len() % map.len());
            let text = format!(
                "the domain `{formal}` of `{child}` gets no domain of this module; add `{formal} = d` to `with {{ ... }}`, with a domain `d` of this module"
            );
            Some((
                format!("the map of `{inst}` has no entry for `{formal}`"),
                start,
                text,
            ))
        }
        DomainMutation::Crossing => {
            let (target, want) = target(body, at)?;
            let inputs = body.iter().filter_map(|s| match s {
                Stmt::Dom(_, inner) => match &**inner {
                    Stmt::Input(input, _) => Some(input.clone()),
                    _ => None,
                },
                _ => None,
            });
            let others: Vec<(String, String)> = inputs
                .filter_map(|input| declared(body, &input).map(|dom| (input, dom)))
                .filter(|(_, dom)| *dom != want)
                .collect();
            let (input, got) = others
                .get(site / sites.len() % others.len().max(1))?
                .clone();
            let Stmt::Connect(place, value) = &mut body[at] else {
                return None;
            };
            *value = HExpr::Name(input.clone());
            let start = match place {
                Place::Name(reg) => format!("{reg} := "),
                Place::Field(inst, port) => format!("{inst}.{port} := "),
                _ => return None,
            };
            let text = format!(
                "{target} is in the domain `{want}`, but its value is in the domain `{got}`; compute the value in `{want}`, or cross through an extern input with a `crossing` entry"
            );
            Some((format!("{target} reads the input `{input}`"), start, text))
        }
    }
}

/// The target of the `:=` statement `i` of `body` in the form of the text,
/// and its domain, if it is a site of `Crossing`.
fn target(body: &[Stmt], at: usize) -> Option<(String, String)> {
    match body.get(at)? {
        Stmt::Connect(Place::Name(name), _) => {
            let kind = if name.starts_with("dmr") {
                "register"
            } else {
                "output"
            };
            let own = name.starts_with("dmr") || name.starts_with("dmo");
            let dom = declared(body, name).filter(|_| own)?;
            Some((format!("the {kind} `{name}`"), dom))
        }
        Stmt::Connect(Place::Field(inst, port), _) => {
            let index = port.strip_prefix("ex")?.parse::<usize>().ok()?;
            let formal = crate::build::domains::CHILD_FORMALS.get(index)?;
            let dom = mapped(body, inst, formal)?;
            Some((format!("the input `{port}` of `{inst}`"), dom))
        }
        _ => None,
    }
}

/// Whether the statement `i` of `body` is a site of `kind`.
fn is_site(kind: DomainMutation, body: &[Stmt], i: usize) -> bool {
    match (kind, &body[i]) {
        (DomainMutation::Annotation, Stmt::Dom(Dom::In(_), inner)) => {
            matches!(&**inner, Stmt::Input(..) | Stmt::Output(..) | Stmt::Reg(..))
        }
        (DomainMutation::Unknown, Stmt::Dom(Dom::With(_), _)) => true,
        (DomainMutation::Missing, Stmt::Dom(Dom::With(map), _)) => !map.is_empty(),
        (DomainMutation::Crossing, _) => target(body, i).is_some(),
        _ => false,
    }
}
