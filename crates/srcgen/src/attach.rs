// SPDX-License-Identifier: Apache-2.0
//! The attachment of a workspace (front-end spec 5.6, 8, and 11.6).
//!
//! The module of the root gets `conforms a::C0(..) using a::P0(..)`, and the
//! map gets the `lean` entry of the package. The front end does not see the
//! Lean constants, so the Lean module is a comment and the generator makes no
//! proof. The contract takes each parameter of the module that has a type of
//! F55, and the proof takes literals. The generator writes the line of
//! `contract` itself: the package token, the Lean names, and the arguments in
//! the serialization of section 7.1, each parameter after its typed use.

use sha2::{Digest, Sha256};

use super::emitted::ROOT;
use super::eval::{Fault, Value, convert};
use super::package::ALIAS;
use super::program::{STy, list};

/// The literals of a proof, each with its serialization (section 7.1).
const LITERALS: [(&str, &str); 5] = [
    ("()", "(unit)"),
    ("\"s\"", "(string \"s\")"),
    ("[1, -2]", "(array int ((int 1) (int -2)))"),
    ("(true, 5)", "(tuple ((bool true) (int 5)))"),
    (
        "[(1, false)]",
        "(array (tuple (int bool)) ((tuple ((int 1) (bool false)))))",
    ),
];

/// The attachment of the module of the root, or the one error of it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Attach {
    /// No attachment and no `lean` entry.
    None,
    Valid,
    /// The proof path has three parts, one part, or no import alias.
    Path,
    /// The map has no `lean` entry.
    NoLean,
    /// The first argument of the proof is the type `Bool`.
    Arg,
}

/// The texts of an attachment. Each is empty without an attachment.
#[derive(Default)]
pub(crate) struct Attachment {
    /// The clause of the module header, after a space.
    pub(crate) clause: String,
    /// The `lean` entry of the map, after a line feed.
    pub(crate) entry: String,
    /// The path and the text of the Lean module of the entry, if it has one.
    pub(crate) file: Option<(String, String)>,
    /// The line that `contract` prints for a valid attachment.
    pub(crate) line: String,
}

impl Attach {
    /// The attachment that the bytes `d` of a digest draw for the package
    /// with the token `token`. `params` and `args` are those of the top. A
    /// function is no argument of F55, so the contract leaves it out. The
    /// builder gives a top no parameter of another type, so one is a fault.
    pub(crate) fn draw(
        self,
        d: &[u8],
        token: &str,
        params: &[(String, STy)],
        args: &[Value],
    ) -> Result<Attachment, Fault> {
        if self == Attach::None {
            return Ok(Attachment::default());
        }
        let namespace = ["Demo", "Spec2", "ax_i"][usize::from(d[6] % 3)];
        let (mut names, mut typed) = (Vec::new(), Vec::new());
        for ((name, ty), value) in params.iter().zip(args) {
            match ty {
                STy::Nat | STy::Int | STy::Bool | STy::UInt(_) | STy::SInt(_) => {
                    names.push(name.as_str());
                    typed.push(convert(ty, value.clone())?.serial(ROOT));
                }
                STy::Fn(_) => {}
                _ => return Err(Fault::Type),
            }
        }
        let pick = usize::from(d[7]);
        let literals = (LITERALS.iter().cycle().skip(pick % 5)).take(pick / 5 % 4);
        let bad = (self == Attach::Arg).then_some("Bool");
        let proof = list(
            bad.into_iter().chain(literals.clone().map(|l| l.0)),
            str::to_owned,
        );
        let serials: Vec<&str> = literals.map(|l| l.1).collect();
        let path = match (self, pick % 3) {
            (Attach::Path, 0) => format!("{ALIAS}::x::P0"),
            (Attach::Path, 1) => "P0".to_owned(),
            (Attach::Path, _) => "q0::P0".to_owned(),
            _ => format!("{ALIAS}::P0"),
        };
        let text = format!("-- The Lean module of the namespace `{namespace}`.\n");
        let file = format!("{namespace}/Spec.lean");
        let digest = Sha256::digest(text.as_bytes());
        // An entry can list no module (section 11.6).
        let (module, file) = if d[8].is_multiple_of(4) {
            (String::new(), None)
        } else {
            (
                format!(" (module \"{namespace}.Spec\" \"{file}\" {digest:x})"),
                Some((file, text)),
            )
        };
        let listed = self != Attach::NoLean;
        Ok(Attachment {
            clause: format!(
                " conforms {ALIAS}::C0({}) using {path}({proof})",
                names.join(", ")
            ),
            entry: if listed {
                format!("\n  (lean 0 {namespace}{module})")
            } else {
                String::new()
            },
            file: file.filter(|_| listed),
            line: format!(
                "(attachment (contract {token} \"{namespace}.C0\" ({})) (proof {token} \"{namespace}.P0\" ({})))",
                typed.join(" "),
                serials.join(" ")
            ),
        })
    }
}
