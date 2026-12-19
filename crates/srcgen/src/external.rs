// SPDX-License-Identifier: Apache-2.0
//! The extern of a workspace (front-end spec 5.6, 7.5, and 11.6).
//!
//! The root file holds one `extern module Ext` with the inputs `a` and `b` and
//! an output `y` of one scalar type, and the map holds its entry. The digest of
//! the package draws the type, the `deps` form, the reset name, and, for a
//! clocked top, whether the extern has the domain. A top with no clock gets an
//! extern with no domain. Only `validate` checks it: the interpreters reject
//! an extern (`E014`).

use super::program::{HExpr, Place, SExpr, Stmt, Ty, int, ty};

/// The `deps` field of the entry for the output `y`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Deps {
    /// `(y (a))`: `y` depends on `a` only, so `b` can read `y`.
    Input,
    /// `(y ())`: `y` depends on no input, so `a` and `b` can read `y`.
    Nothing,
    /// No entry: `y` depends on each input, so on `a` and `b`.
    Missing,
}

/// The extern of one workspace.
pub(crate) struct External {
    /// Whether the extern has the domain `clk`.
    domain: bool,
    ty: Ty,
    deps: Deps,
    reset: bool,
    /// Whether the input `a` reads `y`, which closes a loop.
    looped: bool,
}

impl External {
    /// The extern that the bytes `d` of a digest draw. `clocked` is whether
    /// the top has a clock. A top with no clock has an extern with no domain.
    pub(crate) fn draw(d: &[u8], clocked: bool) -> External {
        let width = int(d[3] % 8 + 1);
        let ty = match d[2] % 3 {
            0 => Ty::Bool,
            1 => Ty::UInt(width),
            _ => Ty::SInt(width),
        };
        let deps = [Deps::Input, Deps::Nothing, Deps::Missing][usize::from(d[4] % 3)];
        External {
            domain: clocked && d[5].is_multiple_of(2),
            ty,
            deps,
            reset: d[1].is_multiple_of(2),
            looped: false,
        }
    }

    /// The extern whose input `a` reads `y`. The entry lists `a`, or it has no
    /// `deps`, so `y` depends on `a`: a combinational loop. The form `(y ())`
    /// becomes `(y (a))`.
    pub(crate) fn looped(self) -> External {
        let deps = if self.deps == Deps::Nothing {
            Deps::Input
        } else {
            self.deps
        };
        External {
            deps,
            looped: true,
            ..self
        }
    }

    /// The item of the root file.
    pub(crate) fn item(&self) -> String {
        let domains = if self.domain { "clk" } else { "" };
        let t = ty(&self.ty);
        format!(
            "extern module Ext() domains({domains}) = \"k::ext\" {{\n    input a: {t};\n    input b: {t};\n    output y: {t};\n}}\n"
        )
    }

    /// The statements of the module of the root: the instance, the binding of
    /// each input, and an output that reads `y`. An input that `y` does not
    /// depend on reads `y`: that is legal only if the check reads the listed
    /// inputs exactly, and it tests the check of cycles.
    pub(crate) fn uses(&self) -> Vec<Stmt> {
        let y = HExpr::Field("ex".to_owned(), "y".to_owned());
        let zero = match &self.ty {
            Ty::Bool => HExpr::Static(SExpr::Bool(false)),
            t => HExpr::Make(t.clone(), int(0)),
        };
        let (a, b) = match self.deps {
            Deps::Input => (zero, y.clone()),
            Deps::Nothing => (y.clone(), y.clone()),
            Deps::Missing => (zero.clone(), zero),
        };
        let a = if self.looped { y.clone() } else { a };
        let input = |name: &str| Place::Field("ex".to_owned(), name.to_owned());
        vec![
            Stmt::Instance("ex".to_owned(), "Ext".to_owned(), Vec::new()),
            Stmt::Output("ey".to_owned(), self.ty.clone()),
            Stmt::Connect(input("a"), a),
            Stmt::Connect(input("b"), b),
            Stmt::Connect(Place::Name("ey".to_owned()), y),
        ]
    }

    /// The entry of the map, with its line feed.
    pub(crate) fn entry(&self) -> String {
        let ports = match (self.domain, self.reset) {
            (false, _) => "(clock) (reset)",
            (true, true) => "(clock CK) (reset RST)",
            (true, false) => "(clock CK) (reset)",
        };
        let deps = match self.deps {
            Deps::Input => " (y (a))",
            Deps::Nothing => " (y ())",
            Deps::Missing => "",
        };
        format!("\n  (extern \"k::ext\" ext_core {ports} (deps{deps}))")
    }
}
