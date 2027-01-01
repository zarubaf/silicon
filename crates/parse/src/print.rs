// SPDX-License-Identifier: Apache-2.0
//! The source printer of Lean `Source.Print` (`Expr.print` and `TypeExpr.print`), for the texts
//! of section 6.2 of the design that print a part of the source. Examples are the base of an
//! `@field` in the text "Family as a value" and the word type of a layout record (ADR 0057). The
//! text of an error prints the expression as the source form writes it, not as a slice of the
//! source. It runs once, at the winning error. The caller runs on a stack that fits the height of
//! the AST, and the walk recurses over that height only.

use crate::ast::{Arm, BinOp, BuiltinArgs, Expr, FnParam, Pattern, TypeExpr, UnOp};

/// The level of a postfix form or a primary: the context of a base.
pub const POSTFIX: u8 = 12;

/// The level of a prefix operator and of a function type.
const UNARY: u8 = 11;

/// The text of `e` in a context that needs at least the level `ctx`.
#[must_use]
pub fn print(e: &Expr, ctx: u8) -> String {
    let mut out = String::new();
    expr(e, ctx, &mut out);
    out
}

/// The text of the type expression `t` in its source form (Lean `TypeExpr.print`).
#[must_use]
pub fn print_type(t: &TypeExpr) -> String {
    let mut out = String::new();
    type_expr(t, &mut out);
    out
}

fn binary_level(op: BinOp) -> u8 {
    match op {
        BinOp::Lor => 1,
        BinOp::Land => 2,
        BinOp::Or => 3,
        BinOp::Xor => 4,
        BinOp::And => 5,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 6,
        BinOp::Concat => 7,
        BinOp::Shl | BinOp::Shr => 8,
        BinOp::Add | BinOp::Sub | BinOp::Addw | BinOp::Subw => 9,
        BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Mulw => 10,
    }
}

fn level(e: &Expr) -> u8 {
    match e {
        Expr::Cond { .. } | Expr::Match { .. } => 0,
        Expr::Binary { op, .. } => binary_level(*op),
        Expr::Unary { .. } | Expr::FnType { .. } => UNARY,
        _ => POSTFIX,
    }
}

/// Whether the text of `e` at the postfix level starts with a number literal (Lean
/// `Expr.numLead`). A `field` callee of a `call` prints in parentheses.
fn num_lead(e: &Expr) -> bool {
    match e {
        Expr::Num { .. } => true,
        Expr::Call { callee, .. } => !matches!(**callee, Expr::Field { .. }) && num_lead(callee),
        Expr::Index { base, .. }
        | Expr::Field { base, .. }
        | Expr::Select { base, .. }
        | Expr::Range { base, .. }
        | Expr::Record { head: base, .. } => num_lead(base),
        Expr::Method { recv, .. } => num_lead(recv),
        _ => false,
    }
}

/// Whether a record literal is on the spine of `e` (Lean `Expr.bare`): `e`, and the operand of a
/// unary or a binary operator and the base of a postfix form on the spine.
fn bare(e: &Expr) -> bool {
    match e {
        Expr::Record { .. } => true,
        Expr::Unary { arg, .. } => bare(arg),
        Expr::Binary { lhs, rhs, .. } => bare(lhs) || bare(rhs),
        Expr::Call { callee: base, .. }
        | Expr::Index { base, .. }
        | Expr::Field { base, .. }
        | Expr::Select { base, .. }
        | Expr::Range { base, .. }
        | Expr::Method { recv: base, .. } => bare(base),
        _ => false,
    }
}

/// A bound of a loop header (Lean `Expr.boundLevel`): in parentheses with a record literal on
/// its spine.
fn bound(e: &Expr, out: &mut String) {
    expr(e, if bare(e) { POSTFIX + 1 } else { 0 }, out);
}

/// The elements `xs` separated by a comma and a space.
fn args<'a>(xs: impl IntoIterator<Item = &'a Expr>, out: &mut String) {
    for (i, x) in xs.into_iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        expr(x, 0, out);
    }
}

#[allow(clippy::too_many_lines)]
fn expr(e: &Expr, ctx: u8, out: &mut String) {
    let paren = level(e) < ctx;
    if paren {
        out.push('(');
    }
    match e {
        Expr::Num { value, .. } => out.push_str(value.as_str()),
        Expr::Bool { value, .. } => out.push_str(if *value { "true" } else { "false" }),
        Expr::Str { value, .. } => crate::quote(value, out),
        Expr::Name { name, .. } => out.push_str(name),
        Expr::Unary { op, arg, .. } => {
            out.push_str(match op {
                UnOp::Not => "!",
                UnOp::Inv => "~",
                UnOp::Neg => "-",
            });
            // A `-` before a postfix form that starts with a number prints its operand in
            // parentheses, so it never stands before a width call such as `1.u(8)` (F84).
            let wraps = *op == UnOp::Neg && num_lead(arg) && !matches!(**arg, Expr::Num { .. });
            expr(arg, if wraps { POSTFIX + 1 } else { UNARY }, out);
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let own = binary_level(*op);
            // A comparison is not associative, so neither of its operands is a comparison.
            expr(lhs, if own == 6 { own + 1 } else { own }, out);
            out.push(' ');
            out.push_str(op.text());
            out.push(' ');
            expr(rhs, own + 1, out);
        }
        Expr::Cond { cond, yes, no, .. } => {
            out.push_str("if (");
            expr(cond, 0, out);
            out.push_str(") { ");
            expr(yes, 0, out);
            out.push_str(" } else { ");
            expr(no, 0, out);
            out.push_str(" }");
        }
        Expr::Call {
            callee, args: xs, ..
        } => {
            // The parser reads `a.f(x)` as a receiver call, so a field callee needs parentheses.
            if matches!(**callee, Expr::Field { .. }) {
                out.push('(');
                expr(callee, 0, out);
                out.push(')');
            } else {
                expr(callee, POSTFIX, out);
            }
            out.push('(');
            args(xs, out);
            out.push(')');
        }
        Expr::Index { base, args: xs, .. } => {
            expr(base, POSTFIX, out);
            out.push('[');
            args(xs, out);
            out.push(']');
        }
        Expr::Record {
            head, fields, base, ..
        } => {
            expr(head, POSTFIX, out);
            if fields.is_empty() && base.is_none() {
                out.push_str(" {}");
            } else {
                out.push_str(" { ");
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&f.name.name);
                    if !matches!(&f.value, Expr::Name { name, .. } if *name == f.name.name) {
                        out.push_str(": ");
                        expr(&f.value, 0, out);
                    }
                }
                // The base prints last at the level 0, as Lean `Expr.print` writes it.
                if let Some(b) = base {
                    if !fields.is_empty() {
                        out.push_str(", ");
                    }
                    out.push_str("..");
                    expr(b, 0, out);
                }
                out.push_str(" }");
            }
        }
        Expr::Range { base, hi, lo, .. } => {
            expr(base, POSTFIX, out);
            out.push('[');
            expr(hi, 0, out);
            out.push(':');
            expr(lo, 0, out);
            out.push(']');
        }
        Expr::Method {
            recv,
            callee,
            args: xs,
            ..
        } => {
            expr(recv, POSTFIX, out);
            out.push('.');
            out.push_str(&callee.name().name);
            out.push('(');
            args(xs, out);
            out.push(')');
        }
        Expr::Field { base, field, .. } => {
            expr(base, POSTFIX, out);
            out.push('.');
            out.push_str(&field.name);
        }
        Expr::Unit { .. } => out.push_str("()"),
        Expr::Tuple { elems, .. } => {
            out.push('(');
            args(elems, out);
            out.push_str(if elems.len() == 1 { ",)" } else { ")" });
        }
        Expr::Array { elems, .. } => {
            out.push('[');
            args(elems, out);
            out.push(']');
        }
        Expr::Compr {
            var, lo, hi, body, ..
        } => {
            out.push_str("[comptime for ");
            out.push_str(&var.name);
            out.push_str(" in ");
            bound(lo, out);
            out.push_str("..");
            bound(hi, out);
            out.push_str(" { ");
            expr(body, 0, out);
            out.push_str(" }]");
        }
        Expr::Select { base, index, .. } => {
            expr(base, POSTFIX, out);
            out.push('.');
            out.push_str(index.as_str());
        }
        Expr::Path { ty, variant, .. } => {
            out.push_str(&ty.name);
            out.push_str("::");
            out.push_str(&variant.name);
        }
        Expr::Match { scrut, arms, .. } => {
            out.push_str("match (");
            expr(scrut, 0, out);
            out.push_str(") {");
            for a in arms {
                out.push(' ');
                arm(a, out);
                out.push(',');
            }
            out.push_str(" }");
        }
        Expr::Builtin { args: xs, .. } => builtin(xs, out),
        Expr::ArrayType { elem, len, .. } => {
            out.push('[');
            type_expr(elem, out);
            out.push_str("; ");
            expr(len, 0, out);
            out.push(']');
        }
        Expr::FnType { params, ret, .. } => fn_type(params, ret, out),
    }
    if paren {
        out.push(')');
    }
}

/// An arm: its patterns with ` | ` between two, then `=>` and its value (Lean `Arm.print`).
fn arm(a: &Arm, out: &mut String) {
    for (i, p) in a.pats.iter().enumerate() {
        if i > 0 {
            out.push_str(" | ");
        }
        pattern(p, out);
    }
    out.push_str(" => ");
    expr(&a.value, 0, out);
}

fn pattern(p: &Pattern, out: &mut String) {
    match p {
        Pattern::Wild { .. } => out.push('_'),
        Pattern::Int { neg, value, .. } => {
            if *neg {
                out.push('-');
            }
            out.push_str(value.as_str());
        }
        Pattern::Bool { value, .. } => out.push_str(if *value { "true" } else { "false" }),
        Pattern::Variant {
            ty,
            variant,
            binders,
            ..
        } => {
            out.push_str(&ty.name);
            out.push_str("::");
            out.push_str(&variant.name);
            if !binders.is_empty() {
                out.push('(');
                for (i, b) in binders.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(b.as_ref().map_or("_", |b| b.name.as_str()));
                }
                out.push(')');
            }
        }
    }
}

fn fn_type(params: &[FnParam], ret: &TypeExpr, out: &mut String) {
    out.push_str("fn (");
    for (i, p) in params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        if p.mutable {
            out.push_str("mut ");
        }
        type_expr(&p.ty, out);
    }
    out.push_str(") -> ");
    type_expr(ret, out);
}

fn type_expr(t: &TypeExpr, out: &mut String) {
    match t {
        TypeExpr::Name { name, .. } => out.push_str(name),
        TypeExpr::Index { base, args: xs, .. } => {
            if matches!(**base, TypeExpr::Fn { .. }) {
                out.push('(');
                type_expr(base, out);
                out.push(')');
            } else {
                type_expr(base, out);
            }
            out.push('[');
            args(xs, out);
            out.push(']');
        }
        TypeExpr::Unit { .. } => out.push_str("()"),
        TypeExpr::Tuple { elems, .. } => {
            out.push('(');
            for (i, x) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                type_expr(x, out);
            }
            out.push_str(if elems.len() == 1 { ",)" } else { ")" });
        }
        TypeExpr::Array { elem, len, .. } => {
            out.push('[');
            type_expr(elem, out);
            out.push_str("; ");
            expr(len, 0, out);
            out.push(']');
        }
        TypeExpr::Fn { params, ret, .. } => fn_type(params, ret, out),
        TypeExpr::Builtin { args: xs, .. } => builtin(xs, out),
        // The callee holds the expression of the same text, so it prints as an expression.
        TypeExpr::Call {
            callee, args: xs, ..
        } => {
            expr(callee, POSTFIX, out);
            out.push('(');
            args(xs, out);
            out.push(')');
        }
        TypeExpr::Path {
            head, qual, name, ..
        } => {
            let mut sep = "";
            for part in head.iter().chain([qual, name]) {
                out.push_str(sep);
                out.push_str(&part.name);
                sep = "::";
            }
        }
    }
}

/// A builtin in an expression or in a type position: `@name(operands)`.
fn builtin(xs: &BuiltinArgs, out: &mut String) {
    out.push('@');
    out.push_str(xs.builtin().name());
    out.push('(');
    args(xs.operands(), out);
    out.push(')');
}

#[cfg(test)]
mod tests {
    use super::{POSTFIX, print};

    /// The text of the expression `e` after a parse, at the context 0.
    fn printed(e: &str) -> String {
        let parsed = crate::parse_expr(e, 64, 0).unwrap().unwrap();
        print(parsed.expr(), 0)
    }

    /// A `-` before a postfix form that starts with a number prints its operand in parentheses,
    /// as Lean `UnOp.argLevel` does, so the text parses again (F84).
    #[test]
    fn a_minus_before_a_width_call_keeps_its_parentheses() {
        for (e, want) in [
            ("-(1.u(8))", "-(1.u(8))"),
            ("-(1.s(8)[0])", "-(1.s(8)[0])"),
            ("-(1.u(8)[3:0])", "-(1.u(8)[3:0])"),
            ("-(-(1.u(8)))", "--(1.u(8))"),
            ("-1", "-1"),
            ("-x.u(8)", "-x.u(8)"),
            ("~1.u(8)", "~1.u(8)"),
            ("(-1).s(8)", "(-1).s(8)"),
            ("-(1.x)", "-(1.x)"),
        ] {
            let text = printed(e);
            assert_eq!(text, want, "{e}");
            assert!(crate::parse_expr(&text, 64, 0).unwrap().is_ok(), "{text}");
        }
        assert_eq!(
            print(
                crate::parse_expr("-(1.u(8))", 64, 0)
                    .unwrap()
                    .unwrap()
                    .expr(),
                POSTFIX
            ),
            "(-(1.u(8)))"
        );
    }

    /// ADR 0054: an arm prints its patterns with ` | ` between two, as Lean `Arm.print` does, and
    /// a `|` after `=>` is the bit OR of the value. The text parses again.
    #[test]
    fn an_arm_prints_its_list_of_patterns() {
        for (e, want) in [
            (
                "match (x) { 0 | -1 | 7 => a | b, _ => 0 }",
                "match (x) { 0 | -1 | 7 => a | b, _ => 0, }",
            ),
            (
                "match (e) { E::V(_) | E::W | true => 1 }",
                "match (e) { E::V(_) | E::W | true => 1, }",
            ),
        ] {
            let text = printed(e);
            assert_eq!(text, want, "{e}");
            assert!(crate::parse_expr(&text, 64, 0).unwrap().is_ok(), "{text}");
        }
    }
}
