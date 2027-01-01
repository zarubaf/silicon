// SPDX-License-Identifier: Apache-2.0
//! The AST dump of section 11.1 of the front-end design. The bytes follow the module doc of
//! `Silicon/Source/Print.lean`, which is the normative text.
//!
//! The dump recurses over the AST, so its depth of calls is at most about twice the syntax
//! depth of the parse that made the AST. `Parse::dump` runs it on a stack for that depth.

use crate::ast::{
    Arm, Attachment, BitRange, BuiltinArgs, Callee, DomainBinding, Expr, FnParam, Ident, Item,
    Member, Param, Pattern, PortForm, RecordEntry, Stmt, StructField, TypeExpr, Variant,
};
use std::fmt::{Debug, Write};

/// The dump of a file: one line for each item, and an LF ends each line.
#[must_use]
pub(crate) fn dump(items: &[Item]) -> String {
    let mut out = String::new();
    for item in items {
        item_dump(item, &mut out);
        out.push('\n');
    }
    out
}

/// A string literal with the escapes of the grammar, as `Print.quote` in Lean writes it. The
/// AST dump and the serialization of a static string share it.
pub fn quote(text: &str, out: &mut String) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// The name of a constructor: its Lean name is the lowercase name of the variant.
fn constructor(value: &impl Debug, out: &mut String) {
    write!(out, "{}", format!("{value:?}").to_ascii_lowercase()).ok();
}

fn boolean(value: bool, out: &mut String) {
    out.push_str(if value { "true" } else { "false" });
}

fn ident(name: &Ident, out: &mut String) {
    quote(&name.name, out);
}

/// A node: `(name` and the fields, each after a space, and `)`.
fn node(name: &str, out: &mut String, fields: impl FnOnce(&mut String)) {
    out.push('(');
    out.push_str(name);
    fields(out);
    out.push(')');
}

/// A list: `(` the elements with one space between two, and `)`.
fn list<T>(items: &[T], out: &mut String, each: impl Fn(&T, &mut String)) {
    out.push('(');
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        each(item, out);
    }
    out.push(')');
}

/// `none`, or `(some <value>)`.
fn option<T>(value: Option<&T>, out: &mut String, each: impl FnOnce(&T, &mut String)) {
    match value {
        None => out.push_str("none"),
        Some(value) => node("some", out, |out| {
            out.push(' ');
            each(value, out);
        }),
    }
}

/// The form of a port: `none` for a scalar, `(some <index>)` for an indexed port, and
/// `(keyed <key>)` for a port with an `as` key.
fn port_form(form: &PortForm, out: &mut String) {
    match form {
        PortForm::Scalar => option::<Expr>(None, out, expr),
        PortForm::Indexed(k) => option(Some(k), out, expr),
        PortForm::Keyed(k) => node("keyed", out, |out| {
            out.push(' ');
            expr(k, out);
        }),
    }
}

/// The node `path` of an expression, also as the function of a receiver call.
fn path(head: Option<&Ident>, ty: &Ident, variant: &Ident, out: &mut String) {
    node("path", out, |out| {
        out.push(' ');
        head_dump(head, out);
        ident(ty, out);
        out.push(' ');
        ident(variant, out);
    });
}

fn expr(e: &Expr, out: &mut String) {
    let sp = |out: &mut String| out.push(' ');
    match e {
        Expr::Num { value, .. } => node("num", out, |out| {
            sp(out);
            out.push_str(value.as_str());
        }),
        Expr::Bool { value, .. } => node("bool", out, |out| {
            sp(out);
            boolean(*value, out);
        }),
        Expr::Str { value, .. } => node("str", out, |out| {
            sp(out);
            quote(value, out);
        }),
        Expr::Name { name, .. } => node("name", out, |out| {
            sp(out);
            quote(name, out);
        }),
        Expr::Unary { op, arg, .. } => node("unary", out, |out| {
            sp(out);
            constructor(op, out);
            sp(out);
            expr(arg, out);
        }),
        Expr::Binary { op, lhs, rhs, .. } => node("binary", out, |out| {
            sp(out);
            constructor(op, out);
            sp(out);
            expr(lhs, out);
            sp(out);
            expr(rhs, out);
        }),
        Expr::Cond { cond, yes, no, .. } => node("cond", out, |out| {
            for part in [cond, yes, no] {
                sp(out);
                expr(part, out);
            }
        }),
        Expr::Call { callee, args, .. } => node("call", out, |out| {
            sp(out);
            expr(callee, out);
            sp(out);
            list(args, out, expr);
        }),
        Expr::Method {
            recv, callee, args, ..
        } => method(recv, callee, args, out),
        Expr::Index { base, args, .. } => node("index", out, |out| {
            sp(out);
            expr(base, out);
            sp(out);
            list(args, out, expr);
        }),
        Expr::Field { base, field, .. } => node("field", out, |out| {
            sp(out);
            expr(base, out);
            sp(out);
            ident(field, out);
        }),
        Expr::Range { base, hi, lo, .. } => node("range", out, |out| {
            for part in [base, hi, lo] {
                sp(out);
                expr(part, out);
            }
        }),
        Expr::Compr {
            var, lo, hi, body, ..
        } => node("compr", out, |out| {
            sp(out);
            ident(var, out);
            for part in [lo, hi, body] {
                sp(out);
                expr(part, out);
            }
        }),
        Expr::Unit { .. } => node("unit", out, |_| {}),
        Expr::Tuple { elems, .. } => node("tuple", out, |out| {
            sp(out);
            list(elems, out, expr);
        }),
        Expr::Array { elems, .. } => node("array", out, |out| {
            sp(out);
            list(elems, out, expr);
        }),
        Expr::Select { base, index, .. } => node("select", out, |out| {
            sp(out);
            expr(base, out);
            sp(out);
            out.push_str(index.as_str());
        }),
        Expr::Path {
            head, ty, variant, ..
        } => path(head.as_ref(), ty, variant, out),
        Expr::Match { scrut, arms, .. } => match_expr(scrut, arms, out),
        Expr::Record {
            head, fields, base, ..
        } => record(head, fields, base.as_deref(), out),
        Expr::Builtin { args, .. } => builtin(args, out),
        Expr::ArrayType { .. } | Expr::FnType { .. } => type_expr_in_expr(e, out),
    }
}

/// A builtin in an expression or in a type position: its name, then the list of its operands.
fn builtin(args: &BuiltinArgs, out: &mut String) {
    node("builtin", out, |out| {
        out.push(' ');
        out.push_str(args.builtin().name());
        out.push(' ');
        let operands: Vec<&Expr> = args.operands().collect();
        list(&operands, out, |x, out| expr(x, out));
    });
}

/// An array type or a function type in an expression.
fn type_expr_in_expr(e: &Expr, out: &mut String) {
    let sp = |out: &mut String| out.push(' ');
    match e {
        Expr::ArrayType { elem, len, .. } => node("arraytype", out, |out| {
            sp(out);
            type_expr(elem, out);
            sp(out);
            expr(len, out);
        }),
        Expr::FnType { params, ret, .. } => node("fntype", out, |out| {
            sp(out);
            list(params, out, fn_param);
            sp(out);
            type_expr(ret, out);
        }),
        _ => {}
    }
}

/// A receiver call: its receiver, its function, and its arguments (ADR 0046).
fn method(recv: &Expr, callee: &Callee, args: &[Expr], out: &mut String) {
    node("method", out, |out| {
        out.push(' ');
        expr(recv, out);
        out.push(' ');
        match callee {
            Callee::Name(name) => ident(name, out),
            Callee::Path {
                head, ty, variant, ..
            } => path(head.as_ref(), ty, variant, out),
        }
        out.push(' ');
        list(args, out, expr);
    });
}

fn match_expr(scrut: &Expr, arms: &[Arm], out: &mut String) {
    node("match", out, |out| {
        out.push(' ');
        expr(scrut, out);
        out.push(' ');
        list(arms, out, arm);
    });
}

fn record(head: &Expr, fields: &[RecordEntry], base: Option<&Expr>, out: &mut String) {
    node("record", out, |out| {
        out.push(' ');
        expr(head, out);
        out.push(' ');
        list(fields, out, |f, out| {
            out.push('(');
            ident(&f.name, out);
            out.push(' ');
            expr(&f.value, out);
            out.push(')');
        });
        out.push(' ');
        option(base, out, expr);
    });
}

fn pattern(p: &Pattern, out: &mut String) {
    match p {
        Pattern::Wild { .. } => node("wild", out, |_| {}),
        Pattern::Int { neg, value, .. } => node("int", out, |out| {
            out.push(' ');
            boolean(*neg, out);
            out.push(' ');
            out.push_str(value.as_str());
        }),
        Pattern::Bool { value, .. } => node("bool", out, |out| {
            out.push(' ');
            boolean(*value, out);
        }),
        Pattern::Variant {
            head,
            ty,
            variant,
            binders,
            ..
        } => node("variant", out, |out| {
            out.push(' ');
            head_dump(head.as_ref(), out);
            ident(ty, out);
            out.push(' ');
            ident(variant, out);
            out.push(' ');
            list(binders, out, |b, out| option(b.as_ref(), out, ident));
        }),
    }
}

/// An arm with one pattern prints as `(arm <pat> <value>)`, and an arm with another number of
/// patterns as `(arm (<pat> ...) <value>)` (ADR 0054).
fn arm(a: &Arm, out: &mut String) {
    node("arm", out, |out| {
        out.push(' ');
        match a.pats.as_slice() {
            [p] => pattern(p, out),
            ps => list(ps, out, pattern),
        }
        out.push(' ');
        expr(&a.value, out);
    });
}

fn fn_param(p: &FnParam, out: &mut String) {
    node("fnparam", out, |out| {
        out.push(' ');
        boolean(p.mutable, out);
        out.push(' ');
        type_expr(&p.ty, out);
    });
}

/// The first name of a path of three parts with its space, or nothing.
fn head_dump(head: Option<&Ident>, out: &mut String) {
    if let Some(h) = head {
        ident(h, out);
        out.push(' ');
    }
}

/// The module of an `inst`: its name, or `(path <quals> <module>)`.
/// The domain map of an `inst`: `none`, or `(some <entries>)` (slice 6b).
fn domain_map(map: Option<&[DomainBinding]>, out: &mut String) {
    match map {
        None => out.push_str("none"),
        Some(entries) => node("some", out, |out| {
            out.push(' ');
            list(entries, out, domain_binding);
        }),
    }
}

/// An entry of a domain map: `(domainbinding <formal> <actual>)` (slice 6b).
fn domain_binding(b: &DomainBinding, out: &mut String) {
    node("domainbinding", out, |out| {
        out.push(' ');
        ident(&b.formal, out);
        out.push(' ');
        ident(&b.actual, out);
    });
}

fn module_dump(quals: &[Ident], module: &Ident, out: &mut String) {
    if quals.is_empty() {
        ident(module, out);
        return;
    }
    node("path", out, |out| {
        for q in quals {
            out.push(' ');
            ident(q, out);
        }
        out.push(' ');
        ident(module, out);
    });
}

fn type_expr(t: &TypeExpr, out: &mut String) {
    match t {
        TypeExpr::Path {
            head, qual, name, ..
        } => node("path", out, |out| {
            out.push(' ');
            head_dump(head.as_ref(), out);
            ident(qual, out);
            out.push(' ');
            ident(name, out);
        }),
        TypeExpr::Name { name, .. } => node("name", out, |out| {
            out.push(' ');
            quote(name, out);
        }),
        TypeExpr::Index { base, args, .. } => node("index", out, |out| {
            out.push(' ');
            type_expr(base, out);
            out.push(' ');
            list(args, out, expr);
        }),
        TypeExpr::Unit { .. } => node("unit", out, |_| {}),
        TypeExpr::Tuple { elems, .. } => node("tuple", out, |out| {
            out.push(' ');
            list(elems, out, type_expr);
        }),
        TypeExpr::Array { elem, len, .. } => node("array", out, |out| {
            out.push(' ');
            type_expr(elem, out);
            out.push(' ');
            expr(len, out);
        }),
        TypeExpr::Fn { params, ret, .. } => node("fn", out, |out| {
            out.push(' ');
            list(params, out, fn_param);
            out.push(' ');
            type_expr(ret, out);
        }),
        TypeExpr::Builtin { args, .. } => builtin(args, out),
        TypeExpr::Call { callee, args, .. } => type_call(callee, args, out),
    }
}

/// A call in a type position, as Lean dumps `TypeExpr.call`: the callee dumps as a type.
fn type_call(callee: &Expr, args: &[Expr], out: &mut String) {
    node("call", out, |out| {
        out.push(' ');
        callee_type(callee, out);
        out.push(' ');
        list(args, out, expr);
    });
}

/// The callee of a call in a type position, which holds the expression form of a type, as the
/// dump of the type. A name, a path, `()`, and a builtin dump alike in both forms.
fn callee_type(e: &Expr, out: &mut String) {
    match e {
        Expr::Index { base, args, .. } => node("index", out, |out| {
            out.push(' ');
            callee_type(base, out);
            out.push(' ');
            list(args, out, expr);
        }),
        Expr::Call { callee, args, .. } => type_call(callee, args, out),
        Expr::Tuple { elems, .. } => node("tuple", out, |out| {
            out.push(' ');
            list(elems, out, callee_type);
        }),
        Expr::ArrayType { elem, len, .. } => node("array", out, |out| {
            out.push(' ');
            type_expr(elem, out);
            out.push(' ');
            expr(len, out);
        }),
        Expr::FnType { params, ret, .. } => node("fn", out, |out| {
            out.push(' ');
            list(params, out, fn_param);
            out.push(' ');
            type_expr(ret, out);
        }),
        _ => expr(e, out),
    }
}

/// The fields of a node, each after a space.
macro_rules! fields {
    ($out:ident; $($part:expr),* $(,)?) => {{
        $( $out.push(' '); $part; )*
    }};
}

/// An attachment, as Lean `Attachment.dumpTo`: each path as the module of an `inst`, then its
/// arguments.
fn attachment(a: &Attachment, out: &mut String) {
    node("attachment", out, |out| {
        fields!(out; module_dump(&a.contract_quals, &a.contract, out),
            list(&a.contract_args, out, expr), module_dump(&a.proof_quals, &a.proof, out),
            list(&a.proof_args, out, expr));
    });
}

fn stmt(s: &Stmt, out: &mut String) {
    match s {
        Stmt::Local {
            mutable,
            name,
            ty,
            value,
            ..
        } => node("local", out, |out| {
            fields!(out; boolean(*mutable, out), ident(name, out),
                option(ty.as_ref(), out, type_expr), expr(value, out));
        }),
        Stmt::Assign { target, value, .. } => node("assign", out, |out| {
            fields!(out; expr(target, out), expr(value, out));
        }),
        Stmt::Connect { target, value, .. } => node("connect", out, |out| {
            fields!(out; expr(target, out), expr(value, out));
        }),
        Stmt::Reg {
            name,
            ty,
            domain,
            init,
            ..
        } => node("reg", out, |out| {
            fields!(out; ident(name, out), type_expr(ty, out),
                option(domain.as_ref(), out, ident), option(init.as_ref(), out, expr));
        }),
        Stmt::Wire {
            name, ty, domain, ..
        } => node("wire", out, |out| {
            fields!(out; ident(name, out), type_expr(ty, out),
                option(domain.as_ref(), out, ident));
        }),
        Stmt::Mem {
            name,
            word,
            depth,
            domain,
            ..
        } => node("mem", out, |out| {
            fields!(out; ident(name, out), type_expr(word, out), expr(depth, out),
                option(domain.as_ref(), out, ident));
        }),
        Stmt::Input {
            name,
            form,
            ty,
            domain,
            ..
        } => node("input", out, |out| {
            fields!(out; ident(name, out), port_form(form, out), type_expr(ty, out),
                option(domain.as_ref(), out, ident));
        }),
        Stmt::Output {
            name,
            form,
            ty,
            domain,
            ..
        } => node("output", out, |out| {
            fields!(out; ident(name, out), port_form(form, out), type_expr(ty, out),
                option(domain.as_ref(), out, ident));
        }),
        Stmt::Inst {
            name,
            quals,
            module,
            args,
            map,
            ..
        } => node("inst", out, |out| {
            fields!(out; ident(name, out), module_dump(quals, module, out),
                list(args, out, expr), domain_map(map.as_deref(), out));
        }),
        Stmt::Ret { value, .. } => node("ret", out, |out| {
            fields!(out; option(value.as_ref(), out, expr));
        }),
        Stmt::CtIf { cond, yes, no, .. } => node("ctif", out, |out| {
            fields!(out; expr(cond, out), list(yes, out, stmt),
                option(no.as_ref(), out, |no, out| list(no, out, stmt)));
        }),
        Stmt::CtFor {
            var, lo, hi, body, ..
        } => node("ctfor", out, |out| {
            fields!(out; ident(var, out), expr(lo, out), expr(hi, out), list(body, out, stmt));
        }),
        Stmt::Block { body, .. } => node("block", out, |out| {
            fields!(out; list(body, out, stmt));
        }),
        Stmt::Expr { value, .. } => node("expr", out, |out| {
            fields!(out; expr(value, out));
        }),
        Stmt::Alias { name, ty, .. } => node("alias", out, |out| {
            fields!(out; ident(name, out), type_expr(ty, out));
        }),
    }
}

fn param(p: &Param, out: &mut String) {
    node("param", out, |out| {
        fields!(out; constructor(&p.mode, out), ident(&p.name, out), type_expr(&p.ty, out));
    });
}

fn bit_range(r: &BitRange, out: &mut String) {
    node("bitrange", out, |out| {
        fields!(out; expr(&r.hi, out), option(r.lo.as_ref(), out, expr));
    });
}

/// A field, as Lean `StructField.dumpTo`: its range only when it has one (ADR 0057).
fn struct_field(f: &StructField, out: &mut String) {
    node("structfield", out, |out| {
        fields!(out; ident(&f.name, out));
        if let Some(r) = &f.range {
            fields!(out; bit_range(r, out));
        }
        fields!(out; type_expr(&f.ty, out));
    });
}

fn member(m: &Member, out: &mut String) {
    match m {
        Member::Field(f) => struct_field(f, out),
        Member::Reserved { range, .. } => node("reserved", out, |out| {
            fields!(out; bit_range(range, out));
        }),
    }
}

fn variant(v: &Variant, out: &mut String) {
    node("variant", out, |out| {
        fields!(out; ident(&v.name, out), list(&v.payload, out, type_expr), expr(&v.tag, out));
    });
}

fn item_dump(item: &Item, out: &mut String) {
    match item {
        Item::Import { dep, name, .. } => node("import", out, |out| {
            fields!(out; ident(dep, out), ident(name, out));
        }),
        Item::Pub { item, .. } => node("pub", out, |out| {
            out.push(' ');
            item_dump(item, out);
        }),
        Item::Const {
            name, ty, value, ..
        } => node("const", out, |out| {
            fields!(out; ident(name, out), type_expr(ty, out), expr(value, out));
        }),
        Item::Fn {
            comptime,
            name,
            params,
            ret,
            body,
            ..
        } => node("fn", out, |out| {
            fields!(out; boolean(*comptime, out), ident(name, out), list(params, out, param),
                type_expr(ret, out), list(body, out, stmt));
        }),
        Item::Module {
            name,
            params,
            domains,
            attach,
            body,
            ext: None,
            ..
        } => node("module", out, |out| {
            fields!(out; ident(name, out), list(params, out, param),
                option(domains.as_ref(), out, |ds, out| list(ds, out, ident)),
                option(attach.as_ref(), out, attachment), list(body, out, stmt));
        }),
        Item::Module {
            name,
            domains,
            body,
            ext: Some(key),
            ..
        } => node("extern", out, |out| {
            fields!(out; ident(name, out),
                option(domains.as_ref(), out, |ds, out| list(ds, out, ident)),
                quote(&key.key, out), list(body, out, stmt));
        }),
        Item::Struct {
            name,
            params,
            word,
            members,
            ..
        } => node("struct", out, |out| {
            fields!(out; ident(name, out), list(params, out, param));
            if let Some(w) = word {
                fields!(out; type_expr(w, out));
            }
            fields!(out; list(members, out, member));
        }),
        Item::Alias { name, ty, .. } => node("alias", out, |out| {
            fields!(out; ident(name, out), type_expr(ty, out));
        }),
        Item::Enum {
            name,
            tag,
            variants,
            ..
        } => node("enum", out, |out| {
            fields!(out; ident(name, out), type_expr(tag, out), list(variants, out, variant));
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::dump;
    use crate::parse;

    /// The dump of a source text that has no error.
    fn dump_of(source: &str) -> String {
        let parsed = parse(source).unwrap();
        assert!(parsed.errors.is_empty(), "{source}: {:?}", parsed.errors);
        dump(parsed.ast.as_deref().unwrap_or_default())
    }

    /// The dump of the expression `e` in a constant.
    fn expr_of(e: &str) -> String {
        let text = dump_of(&format!("const X: T = {e};"));
        let body = text
            .strip_prefix("(const \"X\" (name \"T\") ")
            .unwrap_or(&text);
        body.strip_suffix(")\n").unwrap_or(body).to_owned()
    }

    /// The dump of the statement `s` in a module.
    fn stmt_of(s: &str) -> String {
        let text = dump_of(&format!("module M() {{ {s} }}"));
        let body = text
            .strip_prefix("(module \"M\" () none none (")
            .unwrap_or(&text);
        body.strip_suffix("))\n").unwrap_or(body).to_owned()
    }

    #[test]
    fn no_items_dump_to_nothing() {
        assert_eq!(dump_of(""), "");
        assert_eq!(dump_of("// a\n"), "");
    }

    #[test]
    fn function_types() {
        assert_eq!(expr_of("fn () -> T"), "(fntype () (name \"T\"))");
        assert_eq!(
            expr_of("fn (T, mut U) -> V"),
            "(fntype ((fnparam false (name \"T\")) (fnparam true (name \"U\"))) (name \"V\"))"
        );
        assert_eq!(
            expr_of("-fn (A) -> fn () -> B"),
            "(unary neg (fntype ((fnparam false (name \"A\"))) (fn () (name \"B\"))))"
        );
        assert_eq!(
            dump_of("type F = fn (mut T,) -> UInt[8];"),
            "(alias \"F\" (fn ((fnparam true (name \"T\"))) (index (name \"UInt\") ((num 8)))))\n"
        );
    }

    #[test]
    fn expressions() {
        assert_eq!(expr_of("42"), "(num 42)");
        assert_eq!(expr_of("0xff"), "(num 255)");
        assert_eq!(expr_of("0b101"), "(num 5)");
        assert_eq!(expr_of("007"), "(num 7)");
        assert_eq!(expr_of("true"), "(bool true)");
        assert_eq!(expr_of("false"), "(bool false)");
        assert_eq!(expr_of("\"a\""), "(str \"a\")");
        assert_eq!(expr_of("x"), "(name \"x\")");
        assert_eq!(expr_of("!x"), "(unary not (name \"x\"))");
        assert_eq!(expr_of("~x"), "(unary inv (name \"x\"))");
        assert_eq!(expr_of("-x"), "(unary neg (name \"x\"))");
        assert_eq!(expr_of("a +% b"), "(binary addw (name \"a\") (name \"b\"))");
        assert_eq!(
            expr_of("if (c) { 1 } else { 2 }"),
            "(cond (name \"c\") (num 1) (num 2))"
        );
        assert_eq!(expr_of("f()"), "(call (name \"f\") ())");
        assert_eq!(expr_of("f(1, 2)"), "(call (name \"f\") ((num 1) (num 2)))");
        assert_eq!(expr_of("a[1]"), "(index (name \"a\") ((num 1)))");
        assert_eq!(expr_of("a.b"), "(field (name \"a\") \"b\")");
    }

    #[test]
    fn every_binary_operator_has_its_name() {
        let ops = [
            ("||", "lor"),
            ("&&", "land"),
            ("|", "or"),
            ("^", "xor"),
            ("&", "and"),
            ("==", "eq"),
            ("!=", "ne"),
            ("<", "lt"),
            ("<=", "le"),
            (">", "gt"),
            (">=", "ge"),
            ("<<", "shl"),
            (">>", "shr"),
            ("+", "add"),
            ("-", "sub"),
            ("+%", "addw"),
            ("-%", "subw"),
            ("*", "mul"),
            ("/", "div"),
            ("%", "rem"),
            ("*%", "mulw"),
        ];
        for (op, name) in ops {
            assert_eq!(
                expr_of(&format!("a {op} b")),
                format!("(binary {name} (name \"a\") (name \"b\"))")
            );
        }
    }

    #[test]
    fn strings_escape_like_the_grammar() {
        assert_eq!(
            expr_of(r#""a\"b\\c\nd\re\tf""#),
            r#"(str "a\"b\\c\nd\re\tf")"#
        );
        assert_eq!(expr_of("\"é∀\""), "(str \"é∀\")");
    }

    #[test]
    fn a_number_has_any_size() {
        let big = "123456789012345678901234567890";
        assert_eq!(expr_of(big), format!("(num {big})"));
    }

    /// Each accepted form of a reset value and the text that Lean `Print` writes for its AST give
    /// one dump: parse, print, and parse again (ADR 0047). `Print` writes `= _` for no value and
    /// `= (_)` for the name `_`.
    #[test]
    fn a_reset_value_parses_back_from_its_printed_text() {
        let pairs = [
            ("reg r: T = _;", "reg r: T = _;"),
            ("reg r: T =/* a */_ // b\n ;", "reg r: T = _;"),
            ("reg r: T in d =_;", "reg r: T in d = _;"),
            ("reg r: T = ( _ );", "reg r: T = (_);"),
            ("reg r: T = _+%1;", "reg r: T = _ +% 1;"),
            ("reg r: T = _x;", "reg r: T = _x;"),
        ];
        for (source, printed) in pairs {
            assert_eq!(stmt_of(source), stmt_of(printed), "{source}");
        }
        assert_eq!(
            stmt_of("reg r: T = _ +% 1;"),
            "(reg \"r\" (name \"T\") none (some (binary addw (name \"_\") (num 1))))"
        );
    }

    #[test]
    fn statements() {
        assert_eq!(stmt_of("let x = 1;"), "(local false \"x\" none (num 1))");
        assert_eq!(
            stmt_of("let mut x: UInt[8] = 1;"),
            "(local true \"x\" (some (index (name \"UInt\") ((num 8)))) (num 1))"
        );
        assert_eq!(stmt_of("x = 1;"), "(assign (name \"x\") (num 1))");
        assert_eq!(stmt_of("x := 1;"), "(connect (name \"x\") (num 1))");
        assert_eq!(
            stmt_of("reg r: T = 0;"),
            "(reg \"r\" (name \"T\") none (some (num 0)))"
        );
        assert_eq!(
            stmt_of("reg r: T = _;"),
            "(reg \"r\" (name \"T\") none none)"
        );
        assert_eq!(
            stmt_of("reg r: T = (_);"),
            "(reg \"r\" (name \"T\") none (some (name \"_\")))"
        );
        assert_eq!(stmt_of("wire w: T;"), "(wire \"w\" (name \"T\") none)");
        assert_eq!(
            stmt_of("mem m: [T; 4];"),
            "(mem \"m\" (name \"T\") (num 4) none)"
        );
        assert_eq!(
            stmt_of("input i: T;"),
            "(input \"i\" none (name \"T\") none)"
        );
        assert_eq!(
            stmt_of("output o: T;"),
            "(output \"o\" none (name \"T\") none)"
        );
        assert_eq!(
            stmt_of("reg r: T in d = 0;"),
            "(reg \"r\" (name \"T\") (some \"d\") (some (num 0)))"
        );
        assert_eq!(
            stmt_of("mem m: [T; 4] in d;"),
            "(mem \"m\" (name \"T\") (num 4) (some \"d\"))"
        );
        assert_eq!(
            stmt_of("output o: T in d as \"p\";"),
            "(output \"o\" (keyed (str \"p\")) (name \"T\") (some \"d\"))"
        );
        assert_eq!(
            stmt_of("instance u = Child(1);"),
            "(inst \"u\" \"Child\" ((num 1)) none)"
        );
        assert_eq!(
            stmt_of("instance u = Child() with {};"),
            "(inst \"u\" \"Child\" () (some ()))"
        );
        assert_eq!(
            stmt_of("instance u = Child() with { c = a, d = b, };"),
            "(inst \"u\" \"Child\" () (some ((domainbinding \"c\" \"a\") \
             (domainbinding \"d\" \"b\"))))"
        );
        assert_eq!(stmt_of("return;"), "(ret none)");
        assert_eq!(stmt_of("return 1;"), "(ret (some (num 1)))");
        assert_eq!(
            stmt_of("comptime if (c) { x; }"),
            "(ctif (name \"c\") ((expr (name \"x\"))) none)"
        );
        assert_eq!(
            stmt_of("comptime if (c) { } else { x; }"),
            "(ctif (name \"c\") () (some ((expr (name \"x\")))))"
        );
        assert_eq!(
            stmt_of("comptime for i in 0 .. 4 { x; }"),
            "(ctfor \"i\" (num 0) (num 4) ((expr (name \"x\"))))"
        );
        assert_eq!(stmt_of("{ }"), "(block ())");
        assert_eq!(stmt_of("x;"), "(expr (name \"x\"))");
        assert_eq!(stmt_of("x; y;"), "(expr (name \"x\")) (expr (name \"y\"))");
    }

    #[test]
    fn receiver_calls() {
        assert_eq!(
            expr_of("t.f(x)"),
            "(method (name \"t\") \"f\" ((name \"x\")))"
        );
        assert_eq!(
            expr_of("t.0.f(x)"),
            "(method (select (name \"t\") 0) \"f\" ((name \"x\")))"
        );
        assert_eq!(
            expr_of("xs.push(1,)"),
            "(method (name \"xs\") \"push\" ((num 1)))"
        );
        assert_eq!(expr_of("x.f()"), "(method (name \"x\") \"f\" ())");
        assert_eq!(
            expr_of("a.b.c(1).d"),
            "(field (method (field (name \"a\") \"b\") \"c\" ((num 1))) \"d\")"
        );
        assert_eq!(
            expr_of("x.f(a)(b)"),
            "(call (method (name \"x\") \"f\" ((name \"a\"))) ((name \"b\")))"
        );
        assert_eq!(
            expr_of("(x.f)(1)"),
            "(call (field (name \"x\") \"f\") ((num 1)))"
        );
        assert_eq!(
            expr_of("(a + b).f(c)"),
            "(method (binary add (name \"a\") (name \"b\")) \"f\" ((name \"c\")))"
        );
        assert_eq!(
            stmt_of("xs.push(x);"),
            "(expr (method (name \"xs\") \"push\" ((name \"x\"))))"
        );
    }

    #[test]
    fn type_forms() {
        assert_eq!(
            expr_of("[UInt[8]; 4]"),
            "(arraytype (index (name \"UInt\") ((num 8))) (num 4))"
        );
        assert_eq!(
            expr_of("[T; 4]()"),
            "(call (arraytype (name \"T\") (num 4)) ())"
        );
        assert_eq!(
            stmt_of("type A = [UInt[8]; 4];"),
            "(alias \"A\" (array (index (name \"UInt\") ((num 8))) (num 4)))"
        );
        assert_eq!(
            dump_of("struct P(comptime W: Nat) { a: UInt[W], b: Bool, }"),
            "(struct \"P\" ((param comptime \"W\" (name \"Nat\"))) ((structfield \"a\" \
             (index (name \"UInt\") ((name \"W\")))) (structfield \"b\" (name \"Bool\"))))\n"
        );
        assert_eq!(dump_of("struct P {}"), "(struct \"P\" () ())\n");
        assert_eq!(dump_of("struct P() {}"), "(struct \"P\" () ())\n");
        assert_eq!(
            dump_of("type A = (T, U);"),
            "(alias \"A\" (tuple ((name \"T\") (name \"U\"))))\n"
        );
    }

    #[test]
    fn items() {
        assert_eq!(
            dump_of("const C: T = 1;\nconst D: T = 2;"),
            "(const \"C\" (name \"T\") (num 1))\n(const \"D\" (name \"T\") (num 2))\n"
        );
        assert_eq!(
            dump_of("fn f() -> T { }"),
            "(fn false \"f\" () (name \"T\") ())\n"
        );
        assert_eq!(
            dump_of("comptime fn f(a: T, comptime n: Nat) -> T { return a; }"),
            "(fn true \"f\" ((param none \"a\" (name \"T\")) (param comptime \"n\" (name \"Nat\"))) \
             (name \"T\") ((ret (some (name \"a\")))))\n"
        );
        assert_eq!(
            dump_of("module M(comptime n: Nat) { }"),
            "(module \"M\" ((param comptime \"n\" (name \"Nat\"))) none none ())\n"
        );
        assert_eq!(
            dump_of("fn f(mut xs: L, comptime T: Type, x: T) -> T {}"),
            "(fn false \"f\" ((param mut \"xs\" (name \"L\")) \
             (param comptime \"T\" (name \"Type\")) (param none \"x\" (name \"T\"))) \
             (name \"T\") ())\n"
        );
        assert_eq!(
            dump_of("comptime fn g(mut n: Nat) -> () {}"),
            "(fn true \"g\" ((param mut \"n\" (name \"Nat\"))) (unit) ())\n"
        );
        assert_eq!(
            dump_of("module M() domains(clk) { }"),
            "(module \"M\" () (some (\"clk\")) none ())\n"
        );
    }
}
