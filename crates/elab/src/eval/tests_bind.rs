// SPDX-License-Identifier: Apache-2.0
//! The cases of the typed use and the bindings of a hardware aggregate in
//! `Silicon.Source.Test.Eval` and `Test.Elab` in Lean (design sections 5.4 and 7.3): a typed use
//! that never expands a reference, the parts that check in walk order before the charge, the
//! copy of a register read, the leaf `let` statements of a binding, the rebind of a place update
//! with its exact charge, the arguments, the results, and the write-backs. The tests count the
//! work of each walk and not the time.

use super::{Evaluator, Slot, Stop};
use crate::agg::{Agg, Base};
use crate::counters;
use crate::hw::{Handle, Kind, Op, Seen, Val};
use crate::names::{self, Field, PathId, Role, Step};
use crate::ops::Fuel;
use crate::scan;
use crate::tests_elab::{load, names as core_names};
use crate::types::{Ty, TyId};
use crate::value::Value;
use crate::{Budget, int::Int};
use parse::ast::{Expr, Item, Pattern, Pos};

const AT: Pos = Pos::root(1, 1);

/// The core name of `p` as text.
pub(super) fn name_of(ev: &Evaluator<'_>, p: PathId) -> String {
    names::encode(&ev.paths.name(p, &ev.syms.texts))
}

fn base_text(ev: &Evaluator<'_>, b: &Base) -> String {
    match b {
        Base::Name(p) => name_of(ev, *p),
        Base::Out(i, q) => format!("{}.{}", name_of(ev, *i), name_of(ev, *q)),
        Base::Word(m, off) => format!("{}+{off}", name_of(ev, *m)),
    }
}

/// A hardware leaf: its core name, or `hardware T` for an operation.
fn hw_text(ev: &Evaluator<'_>, h: crate::hw::HwId) -> String {
    match ev.graph.node(h) {
        Some(n) => match &n.op {
            Op::Ref(p) => name_of(ev, *p),
            Op::Lit(v) => v.serialize(&ev.tys),
            _ => format!("hardware {}", ev.tys.text_of(&n.ty)),
        },
        None => String::new(),
    }
}

/// An aggregate: a part of a node prints in brackets, and a reference as `ref` and its base.
fn agg_text(ev: &Evaluator<'_>, a: &Agg) -> String {
    match a {
        Agg::Static(v) => v.serialize(&ev.tys),
        Agg::Hw(h) => hw_text(ev, *h),
        Agg::Ref(b, _) => format!("ref {}", base_text(ev, b)),
        Agg::Handle(h) => ev.text(Seen::Handle(h)),
        Agg::Array(_, p) | Agg::Tuple(_, p) | Agg::Record(_, p) | Agg::List(_, p) => {
            let parts: Vec<String> = p.0.iter().map(|x| agg_text(ev, x)).collect();
            format!("[{}]", parts.join(", "))
        }
    }
}

fn val_text(ev: &Evaluator<'_>, v: &Val) -> String {
    match v {
        Val::Agg(a) => agg_text(ev, a),
        Val::Hw(h) => hw_text(ev, *h),
        Val::Static(v) => v.serialize(&ev.tys),
        v => ev.text(v.seen()),
    }
}

pub(super) fn error_text<T>(r: Result<T, Stop>) -> Result<T, String> {
    match r {
        Ok(v) => Ok(v),
        Err(Stop::Error(e)) => Err(format!("{} {}:{}", e.code, e.pos.line, e.pos.col)),
        Err(_) => Err("stop".to_owned()),
    }
}

/// An evaluator over `src` with the run number `run`, which keys its counters.
pub(super) fn evaluator(file: &resolve::Resolved, run: u64) -> Evaluator<'_> {
    Evaluator::new(
        file,
        None,
        Budget {
            fuel: run,
            depth: 1000,
        },
        scan::of(file, None),
        names::sha16,
    )
}

/// A hardware leaf of the type `ty` with the core name `name`.
fn leaf(ev: &mut Evaluator<'_>, name: &str, ty: Ty) -> Agg {
    ev.syms.texts.push(name.to_owned());
    let sym = ev.syms.texts.len() - 1;
    let p = ev.paths.child(None, sym);
    Agg::Hw(ev.graph.mk(AT, ty, Op::Ref(p), Vec::new()))
}

pub(super) fn tuple_of(ev: &mut Evaluator<'_>, parts: Vec<Ty>) -> TyId {
    let parts = parts.into_iter().map(|t| ev.tys.mk(t)).collect();
    ev.tys.tuple(parts)
}

pub(super) fn node(ev: &Evaluator<'_>, ty: TyId, parts: Vec<Agg>) -> Val {
    match Agg::node(&ev.graph, &ev.tys, ty, parts) {
        Some(a) => a.into_val(),
        None => Val::Static(Value::Unit),
    }
}

/// A reference to the core name `name` of the type `t`.
fn reference(ev: &mut Evaluator<'_>, name: &str, t: TyId) -> Agg {
    ev.syms.texts.push(name.to_owned());
    let sym = ev.syms.texts.len() - 1;
    Agg::Ref(Base::Name(ev.paths.child(None, sym)), t)
}

const TUPLES: &str = "type A = (Bool, UInt[4]);\ntype B = (Bool, Nat);\ntype C = (UInt[1], Nat);\n\
    type D = (Nat, UInt[1]);\ntype E = (Bool, UInt[8]);\n\
    type F = (Bool, [UInt[8]; 4], UInt[4]);\nstruct Q { a: Bool }\nstruct R { a: Bool }\n";

/// The typed use of the value that `make` builds at the type expression `ty` after the items
/// of `src`. The result shows the value and the units of the typed use alone, with the fuel
/// `fuel` for it. `run` keys the counters.
fn typed_use(
    src: &str,
    ty: &str,
    run: u64,
    fuel: u64,
    make: impl FnOnce(&mut Evaluator<'_>, TyId) -> Val,
) -> String {
    let file = load(src).unwrap();
    let e = parse::parse_expr(ty, parse::DEFAULT_SYNTAX_DEPTH, 0)
        .unwrap()
        .unwrap();
    let top = resolve::resolve_expr(&file, e).unwrap().unwrap();
    let mut ev = Evaluator::new(
        &file,
        Some(&top),
        Budget {
            fuel: run,
            depth: 1000,
        },
        scan::of(&file, Some(&top)),
        names::sha16,
    );
    let t = match ev.eval(top.expr()) {
        Ok(Some(out)) => match ev.store.value(&out) {
            Value::Type(t) => *t,
            _ => return "no type".to_owned(),
        },
        _ => return "no type".to_owned(),
    };
    let v = make(&mut ev, t);
    ev.fuel = Fuel::new(fuel);
    match error_text(ev.typed_use(AT, t, false, super::Out::Made(v), super::typed::Whole)) {
        Ok(x) => format!("{} {}", val_text(&ev, &x), fuel - ev.fuel.left()),
        Err(e) => e,
    }
}

fn pair(ev: &mut Evaluator<'_>, second: Ty, x: Value) -> Val {
    let t = tuple_of(ev, vec![Ty::Bool, second]);
    let b = leaf(ev, "b", Ty::Bool);
    node(ev, t, vec![b, Agg::Static(x)])
}

pub(super) fn int(n: i64) -> Value {
    Value::Int(Int::from_decimal(&n.to_string()).unwrap_or_else(Int::zero))
}

/// A reference checks by its type in one step and never expands. Thus a typed use of a
/// reference to a huge array at its own type takes no unit and walks nothing, and another type
/// is `S010` before any charge.
#[test]
fn a_typed_use_of_a_reference_at_its_type_takes_one_step() {
    let run = 700_000_200;
    let huge = typed_use("", "[UInt[8]; 1099511627776]", run, 0, |ev, t| {
        reference(ev, "r", t).into_val()
    });
    assert_eq!(huge, "ref r 0");
    let c = counters::last();
    assert_eq!((c.typed, c.nodes, c.bound, c.expanded), (0, 0, 0, 0));
    let other = typed_use("", "[UInt[4]; 4]", run + 1, 0, |ev, _| {
        let t = ev.tys.mk(Ty::UInt(8));
        let t = ev.tys.array(t, Int::from_u64(4));
        reference(ev, "r", t).into_val()
    });
    assert_eq!(other, "S010 1:1");
}

/// Another aggregate checks each part first: a hardware leaf needs the type of its position
/// (`S010`), and a static leaf its sign (`S012`). The first failing part in walk order reports,
/// before the charge. Then the conversion charges the size of the value plus the size of the
/// result, here 3 + 3. Then a static leaf converts and checks its fit (`S012`), after the
/// charge. A reference part keeps its form and counts its zero size, here 5, in both sizes.
#[test]
fn the_parts_check_in_walk_order_before_the_charge() {
    let plenty = 1000;
    let typed = |src: &str, ty: &str, run: u64, fuel: u64, second: Ty, x: Value| {
        typed_use(src, ty, run, fuel, move |ev, _| pair(ev, second, x))
    };
    assert_eq!(
        typed(TUPLES, "A", 700_000_210, plenty, Ty::Int, int(3)),
        "[b, (uint 4 3)] 6"
    );
    assert_eq!(
        typed(TUPLES, "B", 700_000_211, 0, Ty::Int, int(-1)),
        "S012 1:1"
    );
    assert_eq!(
        typed(TUPLES, "C", 700_000_212, 0, Ty::Int, int(-1)),
        "S010 1:1"
    );
    let d = typed_use(TUPLES, "D", 700_000_213, 0, |ev, _| {
        let t = tuple_of(ev, vec![Ty::Int, Ty::Bool]);
        let b = leaf(ev, "b", Ty::Bool);
        node(ev, t, vec![Agg::Static(int(-1)), b])
    });
    assert_eq!(d, "S012 1:1");
    assert_eq!(
        typed(TUPLES, "E", 700_000_214, plenty, Ty::Int, int(300)),
        "S012 1:1"
    );
    assert_eq!(
        typed(TUPLES, "E", 700_000_215, 5, Ty::Int, int(300)),
        "S015 1:1"
    );
    let big = typed_use(TUPLES, "F", 700_000_216, plenty, |ev, _| {
        let arr = ev.tys.mk(Ty::UInt(8));
        let arr = ev.tys.array(arr, Int::from_u64(4));
        let t = {
            let (b, i) = (ev.tys.mk(Ty::Bool), ev.tys.mk(Ty::Int));
            ev.tys.tuple(vec![b, arr, i])
        };
        let b = leaf(ev, "b", Ty::Bool);
        let r = reference(ev, "r", arr);
        node(ev, t, vec![b, r, Agg::Static(int(3))])
    });
    assert_eq!(big, "[b, ref r, (uint 4 3)] 16");
}

/// A record needs its own struct type, and it converts nothing.
#[test]
fn a_record_needs_its_own_struct_type() {
    let own = typed_use(TUPLES, "Q", 700_000_220, 0, |ev, t| {
        let b = leaf(ev, "b", Ty::Bool);
        node(ev, t, vec![b])
    });
    assert_eq!(own, "[b] 0");
    let other = typed_use(TUPLES, "Q", 700_000_221, 0, |ev, _| {
        let Ok(r) = ev.spec(AT, 7, &[]) else {
            return Val::Static(Value::Unit);
        };
        let b = leaf(ev, "b", Ty::Bool);
        node(ev, r, vec![b])
    });
    assert_eq!(other, "S010 1:1");
}

/// A register of the type `t` as the handle that a use reads.
fn register(ev: &mut Evaluator<'_>, t: TyId) -> Val {
    ev.syms.texts.push("r".to_owned());
    let path = ev.paths.child(None, ev.syms.texts.len() - 1);
    Val::Handle(Handle::Res {
        kind: Kind::Reg,
        id: 0,
        ty: t,
        path,
    })
}

/// The copy of a register charges 1 for the handle. A read of an aggregate register is a
/// reference, so its copy also charges the zero size of its type. A huge one thus fails before
/// any leaf exists. A scalar read charges only the handle, as in slice 1. A read without a
/// hardware leaf makes a new static value with the charge of its zero size.
#[test]
fn the_copy_of_an_aggregate_register_read_charges_its_zero_size() {
    let copy = |run: u64, ty: Ty, len: Option<u64>, fuel: u64| {
        let file = load("").unwrap();
        let mut ev = evaluator(&file, run);
        let t = ev.tys.mk(ty);
        let t = match len {
            Some(n) => ev.tys.array(t, Int::from_u64(n)),
            None => t,
        };
        let r = register(&mut ev, t);
        ev.fuel = Fuel::new(fuel);
        match error_text(ev.typed_use(AT, t, true, super::Out::Named(r), super::typed::Whole)) {
            Ok(v) => format!("{} {}", val_text(&ev, &v), fuel - ev.fuel.left()),
            Err(e) => e,
        }
    };
    assert_eq!(copy(700_000_230, Ty::UInt(8), Some(4), 100), "ref r 6");
    assert_eq!(
        copy(700_000_231, Ty::UInt(8), Some(1 << 40), 100),
        "S015 1:1"
    );
    assert_eq!(copy(700_000_232, Ty::UInt(256), None, 100), "r 1");
    let empty = copy(700_000_233, Ty::Unit, Some(3), 100);
    assert!(empty.ends_with(" 5"), "{empty}");
}

/// The text of a hardware value in a core `let`.
pub(super) type Shown = fn(&Evaluator<'_>, crate::hw::HwId) -> String;

/// The text of the core `let` statements: each core name with its value.
fn lets_text(ev: &Evaluator<'_>, shown: Shown) -> String {
    let parts: Vec<String> = ev
        .naming
        .lets
        .iter()
        .map(|l| format!("{}={}", name_of(ev, l.path), shown(ev, l.value)))
        .collect();
    parts.join(" ")
}

/// The body of the function `f` of `src`. Its first parameter `x` is a mutable local with the
/// value that `base` makes at the name path of `x`, and it took its first core name, as a
/// copy-in does. The result shows the core `let` statements, the final value of `x`, and the
/// units of the body alone, with the fuel `fuel` for it. `run` keys the counters.
pub(super) fn run_f(
    src: &str,
    run: u64,
    fuel: u64,
    base: impl FnOnce(&mut Evaluator<'_>, PathId, TyId) -> Val + Send,
) -> String {
    run_shown(src, run, fuel, base, hw_text)
}

/// `run_f` with the text `shown` of the hardware value of each core `let`.
pub(super) fn run_shown(
    src: &str,
    run: u64,
    fuel: u64,
    base: impl FnOnce(&mut Evaluator<'_>, PathId, TyId) -> Val + Send,
    shown: Shown,
) -> String {
    let started = counters::Handoff::new(None);
    let slot = &started;
    let text = parse::on_stack(1024, move || {
        let text = run_shown_here(src, run, fuel, base, shown);
        counters::report(slot);
        text
    })
    .unwrap_or_else(|_| "stack".to_owned());
    counters::adopt(&started);
    text
}

/// `run_shown` on the thread that calls it.
fn run_shown_here(
    src: &str,
    run: u64,
    fuel: u64,
    base: impl FnOnce(&mut Evaluator<'_>, PathId, TyId) -> Val,
    shown: Shown,
) -> String {
    let file = load(src).unwrap();
    let mut ev = evaluator(&file, run);
    let drive = |ev: &mut Evaluator<'_>| -> Result<String, Stop> {
        let Some(item) = file
            .ast()
            .iter()
            .position(|it| matches!(it, Item::Fn { name, .. } if name.name == "f"))
        else {
            return Ok("no function f".to_owned());
        };
        let Some(Item::Fn { params, body, .. }) = file.ast().get(item) else {
            return Ok("no function f".to_owned());
        };
        let Some(param) = params.first() else {
            return Ok("no parameter".to_owned());
        };
        ev.item = item;
        ev.ret = Some(ev.tys.mk(Ty::Bool));
        let ty = ev.type_expr(&param.ty)?;
        let id = ev.decl(&param.name)?;
        let sym = ev.sym(id);
        let path = ev.paths.child(None, sym);
        let value = base(ev, path, ty);
        ev.bind(
            id,
            Slot {
                ty: Some(ty),
                mutable: true,
                value,
            },
        );
        ev.fresh(id);
        ev.fuel = Fuel::new(fuel);
        for stmt in body {
            if ev.stmt(stmt)?.is_some() {
                break;
            }
        }
        let last = ev.store.slot(id).map(|s| val_text(ev, &s.value));
        Ok(format!(
            "{} | {} | {}",
            lets_text(ev, shown),
            last.unwrap_or_else(|| "-".to_owned()),
            fuel - ev.fuel.left()
        ))
    };
    match error_text(drive(&mut ev)) {
        Ok(s) | Err(s) => s,
    }
}

/// A reference to the name of `x` at the type of its parameter.
pub(super) fn ref_x(ev: &mut Evaluator<'_>, p: PathId, t: TyId) -> Val {
    let _ = ev;
    Agg::Ref(Base::Name(p), t).into_val()
}

/// The hardware leaf of the element `k` of `x`, of the type `UInt[8]`.
pub(super) fn leaf_x(ev: &mut Evaluator<'_>, p: PathId, k: u64) -> Agg {
    let q = ev.paths.push(p, Step::Elem(k));
    let ty = Ty::UInt(8);
    Agg::Hw(ev.graph.mk(AT, ty, Op::Ref(q), Vec::new()))
}

pub(super) fn assign_in(t: &str, s: &str) -> String {
    format!("fn f(mut x: {t}) -> Bool {{\n  {s}\n  return true;\n}}\n")
}

/// A place update binds only the hardware leaves of its new part (section 7.3). The static leaf
/// `7` gets no core name, so the root takes no version, and each other leaf keeps its name. The
/// assignment charges 1, its step 1, the index 2, the value 2, and its conversion 2. The rebind
/// charges 5: the new part 1, plus the part count 4 of the reference that expands (cost spec,
/// **Path charge**). `return true;` charges 4.
#[test]
fn a_place_update_rebinds_each_hardware_leaf_with_its_exact_charge() {
    let src = assign_in("[UInt[8]; 4]", "x[1] = 7;");
    assert_eq!(
        run_f(&src, 700_000_240, 1000, ref_x),
        " | [x$0e, (uint 8 7), x$2e, x$3e] | 17"
    );
    assert_eq!(run_f(&src, 700_000_241, 12, ref_x), "S015 2:3");
    assert_eq!(run_f(&src, 700_000_242, 13, ref_x), "S015 3:3");
}

/// The rebind charges from the stored sizes before the path copies and before the reference
/// root expands. Thus a huge root fails at the assignment before any work on its elements.
#[test]
fn a_huge_reference_root_fails_at_the_rebind_before_it_expands() {
    let run = 700_000_250;
    let src = assign_in("[UInt[8]; 1 << 40]", "x[5] = 7;");
    assert_eq!(run_f(&src, run, 1_000_000, ref_x), "S015 2:3");
    let c = counters::last();
    assert_eq!((c.expanded, c.nodes, c.bound, c.typed), (0, 0, 0, 0));
}

/// Only the references on the path expand, one level for each step. The part `x[0]` stays a
/// reference to its old name, and only the new leaf binds, at the name of its place. The rebind
/// charges the new part 1 and the part counts 2 and 2 of the two references that expand.
#[test]
fn only_the_references_on_the_path_expand() {
    let run = 700_000_251;
    let src = assign_in("[[UInt[8]; 2]; 2]", "x[1][0] = x[0][1];");
    assert_eq!(
        run_f(&src, run, 1_000_000, ref_x),
        "x$1v$1e$0e=x$0e$1e | [ref x$0e, [x$1v$1e$0e, x$1e$1e]] | 24"
    );
    assert_eq!(counters::last().expanded, 4);
}

/// A new root without a hardware leaf is a static value with no rebind charge. A static part of
/// an aggregate root takes a static value and keeps the other leaves. No leaf binds, and the
/// rebind charges only the new part 1. A static part that takes a hardware value opens one
/// level, and it charges its part count 2. Only the new leaf binds.
#[test]
fn a_static_part_of_a_root_takes_a_static_value_or_opens_for_a_hardware_one() {
    let src = assign_in("(UInt[8], Int)", "x.0 = 5;");
    let mixed = |ev: &mut Evaluator<'_>, p: PathId, t: TyId| {
        let a = leaf_x(ev, p, 0);
        node(ev, t, vec![a, Agg::Static(int(3))])
    };
    assert_eq!(
        run_f(&src, 700_000_252, 1000, mixed),
        " | (tuple ((uint 8 5) (int 3))) | 10"
    );
    let with_array = |ev: &mut Evaluator<'_>, p: PathId, t: TyId| {
        let a = leaf_x(ev, p, 0);
        let e = ev.tys.mk(Ty::UInt(8));
        let xs = vec![byte(1), byte(2)];
        node(ev, t, vec![a, Agg::Static(Value::Array(e, xs))])
    };
    let src = assign_in("(UInt[8], [UInt[8]; 2])", "x.1[0] = 9;");
    let out = run_f(&src, 700_000_253, 1000, with_array);
    assert_eq!(
        out,
        " | [x$0e, (array (uint 8) ((uint 8 9) (uint 8 2)))] | 14"
    );
    let src = assign_in("(UInt[8], [UInt[8]; 2])", "x.1[0] = x.0;");
    assert_eq!(
        run_f(&src, 700_000_254, 1000, with_array),
        "x$1v$1e$0e=x$0e | [x$0e, [x$1v$1e$0e, (uint 8 2)]] | 15"
    );
}

/// The value `n` of the type `UInt[8]`.
fn byte(n: u64) -> Value {
    Value::UInt(crate::int::finite(8, n).unwrap_or_else(|| panic!("a byte")))
}

/// A binding takes one version, and each hardware leaf gets one core `let`. A typed binding and
/// an assignment without a step read a reference by its leaves.
#[test]
fn a_binding_takes_one_version_and_a_let_for_each_leaf() {
    let src = assign_in("[UInt[8]; 2]", "let y: [UInt[8]; 2] = x;\n  x = y;");
    assert_eq!(
        run_f(&src, 700_000_260, 1000, ref_x),
        "y$0e=x$0e y$1e=x$1e x$1v$0e=y$0e x$1v$1e=y$1e | ref x$1v | 30"
    );
}

const AGG_CALLS: &str = "struct S { a: UInt[8], b: Bool }\nfn g(a: S) -> S {\n  return a;\n}\n\
    fn f(mut x: S) -> Bool {\n  let y = g(x);\n  comptime for i in 0..2 {\n\
    \x20   let z = g(y);\n  }\n  return true;\n}\n";

/// An argument, a call result, and a `mut` write-back bind by leaf (section 7.3). The result
/// puts its role `0ret` in the place of a name, with no version, and the leaves follow it. A
/// loop adds its frame, so no two names are equal.
#[test]
fn an_argument_and_a_result_bind_by_leaf_and_the_result_takes_no_version() {
    let out = run_f(AGG_CALLS, 700_000_270, 1_000_000, ref_x);
    assert_eq!(
        out,
        "g$0c$a$a=x$a g$0c$a$b=x$b g$0c$0ret$a=g$0c$a$a g$0c$0ret$b=g$0c$a$b y$a=g$0c$0ret$a \
         y$b=g$0c$0ret$b i$0$g$1c$a$a=y$a i$0$g$1c$a$b=y$b i$0$g$1c$0ret$a=i$0$g$1c$a$a \
         i$0$g$1c$0ret$b=i$0$g$1c$a$b i$0$z$a=i$0$g$1c$0ret$a i$0$z$b=i$0$g$1c$0ret$b \
         i$1$g$1c$a$a=y$a i$1$g$1c$a$b=y$b i$1$g$1c$0ret$a=i$1$g$1c$a$a \
         i$1$g$1c$0ret$b=i$1$g$1c$a$b i$1$z$a=i$1$g$1c$0ret$a i$1$z$b=i$1$g$1c$0ret$b \
         | ref x | 60"
    );
    let called: Vec<names::Name> = out
        .split(" | ")
        .next()
        .unwrap_or_default()
        .split(' ')
        .filter_map(|w| names::decode(w.split('=').next().unwrap_or_default()))
        .collect();
    let ret = Field::Role(Role::Ret);
    let leaves: Vec<&names::Name> = called.iter().filter(|p| p.rest.contains(&ret)).collect();
    assert_eq!(leaves.len(), 6);
    assert!(
        leaves
            .iter()
            .all(|p| !p.rest.iter().any(|f| matches!(f, Field::Version(_))))
    );
    assert!(
        leaves
            .iter()
            .all(|p| { p.rest.iter().skip_while(|f| **f != ret).count() == 2 })
    );
    let mut all: Vec<String> = called.iter().map(names::encode).collect();
    let n = all.len();
    all.sort();
    all.dedup();
    assert_eq!(all.len(), n);
}

/// A call result never gets a version (section 7.3), for a scalar result as for an aggregate.
/// A loop and a recursion add frames. Each result name thus ends with `0ret`, and no two names
/// are equal.
#[test]
fn a_scalar_call_result_takes_no_version() {
    let src = "fn g(comptime n: Nat, a: UInt[8]) -> UInt[8] {\n\
        \x20 comptime if (n == 0) {\n    return a +% 1;\n  }\n\
        \x20 let b = g(n - 1, a);\n  return b +% 1;\n}\n\
        module M() {\n  input x: UInt[8];\n  output y: UInt[8];\n\
        \x20 let mut s = g(0, x);\n  comptime for i in 0..2 {\n    s = g(2, s);\n  }\n  y := s;\n}\n";
    let all = core_names(src, "M", "M");
    let ret = Field::Role(Role::Ret);
    let rets: Vec<names::Name> = all
        .iter()
        .filter_map(|n| names::decode(n))
        .filter(|p| p.rest.contains(&ret))
        .collect();
    assert_eq!(rets.len(), 7);
    assert!(rets.iter().all(|p| p.rest.last() == Some(&ret)));
    assert!(
        rets.iter()
            .all(|p| !p.rest.iter().any(|f| matches!(f, Field::Version(_))))
    );
    let mut sorted = all.clone();
    sorted.sort();
    sorted.dedup();
    assert_eq!(sorted.len(), all.len());
    assert!(all.iter().any(|n| n == "i$1$g$1c$g$0c$g$0c$0ret"));
}

/// A `mut` write-back binds the final value of the formal to the next version of the caller
/// root. The update of the formal in the frame of the call gives a static part, so it binds
/// nothing.
#[test]
fn a_write_back_binds_the_final_value_at_the_next_version_of_the_root() {
    let src = "fn g(mut a: [UInt[8]; 2]) -> Bool {\n  a[0] = 1;\n  return true;\n}\n\
        fn f(mut x: [UInt[8]; 2]) -> Bool {\n  let b = g(x);\n  return b;\n}\n";
    assert_eq!(
        run_f(src, 700_000_280, 1_000_000, ref_x),
        "g$0c$a$0e=x$0e g$0c$a$1e=x$1e x$1v$1e=g$0c$a$1e | [(uint 8 1), x$1v$1e] | 45"
    );
}

/// A list holds no value with a hardware leaf: `push` of an aggregate is `S011` at the element.
#[test]
fn push_of_an_aggregate_is_s011_at_the_element() {
    let src = assign_in(
        "[UInt[8]; 2]",
        "let mut l = list([UInt[8]; 2]);\n  l.push(x);",
    );
    assert_eq!(run_f(&src, 700_000_290, 1_000_000, ref_x), "S011 3:10");
}

/// A rebind that leaves no hardware leaf charges the zero size of each empty part that a
/// reference on its path makes, from the metadata, before the static value exists (Lean
/// `Agg.emptySize`). On `(UInt[8], [(); 3])`, `x.0 = 5;` charges 10, and 4 of it is the zero
/// size of `[(); 3]`. `return true;` charges 4.
#[test]
fn a_rebind_without_a_hardware_leaf_charges_the_empty_parts_it_makes() {
    let run = 700_000_300;
    let src = assign_in("(UInt[8], ())", "x.0 = 5;");
    assert_eq!(
        run_f(&src, run, 1000, ref_x),
        " | (tuple ((uint 8 5) (unit))) | 11"
    );
    let src = assign_in("(UInt[8], [(); 3])", "x.0 = 5;");
    assert_eq!(
        run_f(&src, run + 1, 1000, ref_x),
        " | (tuple ((uint 8 5) (array unit ((unit) (unit) (unit))))) | 14"
    );
    assert_eq!(run_f(&src, run + 2, 9, ref_x), "S015 2:3");
    assert_eq!(run_f(&src, run + 3, 10, ref_x), "S015 3:3");
    let src = assign_in("((UInt[8], [(); 3]), [(); 2])", "x.0.0 = 5;");
    assert_eq!(
        run_f(&src, run + 4, 1000, ref_x),
        " | (tuple ((tuple ((uint 8 5) (array unit ((unit) (unit) (unit))))) (array unit ((unit) (unit))))) | 18"
    );
}

/// A huge empty part fails at the charge, before any work on its elements.
#[test]
fn a_huge_empty_part_fails_at_the_charge_before_it_expands() {
    let run = 700_000_310;
    let src = assign_in("(UInt[8], [(); 1 << 40])", "x.0 = 5;");
    assert_eq!(run_f(&src, run, 1000, ref_x), "S015 2:3");
    assert_eq!(counters::last().expanded, 0);
}

/// A root that keeps a hardware leaf has the rebind charge (cost spec, **Path charge**). In the
/// normal case, it is the new part 1, the part count 3 of the reference, and the zero size 4 of
/// `[(); 3]`. The new part is static, so no leaf binds and the root takes no version.
#[test]
fn a_kept_root_charges_the_expansion_and_its_empty_parts() {
    let src = assign_in("(UInt[8], [(); 3], UInt[8])", "x.0 = 5;");
    assert_eq!(
        run_f(&src, 700_000_311, 1000, ref_x),
        " | [(uint 8 5), (array unit ((unit) (unit) (unit))), x$2e] | 18"
    );
}

const SYMBOLS: &str = "const first: Nat = 1;\nenum E: UInt[1] { A(Nat) = 0 }\n\
    module M() { input a: Bool; }\n";

/// The top expression of the symbol tests, and the id of its binder `x`.
fn binder_of_top(file: &resolve::Resolved) -> (resolve::ResolvedExpr, resolve::DeclId) {
    let e = parse::parse_expr(
        "match (E::A(2)) { E::A(x) => x }",
        parse::DEFAULT_SYNTAX_DEPTH,
        0,
    )
    .unwrap()
    .unwrap();
    let top = resolve::resolve_expr(file, e).unwrap().unwrap();
    let Expr::Match { arms, .. } = top.expr() else {
        panic!("the top expression is a match");
    };
    let Pattern::Variant { binders, .. } = &arms[0].pats[0] else {
        panic!("the first arm has a variant pattern");
    };
    let x = binders[0].as_ref().unwrap();
    let Some(resolve::Target::Decl(id)) = top.target(x.id) else {
        panic!("the binder declares itself");
    };
    (top, id)
}

/// Each declaration has the symbol of its name. An item, the implicit domain `clock`, and a
/// binder of the top expression have no binder that the scan of an item body visits. The symbol
/// 0 is the first name of the file, so no answer here is a default.
#[test]
fn each_declaration_has_the_symbol_of_its_name() {
    let file = load(SYMBOLS).unwrap();
    let (top, x) = binder_of_top(&file);
    let syms = scan::of(&file, Some(&top)).syms;
    let text = |id: resolve::DeclId| syms.texts[syms.decl(id)].as_str();
    assert_eq!(text(file.item("first").unwrap()), "first");
    assert_eq!(text(file.item("E").unwrap()), "E");
    assert_eq!(text(file.item("M").unwrap()), "M");
    assert_eq!(text(file.implicit_domain(2).unwrap()), "clock");
    assert_eq!(text(x), "x");
    assert_eq!(x.index(), file.decls().len());
}

/// A declaration that the scan did not see stops the run. The scan of the file
/// alone has no symbol for a binder of a top expression.
#[test]
#[should_panic(expected = "is not in the table of symbols")]
fn a_declaration_without_a_symbol_stops_the_run() {
    let file = load(SYMBOLS).unwrap();
    let (_, x) = binder_of_top(&file);
    let syms = scan::of(&file, None).syms;
    let _ = syms.decl(x);
}

/// Whether each container node of `a` has the numbers that a build from its parts gives. The
/// walk keeps its own stack.
fn numbers_hold(ev: &Evaluator<'_>, a: &Agg) -> bool {
    let mut work = vec![a];
    while let Some(x) = work.pop() {
        if let Agg::Array(n, p) | Agg::Tuple(n, p) | Agg::Record(n, p) | Agg::List(n, p) = x {
            if Agg::shape(&ev.graph, &ev.tys, n.ty, &p.0) != Some(*n) {
                return false;
            }
            work.extend(p.0.iter());
        }
    }
    true
}

/// The function `f` of `src` with the parameter `x` as a reference, run with much fuel. The
/// result is `Ok` with the text of the final value of `x` when the stored numbers of each node
/// of `x` equal a build from its parts, else `Err` with that text or the error.
fn final_numbers(src: &str, run: u64) -> Result<String, String> {
    let file = load(src).unwrap();
    let mut ev = evaluator(&file, run);
    let drive = |ev: &mut Evaluator<'_>| -> Result<Result<String, String>, Stop> {
        let Some(item) = file
            .ast()
            .iter()
            .position(|it| matches!(it, Item::Fn { name, .. } if name.name == "f"))
        else {
            return Ok(Err("no function f".to_owned()));
        };
        let Some(Item::Fn { params, body, .. }) = file.ast().get(item) else {
            return Ok(Err("no function f".to_owned()));
        };
        let Some(param) = params.first() else {
            return Ok(Err("no parameter".to_owned()));
        };
        ev.item = item;
        ev.ret = Some(ev.tys.mk(Ty::Bool));
        let ty = ev.type_expr(&param.ty)?;
        let id = ev.decl(&param.name)?;
        let sym = ev.sym(id);
        let path = ev.paths.child(None, sym);
        let value = ref_x(ev, path, ty);
        ev.bind(
            id,
            Slot {
                ty: Some(ty),
                mutable: true,
                value,
            },
        );
        ev.fresh(id);
        ev.fuel = Fuel::new(1 << 40);
        for stmt in body {
            if ev.stmt(stmt)?.is_some() {
                break;
            }
        }
        let Some(slot) = ev.store.slot(id) else {
            return Ok(Err("no x".to_owned()));
        };
        let text = val_text(ev, &slot.value);
        Ok(match &slot.value {
            Val::Agg(a) if !numbers_hold(ev, a) => Err(text),
            _ => Ok(text),
        })
    };
    error_text(drive(&mut ev)).and_then(|r| r)
}

/// The places of the root `((UInt[8], [UInt[8]; 2]), [UInt[8]; 3])` with the values that each
/// can take: a static value, and a value with a hardware leaf.
const PLACES: &[(&str, &[&str])] = &[
    ("x.0.0", &["7", "x.1[2]", "x.0.1[0] +% 1"]),
    ("x.0.1[0]", &["5", "x.0.0"]),
    ("x.0.1[1]", &["6", "x.1[0] ^ x.0.0"]),
    (
        "x.0.1",
        &["[UInt[8](1), UInt[8](2)]", "[x.0.0, UInt[8](3)]"],
    ),
    ("x.1[0]", &["0", "x.0.1[1]"]),
    ("x.1[2]", &["9", "x.1[1]"]),
    (
        "x.1",
        &[
            "[UInt[8](1), UInt[8](2), UInt[8](3)]",
            "[x.0.0, UInt[8](0), x.1[0]]",
        ],
    ),
    (
        "x.0",
        &["(UInt[8](4), [UInt[8](1), UInt[8](2)])", "(x.1[1], x.0.1)"],
    ),
];

/// The scalar places that a `mut` actual of a call takes while a read of `x` waits.
const SCALARS: &[&str] = &[
    "x.0.0", "x.0.1[0]", "x.0.1[1]", "x.1[0]", "x.1[1]", "x.1[2]",
];

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(96))]

    /// A random sequence of place updates of a root, with reads that wait at the root while a
    /// `mut` write-back changes it, keeps the stored numbers of each node equal to a build from
    /// its parts. A debug build also checks the path of each refresh (`refresh_path`).
    #[test]
    fn random_place_updates_keep_the_stored_numbers(
        steps in proptest::collection::vec((0usize..64, 0usize..4, 0usize..6), 1..14),
        run in 0u64..1_000_000,
    ) {
        use std::fmt::Write as _;
        let mut body = String::new();
        for (i, (place, value, scalar)) in steps.into_iter().enumerate() {
            let (p, vs) = PLACES[place % PLACES.len()];
            if place >= 48 {
                let s = SCALARS[scalar];
                let g = if value % 2 == 0 { "zero" } else { "bump" };
                let _ = write!(body, "let q{i} = (x, {g}({s}), x.0, x.1[{}]);\n  ", scalar % 3);
            } else {
                let _ = write!(body, "{p} = {};\n  ", vs[value % vs.len()]);
            }
        }
        let src = format!(
            "fn zero(mut z: UInt[8]) -> Int {{\n  z = UInt[8](0);\n  return 0;\n}}\n\
             fn bump(mut z: UInt[8]) -> Int {{\n  z = z +% 1;\n  return 0;\n}}\n{}",
            assign_in("((UInt[8], [UInt[8]; 2]), [UInt[8]; 3])", &body)
        );
        let r = final_numbers(&src, 700_100_000 + run);
        proptest::prop_assert!(r.is_ok(), "{src}\n{r:?}");
    }
}

/// A differential test of the reads that wait while their local changes (ADR 0044). A generator
/// writes a program that changes the local `t` by place updates, pushes, pops, and writes that
/// bind `t` again. The changes run in the indices of reads of `t`, and the reads nest at random
/// depths. A model runs the same changes on plain values and keeps a whole copy of `t` when each
/// read starts. The value of each read, or the first error, must equal that of the model.
mod waiting {
    use crate::tests_elab::load;
    use crate::tests_flatten::sil;
    use crate::{Budget, elaborate};

    /// The number of the result locals `o0`, `o1`, ... and of their outputs.
    const POOL: usize = 8;

    /// The declarations of the program. Each helper changes its `mut` formal, so its call is a place
    /// update of the actual.
    const HEAD: &str = "struct P {\n    x: Int,\n    v: [UInt[8]; 2],\n}\n\
    struct Q {\n    x: Int,\n    ps: List[P],\n}\n\
    fn pv(x: Int, b: Int) -> P {\n    return P(x, [UInt[8](b), UInt[8](b + 1)]);\n}\n\
    fn qv(c: Int) -> Q {\n    let mut ps = list(P);\n    ps.push(pv(c, c));\n    return Q(c, ps);\n}\n\
    fn wq(mut z: Q, c: Int) -> Int {\n    z.x = c;\n    return 0;\n}\n\
    fn wp(mut z: P, c: Int) -> Int {\n    z.x = c;\n    z.v[1] = UInt[8](c);\n    return 0;\n}\n\
    fn wv(mut z: [UInt[8]; 2], c: Int) -> Int {\n    z[0] = UInt[8](c);\n    return 0;\n}\n\
    fn shrink(mut z: List[P]) -> Int {\n    z.pop();\n    return 0;\n}\n\
    fn grow(mut z: List[P], c: Int) -> Int {\n    z.push(pv(c, c));\n    return 0;\n}\n\
    fn wt(mut z: (UInt[8], List[Q]), c: Int) -> Int {\n    z.1.push(qv(c));\n    return 0;\n}\n\
    fn rec(mut o: UInt[8], x: UInt[8]) -> Int {\n    o = x;\n    return 0;\n}\n\
    fn reci(mut o: UInt[8], x: Int) -> Int {\n    o = UInt[8](x);\n    return 0;\n}\n";

    /// The model of a `P`.
    #[derive(Clone)]
    struct P {
        x: i64,
        v: [i64; 2],
    }

    /// The model of a `Q`.
    #[derive(Clone)]
    struct Q {
        x: i64,
        ps: Vec<P>,
    }

    fn pv(x: i64, b: i64) -> P {
        P { x, v: [b, b + 1] }
    }

    fn qv(c: i64) -> Q {
        Q {
            x: c,
            ps: vec![pv(c, c)],
        }
    }

    /// The generator of a program and the model of its run. It writes the source in the order of
    /// the evaluation, so the model changes `live`, the list `t.1`, as the program does. Each change
    /// is valid on `live`. `err` is the first error with the offset of its position in `src`.
    struct Gen {
        rng: u64,
        src: String,
        live: Vec<Q>,
        err: Option<(usize, String)>,
        outs: [i64; POOL],
        used: usize,
    }

    /// The message of an index out of range.
    fn range(k: usize, len: usize) -> String {
        format!("the index {k} is out of range for {len} element(s)")
    }

    impl Gen {
        fn next(&mut self) -> u64 {
            self.rng ^= self.rng << 13;
            self.rng ^= self.rng >> 7;
            self.rng ^= self.rng << 17;
            self.rng
        }

        /// A number below `n`, or 0.
        fn below(&mut self, n: usize) -> usize {
            if n == 0 {
                return 0;
            }
            usize::try_from(self.next() % n as u64).unwrap_or(0)
        }

        fn chance(&mut self, percent: u64) -> bool {
            self.next() % 100 < percent
        }

        fn value(&mut self) -> i64 {
            i64::try_from(self.below(100)).unwrap_or(0)
        }

        fn put(&mut self, s: &str) {
            self.src.push_str(s);
        }

        fn fail(&mut self, at: usize, message: String) {
            if self.err.is_none() {
                self.err = Some((at, message));
            }
        }

        /// One change of `t` that is valid on `live`, as an element of an index tuple, or a read
        /// that records its value when `depth` allows one.
        fn change(&mut self, depth: u32) {
            let c = self.value();
            let len = self.live.len();
            let qi = self.below(len);
            let inner = self.live.get(qi).map_or(0, |q| q.ps.len());
            let pi = self.below(inner);
            match self.below(11) {
                0 if len < 4 => {
                    self.put(&format!("t.1.push(qv({c}))"));
                    self.live.push(qv(c));
                }
                1 if len > 0 => {
                    self.put("t.1.pop()");
                    self.live.pop();
                }
                2 if len > 0 && inner < 4 => {
                    self.put(&format!("t.1[{qi}].ps.push(pv({c}, {c}))"));
                    self.live[qi].ps.push(pv(c, c));
                }
                3 if inner > 0 => {
                    self.put(&format!("t.1[{qi}].ps.pop()"));
                    self.live[qi].ps.pop();
                }
                4 if len > 0 => {
                    self.put(&format!("wq(t.1[{qi}], {c})"));
                    self.live[qi].x = c;
                }
                5 if inner > 0 => {
                    self.put(&format!("wp(t.1[{qi}].ps[{pi}], {c})"));
                    let part = &mut self.live[qi].ps[pi];
                    part.x = c;
                    part.v[1] = c;
                }
                6 if inner > 0 => {
                    self.put(&format!("wv(t.1[{qi}].ps[{pi}].v, {c})"));
                    self.live[qi].ps[pi].v[0] = c;
                }
                7 if inner > 0 => {
                    self.put(&format!("shrink(t.1[{qi}].ps)"));
                    self.live[qi].ps.pop();
                }
                8 if len > 0 && inner < 4 => {
                    self.put(&format!("grow(t.1[{qi}].ps, {c})"));
                    self.live[qi].ps.push(pv(c, c));
                }
                9 if len < 4 => {
                    self.put(&format!("wt(t, {c})"));
                    self.live.push(qv(c));
                }
                10 if depth < 3 && self.used < POOL => self.recorded(depth + 1),
                _ => self.put("0"),
            }
        }

        /// A read of `t` that records its value in the next result local.
        fn recorded(&mut self, depth: u32) {
            let k = self.used;
            self.used += 1;
            let ends_at_int = self.chance(40);
            self.put(&format!(
                "{}(o{k}, ",
                if ends_at_int { "reci" } else { "rec" }
            ));
            if let Some(v) = self.read(depth, ends_at_int) {
                self.outs[k] = v;
            }
            self.put(")");
        }

        /// The number of the step into a container of `len` parts: in range at most times.
        fn number(&mut self, len: usize) -> usize {
            if self.chance(95) {
                self.below(len)
            } else {
                len + self.below(2)
            }
        }

        /// A read `t.1[s0].x`, `t.1[s0].ps[s1].x`, or `t.1[s0].ps[s1].v[s2]` with one index with
        /// calls. The read sees `t` as it was when it started, and each step checks on that copy.
        /// The steps before the index with calls check before its changes run, and the others after.
        fn read(&mut self, depth: u32, ends_at_int: bool) -> Option<i64> {
            let snap = self.live.clone();
            let steps = if ends_at_int { 1 + self.below(2) } else { 3 };
            let call = self.below(steps);
            self.put("t.1");
            let mut q: Option<&Q> = None;
            let mut p: Option<&P> = None;
            let mut ok = true;
            for step in 0..steps {
                match step {
                    1 => self.put(".ps"),
                    2 => self.put(".v"),
                    _ => {}
                }
                self.put("[");
                let len = match step {
                    0 => Some(snap.len()),
                    1 => q.map(|q| q.ps.len()),
                    _ => p.map(|_| 2),
                };
                let at = self.src.len();
                let k = if step == call {
                    self.put("(");
                    let mut count = 0;
                    for _ in 0..self.below(4) {
                        self.change(depth);
                        self.put(", ");
                        count += 1;
                    }
                    // Mostly the old range of the list, else up to one beyond the old and the
                    // new range.
                    let old = len.unwrap_or(0);
                    let wide = match step {
                        0 => old.max(self.live.len()) + 2,
                        _ => old + 2,
                    };
                    let k = if self.chance(80) {
                        self.below(old.max(1))
                    } else {
                        self.below(wide)
                    };
                    self.put(&format!("{k}, 0).{count}"));
                    k
                } else {
                    let k = self.number(len.unwrap_or(1));
                    self.put(&k.to_string());
                    k
                };
                self.put("]");
                match len {
                    Some(len) if ok && k < len => {}
                    Some(len) if ok => {
                        self.fail(at, range(k, len));
                        ok = false;
                    }
                    _ => ok = false,
                }
                if !ok {
                    continue;
                }
                match step {
                    0 => q = snap.get(k),
                    1 => p = q.and_then(|q| q.ps.get(k)),
                    _ => {
                        return self.finish_read(p.map(|p| p.v[k]), ok);
                    }
                }
            }
            if ends_at_int {
                self.put(".x");
            }
            let v = match steps {
                1 => q.map(|q| q.x),
                _ => p.map(|p| p.x),
            };
            self.finish_read(v, ok)
        }

        fn finish_read(&self, v: Option<i64>, ok: bool) -> Option<i64> {
            if ok && self.err.is_none() { v } else { None }
        }
    }

    /// The line and the column of the byte `at` of `src`.
    fn line_col(src: &str, at: usize) -> (usize, usize) {
        let before = src.get(..at).unwrap_or_default();
        let line = before.matches('\n').count() + 1;
        let col = at - before.rfind('\n').map_or(0, |n| n + 1) + 1;
        (line, col)
    }

    /// The program of `seed` and the outcome of its model: the value of each output, or the code,
    /// the position, and the message of the first error.
    fn program(seed: u64) -> (String, Result<Vec<i64>, String>) {
        let mut g = Gen {
            rng: seed | 1,
            src: HEAD.to_owned(),
            live: Vec::new(),
            err: None,
            outs: [0; POOL],
            used: 0,
        };
        g.put("module M() domains() {\n    input a: UInt[8];\n");
        for k in 0..POOL {
            g.put(&format!(
                "    output y{k}: UInt[8];\n    let mut o{k} = UInt[8](0);\n"
            ));
        }
        g.put("    let mut l = list(Q);\n");
        for _ in 0..=g.below(3) {
            let c = g.value();
            g.put(&format!("    l.push(qv({c}));\n"));
            g.live.push(qv(c));
            if g.chance(50) {
                let d = g.value();
                let i = g.live.len() - 1;
                g.put(&format!("    l[{i}].ps.push(pv({d}, {d}));\n"));
                g.live[i].ps.push(pv(d, d));
            }
        }
        g.put("    let mut t = (a, l);\n");
        let mut s = 0;
        while g.used < POOL && s < 4 {
            if g.chance(30) {
                g.put(&format!("    let s{s} = ("));
                g.change(3);
                g.put(", 0);\n");
            } else {
                g.put(&format!("    let d{s} = "));
                g.recorded(0);
                g.put(";\n");
            }
            s += 1;
        }
        for k in 0..POOL {
            g.put(&format!("    y{k} := a ^ o{k};\n"));
        }
        g.put("}\n");
        let want = match g.err.take() {
            Some((at, message)) => {
                let (line, col) = line_col(&g.src, at);
                Err(format!("S013 {line}:{col} {message}"))
            }
            None => Ok(g.outs.to_vec()),
        };
        (g.src, want)
    }

    /// The outcome of the front end on `src`: the value of each output, or the code, the position,
    /// and the message of the first error.
    fn outcome(src: &str) -> Result<Vec<i64>, String> {
        let file = load(src)?;
        match elaborate(&file, "M()", parse::DEFAULT_SYNTAX_DEPTH, Budget::default()) {
            Ok(Ok(_)) => {}
            Ok(Err(e)) => {
                return Err(format!(
                    "{} {}:{} {}",
                    e.code, e.pos.line, e.pos.col, e.message
                ));
            }
            Err(e) => return Err(format!("{e:?}")),
        }
        let text = sil(src, "M()");
        (0..POOL)
            .map(|k| {
                let head = format!("(assign y{k} (xor a (const 8 ");
                let at = text.find(&head).ok_or_else(|| text.clone())?;
                let rest = text.get(at + head.len()..).unwrap_or_default();
                let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
                digits.parse::<i64>().map_err(|_| text.clone())
            })
            .collect()
    }

    /// The declarations of the second family (#745): the local `t` holds a reference to the input
    /// port `r` and the hardware leaves that the helpers write into it, so each read walks
    /// hardware parts and references and ends at a hardware leaf. The model names each leaf by the
    /// input that the `let` statements of the output lead to.
    const HW_HEAD: &str = "struct H {\n    x: UInt[8],\n    v: [UInt[8]; 2],\n}\n\
    fn wx(mut z: H, c: UInt[8]) -> Int {\n    z.x = c;\n    return 0;\n}\n\
    fn wv(mut z: [UInt[8]; 2], c: UInt[8]) -> Int {\n    z[1] = c;\n    return 0;\n}\n\
    fn wh(mut z: H, h: H) -> Int {\n    z = h;\n    return 0;\n}\n\
    fn wr(mut z: (UInt[8], [H; 4]), w: [H; 4]) -> Int {\n    z.1 = w;\n    return 0;\n}\n\
    fn w0(mut z: UInt[8], c: UInt[8]) -> Int {\n    z = c;\n    return 0;\n}\n\
    fn rec(mut o: UInt[8], x: UInt[8]) -> Int {\n    o = x;\n    return 0;\n}\n";

    /// The number of the inputs `i0`, `i1`, ... that the helpers write into `t`.
    const INPUTS: usize = 8;

    /// The model of an `H` of the second family: the core name of the input leaf of each part.
    #[derive(Clone)]
    struct Hm {
        x: String,
        v: [String; 2],
    }

    /// The element `m` of the input port `r`.
    fn port(m: usize) -> Hm {
        Hm {
            x: format!("r${m}e$x"),
            v: [format!("r${m}e$v$0e"), format!("r${m}e$v$1e")],
        }
    }

    /// The generator of the second family. It draws with `g`, and `live` is the model of `t`.
    struct HwGen {
        g: Gen,
        first: String,
        live: Vec<Hm>,
        outs: Vec<String>,
    }

    impl HwGen {
        /// One change of `t` as an element of an index tuple, or a read that records its value.
        fn change(&mut self, depth: u32) {
            let c = self.g.below(INPUTS);
            let k = self.g.below(self.live.len());
            match self.g.below(7) {
                0 => {
                    self.g.put(&format!("wx(t.1[{k}], j{c})"));
                    self.live[k].x = format!("i{c}");
                }
                1 => {
                    self.g.put(&format!("wv(t.1[{k}].v, j{c})"));
                    self.live[k].v[1] = format!("i{c}");
                }
                2 => {
                    let m = self.g.below(self.live.len());
                    self.g.put(&format!("wh(t.1[{k}], q[{m}])"));
                    self.live[k] = port(m);
                }
                3 => {
                    self.g.put("wr(t, q)");
                    self.live = (0..self.live.len()).map(port).collect();
                }
                4 => {
                    self.g.put(&format!("w0(t.0, j{c})"));
                    self.first = format!("i{c}");
                }
                5 if depth < 3 && self.g.used < POOL => self.recorded(depth + 1),
                _ => self.g.put("0"),
            }
        }

        /// A read of `t` that records its leaf in the next result local.
        fn recorded(&mut self, depth: u32) {
            let k = self.g.used;
            self.g.used += 1;
            self.g.put(&format!("rec(o{k}, "));
            if let Some(v) = self.read(depth) {
                self.outs[k] = v;
            }
            self.g.put(")");
        }

        /// A read `t.0`, `t.1[s0].x`, or `t.1[s0].v[s1]` with at most one index with calls. The
        /// read sees `t` as it was when it started.
        fn read(&mut self, depth: u32) -> Option<String> {
            let (snap, first) = (self.live.clone(), self.first.clone());
            let shape = self.g.below(3);
            if shape == 0 {
                self.g.put("t.0");
                return self.g.err.is_none().then_some(first);
            }
            let call = self.g.below(shape);
            self.g.put("t.1");
            let mut h: Option<&Hm> = None;
            let mut ok = true;
            let mut end = None;
            for step in 0..shape {
                if step == 1 {
                    self.g.put(".v");
                }
                self.g.put("[");
                let len = if step == 0 { snap.len() } else { 2 };
                let at = self.g.src.len();
                let k = if step == call {
                    self.g.put("(");
                    let mut count = 0;
                    for _ in 0..self.g.below(4) {
                        self.change(depth);
                        self.g.put(", ");
                        count += 1;
                    }
                    let k = if self.g.chance(90) {
                        self.g.below(len)
                    } else {
                        len + self.g.below(2)
                    };
                    self.g.put(&format!("{k}, 0).{count}"));
                    k
                } else {
                    let k = self.g.number(len);
                    self.g.put(&k.to_string());
                    k
                };
                self.g.put("]");
                if ok && k >= len {
                    self.g.fail(at, range(k, len));
                    ok = false;
                }
                match step {
                    0 => h = snap.get(k).filter(|_| ok),
                    _ => end = h.and_then(|h| h.v.get(k)),
                }
            }
            if shape == 1 {
                self.g.put(".x");
                end = h.map(|h| &h.x);
            }
            self.leaf(end)
        }

        /// The leaf `v` of a read that ended, if no error came first.
        fn leaf(&self, v: Option<&String>) -> Option<String> {
            v.filter(|_| self.g.err.is_none()).cloned()
        }
    }

    /// The program of `seed` in the second family and the outcome of its model: the input leaf of
    /// each output, or the code, the position, and the message of the first error.
    fn hw_program(seed: u64) -> (String, Result<Vec<String>, String>) {
        let g = Gen {
            rng: seed | 1,
            src: HW_HEAD.to_owned(),
            live: Vec::new(),
            err: None,
            outs: [0; POOL],
            used: 0,
        };
        let mut h = HwGen {
            g,
            first: "a".to_owned(),
            live: (0..4).map(port).collect(),
            outs: vec!["0".to_owned(); POOL],
        };
        h.g.put("module M() domains() {\n    input a: UInt[8];\n    input r: [H; 4];\n");
        for c in 0..INPUTS {
            h.g.put(&format!("    input i{c}: UInt[8];\n"));
        }
        // An index names no port (pass 4), so the changes in an index take the inputs through
        // the locals `j0`, `j1`, ... and `q`.
        for c in 0..INPUTS {
            h.g.put(&format!("    let j{c} = i{c};\n"));
        }
        h.g.put("    let q = r;\n");
        for k in 0..POOL {
            h.g.put(&format!(
                "    output y{k}: UInt[8];\n    let mut o{k} = UInt[8](0);\n"
            ));
        }
        h.g.put("    let mut t = (a, r);\n");
        let mut s = 0;
        while h.g.used < POOL && s < 4 {
            if h.g.chance(30) {
                h.g.put(&format!("    let s{s} = ("));
                h.change(3);
                h.g.put(", 0);\n");
            } else {
                h.g.put(&format!("    let d{s} = "));
                h.recorded(0);
                h.g.put(";\n");
            }
            s += 1;
        }
        for k in 0..POOL {
            h.g.put(&format!("    y{k} := o{k};\n"));
        }
        h.g.put("}\n");
        let want = match h.g.err.take() {
            Some((at, message)) => {
                let (line, col) = line_col(&h.g.src, at);
                Err(format!("S013 {line}:{col} {message}"))
            }
            None => Ok(h.outs),
        };
        (h.g.src, want)
    }

    /// The outcome of the front end on a program of the second family: the input leaf that each
    /// output reads through the `let` statements, `0` for the constant 0, or the first error.
    fn hw_outcome(src: &str) -> Result<Vec<String>, String> {
        let file = load(src)?;
        match elaborate(&file, "M()", parse::DEFAULT_SYNTAX_DEPTH, Budget::default()) {
            Ok(Ok(_)) => {}
            Ok(Err(e)) => {
                return Err(format!(
                    "{} {}:{} {}",
                    e.code, e.pos.line, e.pos.col, e.message
                ));
            }
            Err(e) => return Err(format!("{e:?}")),
        }
        let text = sil(src, "M()");
        let lets: std::collections::BTreeMap<&str, &str> = text
            .lines()
            .filter_map(|l| l.trim().strip_prefix("(let "))
            .filter_map(|l| l.split_once(" (bits 8) "))
            .map(|(name, e)| (name, e.strip_suffix(')').unwrap_or(e)))
            .collect();
        (0..POOL)
            .map(|k| {
                let head = format!("(assign y{k} ");
                let at = text.find(&head).ok_or_else(|| text.clone())?;
                let rest = text.get(at + head.len()..).unwrap_or_default();
                let line = rest.lines().next().unwrap_or_default();
                if line.starts_with("(const 8 0)") {
                    return Ok("0".to_owned());
                }
                let mut e = line.trim_end_matches(')');
                while let Some(next) = lets.get(e) {
                    e = next;
                }
                Ok(e.to_owned())
            })
            .collect()
    }

    proptest::proptest! {
        #![proptest_config(proptest::prelude::ProptestConfig::with_cases(4096))]

        /// Each read that waits while its index changes `t` gives the value of the copy of `t` that
        /// the model kept when the read started, and the first error is the error of the model.
        #[test]
        fn a_waiting_read_sees_its_local_as_it_was(seed in proptest::prelude::any::<u64>()) {
            let (src, want) = program(seed);
            let got = outcome(&src);
            proptest::prop_assert_eq!(got, want, "{}", src);
        }

        /// The same for a local with references and hardware leaves on the read path (#745).
        #[test]
        fn a_waiting_read_of_hardware_sees_its_local_as_it_was(
            seed in proptest::prelude::any::<u64>(),
        ) {
            let (src, want) = hw_program(seed);
            let got = hw_outcome(&src);
            proptest::prop_assert_eq!(got, want, "{}", src);
        }
    }
}
