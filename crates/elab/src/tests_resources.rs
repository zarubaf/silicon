// SPDX-License-Identifier: Apache-2.0
//! The cases of the hardware resources in `Silicon.Source.Test.Elab`: an aggregate or an empty
//! port, register, and wire, the register initializer, the `:=` binding of an aggregate, the
//! copy charge, the `S017` targets, and a function type in an aggregate. The elaboration alone
//! runs here: `ok` with its units, or the code and the position of the first error.

use crate::tests_elab::{cost, total};

/// The elaboration of `src` with the top module `M`.
fn elab(src: &str) -> String {
    let c = cost(src, "M");
    match c.strip_prefix("total ") {
        Some(rest) => format!("ok {}", rest.lines().next().unwrap_or_default()),
        None => c,
    }
}

/// The units of the elaboration, or 0 for an error.
fn units(src: &str) -> u64 {
    elab(src)
        .strip_prefix("ok ")
        .and_then(|n| n.parse().ok())
        .unwrap_or(0)
}

fn ok(src: &str) {
    assert!(elab(src).starts_with("ok"), "{src}\n{}", elab(src));
}

const PS: &str = "struct P(comptime W: Nat) { a: UInt[W], b: Bool }\n";

fn agg(body: &str) -> String {
    format!("{PS}module M() {{\n  input x: P[8];\n{body}}}\n")
}

/// A port, a register, and a wire have a hardware data type: a struct, an array, or a tuple.
#[test]
fn aggregate_resources_read_select_and_bind() {
    ok(&agg(""));
    ok(&agg("  output y: P[8];\n  y := x;\n"));
    ok(&agg("  output y: UInt[8];\n  y := x.a;\n"));
    ok(&agg("  reg r: P[8] = P[8](3, true);\n  r := x;\n"));
    ok(&agg(
        "  reg r: P[8] = P[8]();\n  r := r;\n  output y: Bool;\n  y := r.b;\n",
    ));
    ok(&agg(
        "  wire w: [Bool; 2];\n  w := [x.b, true];\n  output y: Bool;\n  y := w[1];\n",
    ));
    ok(&agg(
        "  wire w: (UInt[8], Bool);\n  w := (x.a, x.b);\n  output y: UInt[8];\n  y := w.0;\n",
    ));
}

fn reg_init(ty: &str, v: &str) -> String {
    format!("module M() {{\n  reg r: {ty} = {v};\n  r := r;\n}}\n")
}

/// The register value takes the register type by a typed use. `[]` gets the register type.
#[test]
fn a_register_initializer_takes_the_register_type() {
    ok(&reg_init("[UInt[4]; 2]", "[1, 2]"));
    assert_eq!(elab(&reg_init("[UInt[4]; 2]", "[1, 16]")), "S012 2:3");
    assert_eq!(elab(&format!("{PS}{}", reg_init("P[8]", "1"))), "S010 3:3");
    ok(&reg_init("[Bool; 0]", "[]"));
    ok(&reg_init("([UInt[8]; 0], Bool)", "([], false)"));
    assert_eq!(elab(&reg_init("[Bool; 1]", "[]")), "S010 2:3");
}

/// A `:=` binding of an aggregate is one binding. A static leaf takes its type, and another
/// type is `S010`.
#[test]
fn a_binding_of_an_aggregate_is_one_binding() {
    ok(&agg("  output y: (UInt[8], UInt[8]);\n  y := (x.a, 1);\n"));
    assert_eq!(
        elab(&agg(
            "  output y: (UInt[8], UInt[8]);\n  y := (x.a, 256);\n"
        )),
        "S012 5:3"
    );
    assert_eq!(
        elab(&format!(
            "{PS}module M() {{\n  input x: P[4];\n  output y: P[8];\n  y := x;\n}}\n"
        )),
        "S010 5:3"
    );
    assert_eq!(elab(&agg("  output y: UInt[8];\n  y := x;\n")), "S010 5:3");
}

/// The copy of an aggregate handle charges 1 plus the zero size of its type. A port is a
/// reference already, so its copy charges the zero size alone.
#[test]
fn the_copy_of_an_aggregate_charges_its_zero_size() {
    let via = |y: &str| {
        format!(
            "module M() {{\n  input x: (UInt[256], Bool);\n  wire w: (UInt[256], Bool);\n  \
             output y: (UInt[256], Bool);\n  w := x;\n  y := {y};\n}}\n"
        )
    };
    assert_eq!(units(&via("w")), units(&via("x")) + 1);
    assert!(units(&via("x")) > 0);
}

/// A `:=` target is a resource or a part of one (ADR 0052). Each leaf needs one binding, so a
/// part of a register or an output alone is `S018` at the declaration. A hardware index is
/// `S011`.
#[test]
fn a_part_of_a_resource_is_no_target() {
    assert_eq!(
        elab(&agg("  reg r: P[8] = P[8]();\n  r.a := 1;\n")),
        "S018 4:3"
    );
    assert_eq!(
        elab(&agg("  output y: P[8];\n  y.b := true;\n")),
        "S018 4:3"
    );
    assert_eq!(
        elab(&agg("  output y: P[8];\n  y := x;\n  x := y;\n")),
        "S017 6:3"
    );
    assert_eq!(
        elab(&agg(
            "  input z: [Bool; 4];\n  output y: Bool;\n  let k = x.a;\n  y := z[k];\n"
        )),
        "S011 7:10"
    );
    assert_eq!(
        elab("module M() {\n  input x: [Bool; 4];\n  output y: Bool;\n  y := x[4];\n}\n"),
        "S013 4:10"
    );
}

/// A reference stays lazy: a read and a static index of a port with 2^40 leaves take constant
/// work, and the copy of the whole port is `S015` at the statement.
#[test]
fn a_huge_port_selects_cheaply_and_copies_never() {
    let huge = |body: &str| format!("module M() {{\n  input x: [Bool; 1099511627776];\n{body}}}\n");
    assert!(units(&huge("  output y: Bool;\n  y := x[5];\n")) < 100);
    assert_eq!(
        elab(&huge("  output y: [Bool; 1099511627776];\n  y := x;\n")),
        "S015 4:3"
    );
}

const WITH_FN: &str = "struct R { f: fn () -> Bool, a: Bool }\n";

/// A type with a function type at any depth is not hardware data.
#[test]
fn a_function_type_in_an_aggregate_is_no_data() {
    let m = |body: &str| format!("{WITH_FN}module M() {{\n{body}}}\n");
    assert_eq!(elab(&m("  input x: R;\n")), "S010 3:3");
    assert_eq!(
        elab(&m("  output y: (Bool, [fn () -> Bool; 0]);\n")),
        "S010 3:3"
    );
    assert_eq!(elab(&m("  wire w: [R; 0];\n")), "S010 3:3");
    assert_eq!(elab(&m("  reg r: (Bool, R) = (true, R());\n")), "S010 3:3");
}

fn empty(body: &str) -> String {
    format!("module M() {{\n{body}}}\n")
}

/// A port, a register, and a wire can have an empty type. Each still needs exactly one `:=`.
/// A register in a combinational module is `S017` first.
#[test]
fn empty_resources_need_one_binding() {
    ok(&empty(
        "  input e: ();\n  output o: ();\n  o := e;\n  wire w: [UInt[8]; 0];\n  w := [];\n  \
         reg r: () = ();\n  r := ();\n",
    ));
    assert_eq!(elab(&empty("  wire w: ();\n")), "S018 2:3");
    assert_eq!(elab(&empty("  output o: [Bool; 0];\n")), "S018 2:3");
    assert_eq!(elab(&empty("  reg r: () = ();\n")), "S018 2:3");
    assert_eq!(
        elab("module M() domains() {\n  reg r: () = ();\n}\n"),
        "S017 2:3"
    );
    assert_eq!(
        elab(&empty("  wire w: ();\n  w := ();\n  w := ();\n")),
        "S018 4:3"
    );
}

fn empty_child(bind: &str) -> String {
    format!("module C() {{\n  input p: ();\n}}\nmodule M() {{\n  instance c = C();\n{bind}}}\n")
}

/// An empty input of a child still needs its binding at the `instance` statement.
#[test]
fn an_empty_child_input_needs_one_binding() {
    assert_eq!(elab(&empty_child("")), "S018 5:3");
    ok(&empty_child("  c.p := ();\n"));
}

fn empty_in(ty: &str, body: &str) -> String {
    format!("module M() {{\n  input x: {ty};\n{body}}}\n")
}

/// An empty input charges nothing at its declaration, also with 2^40 leaves. Each read of it
/// charges the zero size of its type. `[(); 8]` has the zero size 9, the `let` and the name
/// charge 1 each.
#[test]
fn an_empty_input_is_lazy() {
    assert_eq!(elab(&empty_in("[(); 1 << 40]", "")), "ok 43");
    assert_eq!(
        elab(&empty_in("[(); 1 << 40]", "  let y = x;\n")),
        "S015 3:11"
    );
    assert_eq!(
        units(&empty_in("[(); 8]", "  let y = x;\n")),
        units(&empty_in("[(); 8]", "")) + 11
    );
    assert_eq!(
        units(&empty_in("()", "  let y = x;\n")),
        units(&empty_in("()", "")) + 3
    );
    assert!(total(&empty_in("()", ""), "M") > 0);
}

fn agg_child(bind: &str) -> String {
    format!(
        "{PS}module C() {{\n  input p: P[8];\n  output q: P[8];\n  q := p;\n}}\n\
         module M() {{\n  input x: P[8];\n  output y: UInt[8];\n  instance c = C();\n{bind}  \
         y := c.q.a;\n}}\n"
    )
}

/// A child port can have an aggregate type. A `:=` of a child input is one binding. A child
/// output gives a reference, and a part of it is read. A part of a child input alone leaves a
/// part without a binding, `S018` at the `instance` statement.
#[test]
fn a_child_port_can_be_an_aggregate() {
    ok(&agg_child("  c.p := x;\n"));
    assert_eq!(elab(&agg_child("  c.p.a := x.a;\n")), "S018 10:3");
    assert_eq!(elab(&agg_child("")), "S018 10:3");
    assert_eq!(elab(&agg_child("  c.p := (x.a, x.b);\n")), "S010 11:3");
    let whole = format!(
        "{PS}module C() {{\n  output q: P[8];\n  q := P[8](1, true);\n}}\n\
         module M() {{\n  output y: P[8];\n  instance c = C();\n  y := c.q;\n}}\n"
    );
    ok(&whole);
}

fn read_child(ty: &str, read: &str) -> String {
    format!(
        "{PS}module C() {{\n  input p: {ty};\n}}\n\
         module M() {{\n  input x: {ty};\n  output y: Bool;\n  instance c = C();\n  \
         c.p := x;\n  y := {read};\n}}\n"
    )
}

/// A data selection is a data context (section 9.2). A read of a part of a child input is thus
/// `S017` at the start of the selection, before the field check.
#[test]
fn a_part_of_a_child_input_is_never_read() {
    for (ty, read, at) in [
        ("P[8]", "c.p.b", "10:8"),
        ("P[8]", "!c.p.b", "10:9"),
        ("P[8]", "c.p.c", "10:8"),
        ("[Bool; 2]", "c.p[0]", "10:8"),
        ("(Bool, Bool)", "c.p.1", "10:8"),
    ] {
        assert_eq!(elab(&read_child(ty, read)), format!("S017 {at}"), "{read}");
    }
}

fn mem_body(ss: &str) -> String {
    format!("module M() {{\n{ss}}}\n")
}

fn fuel_at(src: &str, fuel: u64) -> String {
    crate::tests_elab::cost_fuel(src, "M", fuel)
}

/// The `mem` statement (spec section 6.2). Each check is at the statement, in this order: the
/// charge, a combinational module, the word type, then the depth. The cases and their values
/// come from `Silicon.Source.Test.Elab`.
#[test]
fn the_mem_statement_checks_in_order() {
    let comb = "module M() domains() {\n  mem m: [Int; 0];\n}\n";
    assert_eq!(cost(comb, "M"), "S017 2:3");
    assert_eq!(fuel_at(comb, 28), "S017 2:3");
    assert_eq!(fuel_at(comb, 27), "S015 2:3");
    let hw = "  input x: UInt[4];\n  let h = x;\n";
    let cases = [
        ("  mem m: [Int; 4];\n".to_owned(), "S010 2:3"),
        ("  mem m: [(); 4];\n".to_owned(), "S010 2:3"),
        ("  mem m: [[Unit; 4]; 4];\n".to_owned(), "S010 2:3"),
        ("  mem m: [[fn () -> Bool; 0]; 4];\n".to_owned(), "S010 2:3"),
        (
            "  mem m: [UInt[65536]; 4];\n  mem k: [[UInt[65536]; 2]; 4];\n".to_owned(),
            "S012 3:3",
        ),
        ("  mem m: [Bool; 0];\n".to_owned(), "S012 2:3"),
        ("  mem m: [Bool; 16777217];\n".to_owned(), "S012 2:3"),
        ("  mem m: [Bool; -1];\n".to_owned(), "S012 2:3"),
        ("  mem m: [Bool; true];\n".to_owned(), "S010 2:3"),
        ("  mem m: [Bool; \"a\"];\n".to_owned(), "S010 2:3"),
        ("  mem m: [Bool; []];\n".to_owned(), "S010 2:3"),
        (format!("{hw}  mem m: [Bool; h];\n"), "S011 4:3"),
        (format!("{hw}  mem m: [Int; h];\n"), "S010 4:3"),
        (format!("{hw}  mem m: [[UInt[65536]; 2]; h];\n"), "S012 4:3"),
    ];
    for (body, want) in cases {
        assert_eq!(cost(&mem_body(&body), "M"), want, "{body}");
    }
}

/// A static `UInt[8]` depth is not an `Int`: `S010`, as the length of an array type.
#[test]
fn a_static_uint_depth_is_s010() {
    let src = mem_body("  mem m: [Bool; UInt[8](3)];\n");
    assert_eq!(cost(&src, "M"), "S010 2:3");
}

/// The charge: the statement, the type, and the depth, with no array type. A wide word with
/// the largest depth costs as much as one with the depth 1.
#[test]
fn the_mem_charge_has_no_array_type() {
    let small = mem_body("  mem m: [Bool; 4];\n");
    assert_eq!(fuel_at(&small, 31), "S018 2:3");
    assert_eq!(fuel_at(&small, 30), "S015 2:17");
    for depth in ["16777216", "1"] {
        let wide = mem_body(&format!("  mem m: [UInt[65536]; {depth}];\n"));
        assert_eq!(fuel_at(&wide, 36), "S018 2:3", "{depth}");
        assert_eq!(fuel_at(&wide, 35), "S015 2:24", "{depth}");
    }
}

/// A memory is never data: a read, an index, a field, and an operand are `S010` at the use. A
/// `let` alias keeps the handle, so only its read fails.
#[test]
fn a_memory_is_never_data() {
    let cases = [
        (
            "  output y: Bool;\n  mem m: [Bool; 4];\n  y := m;\n",
            "S010 4:3",
        ),
        (
            "  output y: Bool;\n  mem m: [Bool; 4];\n  y := m[0];\n",
            "S010 4:8",
        ),
        (
            "  output y: Bool;\n  mem m: [Bool; 4];\n  y := m.a;\n",
            "S010 4:8",
        ),
        (
            "  output y: Bool;\n  mem m: [Bool; 4];\n  y := m + 1;\n",
            "S010 4:8",
        ),
        (
            "  mem m: [Bool; 4];\n  let a = m;\n  let b: Bool = a;\n",
            "S010 4:3",
        ),
        ("  mem m: [Bool; 16777216];\n  let a = m;\n", "S018 2:3"),
    ];
    for (body, want) in cases {
        assert_eq!(cost(&mem_body(body), "M"), want, "{body}");
    }
}

/// `S018` at the statement competes by position with the other bindings, also in a loop.
#[test]
fn a_memory_without_a_port_call_is_s018_at_its_statement() {
    let cases = [
        ("  mem m: [Bool; 4];\n  wire w: Bool;\n", "S018 2:3"),
        ("  wire w: Bool;\n  mem m: [Bool; 4];\n", "S018 2:3"),
        (
            "  output y: Bool;\n  y := true;\n  mem m: [Bool; 4];\n  y := false;\n",
            "S018 4:3",
        ),
        (
            "  comptime for i in 0..2 {\n    mem m: [Bool; 2];\n  }\n",
            "S018 3:5",
        ),
    ];
    for (body, want) in cases {
        assert_eq!(cost(&mem_body(body), "M"), want, "{body}");
    }
}

/// The part bindings of ADR 0052, as in `Silicon.Source.Test.Elab` in Lean (section 5.6 of the
/// front-end spec). A `:=` target names a part of a resource with static steps, and each leaf has
/// exactly one binding. The values are those of the Lean binary, and each text of section 6.2 is
/// pinned in full, with its code and its position.
mod parts {
    use crate::tests_elab::{elab_only, load};
    use crate::tests_flatten::sil;
    use crate::{Budget, elaborate_with};

    const TYPES: &str =
        "struct Q { a: Bool, b: Bool }\nstruct N { a: Q, c: (Bool, Bool, Bool), u: () }\n";

    /// The module `M` with the inputs `x: Bool` and `n: N` from line 4 on, after the items `pre`.
    fn module(body: &str, pre: &str) -> String {
        format!(
            "{TYPES}{pre}module M() domains(clk) {{\n  input x: Bool;\n  input n: N;\n{body}}}\n"
        )
    }

    /// The code, the position, and the message of the first error of `body`, or `ok`.
    fn pb(body: &str, pre: &str) -> String {
        let file = load(&module(body, pre)).unwrap();
        let run = elaborate_with(
            &file,
            "M",
            parse::DEFAULT_SYNTAX_DEPTH,
            Budget::default(),
            crate::names::sha16,
        );
        match run {
            Ok(Ok(_)) => "ok".to_owned(),
            Ok(Err(e)) => format!("{} {}:{} {}", e.code, e.pos.line, e.pos.col, e.message),
            Err(_) => "usage".to_owned(),
        }
    }

    fn overlaps(part: &str, earlier: &str, (at, decl): (&str, &str), res: &str) -> String {
        format!(
            "`{part}` overlaps the binding of `{earlier}` at {at}, and the declaration is at {decl}; \
             bind each part of `{res}` once"
        )
    }

    fn unbound_part(p: &str, r: &str) -> String {
        format!("`{p}` has no binding; bind it with `{p} := ...;`, or bind the whole `{r}` once")
    }

    fn reg_part(p: &str, r: &str) -> String {
        format!(
            "the register part `{p}` has no binding and does not hold; bind it, keep it with \
             `{p} := {p};`, or write `..{r}` in a whole binding"
        )
    }

    fn twice(r: &str, b: &str, d: &str) -> String {
        format!(
            "`{r}` has a second binding; the first binding is at {b}, and the declaration is at \
             {d}; remove one of the two bindings"
        )
    }

    #[test]
    fn disjoint_parts_cover_each_leaf() {
        let body = "  output o: N;\n  o.a.a := x;\n  o.a.b := x;\n  o.c := n.c;\n";
        assert_eq!(pb(body, ""), "ok");
        let body = "  output o: N;\n  o.c := n.c;\n  o.a.b := x;\n  o.a.a := !x;\n";
        assert_eq!(pb(body, ""), "ok");
        assert_eq!(
            pb("  output o: N;\n  o.a := n.a;\n  o.c := n.c;\n", ""),
            "ok"
        );
    }

    /// `y.a := x; y.b := !x;` gives the core IR of `y := Q(x, !x);`, in either order.
    #[test]
    fn a_part_binding_gives_the_core_ir_of_a_whole_binding() {
        let whole = sil(&module("  output y: Q;\n  y := Q(x, !x);\n", ""), "M");
        assert!(whole.contains("(assign y$a x)"), "{whole}");
        let parts = sil(
            &module("  output y: Q;\n  y.a := x;\n  y.b := !x;\n", ""),
            "M",
        );
        assert_eq!(parts, whole);
        let swapped = sil(
            &module("  output y: Q;\n  y.b := !x;\n  y.a := x;\n", ""),
            "M",
        );
        assert_eq!(swapped, whole);
    }

    #[test]
    fn a_whole_binding_and_a_part_binding_overlap() {
        assert_eq!(
            pb("  output o: N;\n  o := n;\n  o.a := n.a;\n", ""),
            format!("S018 8:3 {}", overlaps("o.a", "o", ("7:3", "6:3"), "o"))
        );
        assert_eq!(
            pb("  output o: N;\n  o.a := n.a;\n  o := n;\n", ""),
            format!("S018 8:3 {}", overlaps("o", "o.a", ("7:3", "6:3"), "o"))
        );
        assert_eq!(
            pb(
                "  output o: N;\n  o.a := n.a;\n  o.a.b := x;\n  o.c := n.c;\n",
                ""
            ),
            format!("S018 8:3 {}", overlaps("o.a.b", "o.a", ("7:3", "6:3"), "o"))
        );
        assert_eq!(
            pb("  output o: N;\n  o := n;\n  o.u := ();\n", ""),
            format!("S018 8:3 {}", overlaps("o.u", "o", ("7:3", "6:3"), "o"))
        );
        assert_eq!(
            pb(
                "  output o: Q;\n  o.a := x;\n  o.b := x;\n  o.a := x;\n",
                ""
            ),
            format!("S018 9:3 {}", twice("o.a", "7:3", "6:3"))
        );
    }

    /// Only the first overlap of a resource records its error, as only the second binding did.
    #[test]
    fn only_the_first_overlap_records() {
        assert_eq!(
            pb("  output o: N;\n  o := n;\n  o.a := n.a;\n  o := n;\n", ""),
            format!("S018 8:3 {}", overlaps("o.a", "o", ("7:3", "6:3"), "o"))
        );
        let drive = "fn drive(w: Wire[Bool], x: Bool) -> () {\n  w := x;\n  return ();\n}\n";
        assert_eq!(
            pb(
                "  wire w: Bool;\n  drive(w, x);\n  w := x;\n  drive(w, x);\n",
                drive
            ),
            format!("S018 12:3 {}", twice("w", "4:3", "10:3"))
        );
    }

    #[test]
    fn a_helper_binds_a_part_through_a_handle() {
        let half = "fn half(r: Reg[Q], v: Bool) -> () {\n  r.a := v;\n  return ();\n}\n";
        assert_eq!(
            pb("  reg r: Q = Q();\n  half(r, x);\n  r.b := x;\n", half),
            "ok"
        );
        assert_eq!(
            pb(
                "  reg r: Q = Q();\n  half(r, x);\n  half(r, x);\n  r.b := x;\n",
                half
            ),
            "S018 4:3 `r.a` has a second binding, because the `:=` in `half` runs again for it; run \
             the `:=` once for each resource, for example with one call of `half` for each"
        );
    }

    #[test]
    fn a_free_part_is_the_largest_part_without_a_bound_leaf() {
        assert_eq!(
            pb("  output o: N;\n  o.a.a := x;\n", ""),
            format!("S018 6:3 {}", unbound_part("o.a.b", "o"))
        );
        assert_eq!(
            pb("  output o: N;\n  o.a := n.a;\n  o.c.1 := x;\n", ""),
            format!("S018 6:3 {}", unbound_part("o.c.0", "o"))
        );
        assert_eq!(
            pb("  output o: N;\n  o.a := n.a;\n", ""),
            format!("S018 6:3 {}", unbound_part("o.c", "o"))
        );
        assert_eq!(
            pb("  output o: N;\n  o.u := ();\n", ""),
            "S018 6:3 `o` has no binding; bind it with `o := ...;`, or remove its declaration"
        );
    }

    #[test]
    fn a_register_leaf_without_a_binding_does_not_hold() {
        assert_eq!(
            pb("  reg r: Q = Q();\n  r.a := x;\n", ""),
            format!("S018 6:3 {}", reg_part("r.b", "r"))
        );
        assert_eq!(
            pb("  reg r: Q = Q();\n  r.a := !r.a;\n  r.b := r.b;\n", ""),
            "ok"
        );
    }

    #[test]
    fn a_static_index_names_an_element() {
        let body = "  reg line: [Bool; 2] = _;\n  line[0] := x;\n  line[1] := line[0];\n";
        assert_eq!(pb(body, ""), "ok");
        assert_eq!(
            pb(
                "  reg line: [Bool; 3] = _;\n  line[0] := x;\n  line[2] := x;\n",
                ""
            ),
            format!("S018 6:3 {}", reg_part("line[1]", "line"))
        );
        let body = "  output t: [Bool; 4];\n  comptime for i in 0..4 {\n    t[i] := x;\n  }\n";
        assert_eq!(pb(body, ""), "ok");
        assert_eq!(
            pb("  output t: [Bool; 2];\n  t[2] := x;\n", ""),
            "S013 7:5 the index 2 is out of range for 2 element(s)"
        );
        let body = "  output t: [Bool; 2];\n  let k = x;\n  t[k] := x;\n  t[1] := x;\n";
        assert!(pb(body, "").starts_with("S011 8:5"), "{}", pb(body, ""));
    }

    #[test]
    fn a_step_on_a_part_has_the_checks_of_a_read() {
        let body = "  output o: Q;\n  @field(o, \"a\") := x;\n  @field(o, \"b\") := x;\n";
        assert_eq!(pb(body, ""), "ok");
        assert_eq!(
            pb(
                "  output o: Q;\n  @field(o, \"a\") := x;\n  o.a := x;\n  o.b := x;\n",
                ""
            ),
            format!("S018 8:3 {}", twice("o.a", "7:3", "6:3"))
        );
        assert_eq!(
            pb("  output o: Q;\n  o.c := x;\n", ""),
            "S010 7:3 `Q` has no field `c`; select a field that `Q` declares"
        );
        assert_eq!(
            pb(
                "  output o: E;\n  o.a := x;\n",
                "enum E: UInt[1] { A = 0, B = 1 }\n"
            ),
            "S010 8:3 `E` is an enum and has no field `a`; read a payload with `match`, or the bits \
             with `reinterpret(UInt[1], e)`"
        );
        assert_eq!(
            pb("  output o: (UInt[4], Bool);\n  o.0[1] := x;\n", ""),
            "S017 7:3 a bit range or a bit index is not a `:=` target; drive the whole value, for \
             example `r := r[7:4] ## x;`"
        );
    }

    #[test]
    fn an_own_input_a_memory_and_a_local_are_no_target() {
        let kind = |a: &str| {
            format!(
                "a `:=` target is a wire, a register, an own output, or a child input, not {a}; \
                 select one of these, or assign a local with `=`"
            )
        };
        assert_eq!(
            pb("  n.a := n.a;\n", ""),
            format!("S017 6:3 {}", kind("a value of `N`"))
        );
        assert_eq!(
            pb("  @field(n, \"a\") := n.a;\n", ""),
            format!("S017 6:3 {}", kind("a value of `N`"))
        );
        assert_eq!(
            pb("  mem m: [Bool; 4];\n  m[0] := x;\n", ""),
            format!("S017 7:3 {}", kind("a handle of `Mem[Bool, 4]`"))
        );
        assert_eq!(
            pb("  let s = Q(x, x);\n  s.a := x;\n", ""),
            "S017 7:3 a `:=` target is a resource or a part of one, not a part of a local value; \
             assign the local with `=`"
        );
    }

    #[test]
    fn a_child_input_takes_parts() {
        let kid = "module C() {\n  input p: Q;\n  output q: Q;\n  q := p;\n}\n";
        assert_eq!(
            pb("  instance c = C();\n  c.p.a := x;\n  c.p.b := x;\n", kid),
            "ok"
        );
        assert_eq!(
            pb("  instance c = C();\n  c.p.a := x;\n", kid),
            format!("S018 11:3 {}", unbound_part("c.p.b", "c.p"))
        );
        assert_eq!(
            pb("  instance c = C();\n  c.p := n.a;\n  c.p.b := x;\n", kid),
            format!(
                "S018 13:3 {}",
                overlaps("c.p.b", "c.p", ("12:3", "11:3"), "c.p")
            )
        );
    }

    /// A part binding charges 1 for a field step, then the leaf count of its part after its value.
    #[test]
    fn the_charges_of_a_part_binding() {
        let src = format!(
            "{TYPES}module M() domains(clk) {{\n  output o: N;\n  o.a.a := true;\n  o.a.b := true;\n  \
             o.c := (true, true, true);\n}}\n"
        );
        let b = Budget::default();
        assert_eq!(elab_only(&src, "M", b.fuel, b.depth), "ok 116");
    }

    /// The search for a free part reads a few bound paths for each part that it visits, so an
    /// array of 2^18 elements with one free element finishes in seconds. A scan of each bound
    /// path at each part took minutes. The test asserts no time: it guards the linear search only
    /// through the stop of the test runner after 5 minutes.
    #[test]
    fn a_free_element_of_a_large_array_is_found_fast() {
        let body =
            "  output t: [Bool; 262144];\n  comptime for i in 0..262143 {\n    t[i] := x;\n  }\n";
        assert_eq!(
            pb(body, ""),
            format!("S018 6:3 {}", unbound_part("t[262143]", "t"))
        );
    }
}
