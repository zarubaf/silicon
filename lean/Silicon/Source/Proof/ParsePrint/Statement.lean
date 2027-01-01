-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Parse
import Silicon.Source.Proof.ParsePrint.Erase

/-!
The statement of `parse_print` (section 10.3 of the front-end spec). This module states the
theorem as the proposition `Statement`. `Source.Proof.ParsePrint` proves it:

```lean
theorem parse_print (items : List Item) (h : Printable items)
    (N : Nat) (hN : (Print.print items).length ≤ N) :
    ∃ items', Parse.parseSource N (Print.print items) = .ok items' ∧
      items'.map Item.erase = items.map Item.erase
```

The syntax depth `N` is at least the length of the text. Each bracket depth and each height
is below that length, so no limit check fails.

The proof has two parts. A lexer lemma gives the tokens of the printed text. A parser lemma
reads these tokens back to the erased AST. `Statement.of_erased` reduces the theorem to an
AST without positions.
-/
namespace Silicon.Source.ParsePrint

/-! The proposition of `parse_print`. -/
def Statement : Prop :=
  ∀ (items : List Item), Printable items → ∀ (N : Nat), (Print.print items).length ≤ N →
    ∃ items', Parse.parseSource N (Print.print items) = .ok items' ∧
      items'.map Item.erase = items.map Item.erase

/-!
It is sufficient to prove `parse_print` for an AST without positions. The printer and
`Printable` ignore positions.
-/
theorem Statement.of_erased
    (h : ∀ (items : List Item), items.map Item.erase = items → Printable items →
      ∀ (N : Nat), (Print.print items).length ≤ N →
        ∃ items', Parse.parseSource N (Print.print items) = .ok items' ∧
          items'.map Item.erase = items) :
    Statement := by
  intro items hp N hN
  have he : (items.map Item.erase).map Item.erase = items.map Item.erase := by
    simp [List.map_map, Function.comp_def]
  rw [← Print.print_erase] at hN ⊢
  exact h _ he ((printable_erase items).2 hp) N hN

/-! Examples: the precondition holds for a small AST, and it fails for each kind of defect. -/

private def p : Pos := ⟨0, 1, 1⟩
private def nm (s : String) : Ident := ⟨p, s⟩
private def fn (s : String) : Callee := .name (nm s)
private def v (s : String) : Expr := .name p s
private def t (s : String) : TypeExpr := .name p s

private def counter : Item :=
  .module p (nm "Counter") [⟨p, .comptime, nm "W", t "Nat"⟩] (some [nm "clk"]) none
    [.output p (nm "q") .scalar (.index p (t "UInt") [v "W"]) none,
     .connect p (.field p (v "u") (nm "d")) (.str p "a\n\"b\""),
     .expr p (.cond p (v "en") (.num p 1) (.num p 0))]

private def helper : Item :=
  .fn p false (nm "g") [⟨p, .comptime, nm "n", t "Nat"⟩] (t "Nat")
    [.local p true (nm "y") none (v "n"), .assign p (v "y") (.unary p .neg (v "y")),
     .ctIf p (v "b") [] (some []), .ret p (some (v "y"))]

example : Printable [counter, helper] := by decide +kernel

/-! A keyword name, an empty index, and a target that is not a place. -/
example : ¬ Printable [.const p (nm "in") (t "T") (.num p 0)] := by decide
example : ¬ Printable [.const p (nm "X") (t "T") (.index p (v "a") [])] := by decide
example : ¬ Printable [.fn p false (nm "f") [] (t "T") [.assign p (.num p 0) (v "x")]] := by
  decide

/-! A place with an index, a field, or a selector. -/
example : Printable [.fn p false (nm "f") [] (t "T")
    [.assign p (.field p (.index p (v "a") [.num p 0]) (nm "b")) (v "x")]] := by
  decide +kernel
example : Printable [.fn p false (nm "f") [] (t "T")
    [.assign p (.select p (v "a") p 0) (v "x")]] := by decide +kernel

/-! A bit range in an expression, after an index, and as a place (F82). -/
example : Printable [.fn p false (nm "f") [] (t "T")
    [.assign p (.range p (v "a") (.num p 7) (.num p 4)) (v "x"),
      .expr p (.range p (.index p (v "r") [.num p 3]) (.binary p .sub (v "N") (.num p 1))
        (.num p 0))]] := by decide +kernel

/-! The unit value, tuples of one and two elements, arrays, and a selector of a call. -/
example : Printable [.const p (nm "X") (t "T")
    (.tuple p [.unit p, .tuple p [v "a"], .array p [], .array p [.num p 1, v "b"],
      .select p (.call p (v "g") []) p 1])] := by decide +kernel

/-! An empty tuple: the printer writes it as `()`, the unit value. -/
example : ¬ Printable [.const p (nm "X") (t "T") (.tuple p [])] := by decide

/-! The unit type, tuple types of one and two elements, and array types. -/
example : Printable [.const p (nm "X")
    (.tuple p [.unit p, .tuple p [t "T"], .array p (.tuple p [t "T", t "U"]) (.num p 4),
      .index p (.array p (t "T") (v "N")) [.num p 0]]) (v "x")] := by decide +kernel

/-! An empty tuple type: the printer writes it as `()`, the unit type. -/
example : ¬ Printable [.const p (nm "X") (.tuple p []) (v "x")] := by decide

/-! A struct with parameters and fields, a struct without them, and a `type` item and statement. -/
example : Printable [.struct p (nm "P") [⟨p, .comptime, nm "W", t "Nat"⟩] none
    [.field ⟨nm "a", none, .index p (t "UInt") [v "W"]⟩, .field ⟨nm "b", none, t "Bool"⟩],
    .struct p (nm "E") [] none [],
    .alias p (nm "T") (t "U"), .fn p false (nm "f") [] (t "T") [.alias p (nm "L") (t "T")]] := by
  decide +kernel

/-! A struct parameter without `comptime`, and a keyword as a field name. -/
example : ¬ Printable [.struct p (nm "P") [⟨p, .none, nm "W", t "Nat"⟩] none []] := by decide
example : ¬ Printable [.struct p (nm "P") [] none [.field ⟨nm "in", none, t "T"⟩]] := by decide

/-!
A layout record (ADR 0057): a field with a range, reserved bits, and a field of one bit. A field
with a range in a struct without a word type is not printable. Neither is a field without a range
in a layout record. Reserved bits without a word type and a field `_` with a range are not either.
-/
example : Printable [.struct p (nm "S") [] (some (.index p (t "UInt") [.num p 8]))
    [.field ⟨nm "a", some ⟨.num p 7, some (.num p 4)⟩, .index p (t "UInt") [.num p 4]⟩,
     .reserved p ⟨.num p 3, some (.num p 1)⟩, .field ⟨nm "b", some ⟨.num p 0, none⟩, t "Bool"⟩]]
    := by decide +kernel
example : ¬ Printable [.struct p (nm "S") [] none [.field ⟨nm "b", some ⟨.num p 0, none⟩,
    t "Bool"⟩]] := by decide
example : ¬ Printable [.struct p (nm "S") [] (some (t "W")) [.field ⟨nm "b", none, t "Bool"⟩]] :=
  by decide
example : ¬ Printable [.struct p (nm "S") [] none [.reserved p ⟨.num p 0, none⟩]] := by decide
example : ¬ Printable [.struct p (nm "S") [] (some (t "W"))
    [.field ⟨nm "_", some ⟨.num p 0, none⟩, t "Bool"⟩]] := by decide

/-! Array types in expressions: in an array, as the base of an index, and in a type argument. -/
example : Printable [.const p (nm "X") (t "Type")
    (.array p [.arrayType p (.array p (t "Bool") (.num p 2)) (v "N"),
      .index p (.arrayType p (t "T") (.num p 1)) [.num p 0],
      .call p (v "f") [.arrayType p (.index p (t "UInt") [.arrayType p (t "U") (v "M")])
        (.num p 3)]])] := by decide +kernel

/-! An array type in an expression with an empty tuple type as its element. -/
example : ¬ Printable [.const p (nm "X") (t "Type") (.arrayType p (.tuple p []) (.num p 4))] := by
  decide

/-! A module parameter without `comptime`. Two domains, and a domain annotation (slice 6b). -/
example : ¬ Printable [.module p (nm "M") [⟨p, .none, nm "W", t "Nat"⟩] none none []] := by decide
example : Printable [.module p (nm "M") [] (some [nm "a", nm "b"]) none []] := by decide +kernel
example : Printable
    [.fn p false (nm "f") [] (t "T") [.wire p (nm "w") (t "T") (some (nm "d"))]] := by decide

/-!
The annotation `in d` on each of the five declarations, also before an `as` key. A keyword as the
name of a domain.
-/
example : Printable [.module p (nm "M") [] (some [nm "a", nm "b"]) none
    [.input p (nm "i") .scalar (t "T") (some (nm "a")),
     .output p (nm "o") (.keyed (.str p "k")) (t "T") (some (nm "b")),
     .output p (nm "e") (.indexed (.num p 0)) (t "T") (some (nm "b")),
     .reg p (nm "r") (t "T") (some (nm "a")) (some (.num p 0)),
     .mem p (nm "m") (t "T") (.num p 4) (some (nm "b"))]] := by decide +kernel

/-! A register without a reset value, and a register whose reset value is the name `_` (F81). -/
example : Printable [.fn p false (nm "f") [] (t "T")
    [.reg p (nm "r") (t "T") none none, .reg p (nm "s") (t "T") none (some (v "_"))]] := by
  decide +kernel
example : ¬ Printable
    [.fn p false (nm "f") [] (t "T") [.wire p (nm "w") (t "T") (some (nm "in"))]] := by decide

/-! A port in each `fn`, with or without `comptime`. -/
example : Printable [.fn p false (nm "f") [] (t "T") [.input p (nm "i") .scalar (t "T") none]] :=
  by decide
example : Printable [.fn p true (nm "f") [] (t "T") [.input p (nm "i") .scalar (t "T") none]] :=
  by decide

/-! The key of a family entry is an expression, and it is printable as an expression. -/
example : Printable
    [.module p (nm "M") [] none none [.input p (nm "r") (.indexed (v "i")) (t "T") none]] := by
  decide
example : ¬ Printable
    [.module p (nm "M") [] none none [.output p (nm "r") (.indexed (.tuple p [])) (t "T") none]] :=
    by
  decide

/-! An `as` key is an expression, and it is printable as an expression. -/
example : Printable
    [.module p (nm "M") [] none none [.input p (nm "r") (.keyed (.str p "x")) (t "T") none]] := by
  decide
example : ¬ Printable
    [.module p (nm "M") [] none none [.output p (nm "r") (.keyed (.tuple p [])) (t "T") none]] :=
    by
  decide
example : Printable [.fn p false (nm "f") [] (t "T") [.wire p (nm "w") (t "T") none]] := by decide

/-! A `mut` parameter of a function, but not of a module or a struct. -/
example : Printable [.fn p false (nm "f") [⟨p, .mut, nm "x", t "T"⟩, ⟨p, .none, nm "y", t "T"⟩]
    (t "T") []] := by decide +kernel
example : ¬ Printable [.module p (nm "M") [⟨p, .mut, nm "W", t "Nat"⟩] none none []] := by decide
example : ¬ Printable [.struct p (nm "P") [⟨p, .mut, nm "W", t "Nat"⟩] none []] := by decide

/-!
Receiver calls: on a name, a field, a sum, and a call result, then an index and a call of the
result.
-/
example : Printable [.const p (nm "X") (t "T")
    (.tuple p [.method p (v "a") (fn "m") [], .method p (.field p (v "a") (nm "b")) (fn "m")
      [v "x", .num p 1], .method p (.binary p .add (v "a") (v "b")) (fn "m") [],
      .index p (.method p (.method p (v "a") (fn "m") [v "x"]) (fn "n") []) [.num p 0],
      .call p (.method p (v "a") (fn "m") []) [v "y"]])] := by decide +kernel
example : Printable [.fn p false (nm "f") [] (t "T")
    [.expr p (.method p (v "xs") (fn "push") [v "x"])]] := by decide +kernel

/-! A keyword as a method name, and a receiver call as an assignment target. -/
example : ¬ Printable [.const p (nm "X") (t "T") (.method p (v "a") (fn "in") [])] := by decide
example : ¬ Printable [.fn p false (nm "f") [] (t "T")
    [.assign p (.method p (v "a") (fn "m") []) (v "x")]] := by decide

/-! An enum with and without payload types, a variant path, and a constructor call. -/
example : Printable [.enum p (nm "Op") (t "T")
    [⟨nm "A", [], .num p 0⟩, ⟨nm "B", [t "U", .tuple p [t "V"]], .num p 1⟩],
    .enum p (nm "E") (t "T") [],
    .const p (nm "X") (t "Op")
      (.call p (.path p none (nm "Op") (nm "B")) [.path p none (nm "E") (nm "C")])]
    := by decide +kernel

/-! A keyword in a variant path, and an empty tuple type as a payload type. -/
example : ¬ Printable [.const p (nm "X") (t "T") (.path p none (nm "in") (nm "A"))] := by decide
example : ¬ Printable [.enum p (nm "E") (t "T") [⟨nm "A", [.tuple p []], .num p 0⟩]] := by
  decide

/-! A `match` with each pattern kind, a binder `_`, and zero arms. -/
example : Printable [.const p (nm "X") (t "T") (.match p (v "x")
    [.mk [.int p true 3] (v "a"), .mk [.bool p false] (.match p (v "y") []),
     .mk [.variant p none (nm "E") (nm "V") [some (nm "b"), none]] (v "b"), .mk [.wild p] (v "c")])]
    := by decide +kernel

/-!
A binder named `_`, a variant pattern whose first name is `_`, a keyword as a binder, and a
literal pattern that is too large.
-/
example : ¬ Printable [.const p (nm "X") (t "T")
    (.match p (v "x") [.mk [.variant p none (nm "E") (nm "V") [some (nm "_")]] (v "a")])] := by
  decide
example : ¬ Printable [.const p (nm "X") (t "T")
    (.match p (v "x") [.mk [.variant p none (nm "_") (nm "V") []] (v "a")])] := by decide
example : ¬ Printable [.const p (nm "X") (t "T")
    (.match p (v "x") [.mk [.variant p none (nm "E") (nm "V") [some (nm "if")]] (v "a")])] := by
  decide
example : ¬ Printable [.const p (nm "X") (t "T")
    (.match p (v "x") [.mk [.int p false (2 ^ 65536)] (v "a")])] := by decide +kernel

/-! A list of patterns, with a variant pattern that has `_` for its payload (ADR 0054). -/
example : Printable [.const p (nm "X") (t "T") (.match p (v "x")
    [.mk [.int p false 0, .int p true 1, .bool p true] (v "a"),
     .mk [.variant p none (nm "E") (nm "V") [none], .variant p none (nm "E") (nm "W") []] (v "b")])]
    := by decide +kernel

/-! An arm without a pattern, and `_` or a binder in a list of two or more patterns. -/
example : ¬ Printable [.const p (nm "X") (t "T") (.match p (v "x") [.mk [] (v "a")])] := by
  decide
example : ¬ Printable [.const p (nm "X") (t "T")
    (.match p (v "x") [.mk [.int p false 0, .wild p] (v "a")])] := by decide +kernel
example : ¬ Printable [.const p (nm "X") (t "T")
    (.match p (v "x") [.mk [.variant p none (nm "E") (nm "V") [some (nm "b")], .int p false 1]
      (v "a")])] := by decide +kernel

/-! A control character in a string, and a number that is too large. -/
example : ¬ Printable [.const p (nm "X") (t "T") (.str p "\x01")] := by decide
example : ¬ Printable [.const p (nm "X") (t "T") (.num p (2 ^ 65536))] := by decide +kernel

/-!
The builtins (slice 4): each operand form of `@TypeOf`, `@typeInfo`, `@Struct`, `@field`, and
`@ports` with any operand, and an `@field` selection of a place as a target. A builtin in a type
position, also with an index and inside the other type forms.
-/
example : Printable [.const p (nm "X") (t "T") (.tuple p [.builtin p (.typeOf (v "a")),
    .builtin p (.typeOf (.index p (.field p (v "a") (nm "b")) [.num p 0])),
    .builtin p (.typeOf (.select p (.builtin p (.field (v "a") (.str p "f"))) p 1)),
    .builtin p (.field (.call p (v "g") []) (.num p 0)),
    .field p (.builtin p (.field (v "a") (.num p 0))) (nm "c")])] := by decide +kernel
example : Printable [.const p (nm "X") (t "T") (.tuple p [.builtin p (.typeInfo (v "T")),
    .builtin p (.typeInfo (.call p (v "g") [.num p 1])),
    .field p (.builtin p (.typeInfo (.builtin p (.typeOf (v "a"))))) (nm "fields")])] := by
  decide +kernel
example : Printable [.fn p false (nm "f") [] (t "T")
    [.assign p (.builtin p (.field (.field p (v "a") (nm "b")) (.num p 0))) (v "x"),
     .expr p (.builtin p (.typeOf (v "a")))]] := by decide +kernel
example : Printable [.alias p (nm "R") (.builtin p (.struct (.array p [v "f"]))),
    .const p (nm "X") (.index p (.builtin p (.typeOf (v "a"))) [.num p 8])
      (.builtin p (.struct (.call p (v "g") []))),
    .fn p false (nm "f") [] (.tuple p [.builtin p (.typeInfo (v "T")),
      .fn p [.mk false (.builtin p (.field (v "a") (.num p 0)))] (.builtin p (.typeOf (v "b")))])
    [.local p false (nm "y") (some (.array p (.builtin p (.struct (v "fs"))) (.num p 2))) (v "x"),
     .expr p (.arrayType p (.builtin p (.typeOf (v "x"))) (.num p 4))]] := by decide +kernel
example : Printable [.const p (nm "X") (.builtin p (.ports (v "u")))
    (.tuple p [.builtin p (.ports (.index p (v "us") [.num p 0])),
      .builtin p (.ports (.builtin p (.field (v "us") (.num p 1)))),
      .index p (.builtin p (.ports (.field p (v "a") (nm "b")))) [.num p 0]])] := by
  decide +kernel

/-!
An operand of `@TypeOf` or of `@ports` that is not a place. Also an `@field` selection of a value
that is not a place, as a target. A builtin with another number of operands has no AST
(`BuiltinArgs`).
-/
example : ¬ Printable [.fn p false (nm "f") [] (t "T")
    [.assign p (.builtin p (.typeInfo (v "a"))) (v "x")]] := by decide
example : ¬ Printable [.const p (nm "X") (t "T") (.builtin p (.typeOf (.num p 1)))] := by decide
example : ¬ Printable [.const p (nm "X") (.builtin p (.typeOf (.num p 1))) (v "a")] := by decide
example : ¬ Printable [.const p (nm "X") (t "T")
    (.builtin p (.typeOf (.builtin p (.typeOf (v "a")))))] := by decide
example : ¬ Printable [.const p (nm "X") (t "T") (.builtin p (.ports (.call p (v "g") [])))] := by
  decide
example : ¬ Printable [.const p (nm "X") (t "T")
    (.builtin p (.ports (.builtin p (.ports (v "u")))))] := by decide
example : ¬ Printable [.fn p false (nm "f") [] (t "T")
    [.assign p (.builtin p (.field (.call p (v "g") []) (.num p 0))) (v "x")]] := by decide

/-!
Slice 6a: an attachment of a module and a call in a type position. The contract path has one
part, and the proof path has three parts. Both have arguments.
-/
example : Printable [.module p (nm "M") [⟨p, .comptime, nm "W", t "Nat"⟩] none
    (some ⟨p, [], nm "C", [v "W", .num p 1], [nm "lib", nm "proofs"], nm "P", [v "W"]⟩)
    [.output p (nm "q") .scalar (.call p (t "F") [v "W", .num p 2]) none]] := by decide +kernel

/-! A path of an attachment with four parts, and a keyword in a path of an attachment. -/
example : ¬ Printable [.module p (nm "M") [] none
    (some ⟨p, [nm "a", nm "b", nm "c"], nm "C", [], [], nm "P", []⟩) []] := by decide
example : ¬ Printable [.module p (nm "M") [] none
    (some ⟨p, [], nm "C", [], [], nm "in", []⟩) []] := by decide

end Silicon.Source.ParsePrint
