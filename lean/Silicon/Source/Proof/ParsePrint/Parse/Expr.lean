-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Proof.ParsePrint.Parse.Runs

/-!
The parser lemma of `parse_print` for expressions and types.

`Runs.expr_print` gives `EGoal e` for each expression `e`:

```lean
e.printable = true → Win ctx.input i (e.toks 0 ++ t :: R) → After 0 t →
  4 * (e.toks 0).length + 1 ≤ f →
  Runs (expr f) ctx i (i + (e.toks 0).length) (Res e (e.toks 0).length)
```

The parser reads exactly the kinds of `e`. The result is `e` up to positions. Its height is
at most the number of these kinds. The fuel is at most four times that number, plus one. The
fuel of `parse` for `n` tokens is `32 * (n + 1)`, so it is sufficient.

The proof is an induction on the number of kinds. These parts of the parser need a lemma:

- `climb` and `infixOps`: `spine` gives the operators on the left spine of an expression in the
  order of their levels. `Runs.levels` reads them one level after the other.
- `unary`: the prefix operators, in `wrap`. The check of a `-` before a width call passes
  (`widthAt_unary`): the operand starts with no number, or it is a number, or it is in
  parentheses (`UnOp.argLevel`).
- `postfixExpr` and `suffixes`: `Runs.postfix` takes a continuation for the next suffix.
- `tupleAhead`: the window gives a false comma flag at each `(` of an expression in
  parentheses, and a true comma flag at the `(` of a tuple. At `()`, a `)` follows the `(`.
- `arrayTypeAhead`: the window gives a false semicolon flag at the `[` of an array, and a true
  semicolon flag at the `[` of an array type. `Runs.type_of` reads the element type of the
  array type with the hypothesis of the induction for expressions.
- `args`: a tuple of one element ends with `,)`, and `Runs.args_trail` reads it.
- `checkHeight` in `value` and `typeTop`: each height is at most the syntax depth.
- `typeExpr` at `(`: the window gives a true comma flag at the `(` of a tuple type. At `()`, a
  `)` follows the `(`. `Runs.typeElems` reads the element types, with a `,` before the `)` if
  the tuple has one element.
- `typeExpr` at `[`: the parser reads an array type `[T; N]` without the semicolon flag.
- `fnTypes`: a chain of function types. `CGoal` reads the heads `fn (params) ->` in a loop
  and keeps them in `acc`. `fnFold` puts them around the result type. A function type takes
  no suffix, so `TGoal` needs no `[` and no `(` after it. `Runs.of_stop` gives the result of
  `typeExpr`, because `typeSuffix` stops after a function type.
- `typeExpr` at `(` of an index of a function type: the window gives a false comma flag, and
  the bracket groups the function type.
- `unary` at `fn`: a function type in an expression is a unary operand.
- `primary` at a name: a `::` after the name starts a variant path, and `Runs.primary_path`
  reads it. No `::` follows the second name.
- `primary` at `@`: `Runs.primary_builtin` reads the name and the operands of a builtin. Its
  checks pass, because `Printable` holds `BuiltinArgs.ok`, and the erasure keeps a place.
- `typeExpr` at `@`: a builtin in a type position. `Runs.builtinHead` reads `@name(` for it and
  for `primary`, then `Runs.args` reads the operands, and the type suffixes follow.
- `expr` at `match`: `Runs.arms` reads the arms up to the `}`, and `Runs.pattern` reads each
  pattern with its `=>`. A variant pattern prints its binders only if it has one, and
  `Runs.binders` reads them up to their `)`.
- `expr` at `if`: `ifChain` reads one link. The printer writes the `else` arm in braces, so the
  token after `else` is `{`, the chain ends, and `condFold` of one link is the `cond` node.

`Runs.value`, `Runs.args`, `Runs.type_end`, `Runs.typeTop`, `Runs.postfix_end`, and
`Runs.postfix_climb` are the interfaces for the lemma of the statements.
-/
namespace Silicon.Source.ParsePrint

open Lex Parse Print

/-! ## Results and goals -/

/-! The node `n` is `e` up to positions, and its height is at most `T`. -/
def Res (e : Expr) (T : Nat) (n : Node) : Prop := n.expr.erase = e.erase ∧ n.height ≤ T

/-! `expr` reads the kinds of `e` in the context 0 back to `e`. -/
def EGoal (e : Expr) : Prop :=
  e.printable = true → ∀ ctx i t R f, Win ctx.input i (e.toks 0 ++ t :: R) → After 0 t →
    4 * (e.toks 0).length + 1 ≤ f →
    Runs (expr f) ctx i (i + (e.toks 0).length) (Res e (e.toks 0).length)

/-! `checkHeight` changes nothing for a height of at most the syntax depth. -/
theorem Runs.checkHeight {ctx : Ctx} {i h : Nat} {start : Pos} (hd : h ≤ ctx.depth) :
    Runs (checkHeight start h) ctx i i (fun _ => True) := by
  unfold Parse.checkHeight
  refine Runs.bind (Q := (· = ctx)) (fun _ => ⟨ctx, rfl, rfl⟩) fun c hc => ?_
  subst hc
  intro hh
  refine ⟨(), ?_, trivial⟩
  have : ¬ c.depth < h := by omega
  show Except.ok ((), if _ then _ else _) = _
  simp [this]

theorem Runs.argument {x : Expr} (hE : EGoal x) (hp : x.printable = true) {ctx : Ctx}
    {i : Nat} {t : Kind} {R : List Kind} {f : Nat} {top : Bool}
    (hw : Win ctx.input i (x.toks 0 ++ t :: R)) (ht : After 0 t)
    (hf : 4 * (x.toks 0).length + 2 ≤ f) (htop : top = true → (x.toks 0).length ≤ ctx.depth) :
    Runs (Parse.argument f top) ctx i (i + (x.toks 0).length) (Res x (x.toks 0).length) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.argument]
  refine Runs.peek_bind ?_
  refine Runs.bind (hE hp ctx i t R f hw ht (by omega)) fun n hn => ?_
  cases top
  · exact Runs.pure hn
  · refine Runs.bind (Runs.checkHeight (Nat.le_trans hn.2 (htop rfl))) fun _ _ => Runs.pure hn


/-! ## Arguments -/

/-! The kinds of the arguments after the first, each after its `,`. -/
def commaToks (xs : List Expr) : List Kind := xs.flatMap fun x => .symbol "," :: x.toks 0

theorem argToks_cons (x : Expr) (xs : List Expr) :
    argToks ((x :: xs).map (Expr.toks 0)) = x.toks 0 ++ commaToks xs := by
  induction xs generalizing x with
  | nil => simp [Print.argToks, commaToks]
  | cons y ys ih =>
    have := ih y
    simp only [List.map_cons] at this
    simp [Print.argToks, List.intercalate_cons_cons, commaToks] at this ⊢
    rw [this]

theorem After.comma {c : Nat} : After c (.symbol ",") :=
  After.sym (fun op => by cases op <;> decide) (by decide)

theorem After.colon {c : Nat} : After c (.symbol ":") :=
  After.sym (fun op => by cases op <;> decide) (by decide)

theorem After.close {c : Nat} {close : String} (hc : close = ")" ∨ close = "]") :
    After c (.symbol close) := by
  rcases hc with rfl | rfl
  · exact After.sym (fun op => by cases op <;> decide) (by decide)
  · exact After.sym (fun op => by cases op <;> decide) (by decide)

theorem commaToks_next (xs : List Expr) (close : String) (R : List Kind) :
    ∃ t R', commaToks xs ++ .symbol close :: R = t :: R' ∧
      (t = .symbol "," ∨ t = .symbol close) := by
  cases xs with
  | nil => exact ⟨_, _, rfl, Or.inr rfl⟩
  | cons x xs => exact ⟨_, _, rfl, Or.inl rfl⟩

theorem Runs.argsRest {close : String} (hc : close = ")" ∨ close = "]") {top : Bool}
    {xs : List Expr} (hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true) :
    ∀ (ctx : Ctx) (i f : Nat) (R : List Kind) (acc : List Node),
    Win ctx.input i (commaToks xs ++ .symbol close :: R) →
    4 * (commaToks xs).length + 2 ≤ f →
    (top = true → (commaToks xs).length ≤ ctx.depth) →
    Runs (Parse.argsRest f close top acc) ctx i (i + (commaToks xs).length + 1)
      (fun ns => ∃ ms, ns = acc.reverse ++ ms ∧ ms.map (·.expr.erase) = xs.map Expr.erase ∧
        ∀ n ∈ ms, n.height ≤ (commaToks xs).length) := by
  induction xs with
  | nil =>
    intro ctx i f R acc hw hf _
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.argsRest]
    refine Runs.bind (Runs.acceptSym_true hw.head) fun b hb => ?_
    subst hb
    exact Runs.pure ⟨[], by simp, by simp, by simp⟩
  | cons x xs ih =>
    intro ctx i f R acc hw hf htop
    obtain ⟨hEx, hpx⟩ := hE x (by simp)
    specialize ih fun y hy => hE y (by simp [hy])
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hlen : (commaToks (x :: xs)).length = 1 + (x.toks 0).length + (commaToks xs).length := by
      simp [commaToks]; omega
    have hw1 : Win ctx.input i
        (.symbol "," :: (x.toks 0 ++ (commaToks xs ++ .symbol close :: R))) := by
      simpa [commaToks] using hw
    have hw2 := hw1.tail
    obtain ⟨t, R', hR, ht⟩ := commaToks_next xs close R
    rw [hR] at hw2
    obtain ⟨k, hk, hkc⟩ := Expr.toks_head x 0
    obtain ⟨ks, hks⟩ : ∃ ks, x.toks 0 = k :: ks := List.head?_eq_some_iff.1 hk
    have hk1 : (tokenAt ctx.input (i + 1)).kind = k := by
      rw [hks] at hw2; exact hw2.head
    rw [Parse.argsRest]
    refine Runs.bind (Runs.acceptSym_false (by rw [hw1.head]; rcases hc with rfl | rfl <;> simp))
      fun b hb => ?_
    subst hb
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.peek_bind ?_
    simp only [isSym, hw1.head, beq_self_eq_true, ite_true]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.acceptSym_false (by
      rw [hk1]; rcases hc with rfl | rfl
      · exact hkc.1
      · exact hkc.2)) fun b hb => ?_
    subst hb
    simp only [Bool.false_eq_true, ite_false]
    have hat : After 0 t := by
      rcases ht with rfl | rfl
      · exact After.comma
      · exact After.close hc
    refine Runs.bind (Runs.argument hEx hpx (R := R') hw2 hat (by omega)
      (fun h => by have := htop h; omega)) fun n hn => ?_
    have hw3 := (hR ▸ hw2).drop
    refine Runs.idx (by omega) (Runs.mono (ih _ _ _ _ (n :: acc) hw3 (by omega)
      (fun h => by have := htop h; omega)) ?_)
    rintro ns ⟨ms, rfl, hm, hh⟩
    refine ⟨n :: ms, by simp, by simp [hm, hn.1], ?_⟩
    intro n' hn'
    simp only [List.mem_cons] at hn'
    rcases hn' with rfl | hn'
    · have := hn.2; omega
    · have := hh n' hn'; omega


theorem Runs.args {close : String} (hc : close = ")" ∨ close = "]") {allowEmpty top : Bool}
    {xs : List Expr} (hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true)
    (hne : xs = [] → allowEmpty = true) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (hw : Win ctx.input i (argToks (xs.map (Expr.toks 0)) ++ .symbol close :: R))
    (hf : 4 * (argToks (xs.map (Expr.toks 0))).length + 3 ≤ f)
    (htop : top = true → (argToks (xs.map (Expr.toks 0))).length ≤ ctx.depth) :
    Runs (Parse.args f close allowEmpty top) ctx i (i + (argToks (xs.map (Expr.toks 0))).length + 1)
      (fun ns => ns.map (·.expr.erase) = xs.map Expr.erase ∧
        ∀ n ∈ ns, n.height ≤ (argToks (xs.map (Expr.toks 0))).length) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.args]
  cases xs with
  | nil =>
    simp only [hne rfl, ite_true]
    refine Runs.bind (Runs.acceptSym_true (by simpa [Print.argToks] using hw.head))
      fun b hb => ?_
    subst hb
    exact Runs.pure ⟨rfl, by simp⟩
  | cons x xs =>
    obtain ⟨hEx, hpx⟩ := hE x (by simp)
    have hrest : ∀ y ∈ xs, EGoal y ∧ y.printable = true := fun y hy => hE y (by simp [hy])
    rw [argToks_cons] at hw hf htop ⊢
    rw [List.append_assoc] at hw
    obtain ⟨t, R', hR, ht⟩ := commaToks_next xs close R
    have hw2 := hw
    rw [hR] at hw2
    obtain ⟨k, hk, hkc⟩ := Expr.toks_head x 0
    obtain ⟨ks, hks⟩ : ∃ ks, x.toks 0 = k :: ks := List.head?_eq_some_iff.1 hk
    have hk1 : (tokenAt ctx.input i).kind = k := by
      have := hw2; rw [hks] at this; exact this.head
    have hat : After 0 t := by
      rcases ht with rfl | rfl
      · exact After.comma
      · exact After.close hc
    have main : Runs (do let e ← Parse.argument f top; Parse.argsRest f close top [e]) ctx i
        (i + (x.toks 0 ++ commaToks xs).length + 1)
        (fun ns => ns.map (·.expr.erase) = (x :: xs).map Expr.erase ∧
          ∀ n ∈ ns, n.height ≤ (x.toks 0 ++ commaToks xs).length) := by
      simp only [List.length_append] at hf htop ⊢
      refine Runs.bind (Runs.argument hEx hpx (R := R') hw2 hat (by omega)
        (fun h => by have := htop h; omega)) fun n hn => ?_
      refine Runs.idx (by omega) (Runs.mono (Runs.argsRest hc hrest _ _ _ _ [n] hw.drop
        (by omega) (fun h => by have := htop h; omega)) ?_)
      rintro ns ⟨ms, rfl, hm, hh⟩
      refine ⟨by simp [hm, hn.1], ?_⟩
      intro n' hn'
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.mem_cons] at hn'
      rcases hn' with rfl | hn'
      · have := hn.2; omega
      · have := hh n' hn'; omega
    cases allowEmpty
    · exact main
    · simp only [ite_true]
      refine Runs.bind (Runs.acceptSym_false (by
        rw [hk1]; rcases hc with rfl | rfl
        · exact hkc.1
        · exact hkc.2)) fun b hb => ?_
      subst hb
      exact main


/-! ## Primary forms -/


/-!
The inside of the `[` of an index (F82): the first argument, no `:` after it, then the other
arguments up to the `]`.
-/
theorem Runs.bracket_index {xs : List Expr} (hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true)
    (hne : xs ≠ []) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (hw : Win ctx.input i (argToks (xs.map (Expr.toks 0)) ++ .symbol "]" :: R))
    (hf : 4 * (argToks (xs.map (Expr.toks 0))).length + 3 ≤ f) :
    Runs (Parse.bracket f) ctx i (i + (argToks (xs.map (Expr.toks 0))).length + 1)
      (fun r => ∃ ns, r = .inr ns ∧ ns.map (·.expr.erase) = xs.map Expr.erase ∧
        ∀ n ∈ ns, n.height ≤ (argToks (xs.map (Expr.toks 0))).length) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.bracket]
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    obtain ⟨hEx, hpx⟩ := hE x (by simp)
    have hrest : ∀ y ∈ xs, EGoal y ∧ y.printable = true := fun y hy => hE y (by simp [hy])
    rw [argToks_cons] at hw hf ⊢
    rw [List.append_assoc] at hw
    obtain ⟨t, R', hR, ht⟩ := commaToks_next xs "]" R
    have hw2 := hw
    rw [hR] at hw2
    have hat : After 0 t := by
      rcases ht with rfl | rfl
      · exact After.comma
      · exact After.close (Or.inr rfl)
    simp only [List.length_append] at hf ⊢
    refine Runs.bind (Runs.argument hEx hpx (R := R') (top := false) hw2 hat (by omega)
      (fun h => by cases h)) fun n hn => ?_
    refine Runs.bind (Runs.acceptSym_false (by
      rw [hw2.drop.head]; rcases ht with rfl | rfl <;> simp)) fun b hb => ?_
    subst hb
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.argsRest (Or.inr rfl) (top := false) hrest _ _ _ _ [n] hw.drop
      (by omega) (fun h => by cases h)) fun ns hns => ?_
    obtain ⟨ms, rfl, hm, hh⟩ := hns
    refine Runs.idx (by omega) (Runs.pure ⟨_, rfl, by simp [hm, hn.1], ?_⟩)
    intro n' hn'
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.mem_cons] at hn'
    rcases hn' with rfl | hn'
    · have := hn.2; omega
    · have := hh n' hn'; omega

/-! The inside of the `[` of a bit range (F82): `hi`, `:`, `lo`, and the `]`. -/
theorem Runs.bracket_range {x y : Expr} (hx : EGoal x) (hpx : x.printable = true) (hy : EGoal y)
    (hpy : y.printable = true) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (hw : Win ctx.input i (x.toks 0 ++ .symbol ":" :: (y.toks 0 ++ .symbol "]" :: R)))
    (hf : 4 * ((x.toks 0).length + (y.toks 0).length + 1) + 3 ≤ f) :
    Runs (Parse.bracket f) ctx i (i + ((x.toks 0).length + (y.toks 0).length + 1) + 1)
      (fun r => ∃ a b, r = .inl (a, b) ∧ Res x (x.toks 0).length a ∧
        Res y (y.toks 0).length b) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.bracket]
  refine Runs.bind (Runs.argument hx hpx (top := false) hw After.colon (by omega)
    (fun h => by cases h)) fun a ha => ?_
  have hw1 := hw.drop
  refine Runs.bind (Runs.acceptSym_true hw1.head) fun b hb => ?_
  subst hb
  simp only [ite_true]
  refine Runs.bind (Runs.argument hy hpy (top := false) hw1.tail (After.close (Or.inr rfl))
    (by omega) (fun h => by cases h)) fun c hc => ?_
  have hw2 := hw1.tail.drop
  refine Runs.peek_bind ?_
  simp only [isSym, hw2.head, beq_self_eq_true, ite_true]
  refine Runs.bump_bind ?_
  exact Runs.idx (by omega) (Runs.pure ⟨a, c, rfl, ha, hc⟩)

theorem Runs.ident {ctx : Ctx} {i : Nat} {n : String}
    (h : (tokenAt ctx.input i).kind = .ident n) :
    Runs Parse.ident ctx i (i + 1) (fun id => id.name = n) := by
  unfold Parse.ident
  refine Runs.peek_bind ?_
  simp only [h]
  exact Runs.bump_bind (Runs.pure rfl)

/-! The rest of a path of two parts after its `::`: a name, then no `::`. -/
theorem Runs.pathRest_two {ctx : Ctx} {i : Nat} {x : Ident} {v : String} {t : Kind}
    {R : List Kind} (hw : Win ctx.input i (.ident v :: t :: R)) (ht : t ≠ .symbol "::") :
    Runs (Parse.pathRest x) ctx i (i + 1)
      (fun r => r.1 = none ∧ r.2.1 = x ∧ r.2.2.name = v) := by
  unfold Parse.pathRest
  refine Runs.bind (Runs.ident hw.head) fun y hy => ?_
  refine Runs.peek_bind ?_
  simp only [isSym, beq_iff_eq, hw.tail.head, ht, ite_false]
  exact Runs.pure ⟨rfl, rfl, hy⟩

/-! The rest of a path of three parts after its first `::`: a name, `::`, a name, then no `::`. -/
theorem Runs.pathRest_three {ctx : Ctx} {i : Nat} {x : Ident} {u v : String} {t : Kind}
    {R : List Kind} (hw : Win ctx.input i (.ident u :: .symbol "::" :: .ident v :: t :: R))
    (ht : t ≠ .symbol "::") :
    Runs (Parse.pathRest x) ctx i (i + 3)
      (fun r => r.1 = some x ∧ r.2.1.name = u ∧ r.2.2.name = v) := by
  unfold Parse.pathRest
  refine Runs.bind (Runs.ident hw.head) fun y hy => ?_
  refine Runs.peek_bind ?_
  simp only [isSym, hw.tail.head, beq_self_eq_true, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.ident hw.tail.tail.head) fun z hz => ?_
  refine Runs.peek_bind ?_
  simp only [beq_iff_eq, hw.tail.tail.tail.head, ht, ite_false]
  exact Runs.idx (by omega) (Runs.pure ⟨rfl, hy, hz⟩)

theorem Runs.tupleAhead {ctx : Ctx} {i : Nat}
    (h1 : (tokenAt ctx.input (i + 1)).kind ≠ .symbol ")")
    (h2 : ctx.input.comma.getD i false = false) :
    Runs Parse.tupleAhead ctx i i (· = false) := by
  intro hh
  refine ⟨false, ?_, rfl⟩
  have h1' : isSym ")" (tokenAt ctx.input (i + 1)) = false := by simpa [isSym] using h1
  show Except.ok ((isSym ")" (tokenAt ctx.input (i + 1)) || ctx.input.comma.getD i false), _) = _
  rw [h1', h2]
  rfl

theorem Runs.primary_paren {x : Expr} (hE : EGoal x) (hp : x.printable = true) (ctx : Ctx)
    (i f : Nat) (R : List Kind)
    (hw : Win ctx.input i (.symbol "(" :: (x.toks 0 ++ .symbol ")" :: R)))
    (hf : 4 * (x.toks 0).length + 2 ≤ f) :
    Runs (primary (f + 1)) ctx i (i + (x.toks 0).length + 2)
      (fun r => Res x ((x.toks 0).length + 2) r.1 ∧ r.2 = false) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  have hc := hw.comma [] (x.toks 0) R (by simp) (Expr.trans .comma x 0).seg
  obtain ⟨k, hk, hkc⟩ := Expr.toks_head x 0
  obtain ⟨ks, hks⟩ : ∃ ks, x.toks 0 = k :: ks := List.head?_eq_some_iff.1 hk
  have hw1 := hw.tail
  have hk1 : (tokenAt ctx.input (i + 1)).kind = k := by
    have := hw1; rw [hks] at this; exact this.head
  refine Runs.bind (Runs.tupleAhead (by rw [hk1]; exact hkc.1) (by simpa using hc))
    fun b hb => ?_
  subst hb
  simp only [Bool.false_eq_true, ite_false]
  refine Runs.bump_bind ?_
  refine Runs.bind (hE hp ctx (i + 1) _ R f hw1 (After.close (Or.inl rfl)) (by omega))
    fun n hn => ?_
  have hw2 := hw1.drop
  refine Runs.sym_bind hw2.head ?_
  refine Runs.idx (by omega) (Runs.pure ⟨⟨hn.1, by have := hn.2; simp only; omega⟩, rfl⟩)


theorem Runs.primary_num {ctx : Ctx} {i f v : Nat}
    (hk : (tokenAt ctx.input i).kind = .number v) :
    Runs (primary (f + 1)) ctx i (i + 1)
      (fun r => r.2 = false ∧ r.1.height = 1 ∧ r.1.expr.erase = .num Pos.zero v) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  simp only [hk]
  exact Runs.bump_bind (Runs.pure ⟨rfl, rfl, by simp [leaf, Expr.erase]⟩)

theorem Runs.primary_str {ctx : Ctx} {i f : Nat} {v : String}
    (hk : (tokenAt ctx.input i).kind = .string v) :
    Runs (primary (f + 1)) ctx i (i + 1)
      (fun r => r.2 = false ∧ r.1.height = 1 ∧ r.1.expr.erase = .str Pos.zero v) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  simp only [hk]
  exact Runs.bump_bind (Runs.pure ⟨rfl, rfl, by simp [leaf, Expr.erase]⟩)

theorem Runs.primary_bool {ctx : Ctx} {i f : Nat} {v : Bool}
    (hk : (tokenAt ctx.input i).kind = .keyword (boolean v)) :
    Runs (primary (f + 1)) ctx i (i + 1)
      (fun r => r.2 = false ∧ r.1.height = 1 ∧ r.1.expr.erase = .bool Pos.zero v) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  cases v <;> simp only [hk, boolean] <;>
    exact Runs.bump_bind (Runs.pure ⟨rfl, rfl, by simp [leaf, Expr.erase]⟩)

theorem Runs.primary_name {ctx : Ctx} {i f : Nat} {n : String}
    (hk : (tokenAt ctx.input i).kind = .ident n)
    (h2 : (tokenAt ctx.input (i + 1)).kind ≠ .symbol "::") :
    Runs (primary (f + 1)) ctx i (i + 1)
      (fun r => r.2 = true ∧ r.1.height = 1 ∧ r.1.expr.erase = .name Pos.zero n) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  simp only [hk]
  refine Runs.bump_bind (Runs.peek_bind ?_)
  simp only [isSym, beq_iff_eq, h2, ite_false]
  exact Runs.pure ⟨rfl, rfl, by simp [leaf, Expr.erase]⟩

/-! A path `E::V`: a name, `::`, and a name, then no `::`. -/
theorem Runs.primary_path {ctx : Ctx} {i f : Nat} {n v : String} {t : Kind} {R : List Kind}
    (hw : Win ctx.input i (.ident n :: .symbol "::" :: .ident v :: t :: R))
    (ht : t ≠ .symbol "::") :
    Runs (primary (f + 1)) ctx i (i + 3) (fun r => r.2 = false ∧ r.1.height = 1 ∧
      r.1.expr.erase = .path Pos.zero none ⟨Pos.zero, n⟩ ⟨Pos.zero, v⟩) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind (Runs.peek_bind ?_)
  simp only [isSym, hw.tail.head, beq_self_eq_true, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.pathRest_two hw.tail.tail ht) fun r hr => ?_
  obtain ⟨h, x, y⟩ := r
  dsimp only at hr
  obtain ⟨rfl, rfl, hy⟩ := hr
  exact Runs.idx (by omega) (Runs.pure ⟨rfl, rfl, by simp [leaf, Expr.erase, Ident.erase, hy]⟩)

/-! A path `a::E::V`: a name, `::`, a name, `::`, and a name, then no `::`. -/
theorem Runs.primary_path3 {ctx : Ctx} {i f : Nat} {a n v : String} {t : Kind} {R : List Kind}
    (hw : Win ctx.input i
      (.ident a :: .symbol "::" :: .ident n :: .symbol "::" :: .ident v :: t :: R))
    (ht : t ≠ .symbol "::") :
    Runs (primary (f + 1)) ctx i (i + 5) (fun r => r.2 = false ∧ r.1.height = 1 ∧
      r.1.expr.erase = .path Pos.zero (some ⟨Pos.zero, a⟩) ⟨Pos.zero, n⟩ ⟨Pos.zero, v⟩) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind (Runs.peek_bind ?_)
  simp only [isSym, hw.tail.head, beq_self_eq_true, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.pathRest_three hw.tail.tail ht) fun r hr => ?_
  obtain ⟨h, x, y⟩ := r
  dsimp only at hr
  obtain ⟨rfl, hx, hy⟩ := hr
  exact Runs.idx (by omega)
    (Runs.pure ⟨rfl, rfl, by simp [leaf, Expr.erase, Ident.erase, hx, hy]⟩)

/-! ## Suffixes -/

theorem Runs.suffixes_stop {ctx : Ctx} {i f : Nat} {start : Pos} {n : Node} {pl : Bool}
    (h : suffixStart ctx.records (tokenAt ctx.input i).kind = false) :
    Runs (suffixes (f + 1) start n pl) ctx i i (· = (n, pl)) := by
  rw [Parse.suffixes]
  refine Runs.peek_bind ?_
  simp only [suffixStart, Bool.or_eq_false_iff] at h
  simp only [isSym, h.1.1.1, h.1.1.2, h.1.2, Bool.false_eq_true, ite_false]
  by_cases hb : (tokenAt ctx.input i).kind = .symbol "{"
  · have hr : ctx.records = false := by simpa [hb] using h.2
    simp only [hb, beq_self_eq_true, ite_true]
    refine Runs.bind (Q := (· = ctx)) (fun _ => ⟨ctx, rfl, rfl⟩) fun c hc => ?_
    subst hc
    simp only [hr, Bool.false_and, Bool.false_eq_true, ite_false]
    exact Runs.pure rfl
  · simp only [beq_iff_eq, hb, ite_false]
    exact Runs.pure rfl

theorem Runs.suffixes_call {ctx : Ctx} {i f : Nat} {start : Pos} {n : Node} {pl : Bool}
    {xs : List Expr} (hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true) {R : List Kind}
    (hw : Win ctx.input i (.symbol "(" :: (argToks (xs.map (Expr.toks 0)) ++ .symbol ")" :: R)))
    (hf : 4 * (argToks (xs.map (Expr.toks 0))).length + 3 ≤ f) {l : Nat}
    {Q : Node × Bool → Prop}
    (hk : ∀ ns : List Node, ns.map (·.expr.erase) = xs.map Expr.erase →
      (∀ m ∈ ns, m.height ≤ (argToks (xs.map (Expr.toks 0))).length) →
      Runs (suffixes f start ⟨.call start n.expr (ns.map (·.expr)),
        height (n.height :: ns.map (·.height))⟩ false) ctx
        (i + (argToks (xs.map (Expr.toks 0))).length + 2) l Q) :
    Runs (suffixes (f + 1) start n pl) ctx i l Q := by
  rw [Parse.suffixes]
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_self_eq_true, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.args (Or.inl rfl) (allowEmpty := true) (top := false) hE (fun _ => rfl)
    ctx (i + 1) f R hw.tail hf (by simp)) fun ns hns => ?_
  exact Runs.start (by omega) (hk ns hns.1 hns.2)

theorem Runs.suffixes_index {ctx : Ctx} {i f : Nat} {start : Pos} {n : Node} {pl : Bool}
    {xs : List Expr} (hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true) (hne : xs ≠ [])
    {R : List Kind}
    (hw : Win ctx.input i (.symbol "[" :: (argToks (xs.map (Expr.toks 0)) ++ .symbol "]" :: R)))
    (hf : 4 * (argToks (xs.map (Expr.toks 0))).length + 3 ≤ f) {l : Nat}
    {Q : Node × Bool → Prop}
    (hk : ∀ ns : List Node, ns.map (·.expr.erase) = xs.map Expr.erase →
      (∀ m ∈ ns, m.height ≤ (argToks (xs.map (Expr.toks 0))).length) →
      Runs (suffixes f start ⟨.index start n.expr (ns.map (·.expr)),
        height (n.height :: ns.map (·.height))⟩ pl) ctx
        (i + (argToks (xs.map (Expr.toks 0))).length + 2) l Q) :
    Runs (suffixes (f + 1) start n pl) ctx i l Q := by
  rw [Parse.suffixes]
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_iff_eq, Kind.symbol.injEq, beq_self_eq_true, ite_true]
  simp only [show ("[" : String) ≠ "(" by decide, ite_false]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.bracket_index hE hne ctx (i + 1) f R hw.tail hf) fun r hr => ?_
  obtain ⟨ns, rfl, hns⟩ := hr
  exact Runs.start (by omega) (hk ns hns.1 hns.2)

/-! A bit range suffix `[hi:lo]` (F82). -/
theorem Runs.suffixes_range {ctx : Ctx} {i f : Nat} {start : Pos} {n : Node} {pl : Bool}
    {x y : Expr} (hx : EGoal x) (hpx : x.printable = true) (hy : EGoal y)
    (hpy : y.printable = true) {R : List Kind}
    (hw : Win ctx.input i (.symbol "[" :: (x.toks 0 ++ .symbol ":" :: (y.toks 0 ++
      .symbol "]" :: R))))
    (hf : 4 * ((x.toks 0).length + (y.toks 0).length + 1) + 3 ≤ f) {l : Nat}
    {Q : Node × Bool → Prop}
    (hk : ∀ a b : Node, Res x (x.toks 0).length a → Res y (y.toks 0).length b →
      Runs (suffixes f start ⟨.range start n.expr a.expr b.expr,
        height [n.height, a.height, b.height]⟩ pl) ctx
        (i + ((x.toks 0).length + (y.toks 0).length + 1) + 2) l Q) :
    Runs (suffixes (f + 1) start n pl) ctx i l Q := by
  rw [Parse.suffixes]
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_iff_eq, Kind.symbol.injEq, beq_self_eq_true, ite_true]
  simp only [show ("[" : String) ≠ "(" by decide, ite_false]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.bracket_range hx hpx hy hpy ctx (i + 1) f R hw.tail hf) fun r hr => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ := hr
  exact Runs.start (by omega) (hk a b ha hb)

theorem Runs.suffixes_field {ctx : Ctx} {i f : Nat} {start : Pos} {n : Node} {pl : Bool}
    {m : String} {t : Kind} {R : List Kind}
    (hw : Win ctx.input i (.symbol "." :: .ident m :: t :: R)) (ht : t ≠ .symbol "(")
    (ht2 : t ≠ .symbol "::") {l : Nat} {Q : Node × Bool → Prop}
    (hk : ∀ p, Runs (suffixes f start ⟨.field start n.expr ⟨p, m⟩, n.height + 1⟩ pl) ctx
        (i + 2) l Q) :
    Runs (suffixes (f + 1) start n pl) ctx i l Q := by
  rw [Parse.suffixes]
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_iff_eq, Kind.symbol.injEq]
  simp only [show ("." : String) ≠ "(" by decide, show ("." : String) ≠ "[" by decide,
    ite_false, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.peek_bind ?_
  simp only [hw.tail.head]
  refine Runs.bump_bind ?_
  refine Runs.peek_bind ?_
  simp only [hw.tail.tail.head, ht2, ite_false]
  refine Runs.bind (Runs.acceptSym_false (by rw [hw.tail.tail.head]; exact ht)) fun b hb => ?_
  subst hb
  simp only [Bool.false_eq_true, ite_false]
  exact hk _

/-!
A receiver call: `.`, the name or the path of its function, `(`, the arguments, and `)`. A path
reads its parts with `pathRest`, then needs the `(` (ADR 0046).
-/
theorem Runs.suffixes_method {ctx : Ctx} {i f : Nat} {start : Pos} {n : Node} {pl : Bool}
    {m : Callee} {xs : List Expr} (hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true) {R : List Kind}
    (hw : Win ctx.input i (.symbol "." :: (m.toks ++ .symbol "(" ::
      (argToks (xs.map (Expr.toks 0)) ++ .symbol ")" :: R))))
    (hf : 4 * (argToks (xs.map (Expr.toks 0))).length + 3 ≤ f) {l : Nat}
    {Q : Node × Bool → Prop}
    (hk : ∀ m' : Callee, m'.erase = m.erase → ∀ ns : List Node,
      ns.map (·.expr.erase) = xs.map Expr.erase →
      (∀ m' ∈ ns, m'.height ≤ (argToks (xs.map (Expr.toks 0))).length) →
      Runs (suffixes f start ⟨.method start n.expr m' (ns.map (·.expr)),
        height (n.height :: ns.map (·.height))⟩ false) ctx
        (i + m.toks.length + (argToks (xs.map (Expr.toks 0))).length + 3) l Q) :
    Runs (suffixes (f + 1) start n pl) ctx i l Q := by
  rw [Parse.suffixes]
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_iff_eq, Kind.symbol.injEq]
  simp only [show ("." : String) ≠ "(" by decide, show ("." : String) ≠ "[" by decide,
    ite_false, ite_true]
  refine Runs.bump_bind ?_
  rcases m with ⟨x⟩ | ⟨q, _ | a, t, v⟩
  · simp only [Callee.toks, List.cons_append, List.nil_append] at hw
    refine Runs.peek_bind ?_
    simp only [hw.tail.head]
    refine Runs.bump_bind ?_
    refine Runs.peek_bind ?_
    simp only [hw.tail.tail.head, Kind.symbol.injEq, show ("(" : String) ≠ "::" by decide,
      ite_false]
    refine Runs.bind (Runs.acceptSym_true hw.tail.tail.head) fun b hb => ?_
    subst hb
    simp only [ite_true]
    refine Runs.bind (Runs.args (Or.inl rfl) (allowEmpty := true) (top := false) hE
      (fun _ => rfl) ctx (i + 1 + 1 + 1) f R hw.tail.tail.tail hf (by simp)) fun ns hns => ?_
    exact Runs.start (by simp [Callee.toks]; omega)
      (hk _ (by simp [Callee.erase, Ident.erase]) ns hns.1 hns.2)
  · simp only [Callee.toks, Print.headToks, List.cons_append, List.nil_append] at hw
    refine Runs.peek_bind ?_
    simp only [hw.tail.head]
    refine Runs.bump_bind ?_
    refine Runs.peek_bind ?_
    simp only [hw.tail.tail.head, ite_true]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.pathRest_two hw.tail.tail.tail (by decide)) fun r hr => ?_
    obtain ⟨hd, x, y⟩ := r
    dsimp only at hr
    obtain ⟨rfl, rfl, hy⟩ := hr
    refine Runs.sym_bind hw.tail.tail.tail.tail.head ?_
    refine Runs.bind (Runs.args (Or.inl rfl) (allowEmpty := true) (top := false) hE
      (fun _ => rfl) ctx (i + 1 + 1 + 1 + 1 + 1) f R hw.tail.tail.tail.tail.tail hf (by simp))
      fun ns hns => ?_
    exact Runs.start (by simp [Callee.toks, Print.headToks]; omega)
      (hk _ (by simp [Callee.erase, Ident.erase, hy]) ns hns.1 hns.2)
  · simp only [Callee.toks, Print.headToks, List.cons_append, List.nil_append] at hw
    refine Runs.peek_bind ?_
    simp only [hw.tail.head]
    refine Runs.bump_bind ?_
    refine Runs.peek_bind ?_
    simp only [hw.tail.tail.head, ite_true]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.pathRest_three hw.tail.tail.tail (by decide)) fun r hr => ?_
    obtain ⟨hd, x, y⟩ := r
    dsimp only at hr
    obtain ⟨rfl, hx, hy⟩ := hr
    refine Runs.sym_bind hw.tail.tail.tail.tail.tail.tail.head ?_
    refine Runs.bind (Runs.args (Or.inl rfl) (allowEmpty := true) (top := false) hE
      (fun _ => rfl) ctx (i + 1 + 1 + 1 + 1 + 1 + 1 + 1) f R
      hw.tail.tail.tail.tail.tail.tail.tail hf (by simp)) fun ns hns => ?_
    exact Runs.start (by simp [Callee.toks, Print.headToks]; omega)
      (hk _ (by simp [Callee.erase, Ident.erase, hx, hy]) ns hns.1 hns.2)


/-! ## Postfix forms -/

theorem height_le {l : List Nat} {B : Nat} (h : ∀ x ∈ l, x ≤ B) : height l ≤ B + 1 := by
  unfold height
  suffices ∀ a, a ≤ B → l.foldl max a ≤ B by have := this 0 (Nat.zero_le _); omega
  induction l with
  | nil => intro a ha; exact ha
  | cons x xs ih =>
    intro a ha
    exact ih (fun y hy => h y (by simp [hy])) _ (Nat.max_le.2 ⟨ha, h x (by simp)⟩)

theorem commaToks_mem {xs : List Expr} {y : Expr} (hy : y ∈ xs) :
    (y.toks 0).length ≤ (commaToks xs).length := by
  induction xs with
  | nil => cases hy
  | cons z zs ih =>
    simp only [List.mem_cons] at hy
    simp only [commaToks, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rcases hy with rfl | hy
    · omega
    · have := ih hy; omega

theorem argToks_mem {xs : List Expr} {y : Expr} (hy : y ∈ xs) :
    (y.toks 0).length ≤ (argToks (xs.map (Expr.toks 0))).length := by
  cases xs with
  | nil => cases hy
  | cons z zs =>
    rw [argToks_cons, List.length_append]
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · omega
    · have := commaToks_mem hy; omega

/-!
A list of operands with the erasure of the operands `a` gives operands of the builtin of `a` with
the erasure of `a`.
-/
theorem BuiltinArgs.ofList?_erase {a : BuiltinArgs} {ys : List Expr}
    (h : ys.map Expr.erase = a.list.map Expr.erase) :
    ∃ a', BuiltinArgs.ofList? a.builtin ys = some a' ∧ a'.erase = a.erase ∧ a'.list = ys := by
  cases a <;> rcases ys with _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩ <;>
    simp_all [BuiltinArgs.ofList?, BuiltinArgs.list, BuiltinArgs.erase, BuiltinArgs.builtin]

/-! The checks of a builtin pass on operands that fit it. -/
theorem Runs.builtinCheck {ctx : Ctx} {i : Nat} {u : Token} {o : Pos} {a : BuiltinArgs}
    {ys : List Expr} (hys : ys.map Expr.erase = a.list.map Expr.erase) (hok : a.ok = true) :
    Runs (Parse.builtinCheck u a.builtin o ys) ctx i i
      (fun a' => a'.erase = a.erase ∧ a'.list = ys) := by
  obtain ⟨a', hof, he, hl⟩ := BuiltinArgs.ofList?_erase hys
  have hok' : a'.ok = true := by rw [← BuiltinArgs.ok_erase, he, BuiltinArgs.ok_erase]; exact hok
  unfold Parse.builtinCheck
  simp only [hof, hok']
  intro _
  exact ⟨a', rfl, he, hl⟩

/-! The head `@name(` of a builtin: the parser reads its three kinds and gives the builtin. -/
theorem Runs.builtinHead {b : Builtin} {ctx : Ctx} {i : Nat} {R : List Kind}
    (hw : Win ctx.input i (.symbol "@" :: .ident b.name :: .symbol "(" :: R)) :
    Runs Parse.builtinHead ctx i (i + 1 + 1 + 1) (fun r => r.2 = b) := by
  have hb : Builtin.ofName b.name = some b := by cases b <;> rfl
  unfold Parse.builtinHead
  refine Runs.peekAt_bind ?_
  simp only [hw.tail.head, hb]
  exact Runs.bump_bind (Runs.bump_bind (Runs.sym_bind hw.tail.tail.head (Runs.pure rfl)))

/-!
A builtin at its `@`: the parser reads its head, then the operands of `ops`, then it checks them.
-/
theorem Runs.builtinOf {a : BuiltinArgs} {ctx : Ctx} {i j : Nat} {R : List Kind}
    {ops : P (List Node)} {Q : List Node → Prop}
    (hw : Win ctx.input i (.symbol "@" :: .ident a.builtin.name :: .symbol "(" :: R))
    (hops : Runs ops ctx (i + 1 + 1 + 1) j Q)
    (hys : ∀ ns, Q ns → (ns.map (·.expr)).map Expr.erase = a.list.map Expr.erase)
    (hok : a.ok = true) :
    Runs (Parse.builtinOf ops) ctx i j
      (fun r => r.1.erase = a.erase ∧ Q r.2) := by
  unfold Parse.builtinOf
  refine Runs.bind (Runs.builtinHead hw) fun ub hub => ?_
  obtain ⟨u, b'⟩ := ub
  simp only at hub
  subst b'
  refine Runs.peek_bind ?_
  refine Runs.bind hops fun ns hns => ?_
  exact Runs.bind (Runs.builtinCheck (hys ns hns) hok) fun _ ha => Runs.pure ⟨ha.1, hns⟩

/-!
A builtin `@name(args)`: the parser reads `@`, the name, and the operands up to `)`, then it
checks them.
-/
theorem Runs.primary_builtin {p : Pos} {a : BuiltinArgs}
    (hE : ∀ x ∈ a.list, EGoal x ∧ x.printable = true) (hok : a.ok = true) {ctx : Ctx}
    {i f : Nat} {R : List Kind}
    (hw : Win ctx.input i (.symbol "@" :: .ident a.builtin.name :: .symbol "(" ::
      (argToks (a.list.map (Expr.toks 0)) ++ .symbol ")" :: R)))
    (hf : 4 * (argToks (a.list.map (Expr.toks 0))).length + 3 ≤ f) :
    Runs (primary (f + 1)) ctx i (i + ((argToks (a.list.map (Expr.toks 0))).length + 4))
      (fun r => r.1.expr.erase = (Expr.builtin p a).erase ∧
        r.1.height ≤ (argToks (a.list.map (Expr.toks 0))).length + 1 ∧
        r.2 = (Expr.builtin p a).place) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bind (Runs.builtinOf hw (Runs.args (Or.inl rfl) (allowEmpty := true) (top := false)
    hE (fun _ => rfl) ctx (i + 1 + 1 + 1) f R hw.tail.tail.tail hf (by simp))
    (fun ns hns => by rw [List.map_map]; exact hns.1) hok) fun r hr => ?_
  obtain ⟨a', ns⟩ := r
  simp only at hr
  obtain ⟨ha, hns⟩ := hr
  have he : (Expr.builtin (tokenAt ctx.input i).pos a').erase = (Expr.builtin p a).erase := by
    simp only [Expr.erase, ha]
  refine Runs.idx (by omega) (Runs.pure ⟨he, ?_, ?_⟩)
  · refine height_le fun x hx => ?_
    simp only [List.mem_map] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact hns.2 m hm
  · simp only
    rw [← Expr.place_erase, he, Expr.place_erase]

theorem Expr.toks11_paren (u : Expr) (hl : u.level < 12) :
    u.toks 12 = .symbol "(" :: (u.toks 0 ++ [.symbol ")"]) := by
  rw [Expr.toks_paren]; simp [hl]

theorem Expr.toks11_call_field (p q : Pos) (b : Expr) (m : Ident) (xs : List Expr) :
    (Expr.call p (.field q b m) xs).toks 12 = .symbol "(" :: ((Expr.field q b m).toks 0 ++
      .symbol ")" :: .symbol "(" :: (argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"])) := by
  rw [Expr.toks.eq_def]
  simp [Expr.level, postfixLevel]

theorem Expr.toks11_call (p : Pos) (g : Expr) (xs : List Expr)
    (hg : ∀ q b m, g ≠ .field q b m) :
    (Expr.call p g xs).toks 12 =
      g.toks 12 ++ .symbol "(" :: (argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"]) := by
  rw [Expr.toks.eq_def]
  simp only [Expr.level, postfixLevel, Nat.lt_irrefl, ite_false]
  split
  · rename_i h; obtain ⟨q, b, m, rfl⟩ : ∃ q b m, g = .field q b m := by
      cases g <;> simp_all
    exact absurd rfl (hg q b m)
  · simp

theorem Expr.toks11_index (p : Pos) (b : Expr) (xs : List Expr) :
    (Expr.index p b xs).toks 12 =
      b.toks 12 ++ .symbol "[" :: (argToks (xs.map (Expr.toks 0)) ++ [.symbol "]"]) := by
  simp [Expr.toks, Expr.level, postfixLevel]

theorem Expr.toks11_range (p : Pos) (b h l : Expr) :
    (Expr.range p b h l).toks 12 =
      b.toks 12 ++ .symbol "[" :: (h.toks 0 ++ .symbol ":" :: (l.toks 0 ++ [.symbol "]"])) := by
  simp [Expr.toks, Expr.level, postfixLevel]

theorem Expr.toks11_method (p : Pos) (r : Expr) (m : Callee) (xs : List Expr) :
    (Expr.method p r m xs).toks 12 = r.toks 12 ++ .symbol "." :: (m.toks ++ .symbol "(" ::
      (argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"])) := by
  simp [Expr.toks, Expr.level, postfixLevel]

theorem Expr.toks11_field (p : Pos) (b : Expr) (m : Ident) :
    (Expr.field p b m).toks 12 = b.toks 12 ++ [.symbol ".", .ident m.name] := by
  simp [Expr.toks, Expr.level, postfixLevel]

/-! ## Containers -/

theorem Runs.tupleAhead_true {ctx : Ctx} {i : Nat}
    (h : (tokenAt ctx.input (i + 1)).kind = .symbol ")" ∨ ctx.input.comma.getD i false = true) :
    Runs Parse.tupleAhead ctx i i (· = true) := by
  intro hh
  refine ⟨true, ?_, rfl⟩
  show Except.ok ((isSym ")" (tokenAt ctx.input (i + 1)) || ctx.input.comma.getD i false), _) = _
  rcases h with h | h
  · have h1 : isSym ")" (tokenAt ctx.input (i + 1)) = true := by simp [isSym, h]
    rw [h1, Bool.true_or]
  · rw [h, Bool.or_true]

theorem Runs.arrayTypeAhead {ctx : Ctx} {i : Nat} (h : ctx.input.semi.getD i false = false) :
    Runs Parse.arrayTypeAhead ctx i i (· = false) := by
  intro hh
  refine ⟨false, ?_, rfl⟩
  show Except.ok (ctx.input.semi.getD i false, _) = _
  rw [h]

/-! The elements of a tuple of one element: the element, `,`, and `)`. -/
theorem Runs.args_trail {x : Expr} (hE : EGoal x) (hp : x.printable = true) (ctx : Ctx)
    (i f : Nat) (R : List Kind)
    (hw : Win ctx.input i (x.toks 0 ++ .symbol "," :: .symbol ")" :: R))
    (hf : 4 * (x.toks 0).length + 4 ≤ f) :
    Runs (Parse.args f ")" true false) ctx i (i + (x.toks 0).length + 2)
      (fun ns => ns.map (·.expr.erase) = [x.erase] ∧
        ∀ n ∈ ns, n.height ≤ (x.toks 0).length) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.args]
  obtain ⟨k, hk, hkc⟩ := Expr.toks_head x 0
  obtain ⟨ks, hks⟩ : ∃ ks, x.toks 0 = k :: ks := List.head?_eq_some_iff.1 hk
  have hk1 : (tokenAt ctx.input i).kind = k := by
    have := hw; rw [hks] at this; exact this.head
  simp only [ite_true]
  refine Runs.bind (Runs.acceptSym_false (by rw [hk1]; exact hkc.1)) fun b hb => ?_
  subst hb
  simp only [Bool.false_eq_true, ite_false]
  refine Runs.bind (Runs.argument hE hp (top := false) hw After.comma (by omega)
    (fun h => by cases h)) fun n hn => ?_
  have hw2 := hw.drop
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.argsRest]
  refine Runs.bind (Runs.acceptSym_false (by rw [hw2.head]; decide)) fun b hb => ?_
  subst hb
  simp only [Bool.false_eq_true, ite_false]
  refine Runs.peek_bind ?_
  simp only [isSym, hw2.head, beq_self_eq_true, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.acceptSym_true hw2.tail.head) fun b hb => ?_
  subst hb
  simp only [ite_true]
  refine Runs.idx (by omega) (Runs.pure ⟨by simp [hn.1], ?_⟩)
  simpa using hn.2

/-! `()` or a tuple: `tupleAhead` holds, then the elements up to `)`. -/
theorem Runs.primary_tuple {xs : List Expr} {ctx : Ctx} {i f T B : Nat}
    (hk : (tokenAt ctx.input i).kind = .symbol "(")
    (hta : (tokenAt ctx.input (i + 1)).kind = .symbol ")" ∨ ctx.input.comma.getD i false = true)
    (hargs : Runs (Parse.args f ")" true false) ctx (i + 1) (i + T)
      (fun ns => ns.map (·.expr.erase) = xs.map Expr.erase ∧ ∀ n ∈ ns, n.height ≤ B)) :
    Runs (primary (f + 1)) ctx i (i + T) (fun r => r.2 = false ∧
      (xs = [] → r.1.expr.erase = .unit Pos.zero) ∧
      (xs ≠ [] → r.1.expr.erase = .tuple Pos.zero (xs.map Expr.erase)) ∧
      r.1.height ≤ B + 1) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  simp only [hk]
  refine Runs.bind (Runs.tupleAhead_true hta) fun b hb => ?_
  subst hb
  simp only [ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind hargs fun ns hns => Runs.pure ?_
  cases ns with
  | nil =>
    have hx : xs = [] := by simpa using hns.1.symm
    subst hx
    exact ⟨rfl, fun _ => by simp [leaf, Expr.erase], fun h => absurd rfl h, by simp [leaf]⟩
  | cons n ns =>
    refine ⟨rfl, fun h => by subst h; simp at hns, fun _ => ?_, ?_⟩
    · simp only [Expr.erase, List.map_map, Function.comp_def]
      rw [← hns.1]
    · refine height_le fun x hx => ?_
      simp only [List.map_cons, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨m, hm, rfl⟩
      · exact hns.2 n (by simp)
      · exact hns.2 m (by simp [hm])

/-! The first kind of a window whose list starts with `a`. -/
theorem Win.head' {inp : Input} {i : Nat} {a R : List Kind} {k : Kind} (h : Win inp i (a ++ R))
    (ha : a.head? = some k) : (tokenAt inp i).kind = k := by
  cases a with
  | nil => simp at ha
  | cons x xs => simp only [List.head?_cons, Option.some.injEq] at ha; subst ha; exact h.head

/-! The first kind `k` of a window is no keyword `w`. -/
theorem isKw_of_head {inp : Input} {i : Nat} {k : Kind} {ks : List Kind} {w : String}
    (hw : Win inp i (k :: ks)) (h : k ≠ .keyword w) : isKw w (tokenAt inp i) = false := by
  unfold isKw; rw [hw.head, Kind.beq_eq]; simpa using h

/-! The kind after the `[` of an array literal starts no comprehension (F90). -/
theorem Win.array_ct {inp : Input} {i : Nat} {xs : List Expr} {R : List Kind}
    (hw : Win inp i (argToks (xs.map (Expr.toks 0)) ++ .symbol "]" :: R)) :
    ∀ w, w = "comptime" ∨ w = "for" → isKw w (tokenAt inp i) = false := by
  intro w hwk
  cases xs with
  | nil =>
    refine isKw_of_head (ks := R) (by simpa [Print.argToks] using hw) ?_
    rcases hwk with rfl | rfl <;> decide
  | cons x xs =>
    obtain ⟨k, hk, -⟩ := Expr.toks_head x 0
    obtain ⟨ks, hks⟩ := List.head?_eq_some_iff.1 hk
    rw [argToks_cons, hks] at hw
    have hw' : Win inp i (k :: (ks ++ (commaToks xs ++ .symbol "]" :: R))) := by
      simpa [List.append_assoc] using hw
    refine isKw_of_head hw' ?_
    intro he
    subst he
    exact Expr.toks_head_ct x hwk 0 hk

/-! An array: no `;` in its brackets, then the elements up to `]`. -/
theorem Runs.primary_array {xs : List Expr} {ctx : Ctx} {i f T B : Nat}
    (hk : (tokenAt ctx.input i).kind = .symbol "[")
    (hs : ctx.input.semi.getD i false = false)
    (hn : ∀ w, w = "comptime" ∨ w = "for" → isKw w (tokenAt ctx.input (i + 1)) = false)
    (hargs : Runs (Parse.args f "]" true false) ctx (i + 1) (i + T)
      (fun ns => ns.map (·.expr.erase) = xs.map Expr.erase ∧ ∀ n ∈ ns, n.height ≤ B)) :
    Runs (primary (f + 1)) ctx i (i + T) (fun r => r.2 = false ∧
      r.1.expr.erase = .array Pos.zero (xs.map Expr.erase) ∧ r.1.height ≤ B + 1) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  simp only [hk]
  refine Runs.peekAt_bind ?_
  simp only [hn "comptime" (Or.inl rfl), hn "for" (Or.inr rfl), Bool.false_eq_true, ite_false]
  refine Runs.bind (Runs.arrayTypeAhead hs) fun b hb => ?_
  subst hb
  simp only [Bool.false_eq_true, ite_false]
  refine Runs.bump_bind ?_
  refine Runs.bind hargs fun ns hns => Runs.pure ⟨rfl, ?_, ?_⟩
  · simp only [Expr.erase, List.map_map, Function.comp_def]
    rw [← hns.1]
  · refine height_le fun x hx => ?_
    simp only [List.mem_map] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact hns.2 m hm

theorem Runs.suffixes_select {ctx : Ctx} {i f : Nat} {start : Pos} {n : Node} {pl : Bool}
    {v : Nat} {R : List Kind} (hw : Win ctx.input i (.symbol "." :: .number v :: R))
    {l : Nat} {Q : Node × Bool → Prop}
    (hk : ∀ p, Runs (suffixes f start ⟨.select start n.expr p v, n.height + 1⟩ pl) ctx
        (i + 2) l Q) :
    Runs (suffixes (f + 1) start n pl) ctx i l Q := by
  rw [Parse.suffixes]
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_iff_eq, Kind.symbol.injEq]
  simp only [show ("." : String) ≠ "(" by decide, show ("." : String) ≠ "[" by decide,
    ite_false, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.peek_bind ?_
  simp only [hw.tail.head]
  refine Runs.bump_bind ?_
  exact hk _

/-! A type that is no function type. -/
def NotFn (ty : TypeExpr) : Prop := ∀ p ps r, ty ≠ .fn p ps r

/--
The precondition of `Runs.type` on `ty`. The result type of a function type takes each suffix,
so no suffix follows a function type.
-/
def TGoal (ty : TypeExpr) : Prop :=
  ty.printable = true → ∀ (ctx : Ctx) (i f : Nat) (u : Kind) (R : List Kind),
    Win ctx.input i (ty.toks ++ u :: R) → u ≠ .symbol "::" →
    (NotFn ty ∨ u ≠ .symbol "[" ∧ u ≠ .symbol "(") → 4 * ty.toks.length ≤ f + 2 →
    ∀ (l : Nat) (Q : TypeExpr × Nat → Prop),
    (∀ ty' h f', ty'.erase = ty.erase → h ≤ ty.toks.length →
      2 * f ≤ 2 * f' + ty.toks.length + 1 →
      Runs (typeSuffix f' (tokenAt ctx.input i).pos (ty', h)) ctx (i + ty.toks.length) l Q) →
    Runs (typeExpr f) ctx i l Q

/-! The first kind of a type is no closing bracket. -/
theorem TypeExpr.toks_head (ty : TypeExpr) : ∃ k ks, ty.toks = k :: ks ∧ NotClose k := by
  induction ty using TypeExpr.ind with
  | case2 p b xs ihb =>
    obtain ⟨k, ks, h, hk⟩ := ihb
    rw [TypeExpr.toks.eq_def]
    cases b with
    | fn => exact ⟨.symbol "(", _, by simp; exact rfl, by simp [NotClose]⟩
    | _ => exact ⟨k, ks ++ .symbol "[" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol "]"],
        by simp [h], hk⟩
  | case9 p b xs ihb =>
    obtain ⟨k, ks, h, hk⟩ := ihb
    rw [TypeExpr.toks.eq_def]
    cases b with
    | fn => exact ⟨.symbol "(", _, by simp; exact rfl, by simp [NotClose]⟩
    | _ => exact ⟨k, ks ++ .symbol "(" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"],
        by simp [h], hk⟩
  | case6 => exact ⟨.keyword "fn", _, by simp [TypeExpr.toks]; exact rfl, by simp [NotClose]⟩
  | case1 => exact ⟨_, [], by rw [TypeExpr.toks], by simp [NotClose]⟩
  | case3 => exact ⟨.symbol "(", _, by rw [TypeExpr.toks], by simp [NotClose]⟩
  | case4 => exact ⟨.symbol "(", _, by rw [TypeExpr.toks, List.cons_append], by simp [NotClose]⟩
  | case5 =>
    exact ⟨.symbol "[", _, by rw [TypeExpr.toks, List.cons_append, List.cons_append],
      by simp [NotClose]⟩
  | case7 => exact ⟨.symbol "@", _, by rw [TypeExpr.toks]; rfl, by simp [NotClose]⟩
  | case8 p h q n =>
    cases h with
    | none =>
      exact ⟨.ident q.name, [.symbol "::", .ident n.name],
        by simp [TypeExpr.toks, Print.headToks], by simp [NotClose]⟩
    | some a =>
      exact ⟨.ident a.name, [.symbol "::", .ident q.name, .symbol "::", .ident n.name],
        by simp [TypeExpr.toks, Print.headToks], by simp [NotClose]⟩

/-! The first kind of a type: a name, `(`, `[`, `@`, or the `fn` of a function type. -/
theorem TypeExpr.toks_head_kind (ty : TypeExpr) : ∃ k ks, ty.toks = k :: ks ∧
    ((∃ n, k = .ident n) ∨ k = .symbol "(" ∨ k = .symbol "[" ∨ k = .symbol "@" ∨
      (k = .keyword "fn" ∧ ¬ NotFn ty)) := by
  induction ty using TypeExpr.ind with
  | case2 p b xs ihb =>
    obtain ⟨k, ks, h, hk⟩ := ihb
    rw [TypeExpr.toks.eq_def]
    cases b with
    | fn => exact ⟨.symbol "(", _, by simp; exact rfl, Or.inr (Or.inl rfl)⟩
    | _ =>
      refine ⟨k, ks ++ .symbol "[" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol "]"],
        by simp [h], ?_⟩
      rcases hk with hk | hk | hk | hk | ⟨-, hk⟩
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
      · exact absurd (fun _ _ _ h => by cases h) hk
  | case9 p b xs ihb =>
    obtain ⟨k, ks, h, hk⟩ := ihb
    rw [TypeExpr.toks.eq_def]
    cases b with
    | fn => exact ⟨.symbol "(", _, by simp; exact rfl, Or.inr (Or.inl rfl)⟩
    | _ =>
      refine ⟨k, ks ++ .symbol "(" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"],
        by simp [h], ?_⟩
      rcases hk with hk | hk | hk | hk | ⟨-, hk⟩
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
      · exact absurd (fun _ _ _ h => by cases h) hk
  | case6 p ps r =>
    exact ⟨.keyword "fn", _, by simp [TypeExpr.toks]; exact rfl,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fun h => h p ps r rfl⟩)))⟩
  | case7 =>
    exact ⟨.symbol "@", _, by rw [TypeExpr.toks]; rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | case8 p h q n =>
    cases h with
    | none =>
      exact ⟨.ident q.name, [.symbol "::", .ident n.name],
        by simp [TypeExpr.toks, Print.headToks], Or.inl ⟨_, rfl⟩⟩
    | some a =>
      exact ⟨.ident a.name, [.symbol "::", .ident q.name, .symbol "::", .ident n.name],
        by simp [TypeExpr.toks, Print.headToks], Or.inl ⟨_, rfl⟩⟩
  | case1 p n => exact ⟨_, [], by rw [TypeExpr.toks], Or.inl ⟨n, rfl⟩⟩
  | case3 => exact ⟨.symbol "(", _, by rw [TypeExpr.toks], Or.inr (Or.inl rfl)⟩
  | case4 =>
    exact ⟨.symbol "(", _, by rw [TypeExpr.toks, List.cons_append], Or.inr (Or.inl rfl)⟩
  | case5 =>
    exact ⟨.symbol "[", _, by rw [TypeExpr.toks, List.cons_append, List.cons_append],
      Or.inr (Or.inr (Or.inl rfl))⟩

/-! The kinds of a type family index whose base is no function type. -/
theorem TypeExpr.toks_index {p : Pos} {b : TypeExpr} {xs : List Expr} (hb : NotFn b) :
    (TypeExpr.index p b xs).toks =
      b.toks ++ .symbol "[" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol "]"] := by
  rw [TypeExpr.toks.eq_def]
  cases b with
  | fn q ps r => exact absurd rfl (hb q ps r)
  | _ => rfl

/-! The kinds of a type family index whose base is a function type: the base is in brackets. -/
theorem TypeExpr.toks_index_fn {p q : Pos} {ps : List FnParam} {r : TypeExpr}
    {xs : List Expr} : (TypeExpr.index p (.fn q ps r) xs).toks =
      .symbol "(" :: ((TypeExpr.fn q ps r).toks ++ .symbol ")" :: .symbol "[" ::
        (argToks (xs.map (Expr.toks 0)) ++ [.symbol "]"])) := by
  rw [TypeExpr.toks.eq_def]
  simp only [ite_true, List.cons_append, List.append_assoc]
  rfl

/-! The kinds of a call in a type whose callee is no function type. -/
theorem TypeExpr.toks_call {p : Pos} {b : TypeExpr} {xs : List Expr} (hb : NotFn b) :
    (TypeExpr.call p b xs).toks =
      b.toks ++ .symbol "(" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"] := by
  rw [TypeExpr.toks.eq_def]
  cases b with
  | fn q ps r => exact absurd rfl (hb q ps r)
  | _ => rfl

/-! The kinds of a call in a type whose callee is a function type: the callee is in brackets. -/
theorem TypeExpr.toks_call_fn {p q : Pos} {ps : List FnParam} {r : TypeExpr}
    {xs : List Expr} : (TypeExpr.call p (.fn q ps r) xs).toks =
      .symbol "(" :: ((TypeExpr.fn q ps r).toks ++ .symbol ")" :: .symbol "(" ::
        (argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"])) := by
  rw [TypeExpr.toks.eq_def]
  simp only [ite_true, List.cons_append, List.append_assoc]
  rfl

/-! A type, then a kind that can follow a type (`TAfter`). -/
theorem TGoal.type_end {ty : TypeExpr} (hT : TGoal ty) (hp : ty.printable = true) (ctx : Ctx)
    (i f : Nat) (u : Kind) (R : List Kind) (hw : Win ctx.input i (ty.toks ++ u :: R))
    (hu : TAfter u)
    (hf : 4 * ty.toks.length ≤ f + 2) :
    Runs (typeExpr f) ctx i (i + ty.toks.length)
      (fun r => r.1.erase = ty.erase ∧ r.2 ≤ ty.toks.length) := by
  have h1 : 1 ≤ ty.toks.length := by
    obtain ⟨k, ks, h, -⟩ := TypeExpr.toks_head ty; rw [h]; simp
  refine hT hp ctx i f u R hw hu.2 (Or.inr ⟨hu.ne_index, hu.ne_call⟩) (by omega) _ _ ?_
  intro ty' h f' hty hh hf'
  obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
  rw [Parse.typeSuffix]
  refine Runs.peek_bind ?_
  have hw2 := hw.drop
  simp only [isSym, hw2.head, beq_iff_eq, hu.ne_index, hu.ne_call, ite_false]
  exact Runs.pure ⟨hty, hh⟩

/-! The end of a tuple type: a `)`, after a `,` if `trail`. -/
def tupleTail (trail : Bool) (R : List Kind) : List Kind :=
  (if trail then [.symbol ","] else []) ++ .symbol ")" :: R

theorem argToks_single (a : List Kind) : argToks [a] = a := by simp [Print.argToks]

theorem argToks_cons_cons (a b : List Kind) (l : List (List Kind)) :
    argToks (a :: b :: l) = a ++ .symbol "," :: argToks (b :: l) := by
  simp [Print.argToks, List.intercalate_cons_cons]

theorem argToks_length_le {l : List (List Kind)} {x : List Kind} (hx : x ∈ l) :
    x.length ≤ (argToks l).length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    cases ys with
    | nil =>
      rcases hx with rfl | hx
      · simp [Print.argToks]
      · cases hx
    | cons z zs =>
      rw [argToks_cons_cons, List.length_append, List.length_cons]
      rcases hx with rfl | hx
      · omega
      · have := ih hx; omega

theorem argToks_head (a : List Kind) (l : List (List Kind)) :
    ∃ r, argToks (a :: l) = a ++ r := by
  cases l with
  | nil => exact ⟨[], by simp [Print.argToks]⟩
  | cons b l => exact ⟨_, argToks_cons_cons a b l⟩

/-! `typeElems` reads the element types of a tuple type up to its `)`. -/
theorem Runs.typeElems (trail : Bool) (ts : List TypeExpr) (hne : ts ≠ [])
    (hT : ∀ t ∈ ts, TGoal t ∧ t.printable = true) :
    ∀ (ctx : Ctx) (i f : Nat) (R : List Kind) (acc : List (TypeExpr × Nat)),
    Win ctx.input i (argToks (ts.map TypeExpr.toks) ++ tupleTail trail R) →
    4 * (argToks (ts.map TypeExpr.toks)).length + 4 ≤ f →
    Runs (typeElems f acc) ctx i
      (i + (argToks (ts.map TypeExpr.toks)).length + (if trail then 2 else 1))
      (fun rs => ∃ ms, rs = acc.reverse ++ ms ∧ ms.map (·.1.erase) = ts.map TypeExpr.erase ∧
        ∀ r ∈ ms, r.2 ≤ (argToks (ts.map TypeExpr.toks)).length) := by
  induction ts with
  | nil => exact absurd rfl hne
  | cons t ts ih =>
    intro ctx i f R acc hw hf
    obtain ⟨hTt, hpt⟩ := hT t (by simp)
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.typeElems]
    cases ts with
    | nil =>
      simp only [List.map_cons, List.map_nil, Print.argToks, List.intercalate_singleton] at hw hf ⊢
      cases trail
      · simp only [tupleTail, Bool.false_eq_true, ite_false, List.nil_append] at hw ⊢
        refine Runs.bind (TGoal.type_end hTt hpt ctx i f _ R hw (by decide) (by omega))
          fun r hr => ?_
        refine Runs.bind (Runs.acceptSym_true hw.drop.head) fun b hb => ?_
        subst hb
        exact Runs.pure ⟨[r], by simp, by simp [hr.1], by simpa using hr.2⟩
      · simp only [tupleTail, ite_true, List.singleton_append] at hw ⊢
        refine Runs.bind (TGoal.type_end hTt hpt ctx i f _ _ hw (by decide) (by omega))
          fun r hr => ?_
        have hw2 := hw.drop
        refine Runs.bind (Runs.acceptSym_false (by rw [hw2.head]; decide)) fun b hb => ?_
        subst hb
        simp only [Bool.false_eq_true, ite_false]
        refine Runs.peek_bind ?_
        simp only [isSym, hw2.head, beq_self_eq_true, ite_true]
        refine Runs.bump_bind ?_
        refine Runs.bind (Runs.acceptSym_true hw2.tail.head) fun b hb => ?_
        subst hb
        refine Runs.idx (by omega) (Runs.pure ⟨[r], by simp, by simp [hr.1], ?_⟩)
        simpa using hr.2
    | cons t2 ts =>
      have hrest : ∀ y ∈ t2 :: ts, TGoal y ∧ y.printable = true := fun y hy =>
        hT y (by simp [hy])
      simp only [List.map_cons] at hw hf ih ⊢
      rw [argToks_cons_cons] at hw hf ⊢
      simp only [List.length_append, List.length_cons] at hf ⊢
      rw [List.append_assoc] at hw
      refine Runs.bind (TGoal.type_end hTt hpt ctx i f _ _ hw (by decide) (by omega))
        fun r hr => ?_
      have hw2 := hw.drop
      refine Runs.bind (Runs.acceptSym_false (by rw [hw2.head]; decide)) fun b hb => ?_
      subst hb
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.peek_bind ?_
      simp only [isSym, hw2.head, beq_self_eq_true, ite_true]
      refine Runs.bump_bind ?_
      obtain ⟨k, ks, hks, hk⟩ := TypeExpr.toks_head t2
      have hw3 := hw2.tail
      have hk1 : (tokenAt ctx.input (i + t.toks.length + 1)).kind = k := by
        obtain ⟨r', hr'⟩ := argToks_head t2.toks (ts.map TypeExpr.toks)
        have := hw3; rw [hr', hks] at this; simp only [List.cons_append] at this
        exact this.head
      refine Runs.bind (Runs.acceptSym_false (by rw [hk1]; exact hk.1)) fun b hb => ?_
      subst hb
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.idx (by split <;> omega) (Runs.mono (ih (by simp) hrest ctx _ f R (r :: acc)
        hw3 (by omega)) ?_)
      rintro rs ⟨ms, rfl, hm, hh⟩
      refine ⟨r :: ms, by simp, by simp [hm, hr.1], ?_⟩
      intro r' hr'
      simp only [List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · have := hr.2; omega
      · have := hh r' hr'; omega

/-! ## Function types -/

/-! `typeSuffix` stops at a kind that starts no suffix of a type. -/
theorem Runs.typeSuffix_stop {ctx : Ctx} {i f : Nat} {start : Pos} {r : TypeExpr × Nat}
    (hs : typeSuffixStart (tokenAt ctx.input i).kind = false) :
    Runs (typeSuffix (f + 1) start r) ctx i i (· = r) := by
  simp only [typeSuffixStart, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hs
  obtain ⟨ty, h⟩ := r
  rw [Parse.typeSuffix]
  refine Runs.peek_bind ?_
  simp only [isSym, beq_iff_eq, hs.1, hs.2, ite_false]
  exact Runs.pure rfl

/-!
`m` runs to `j`. If `s a` stops at `j` with the result `a` and also runs to `l` with `Q`, then
`l` is `j`, and `Q` holds for the result of `m`.
-/
theorem Runs.of_stop {α : Type} {m : P α} {s : α → P α} {ctx : Ctx} {i j l : Nat}
    {Q' Q : α → Prop} (hm : Runs m ctx i j Q')
    (hk : ∀ a, Q' a → Runs (s a) ctx j j (· = a) ∧ Runs (s a) ctx j l Q) :
    Runs m ctx i l Q := by
  intro h
  obtain ⟨a, ha, hq⟩ := hm h
  obtain ⟨h1, h2⟩ := hk a hq
  obtain ⟨b, hb, rfl⟩ := h1 h
  obtain ⟨c, hc, hQ⟩ := h2 h
  rw [hb] at hc
  simp only [Except.ok.injEq, Prod.mk.injEq, St.mk.injEq, and_true] at hc
  obtain ⟨rfl, rfl⟩ := hc
  exact ⟨b, ha, hQ⟩

/-! The index suffix `[xs]` of a type, then a continuation. -/
theorem Runs.typeSuffix_index {ctx : Ctx} {i f : Nat} {start : Pos} {ty : TypeExpr} {h : Nat}
    {xs : List Expr} (hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true) (hne : xs ≠ [])
    {R : List Kind}
    (hw : Win ctx.input i (.symbol "[" :: (argToks (xs.map (Expr.toks 0)) ++ .symbol "]" :: R)))
    (hf : 4 * (argToks (xs.map (Expr.toks 0))).length + 3 ≤ f) {l : Nat}
    {Q : TypeExpr × Nat → Prop}
    (hk : ∀ ns : List Node, ns.map (·.expr.erase) = xs.map Expr.erase →
      (∀ m ∈ ns, m.height ≤ (argToks (xs.map (Expr.toks 0))).length) →
      Runs (typeSuffix f start (.index start ty (ns.map (·.expr)),
        height (h :: ns.map (·.height)))) ctx
        (i + (argToks (xs.map (Expr.toks 0))).length + 2) l Q) :
    Runs (typeSuffix (f + 1) start (ty, h)) ctx i l Q := by
  rw [Parse.typeSuffix]
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_self_eq_true, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.args (Or.inr rfl) (allowEmpty := false) (top := false) hE
    (fun h => absurd h hne) ctx (i + 1) f R hw.tail hf (by simp)) fun ns hns => ?_
  exact Runs.start (by omega) (hk ns hns.1 hns.2)

/-! The call suffix `(xs)` of a type, then a continuation. -/
theorem Runs.typeSuffix_call {ctx : Ctx} {i f : Nat} {start : Pos} {ty : TypeExpr} {h : Nat}
    {xs : List Expr} (hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true) {R : List Kind}
    (hw : Win ctx.input i (.symbol "(" :: (argToks (xs.map (Expr.toks 0)) ++ .symbol ")" :: R)))
    (hf : 4 * (argToks (xs.map (Expr.toks 0))).length + 3 ≤ f) {l : Nat}
    {Q : TypeExpr × Nat → Prop}
    (hk : ∀ ns : List Node, ns.map (·.expr.erase) = xs.map Expr.erase →
      (∀ m ∈ ns, m.height ≤ (argToks (xs.map (Expr.toks 0))).length) →
      Runs (typeSuffix f start (.call start ty (ns.map (·.expr)),
        height (h :: ns.map (·.height)))) ctx
        (i + (argToks (xs.map (Expr.toks 0))).length + 2) l Q) :
    Runs (typeSuffix (f + 1) start (ty, h)) ctx i l Q := by
  rw [Parse.typeSuffix]
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_iff_eq, Kind.symbol.injEq]
  simp only [show ("(" : String) ≠ "[" by decide, ite_false, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.args (Or.inl rfl) (allowEmpty := true) (top := false) hE
    (fun _ => rfl) ctx (i + 1) f R hw.tail hf (by simp)) fun ns hns => ?_
  exact Runs.start (by omega) (hk ns hns.1 hns.2)

theorem FnParam.toks_mk (m : Bool) (t : TypeExpr) :
    (FnParam.mk m t).toks = (if m then [.keyword "mut"] else []) ++ t.toks := by
  rw [FnParam.toks]

/-! The `mut` mark of a parameter of a function type. -/
theorem Runs.mutMark (m : Bool) {ctx : Ctx} {i : Nat} {t : TypeExpr} {R : List Kind}
    (hw : Win ctx.input i ((FnParam.mk m t).toks ++ R)) :
    Runs (acceptKw "mut") ctx i (i + (if m then 1 else 0)) (· = m) := by
  obtain ⟨k, ks, hks, hk⟩ := TypeExpr.toks_head_kind t
  rw [FnParam.toks_mk, hks] at hw
  cases m
  · simp only [Bool.false_eq_true, ite_false, List.nil_append, List.cons_append] at hw
    refine Runs.acceptKw_false (by
      rw [hw.head]; rcases hk with ⟨n, rfl⟩ | rfl | rfl | rfl | ⟨rfl, -⟩ <;> simp)
  · exact Runs.acceptKw_true hw.head

/-! The first kind of a parameter of a function type is no `)` and no `comptime`. -/
theorem FnParam.toks_head (m : Bool) (t : TypeExpr) : ∃ k ks, (FnParam.mk m t).toks = k :: ks ∧
    k ≠ .symbol ")" ∧ k ≠ .keyword "comptime" := by
  obtain ⟨k, ks, hks, hk⟩ := TypeExpr.toks_head_kind t
  rw [FnParam.toks_mk, hks]
  cases m
  · refine ⟨k, ks, ?_, ?_⟩
    · simp
    rcases hk with ⟨n, rfl⟩ | rfl | rfl | rfl | ⟨rfl, -⟩ <;> simp
  · exact ⟨.keyword "mut", k :: ks, by simp, by simp, by simp⟩

theorem FnParam.toks_length (m : Bool) (t : TypeExpr) :
    (FnParam.mk m t).toks.length = (if m then 1 else 0) + t.toks.length := by
  rw [FnParam.toks_mk]; cases m <;> simp; omega

theorem Win.fnParam {ctx : Ctx} {i : Nat} {m : Bool} {t : TypeExpr} {R : List Kind}
    (hw : Win ctx.input i ((FnParam.mk m t).toks ++ R)) :
    Win ctx.input (i + (if m then 1 else 0)) (t.toks ++ R) := by
  rw [FnParam.toks_mk, List.append_assoc] at hw
  have e : (if m then [Kind.keyword "mut"] else []).length = if m then 1 else 0 := by
    cases m <;> rfl
  have := hw.drop
  rw [e] at this
  exact this

/-! The parameters of a function type, up to their `)`. -/
theorem Runs.fnParams (ps : List FnParam)
    (hT : ∀ m t, FnParam.mk m t ∈ ps → TGoal t ∧ t.printable = true) :
    ∀ (ctx : Ctx) (i f : Nat) (R : List Kind) (acc : List (FnParam × Nat)),
    Win ctx.input i (argToks (ps.map FnParam.toks) ++ .symbol ")" :: R) →
    4 * (argToks (ps.map FnParam.toks)).length + 2 ≤ f →
    Runs (fnParams f acc) ctx i (i + (argToks (ps.map FnParam.toks)).length + 1)
      (fun rs => ∃ ms, rs = acc.reverse ++ ms ∧ ms.map (·.1.erase) = ps.map FnParam.erase ∧
        ∀ r ∈ ms, r.2 ≤ (argToks (ps.map FnParam.toks)).length) := by
  induction ps with
  | nil =>
    intro ctx i f R acc hw hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.map_nil, Print.argToks, List.intercalate_nil, List.nil_append,
      List.length_nil] at hw hf ⊢
    rw [Parse.fnParams]
    refine Runs.bind (Runs.acceptSym_true hw.head) fun b hb => ?_
    subst hb
    exact Runs.pure ⟨[], by simp, by simp, by simp⟩
  | cons q ps ih =>
    intro ctx i f R acc hw hf
    obtain ⟨m, t⟩ := q
    obtain ⟨hTt, hpt⟩ := hT m t (by simp)
    specialize ih fun m' t' h => hT m' t' (by simp [h])
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨k0, ks0, hks0, hk0, hc0⟩ := FnParam.toks_head m t
    rw [Parse.fnParams]
    have hk1 : (tokenAt ctx.input i).kind = k0 := by
      obtain ⟨r', hr'⟩ := argToks_head (FnParam.mk m t).toks (ps.map FnParam.toks)
      have := hw; simp only [List.map_cons] at this; rw [hr', hks0] at this
      simp only [List.cons_append] at this
      exact this.head
    refine Runs.bind (Runs.acceptSym_false (by rw [hk1]; exact hk0)) fun b hb => ?_
    subst hb
    simp only [Bool.false_eq_true, ite_false]
    cases ps with
    | nil =>
      simp only [List.map_cons, List.map_nil, argToks_single] at hw hf ⊢
      rw [FnParam.toks_length] at hf ⊢
      refine Runs.peek_bind ?_
      simp only [isKw, hk1, beq_iff_eq, hc0, ite_false]
      refine Runs.bind (Runs.mutMark m hw) fun b hb => ?_
      subst b
      refine Runs.bind (TGoal.type_end hTt hpt ctx _ f _ _ hw.fnParam (by decide) (by omega)) ?_
      rintro ⟨ty, h⟩ ⟨hty, hh⟩
      have hw2 := hw.fnParam.drop
      refine Runs.bind (Runs.acceptSym_true hw2.head) fun b hb => ?_
      subst hb
      refine Runs.idx (by omega) (Runs.pure ⟨[(.mk m ty, h)], by simp, ?_, ?_⟩)
      · simp [FnParam.erase, hty]
      · simp only [List.mem_singleton, forall_eq]; omega
    | cons q2 ps =>
      simp only [List.map_cons] at hw hf ih ⊢
      rw [argToks_cons_cons] at hw hf ⊢
      simp only [List.length_append, List.length_cons] at hf ⊢
      rw [List.append_assoc] at hw
      rw [FnParam.toks_length] at hf ⊢
      refine Runs.peek_bind ?_
      simp only [isKw, hk1, beq_iff_eq, hc0, ite_false]
      refine Runs.bind (Runs.mutMark m hw) fun b hb => ?_
      subst b
      refine Runs.bind (TGoal.type_end hTt hpt ctx _ f _ _ hw.fnParam (by decide) (by omega)) ?_
      rintro ⟨ty, h⟩ ⟨hty, hh⟩
      have hw2 := hw.fnParam.drop
      refine Runs.bind (Runs.acceptSym_false (by rw [hw2.head]; decide)) fun b hb => ?_
      subst hb
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.peek_bind ?_
      simp only [isSym, hw2.head, beq_self_eq_true, ite_true]
      refine Runs.bump_bind ?_
      refine Runs.idx (by omega) (Runs.mono (ih ctx _ f R ((.mk m ty, h) :: acc)
        hw2.tail (by omega)) ?_)
      rintro rs ⟨ms, rfl, hm, hh'⟩
      refine ⟨(.mk m ty, h) :: ms, by simp, by simp [hm, FnParam.erase, hty], ?_⟩
      intro r' hr'
      simp only [List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · simp only; omega
      · have := hh' r' hr'; omega

/-! `fn (params) ->`: the head of a function type. -/
theorem Runs.fnHead (ps : List FnParam)
    (hT : ∀ m t, FnParam.mk m t ∈ ps → TGoal t ∧ t.printable = true) (ctx : Ctx) (i f : Nat)
    (R : List Kind)
    (hw : Win ctx.input i (.keyword "fn" :: .symbol "(" :: (argToks (ps.map FnParam.toks) ++
      .symbol ")" :: .symbol "->" :: R)))
    (hf : 4 * (argToks (ps.map FnParam.toks)).length + 3 ≤ f) :
    Runs (fnHead f) ctx i (i + (argToks (ps.map FnParam.toks)).length + 4)
      (fun rs => rs.map (·.1.erase) = ps.map FnParam.erase ∧
        ∀ r ∈ rs, r.2 ≤ (argToks (ps.map FnParam.toks)).length) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.fnHead]
  refine Runs.kw_bind hw.head (Runs.sym_bind hw.tail.head ?_)
  refine Runs.bind (Runs.fnParams ps hT ctx _ f _ [] hw.tail.tail (by omega)) ?_
  rintro rs ⟨ms, rfl, hm, hh⟩
  have hw2 := hw.tail.tail.drop
  refine Runs.sym_bind hw2.tail.head (Runs.idx (by omega) (Runs.pure ⟨by simpa using hm, ?_⟩))
  simpa using hh

/-! The kinds of a function type. -/
theorem TypeExpr.toks_fn (p : Pos) (ps : List FnParam) (r : TypeExpr) :
    (TypeExpr.fn p ps r).toks = .keyword "fn" :: .symbol "(" ::
      (argToks (ps.map FnParam.toks) ++ .symbol ")" :: .symbol "->" :: r.toks) := by
  simp [TypeExpr.toks]

/-! A parameter type of a function type has fewer kinds than its parameters. -/
theorem FnParam.toks_mem {ps : List FnParam} {m : Bool} {t : TypeExpr}
    (h : FnParam.mk m t ∈ ps) : t.toks.length ≤ (argToks (ps.map FnParam.toks)).length := by
  have := argToks_length_le (List.mem_map_of_mem (f := FnParam.toks) h)
  rw [FnParam.toks_length] at this
  omega

theorem FnParam.printable_mem {ps : List FnParam} {m : Bool} {t : TypeExpr}
    (hp : FnParam.printableAll ps = true) (h : FnParam.mk m t ∈ ps) : t.printable = true := by
  rw [FnParam.printableAll_eq, List.all_eq_true] at hp
  simpa [FnParam.printable] using hp _ h

/-! `fnTypes` reads a function type back, after the function types `acc`. -/
def CGoal (ty : TypeExpr) : Prop :=
  ¬ NotFn ty → ty.printable = true → ∀ (ctx : Ctx) (i f : Nat) (u : Kind) (R : List Kind)
    (acc : List (Pos × List (FnParam × Nat))),
    Win ctx.input i (ty.toks ++ u :: R) →
    TAfter u → 4 * ty.toks.length ≤ f + 3 →
    Runs (fnTypes f acc) ctx i (i + ty.toks.length) (fun r => ∃ x : TypeExpr × Nat,
      r = fnFold acc x ∧ x.1.erase = ty.erase ∧ x.2 ≤ ty.toks.length)

/-! `fnTypes` reads each type back, after the function types `acc`. -/
theorem Runs.fnTypes_any {ty : TypeExpr} (hT : TGoal ty) (hC : CGoal ty)
    (hp : ty.printable = true) (ctx : Ctx) (i f : Nat) (u : Kind) (R : List Kind)
    (acc : List (Pos × List (FnParam × Nat))) (hw : Win ctx.input i (ty.toks ++ u :: R))
    (hu : TAfter u)
    (hf : 4 * ty.toks.length ≤ f + 1) :
    Runs (fnTypes f acc) ctx i (i + ty.toks.length) (fun r => ∃ x : TypeExpr × Nat,
      r = fnFold acc x ∧ x.1.erase = ty.erase ∧ x.2 ≤ ty.toks.length) := by
  by_cases hfn : NotFn ty
  · obtain ⟨k, ks, hks, hk⟩ := TypeExpr.toks_head_kind ty
    have h1 : 1 ≤ ty.toks.length := by rw [hks]; simp
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.fnTypes]
    refine Runs.peek_bind ?_
    have hk0 : isKw "fn" (tokenAt ctx.input i) = false := by
      have := hw; rw [hks] at this
      rcases hk with ⟨n, rfl⟩ | rfl | rfl | rfl | ⟨-, hk⟩
      · simp [isKw, this.head]
      · simp [isKw, this.head]
      · simp [isKw, this.head]
      · simp [isKw, this.head]
      · exact absurd hfn hk
    simp only [hk0, Bool.false_eq_true, ite_false]
    refine Runs.bind (TGoal.type_end hT hp ctx i f u R hw hu (by omega)) fun r hr => ?_
    exact Runs.pure ⟨r, rfl, hr⟩
  · exact hC hfn hp ctx i f u R acc hw hu (by omega)

/-!
`typeExpr` reads a type back to it, if `expr` reads each expression with fewer kinds than the
bound `B`. An array type in an expression needs this form: its element is a type.
-/
theorem Runs.type_of (B : Nat) (hE : ∀ x, (x.toks 0).length < B → EGoal x) (ty : TypeExpr) :
    ty.toks.length ≤ B → TGoal ty ∧ CGoal ty := by
  have nf : ∀ ty, NotFn ty → CGoal ty := fun _ h h' => absurd h h'
  induction ty using TypeExpr.ind with
  | case6 p ps r ihps ihr =>
    intro hB
    have hlen : (TypeExpr.fn p ps r).toks.length =
        (argToks (ps.map FnParam.toks)).length + r.toks.length + 4 := by
      rw [TypeExpr.toks_fn]; simp; omega
    have hT : ∀ m t, FnParam.mk m t ∈ ps → TGoal t := fun m t h =>
      (ihps m t h (by have := FnParam.toks_mem h; omega)).1
    have hTr := ihr (by omega)
    have hC : CGoal (TypeExpr.fn p ps r) := by
      intro _ hp ctx i f u R acc hw hu hf
      simp only [TypeExpr.printable, Bool.and_eq_true] at hp
      rw [hlen] at hf ⊢
      rw [TypeExpr.toks_fn] at hw
      simp only [List.cons_append, List.append_assoc] at hw
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [Parse.fnTypes]
      refine Runs.peek_bind ?_
      simp only [isKw, hw.head, beq_self_eq_true, ite_true]
      refine Runs.bind (Runs.fnHead ps (fun m t h => ⟨hT m t h, FnParam.printable_mem hp.1 h⟩)
        ctx i f _ hw (by omega)) fun rs hrs => ?_
      have hw2 : Win ctx.input (i + (argToks (ps.map FnParam.toks)).length + 4)
          (r.toks ++ u :: R) := by
        have := hw.tail.tail.drop.tail.tail
        have e : i + 1 + 1 + (argToks (ps.map FnParam.toks)).length + 1 + 1 =
            i + (argToks (ps.map FnParam.toks)).length + 4 := by omega
        rw [e] at this
        exact this
      refine Runs.idx (by omega) (Runs.mono (Runs.fnTypes_any hTr.1 hTr.2 hp.2 ctx _ f u R
        (((tokenAt ctx.input i).pos, rs) :: acc) hw2 hu (by omega)) ?_)
      rintro res ⟨x, rfl, hx1, hx2⟩
      refine ⟨(.fn (tokenAt ctx.input i).pos (rs.map (·.1)) x.1, height (x.2 :: rs.map (·.2))),
        rfl, ?_, ?_⟩
      · simp only [TypeExpr.erase, hx1, List.map_map, Function.comp_def]
        rw [← hrs.1]
      · refine Nat.le_trans (height_le (B := (argToks (ps.map FnParam.toks)).length +
          r.toks.length) ?_) (by omega)
        intro y hy
        simp only [List.mem_cons, List.mem_map] at hy
        rcases hy with rfl | ⟨m', hm', rfl⟩
        · omega
        · have := hrs.2 m' hm'; omega
    refine ⟨?_, hC⟩
    intro hp ctx i f u R hw hu hfe hf l Q hk
    have hu' : u ≠ .symbol "[" ∧ u ≠ .symbol "(" := by
      rcases hfe with h | h
      · exact absurd rfl (h p ps r)
      · exact h
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by rw [hlen] at hf; omega⟩
    rw [Parse.typeExpr]
    refine Runs.peek_bind ?_
    have hk0 : (tokenAt ctx.input i).kind = .keyword "fn" := by
      have := hw; rw [TypeExpr.toks_fn] at this; exact this.head
    simp only [hk0]
    refine Runs.of_stop (s := fun a => typeSuffix (f + 1) (tokenAt ctx.input i).pos a)
      (hC (fun h => h p ps r rfl) hp ctx i f u R [] hw (TAfter.of_ne hu'.1 hu'.2 hu) (by omega)) ?_
    rintro a ⟨x, hax, hx1, hx2⟩
    simp only [fnFold, List.foldl_nil] at hax
    subst hax
    have hw2 := hw.drop
    exact ⟨Runs.typeSuffix_stop (by rw [hw2.head]; exact (TAfter.of_ne hu'.1 hu'.2 hu).1),
      hk a.1 a.2 (f + 1) hx1 hx2 (by omega)⟩
  | case7 p a =>
    intro hB
    refine ⟨fun hp ctx i f u R hw hu _ hf l Q hk => ?_, nf _ fun _ _ _ h => by cases h⟩
    simp only [TypeExpr.printable, Bool.and_eq_true, BuiltinArgs.printable_eq,
      List.all_eq_true] at hp
    obtain ⟨hok, hpxs⟩ := hp
    simp only [TypeExpr.toks, BuiltinArgs.toks_eq, List.length_append, List.length_cons,
      List.length_nil] at hw hf hk hB
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    have hE : ∀ x ∈ a.list, EGoal x ∧ x.printable = true := fun x hx =>
      ⟨hE x (by have := argToks_mem hx; omega), hpxs x hx⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.typeExpr]
    refine Runs.peek_bind ?_
    simp only [hw.head]
    refine Runs.bind (Runs.builtinOf hw (Runs.args (Or.inl rfl) (allowEmpty := true)
      (top := false) hE (fun _ => rfl) ctx (i + 1 + 1 + 1) f (u :: R) hw.tail.tail.tail
      (by omega) (by simp)) (fun ns hns => by rw [List.map_map]; exact hns.1) hok)
      fun r hr => ?_
    obtain ⟨a', ns⟩ := r
    simp only at hr
    obtain ⟨ha, hns⟩ := hr
    refine Runs.start (by omega) (hk _ _ f ?_ ?_ (by omega))
    · simp only [TypeExpr.erase, ha]
    · refine Nat.le_trans (height_le (B := (argToks (a.list.map (Expr.toks 0))).length) ?_)
        (by omega)
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      exact hns.2 m hm
  | case3 p =>
    intro _
    refine ⟨fun _ ctx i f u R hw hu _ hf l Q hk => ?_, nf _ fun _ _ _ h => by cases h⟩
    simp only [TypeExpr.toks, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append] at hw hf hk
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.typeExpr]
    refine Runs.peek_bind ?_
    simp only [hw.head]
    refine Runs.bind (Runs.tupleAhead_true (Or.inl hw.tail.head)) fun b hb => ?_
    subst hb
    simp only [ite_true]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.acceptSym_true hw.tail.head) fun b hb => ?_
    subst hb
    simp only [ite_true]
    exact Runs.idx (by omega) (hk _ 1 f (by simp [TypeExpr.erase]) (by omega) (by omega))
  | case4 p ts ih =>
    intro hB
    refine ⟨fun hp ctx i f u R hw hu _ hf l Q hk => ?_, nf _ fun _ _ _ h => by cases h⟩
    simp only [TypeExpr.printable, Bool.and_eq_true, TypeExpr.printableAll_eq,
      List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hp
    obtain ⟨hne, hpts⟩ := hp
    have hlt : (argToks (ts.map TypeExpr.toks)).length < (TypeExpr.tuple p ts).toks.length := by
      simp only [TypeExpr.toks]; split <;> simp <;> omega
    have hT : ∀ t ∈ ts, TGoal t ∧ t.printable = true := fun t ht =>
      ⟨(ih t ht (by
        have := argToks_length_le (List.mem_map_of_mem (f := TypeExpr.toks) ht); omega)).1,
        hpts t ht⟩
    have htoks : (TypeExpr.tuple p ts).toks =
        .symbol "(" :: (argToks (ts.map TypeExpr.toks) ++ tupleTail (ts.length == 1) []) := by
      simp only [TypeExpr.toks, tupleTail]
      split <;> simp_all
    have hlen : (TypeExpr.tuple p ts).toks.length =
        (argToks (ts.map TypeExpr.toks)).length + (if ts.length == 1 then 2 else 1) + 1 := by
      rw [htoks]; simp only [tupleTail]; split <;> simp
    have hw' : Win ctx.input i (.symbol "(" :: (argToks (ts.map TypeExpr.toks) ++
        tupleTail (ts.length == 1) (u :: R))) := by
      rw [htoks] at hw; simpa [tupleTail] using hw
    rw [hlen] at hf hk
    obtain ⟨t, ts', rfl⟩ : ∃ t ts', ts = t :: ts' := List.exists_cons_of_ne_nil hne
    obtain ⟨k, ks, hks, hkc⟩ := TypeExpr.toks_head t
    have hta : ctx.input.comma.getD i false = true := by
      have e : ∃ b, Kind.symbol "(" :: (argToks ((t :: ts').map TypeExpr.toks) ++
          tupleTail ((t :: ts').length == 1) (u :: R)) =
          [] ++ .symbol "(" :: (t.toks ++ .symbol "," :: b) := by
        cases ts' with
        | nil => exact ⟨.symbol ")" :: u :: R, by simp [Print.argToks, tupleTail]⟩
        | cons t2 ts' =>
          exact ⟨argToks ((t2 :: ts').map TypeExpr.toks) ++ tupleTail false (u :: R),
            by simp [argToks_cons_cons, tupleTail]⟩
      obtain ⟨b, e⟩ := e
      simpa using hw'.tuple _ _ _ e (TypeExpr.trans .none t).bal
    have hk1 : (tokenAt ctx.input (i + 1)).kind = k := by
      obtain ⟨r', hr'⟩ := argToks_head t.toks (ts'.map TypeExpr.toks)
      have := hw'.tail; simp only [List.map_cons] at this; rw [hr', hks] at this
      simp only [List.cons_append] at this
      exact this.head
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by split at hf <;> omega⟩
    rw [Parse.typeExpr]
    refine Runs.peek_bind ?_
    simp only [hw'.head]
    refine Runs.bind (Runs.tupleAhead_true (Or.inr hta)) fun b hb => ?_
    subst hb
    simp only [ite_true]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.acceptSym_false (by rw [hk1]; exact hkc.1)) fun b hb => ?_
    subst hb
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.typeElems _ _ hne hT ctx (i + 1) f (u :: R) [] hw'.tail
      (by split at hf <;> omega)) fun rs hrs => ?_
    obtain ⟨ms, rfl, hm, hh⟩ := hrs
    refine Runs.start ?_ (hk _ _ f ?_ ?_ ?_)
    · split <;> omega
    · simp only [TypeExpr.erase, List.map_map, Function.comp_def]
      rw [← hm]
    · refine Nat.le_trans (height_le (B := (argToks ((t :: ts').map TypeExpr.toks)).length)
        ?_) (by omega)
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨m, hm', rfl⟩ := hx
      exact hh m hm'
    · split <;> omega
  | case5 p t n iht =>
    intro hB
    refine ⟨fun hp ctx i f u R hw hu _ hf l Q hk => ?_, nf _ fun _ _ _ h => by cases h⟩
    simp only [TypeExpr.printable, Bool.and_eq_true] at hp
    simp only [TypeExpr.toks, List.length_cons, List.length_append, List.length_nil,
      List.cons_append, List.append_assoc, List.nil_append] at hw hf hk hB
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.typeExpr]
    refine Runs.peek_bind ?_
    simp only [hw.head]
    refine Runs.bump_bind ?_
    refine Runs.bind (TGoal.type_end (iht (by omega)).1 hp.1 ctx (i + 1) f _ _ hw.tail (by decide)
      (by omega))
      ?_
    rintro ⟨ty', h⟩ ⟨hty, hh⟩
    have hw2 := hw.tail.drop
    refine Runs.sym_bind hw2.head ?_
    refine Runs.bind (hE n (by omega) hp.2 ctx _ _ (u :: R) f hw2.tail
      (After.close (Or.inr rfl)) (by omega)) fun m hm => ?_
    have hw3 := hw2.tail.drop
    refine Runs.sym_bind hw3.head ?_
    refine Runs.start (by omega) (hk _ _ f ?_ ?_ (by omega))
    · simp [TypeExpr.erase, hty, hm.1]
    · refine Nat.le_trans (height_le (B := t.toks.length + (n.toks 0).length) ?_) (by omega)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · omega
      · have := hm.2; omega
  | case1 p n =>
    intro _
    refine ⟨fun _ ctx i f u R hw hu _ hf l Q hk => ?_, nf _ fun _ _ _ h => by cases h⟩
    simp only [TypeExpr.toks, List.length_singleton, List.singleton_append] at hw hf hk
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.typeExpr]
    refine Runs.peek_bind ?_
    simp only [hw.head]
    refine Runs.bump_bind (Runs.peek_bind ?_)
    have hu' : (tokenAt ctx.input (i + 1)).kind ≠ .symbol "::" := by rw [hw.tail.head]; exact hu
    simp only [isSym, beq_iff_eq, hu', ite_false]
    exact hk _ 1 f (by simp [TypeExpr.erase]) (Nat.le_refl _) (by omega)
  | case8 p h q n =>
    intro _
    refine ⟨fun _ ctx i f u R hw hu _ hf l Q hk => ?_, nf _ fun _ _ _ h => by cases h⟩
    cases h with
    | none =>
      simp only [TypeExpr.toks, Print.headToks, List.nil_append, List.length_cons,
        List.length_nil, List.cons_append] at hw hf hk
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [Parse.typeExpr]
      refine Runs.peek_bind ?_
      simp only [hw.head]
      refine Runs.bump_bind (Runs.peek_bind ?_)
      simp only [isSym, hw.tail.head, beq_self_eq_true, ite_true]
      refine Runs.bump_bind ?_
      refine Runs.bind (Runs.pathRest_two hw.tail.tail hu) fun r hr => ?_
      obtain ⟨h', q', n'⟩ := r
      dsimp only at hr
      obtain ⟨rfl, rfl, hn⟩ := hr
      exact Runs.idx (by omega) (hk _ 1 f (by simp [TypeExpr.erase, Ident.erase, hn])
        (by omega) (by omega))
    | some a =>
      simp only [TypeExpr.toks, Print.headToks, List.length_cons, List.length_nil,
        List.cons_append, List.nil_append] at hw hf hk
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [Parse.typeExpr]
      refine Runs.peek_bind ?_
      simp only [hw.head]
      refine Runs.bump_bind (Runs.peek_bind ?_)
      simp only [isSym, hw.tail.head, beq_self_eq_true, ite_true]
      refine Runs.bump_bind ?_
      refine Runs.bind (Runs.pathRest_three hw.tail.tail hu) fun r hr => ?_
      obtain ⟨h', q', n'⟩ := r
      dsimp only at hr
      obtain ⟨rfl, hq, hn⟩ := hr
      exact Runs.idx (by omega) (hk _ 1 f (by simp [TypeExpr.erase, Ident.erase, hq, hn])
        (by omega) (by omega))
  | case2 p b xs ihb =>
    intro hB
    refine ⟨fun hp ctx i f u R hw hu _ hf l Q hk => ?_, nf _ fun _ _ _ h => by cases h⟩
    simp only [TypeExpr.printable, Bool.and_eq_true, Expr.printableAll_eq, List.all_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at hp
    obtain ⟨⟨hpb, hne⟩, hpxs⟩ := hp
    by_cases hb : NotFn b
    · simp only [TypeExpr.toks_index hb, List.length_append, List.length_cons, List.length_nil]
        at hw hf hk hB
      simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
      have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx =>
        ⟨hE x (by have := argToks_mem hx; omega), hpxs x hx⟩
      refine (ihb (by omega)).1 hpb ctx i f (.symbol "[") _ hw (by decide) (Or.inl hb) (by omega)
        l Q ?_
      intro ty' h f' hty hh hf'
      obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
      refine Runs.typeSuffix_index hE hne hw.drop (by omega) fun ns hns hh' => ?_
      refine Runs.start (by omega) (hk _ _ f'' ?_ ?_ (by omega))
      · simp only [TypeExpr.erase, hty, List.map_map, Function.comp_def]
        rw [← hns]
      · refine Nat.le_trans (height_le (B := b.toks.length +
          (argToks (List.map (Expr.toks 0) xs)).length + 1) ?_) (by omega)
        intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨m', hm', rfl⟩
        · omega
        · have := hh' m' hm'; omega
    · obtain ⟨q, ps, r, rfl⟩ : ∃ q ps r, b = .fn q ps r := by
        simpa [NotFn] using hb
      have hlb : 1 ≤ (TypeExpr.fn q ps r).toks.length := by rw [TypeExpr.toks_fn]; simp
      rw [TypeExpr.toks_index_fn] at hw hf hk hB
      simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hB
      simp only [List.cons_append, List.append_assoc] at hw
      have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx =>
        ⟨hE x (by have := argToks_mem hx; omega), hpxs x hx⟩
      have hc : ctx.input.comma.getD i false = false := by
        simpa using hw.comma [] (TypeExpr.fn q ps r).toks
          (.symbol "[" :: (argToks (xs.map (Expr.toks 0)) ++ .symbol "]" :: u :: R)) (by simp)
          (TypeExpr.trans .comma _).seg
      have hk1 : (tokenAt ctx.input (i + 1)).kind = .keyword "fn" := by
        have := hw.tail; rw [TypeExpr.toks_fn] at this; exact this.head
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [Parse.typeExpr]
      refine Runs.peek_bind ?_
      simp only [hw.head]
      refine Runs.bind (Runs.tupleAhead (by rw [hk1]; decide) hc) fun c hc => ?_
      subst hc
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.bump_bind ?_
      refine Runs.bind (TGoal.type_end (ihb (by omega)).1 hpb ctx (i + 1) f _ _ hw.tail
        (by decide) (by omega)) ?_
      rintro ⟨ty', h⟩ ⟨hty, hh⟩
      have hw2 := hw.tail.drop
      refine Runs.sym_bind hw2.head ?_
      obtain ⟨g, rfl⟩ : ∃ g', f = g' + 1 := ⟨f - 1, by omega⟩
      refine Runs.typeSuffix_index hE hne hw2.tail (by omega) fun ns hns hh' => ?_
      refine Runs.start (by omega) (hk _ _ g ?_ ?_ (by omega))
      · rw [TypeExpr.erase, TypeExpr.erase, hty]
        simp only [List.map_map, Function.comp_def]
        rw [← hns]
      · refine Nat.le_trans (height_le (B := (TypeExpr.fn q ps r).toks.length +
          (argToks (List.map (Expr.toks 0) xs)).length + 3) ?_) (by omega)
        intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨m', hm', rfl⟩
        · omega
        · have := hh' m' hm'; omega
  | case9 p b xs ihb =>
    intro hB
    refine ⟨fun hp ctx i f u R hw hu _ hf l Q hk => ?_, nf _ fun _ _ _ h => by cases h⟩
    simp only [TypeExpr.printable, Bool.and_eq_true, Expr.printableAll_eq, List.all_eq_true]
      at hp
    obtain ⟨hpb, hpxs⟩ := hp
    by_cases hb : NotFn b
    · simp only [TypeExpr.toks_call hb, List.length_append, List.length_cons, List.length_nil]
        at hw hf hk hB
      simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
      have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx =>
        ⟨hE x (by have := argToks_mem hx; omega), hpxs x hx⟩
      refine (ihb (by omega)).1 hpb ctx i f (.symbol "(") _ hw (by decide) (Or.inl hb) (by omega)
        l Q ?_
      intro ty' h f' hty hh hf'
      obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
      refine Runs.typeSuffix_call hE hw.drop (by omega) fun ns hns hh' => ?_
      refine Runs.start (by omega) (hk _ _ f'' ?_ ?_ (by omega))
      · simp only [TypeExpr.erase, hty, List.map_map, Function.comp_def]
        rw [← hns]
      · refine Nat.le_trans (height_le (B := b.toks.length +
          (argToks (List.map (Expr.toks 0) xs)).length + 1) ?_) (by omega)
        intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨m', hm', rfl⟩
        · omega
        · have := hh' m' hm'; omega
    · obtain ⟨q, ps, r, rfl⟩ : ∃ q ps r, b = .fn q ps r := by
        simpa [NotFn] using hb
      have hlb : 1 ≤ (TypeExpr.fn q ps r).toks.length := by rw [TypeExpr.toks_fn]; simp
      rw [TypeExpr.toks_call_fn] at hw hf hk hB
      simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hB
      simp only [List.cons_append, List.append_assoc] at hw
      have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx =>
        ⟨hE x (by have := argToks_mem hx; omega), hpxs x hx⟩
      have hc : ctx.input.comma.getD i false = false := by
        simpa using hw.comma [] (TypeExpr.fn q ps r).toks
          (.symbol "(" :: (argToks (xs.map (Expr.toks 0)) ++ .symbol ")" :: u :: R)) (by simp)
          (TypeExpr.trans .comma _).seg
      have hk1 : (tokenAt ctx.input (i + 1)).kind = .keyword "fn" := by
        have := hw.tail; rw [TypeExpr.toks_fn] at this; exact this.head
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [Parse.typeExpr]
      refine Runs.peek_bind ?_
      simp only [hw.head]
      refine Runs.bind (Runs.tupleAhead (by rw [hk1]; decide) hc) fun c hc => ?_
      subst hc
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.bump_bind ?_
      refine Runs.bind (TGoal.type_end (ihb (by omega)).1 hpb ctx (i + 1) f _ _ hw.tail
        (by decide) (by omega)) ?_
      rintro ⟨ty', h⟩ ⟨hty, hh⟩
      have hw2 := hw.tail.drop
      refine Runs.sym_bind hw2.head ?_
      obtain ⟨g, rfl⟩ : ∃ g', f = g' + 1 := ⟨f - 1, by omega⟩
      refine Runs.typeSuffix_call hE hw2.tail (by omega) fun ns hns hh' => ?_
      refine Runs.start (by omega) (hk _ _ g ?_ ?_ (by omega))
      · rw [TypeExpr.erase, TypeExpr.erase, hty]
        simp only [List.map_map, Function.comp_def]
        rw [← hns]
      · refine Nat.le_trans (height_le (B := (TypeExpr.fn q ps r).toks.length +
          (argToks (List.map (Expr.toks 0) xs)).length + 3) ?_) (by omega)
        intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨m', hm', rfl⟩
        · omega
        · have := hh' m' hm'; omega

theorem Runs.arrayTypeAhead_true {ctx : Ctx} {i : Nat}
    (h : ctx.input.semi.getD i false = true) : Runs Parse.arrayTypeAhead ctx i i (· = true) := by
  intro hh
  refine ⟨true, ?_, rfl⟩
  show Except.ok (ctx.input.semi.getD i false, _) = _
  rw [h]

/-! The first kind of a type starts no comprehension (F90). -/
theorem Win.type_ct {inp : Input} {i : Nat} {t : TypeExpr} {R : List Kind}
    (hw : Win inp i (t.toks ++ R)) :
    ∀ w, w = "comptime" ∨ w = "for" → isKw w (tokenAt inp i) = false := by
  intro w hwk
  obtain ⟨k, ks, hks, hk⟩ := TypeExpr.toks_head_kind t
  rw [hks] at hw
  refine isKw_of_head (ks := ks ++ R) (by simpa using hw) ?_
  rintro rfl
  rcases hk with ⟨n, hn⟩ | hn | hn | hn | ⟨hn, -⟩ <;> rcases hwk with rfl | rfl <;> simp at hn

/-! An array type in an expression: a `;` in its brackets, the element type, `;`, the length. -/
theorem Runs.primary_arrayType {t : TypeExpr} {n : Expr} (hT : TGoal t) (hpt : t.printable = true)
    (hE : EGoal n) (hpn : n.printable = true) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (hw : Win ctx.input i (.symbol "[" :: (t.toks ++ .symbol ";" :: (n.toks 0 ++
      .symbol "]" :: R))))
    (hs : ctx.input.semi.getD i false = true)
    (hf : 4 * (t.toks.length + (n.toks 0).length) + 2 ≤ f) :
    Runs (primary (f + 1)) ctx i (i + (t.toks.length + (n.toks 0).length + 3)) (fun r =>
      r.2 = false ∧ r.1.expr.erase = .arrayType Pos.zero t.erase n.erase ∧
        r.1.height ≤ t.toks.length + (n.toks 0).length + 1) := by
  rw [Parse.primary]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.peekAt_bind ?_
  have hn := Win.type_ct (t := t) (R := .symbol ";" :: (n.toks 0 ++ .symbol "]" :: R)) hw.tail
  simp only [hn "comptime" (Or.inl rfl), hn "for" (Or.inr rfl), Bool.false_eq_true, ite_false]
  refine Runs.bind (Runs.arrayTypeAhead_true hs) fun b hb => ?_
  subst hb
  simp only [ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (TGoal.type_end hT hpt ctx (i + 1) f _ _ hw.tail (by decide) (by omega)) ?_
  rintro ⟨ty', h⟩ ⟨hty, hh⟩
  have hw2 := hw.tail.drop
  refine Runs.sym_bind hw2.head ?_
  refine Runs.bind (hE hpn ctx _ _ R f hw2.tail (After.close (Or.inr rfl)) (by omega))
    fun m hm => ?_
  refine Runs.sym_bind hw2.tail.drop.head (Runs.idx (by omega) (Runs.pure ⟨rfl, ?_, ?_⟩))
  · simp [Expr.erase, hty, hm.1]
  · refine Nat.le_trans (height_le (B := t.toks.length + (n.toks 0).length) ?_) (by omega)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · omega
    · have := hm.2; omega

theorem Runs.postfix_base {ctx : Ctx} {i f T l : Nat} {u : Expr} {pl : Bool}
    {Q : Node × Bool → Prop}
    (hpr : Runs (primary f) ctx i (i + T) (fun r => Res u T r.1 ∧ r.2 = pl))
    (hk : ∀ n f', Res u T n → f = f' →
      Runs (suffixes f' (tokenAt ctx.input i).pos n pl) ctx (i + T) l Q) :
    Runs (postfixExpr (f + 1)) ctx i l Q := by
  rw [Parse.postfixExpr]
  refine Runs.peek_bind ?_
  refine Runs.bind hpr ?_
  rintro ⟨n, pl'⟩ ⟨hres, rfl⟩
  exact hk n f hres rfl


/-! ## Record literals -/

/-! The kinds of the base `..b` of a record literal as one more part of its list (F85). -/
def baseToks : Option Expr → List (List Kind)
  | none => []
  | some b => [.symbol ".." :: b.toks 0]

/-!
The kinds inside the braces of a record literal: its entries and its base, with a `,` between two
(F85).
-/
def recordBody (fs : List RecordEntry) (b : Option Expr) : List Kind :=
  argToks (fs.map RecordEntry.toks ++ baseToks b)

theorem Expr.toks11_record (p : Pos) (h : Expr) (fs : List RecordEntry) (b : Option Expr) :
    (Expr.record p h fs b).toks 12 =
      h.toks 12 ++ .symbol "{" :: (recordBody fs b ++ [.symbol "}"]) := by
  cases b <;> simp [Expr.toks, Expr.level, postfixLevel, recordBody, baseToks]

theorem recordBody_nil : recordBody [] none = [] := by
  simp [recordBody, baseToks, Print.argToks]

theorem recordBody_base (x : Expr) : recordBody [] (some x) = .symbol ".." :: x.toks 0 := by
  simp [recordBody, baseToks, Print.argToks]

theorem recordBody_last (e : RecordEntry) : recordBody [e] none = e.toks := by
  simp [recordBody, baseToks, Print.argToks]

/-! An entry with a part after it: its kinds, a `,`, and the kinds of the rest. -/
theorem recordBody_cons (e : RecordEntry) (fs : List RecordEntry) (b : Option Expr)
    (h : fs ≠ [] ∨ b.isSome = true) :
    recordBody (e :: fs) b = e.toks ++ .symbol "," :: recordBody fs b := by
  obtain ⟨y, ys, hy⟩ : ∃ y ys, fs.map RecordEntry.toks ++ baseToks b = y :: ys := by
    cases fs with
    | cons g gs => exact ⟨g.toks, _, rfl⟩
    | nil =>
      cases b with
      | none => simp at h
      | some x => exact ⟨_, [], rfl⟩
  simp only [recordBody, List.map_cons, List.cons_append, hy]
  rw [argToks_cons_cons]

/-! The kinds of a record body with an entry first start with the kinds of the entry. -/
theorem recordBody_head (e : RecordEntry) (fs : List RecordEntry) (b : Option Expr) :
    ∃ ks, recordBody (e :: fs) b = e.toks ++ ks := by
  cases hy : fs.map RecordEntry.toks ++ baseToks b with
  | nil => exact ⟨[], by simp [recordBody, Print.argToks, hy]⟩
  | cons y ys =>
    refine ⟨.symbol "," :: argToks (y :: ys), ?_⟩
    simp only [recordBody, List.map_cons, List.cons_append, hy]
    rw [argToks_cons_cons]

theorem RecordEntry.toks_head (f : Ident) (v : Expr) :
    ∃ ks, (RecordEntry.mk f v).toks = .ident f.name :: ks := by
  rw [RecordEntry.toks]
  split
  · exact ⟨[], rfl⟩
  · exact ⟨_, rfl⟩

/-! A short entry holds the plain name of its field. -/
theorem Expr.erase_of_short {v : Expr} {f : String} (h : v.short f = true) :
    v.erase = .name Pos.zero f := by
  cases v <;> simp_all [Expr.short, Expr.erase]

theorem After.rbrace {c : Nat} : After c (.symbol "}") :=
  After.sym (fun op => by cases op <;> decide) (by decide)

/-!
`entryValue` reads the value of an entry of a record literal after its name. The value is `:`
and an expression, or nothing when it is the name of the field. The kind `t` after it is `,` or
`}`.
-/
theorem Runs.entryValue {ctx : Ctx} {i f : Nat} {fn : Ident} {v : Expr} {t : Kind}
    {R : List Kind} {p : Pos} (hEv : EGoal v) (hp : v.printable = true)
    (hw : Win ctx.input i ((RecordEntry.mk fn v).toks ++ t :: R))
    (ht : t = .symbol "," ∨ t = .symbol "}")
    (hf : 4 * (RecordEntry.mk fn v).toks.length + 2 ≤ f) :
    Runs (Parse.entryValue f p fn.name) ctx (i + 1) (i + (RecordEntry.mk fn v).toks.length)
      (fun n => n.expr.erase = v.erase ∧ n.height ≤ (RecordEntry.mk fn v).toks.length) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.entryValue]
  refine Runs.peek_bind ?_
  by_cases hs : v.short fn.name = true
  · have hT : (RecordEntry.mk fn v).toks = [.ident fn.name] := by simp [RecordEntry.toks, hs]
    rw [hT] at hw ⊢
    have h1 : (tokenAt ctx.input (i + 1)).kind = t := by simpa using hw.tail.head
    have hc : isSym ":" (tokenAt ctx.input (i + 1)) = false ∧
        (isSym "," (tokenAt ctx.input (i + 1)) || isSym "}" (tokenAt ctx.input (i + 1))) = true :=
      by rcases ht with rfl | rfl <;> simp [isSym, h1]
    simp only [hc.1, hc.2, Bool.false_eq_true, ite_false, ite_true]
    refine Runs.idx (by simp) (Runs.pure ⟨?_, by simp [leaf]⟩)
    simp [leaf, Expr.erase, Expr.erase_of_short hs]
  · have hT : (RecordEntry.mk fn v).toks = .ident fn.name :: .symbol ":" :: v.toks 0 := by
      simp [RecordEntry.toks, hs]
    rw [hT] at hw hf ⊢
    have h1 : (tokenAt ctx.input (i + 1)).kind = .symbol ":" := by simpa using hw.tail.head
    simp only [isSym, h1, beq_self_eq_true, ite_true]
    refine Runs.bump_bind ?_
    have hw2 : Win ctx.input (i + 1 + 1) (v.toks 0 ++ t :: R) := by simpa using hw.tail.tail
    have hat : After 0 t := by
      rcases ht with rfl | rfl
      · exact After.comma
      · exact After.rbrace
    simp only [List.length_cons] at hf ⊢
    refine Runs.mono (Runs.idx (by omega) (hEv hp ctx (i + 1 + 1) t R f hw2 hat (by omega))) ?_
    intro n hn
    exact ⟨hn.1, by have := hn.2; omega⟩

/-! `entries` reads the base `..x` of a record literal and its `}`. -/
theorem Runs.entries_base {ctx : Ctx} {i f : Nat} {x : Expr} {R : List Kind}
    {acc : List (RecordEntry × Nat)} (hEv : EGoal x) (hp : x.printable = true)
    (hw : Win ctx.input i (recordBody [] (some x) ++ .symbol "}" :: R))
    (hf : 4 * (recordBody [] (some x)).length + 3 ≤ f) :
    Runs (Parse.entries f acc) ctx i (i + (recordBody [] (some x)).length + 1)
      (fun r => r.1 = acc.reverse ∧ ∃ n, r.2 = some n ∧ Res x (x.toks 0).length n) := by
  rw [recordBody_base] at hw hf ⊢
  simp only [List.cons_append, List.length_cons] at hw hf ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.entries]
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_iff_eq, Kind.symbol.injEq,
    show (".." : String) ≠ "}" by decide, ite_false, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (hEv hp ctx (i + 1) (.symbol "}") R f hw.tail After.rbrace (by omega))
    fun n hn => ?_
  refine Runs.sym_bind hw.tail.drop.head ?_
  exact Runs.idx (by omega) (Runs.pure ⟨rfl, n, rfl, hn⟩)

/-! `entries` reads the entries `fs` and the base `b` of a record literal up to its `}`. -/
theorem Runs.entries : ∀ (fs : List RecordEntry) (b : Option Expr),
    (∀ f v, RecordEntry.mk f v ∈ fs → EGoal v ∧ (RecordEntry.mk f v).printable = true) →
    (∀ x, b = some x → EGoal x ∧ x.printable = true) →
    ∀ (ctx : Ctx) (i f B : Nat) (R : List Kind) (acc : List (RecordEntry × Nat)),
    Win ctx.input i (recordBody fs b ++ .symbol "}" :: R) →
    4 * (recordBody fs b).length + 3 ≤ f → (recordBody fs b).length ≤ B →
    (∀ x ∈ acc, x.2 ≤ B) →
    Runs (Parse.entries f acc) ctx i (i + (recordBody fs b).length + 1)
      (fun r => r.1.map (·.1.erase) = acc.reverse.map (·.1.erase) ++ fs.map RecordEntry.erase ∧
        (∀ x ∈ r.1, x.2 ≤ B) ∧ r.2.map (·.expr.erase) = b.map Expr.erase ∧
        ∀ n ∈ r.2, n.height ≤ B)
  | [], none, _, _, ctx, i, f, B, R, acc, hw, hf, _, hacc => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.entries]
    refine Runs.peek_bind ?_
    rw [recordBody_nil] at hw ⊢
    simp only [List.nil_append] at hw
    simp only [isSym, hw.head, beq_self_eq_true, ite_true]
    refine Runs.bump_bind (Runs.idx (by simp) (Runs.pure ?_))
    exact ⟨by simp, fun x hx => hacc x (by simpa using hx), rfl, by simp⟩
  | [], some x, _, hb, ctx, i, f, B, R, acc, hw, hf, hB', hacc => by
    obtain ⟨hEv, hp⟩ := hb x rfl
    refine Runs.mono (Runs.entries_base hEv hp hw hf) ?_
    rintro r ⟨h1, n, h2, h3⟩
    rw [recordBody_base] at hB'
    simp only [List.length_cons] at hB'
    refine ⟨by simp [h1], fun y hy => hacc y (by simpa [h1] using hy), by simp [h2, h3.1], ?_⟩
    intro m hm
    rw [h2] at hm
    cases hm
    have := h3.2
    omega
  | .mk fn v :: fs, b, hE, hb, ctx, i, f, B, R, acc, hw, hf, hB', hacc => by
    obtain ⟨hEv, hpe⟩ := hE fn v (by simp)
    simp only [RecordEntry.printable, Bool.and_eq_true] at hpe
    obtain ⟨ks, hks⟩ := RecordEntry.toks_head fn v
    have hk0 : (tokenAt ctx.input i).kind = .ident fn.name := by
      obtain ⟨rs, hrs⟩ := recordBody_head (.mk fn v) fs b
      rw [hrs, hks] at hw
      exact hw.head
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.entries]
    refine Runs.peek_bind ?_
    simp only [isSym, hk0, beq_iff_eq, reduceCtorEq, ite_false]
    refine Runs.bump_bind ?_
    rcases (show (fs = [] ∧ b = none) ∨ (fs ≠ [] ∨ b.isSome = true) by
      cases fs <;> cases b <;> simp) with ⟨rfl, rfl⟩ | hne
    · rw [recordBody_last] at hw hf hB' ⊢
      refine Runs.bind (Runs.entryValue hEv hpe.2 hw (Or.inr rfl) (by omega)) fun n hn => ?_
      have hc : (tokenAt ctx.input (i + (RecordEntry.mk fn v).toks.length)).kind =
          .symbol "}" := hw.drop.head
      refine Runs.bind (Runs.acceptSym_true hc) fun x hx => ?_
      subst hx
      simp only [ite_true]
      refine Runs.idx (by simp) (Runs.pure ⟨?_, ?_, rfl, by simp⟩)
      · simp [RecordEntry.erase, Ident.erase, hn.1]
      · intro x hx
        simp only [List.reverse_cons, List.mem_append, List.mem_reverse,
          List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hacc x hx
        · have := hn.2; simp only; omega
    · -- An entry with a part after it: its value, a `,`, and the rest.
      have ih := Runs.entries fs b (fun f' v' h => hE f' v' (by simp [h])) hb
      rw [recordBody_cons _ _ _ hne] at hw hf hB' ⊢
      simp only [List.append_assoc, List.cons_append, List.length_append,
        List.length_cons] at hw hf hB' ⊢
      refine Runs.bind (Runs.entryValue hEv hpe.2 hw (Or.inl rfl) (by omega)) fun n hn => ?_
      have hc : (tokenAt ctx.input (i + (RecordEntry.mk fn v).toks.length)).kind =
          .symbol "," := hw.drop.head
      refine Runs.bind (Runs.acceptSym_false (by rw [hc]; decide)) fun x hx => ?_
      subst hx
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.peek_bind ?_
      simp only [hc, ite_true]
      refine Runs.bump_bind ?_
      refine Runs.idx (by omega) (Runs.mono (ih ctx _ f B R
        ((.mk ⟨(tokenAt ctx.input i).pos, fn.name⟩ n.expr, n.height) :: acc) hw.drop.tail
        (by omega) (by omega) ?_) ?_)
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · have := hn.2; simp only; omega
        · exact hacc x hx
      · rintro r ⟨h1, h2, h3, h4⟩
        refine ⟨?_, h2, h3, h4⟩
        rw [h1]
        simp [RecordEntry.erase, Ident.erase, hn.1]

/-!
A record literal suffix (F85): `{`, the entries, the base, and `}`. The suffix needs a context
with record literals and a head before it.
-/
theorem Runs.suffixes_record {ctx : Ctx} {i f : Nat} {start : Pos} {n : Node} {pl : Bool}
    {fs : List RecordEntry} {b : Option Expr} (hr : ctx.records = true)
    (hh : n.expr.isHead = true)
    (hE : ∀ f v, RecordEntry.mk f v ∈ fs → EGoal v ∧ (RecordEntry.mk f v).printable = true)
    (hB : ∀ x, b = some x → EGoal x ∧ x.printable = true)
    {R : List Kind} (hw : Win ctx.input i (.symbol "{" :: (recordBody fs b ++ .symbol "}" :: R)))
    (hf : 4 * (recordBody fs b).length + 3 ≤ f) {l : Nat} {Q : Node × Bool → Prop}
    (hk : ∀ (es : List (RecordEntry × Nat)) (bn : Option Node),
      es.map (·.1.erase) = fs.map RecordEntry.erase →
      (∀ x ∈ es, x.2 ≤ (recordBody fs b).length) → bn.map (·.expr.erase) = b.map Expr.erase →
      (∀ m ∈ bn, m.height ≤ (recordBody fs b).length) →
      Runs (suffixes f start ⟨.record start n.expr (es.map (·.1)) (bn.map (·.expr)),
        height (n.height :: es.map (·.2) ++ bn.toList.map (·.height))⟩ false) ctx
        (i + (recordBody fs b).length + 2) l Q) :
    Runs (suffixes (f + 1) start n pl) ctx i l Q := by
  rw [Parse.suffixes]
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_iff_eq, Kind.symbol.injEq]
  simp only [show ("{" : String) ≠ "(" by decide, show ("{" : String) ≠ "[" by decide,
    show ("{" : String) ≠ "." by decide, ite_false, ite_true]
  refine Runs.bind (Q := (· = ctx)) (fun _ => ⟨ctx, rfl, rfl⟩) fun c hc => ?_
  subst hc
  simp only [hr, hh, Bool.and_self, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.entries fs b hE hB c (i + 1) f (recordBody fs b).length R [] hw.tail
    (by omega) (Nat.le_refl _) (by simp)) ?_
  rintro ⟨es, bn⟩ ⟨h1, h2, h3, h4⟩
  simp only [List.reverse_nil, List.map_nil, List.nil_append] at h1
  exact Runs.start (by omega) (hk es bn h1 h2 h3 h4)

/-! A head of a record literal has no record literal on its spine. -/
theorem Expr.bare_of_isHead {e : Expr} (h : e.isHead = true) : e.bare = false := by
  induction e using Expr.ind with
  | case4 | case18 => rfl
  | case9 p b xs ihb _ => simp only [Expr.isHead, Expr.bare] at h ⊢; exact ihb h
  | _ => simp [Expr.isHead] at h

theorem RecordEntry.value_length (f : Ident) (v : Expr) :
    (v.toks 0).length ≤ (RecordEntry.mk f v).toks.length := by
  rw [RecordEntry.toks]
  split
  · rename_i hs
    cases v <;> simp_all [Expr.short, Expr.toks, Expr.level, postfixLevel]
  · simp only [List.length_cons]; omega

theorem recordBody_mem {fs : List RecordEntry} {b : Option Expr} {e : RecordEntry}
    (he : e ∈ fs) : e.toks.length ≤ (recordBody fs b).length :=
  argToks_length_le (List.mem_append_left _ (List.mem_map_of_mem he))

/-! The base of a record literal, with its `..`, is in its body. -/
theorem recordBody_base_le (fs : List RecordEntry) (x : Expr) :
    (x.toks 0).length + 1 ≤ (recordBody fs (some x)).length := by
  have := argToks_length_le (l := fs.map RecordEntry.toks ++ baseToks (some x))
    (x := .symbol ".." :: x.toks 0) (by simp [baseToks])
  simpa [recordBody] using this

/-! The kinds of an expression in a context are at least the kinds in the context 0. -/
theorem Expr.toks_length_le (e : Expr) (c : Nat) : (e.toks 0).length ≤ (e.toks c).length := by
  rw [Expr.toks_paren e c]; split <;> simp <;> omega

/-- The suffix continuation of `Runs.postfix`. -/
def SufK (u : Expr) (ctx : Ctx) (i f l : Nat) (Q : Node × Bool → Prop) : Prop :=
  ∀ n f', Res u (u.toks 12).length n → 2 * f ≤ 2 * f' + (u.toks 12).length + 1 →
    Runs (suffixes f' (tokenAt ctx.input i).pos n u.place) ctx (i + (u.toks 12).length) l Q

/--
`boundNode` reads a bound `e` of a loop header in its print context `e.boundLevel`, then `..` or
the `{` of the body.
-/
def NGoal (e : Expr) : Prop :=
  e.printable = true → ∀ ctx i t R f, Win ctx.input i (e.toks e.boundLevel ++ t :: R) →
    (t = .symbol ".." ∨ t = .symbol "{") → 4 * (e.toks e.boundLevel).length + 8 ≤ f →
    Runs (boundNode f) ctx i (i + (e.toks e.boundLevel).length) (Res e (e.toks e.boundLevel).length)

/-- The precondition of `Runs.postfix` on `u`. -/
def PGoal (u : Expr) : Prop :=
  u.printable = true → (∀ x, (x.toks 0).length < (u.toks 12).length → EGoal x) →
    (∀ x, (x.toks 0).length < (u.toks 12).length → NGoal x) →
    ∀ (ctx : Ctx) (i f : Nat) (t : Kind) (R : List Kind),
    Win ctx.input i (u.toks 12 ++ t :: R) → (ctx.records = false → u.bare = false) →
    t ≠ .symbol "::" →
    (∀ p b m, u = .field p b m → t ≠ .symbol "(") →
    4 * (u.toks 12).length ≤ f + 2 →
    ∀ (l : Nat) (Q : Node × Bool → Prop), SufK u ctx i f l Q → Runs (postfixExpr f) ctx i l Q

theorem Runs.postfix_paren (u : Expr) (hl : u.level < 12) (hpl : u.place = false) : PGoal u := by
  intro hp hIH hN ctx i f t R hw hb _ _ hf l Q hk
  unfold SufK at hk
  rw [Expr.toks11_paren u hl] at hw hf hk hIH hN
  simp only [List.length_cons, List.length_append] at hf hk hIH hN
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [List.cons_append, List.append_assoc] at hw
  obtain ⟨g, rfl⟩ : ∃ g', f = g' + 1 := ⟨f - 1, by omega⟩
  refine Runs.postfix_base (T := (u.toks 0).length + 2) (pl := false)
    (Runs.idx (by omega) (Runs.primary_paren (hIH u (by omega)) hp ctx i g _ hw (by omega))) ?_
  intro n f' hn hf'
  rw [hpl] at hk
  exact Runs.idx (by omega) (hk n f' hn (by omega))

theorem Runs.postfix (u : Expr) : PGoal u := by
  induction u using Expr.ind with
  | case20 p a _ =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Bool.and_eq_true, BuiltinArgs.printable_eq, List.all_eq_true]
      at hp
    obtain ⟨hok, hpxs⟩ := hp
    have hT : (Expr.builtin p a).toks 12 = .symbol "@" :: .ident a.builtin.name :: .symbol "(" ::
        (argToks (a.list.map (Expr.toks 0)) ++ [.symbol ")"]) := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [hT] at hw hf hk hIH hN
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    have hE : ∀ x ∈ a.list, EGoal x ∧ x.printable = true := fun x hx =>
      ⟨hIH x (by have := argToks_mem hx; omega), hpxs x hx⟩
    refine Runs.postfix_base (T := (argToks (a.list.map (Expr.toks 0))).length + 4)
      (u := .builtin p a) (pl := (Expr.builtin p a).place)
      (Runs.mono (Runs.primary_builtin (p := p) hE hok hw (by omega)) ?_) ?_
    · rintro r ⟨h1, h2, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
    · intro n f' hn hf'; exact hk n f' hn (by omega)
  | case17 => exact Runs.postfix_paren _ (by simp [Expr.level, unaryLevel]) rfl
  | case16 p r m xs ihr _ =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Bool.and_eq_true, Expr.printableAll_eq, List.all_eq_true] at hp
    obtain ⟨⟨hpr, -⟩, hpxs⟩ := hp
    rw [Expr.toks11_method] at hw hf hk hIH hN
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx =>
      ⟨hIH x (by have := argToks_mem hx; omega), hpxs x hx⟩
    refine ihr hpr (fun x hx => hIH x (by omega))
      (fun x hx => hN x (by omega)) ctx i f (.symbol ".") _ hw hb (by decide)
      (fun q b m _ => by decide) (by omega) l Q ?_
    intro n f' hn hf'
    obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hm1 : 1 ≤ m.toks.length := by
      rcases m with _ | ⟨_, _ | _, _, _⟩ <;> simp [Callee.toks, Print.headToks]
    refine Runs.suffixes_method hE hw.drop (by omega) ?_
    intro m' hm' ns hns hh
    have hres : (Expr.method (tokenAt ctx.input i).pos n.expr m'
        (ns.map (·.expr))).erase = (Expr.method p r m xs).erase := by
      simp only [Expr.erase, hn.1, List.map_map, Function.comp_def, hm']
      rw [← hns]
    refine Runs.start (by omega) (hk _ f'' ⟨hres, ?_⟩ (by omega))
    refine Nat.le_trans (height_le (B := (Expr.toks 12 r).length +
      (argToks (List.map (Expr.toks 0) xs)).length + 3) ?_) (by omega)
    intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨m', hm', rfl⟩
    · have := hn.2; omega
    · have := hh m' hm'; omega
  | case15 p t n _ =>
    intro hp hIH hN ctx i f u R hw hb ht _ hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Bool.and_eq_true] at hp
    have hT : (Expr.arrayType p t n).toks 12 =
        .symbol "[" :: (t.toks ++ .symbol ";" :: (n.toks 0 ++ [.symbol "]"])) := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [hT] at hw hf hk hIH hN
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    have hTt : TGoal t := (Runs.type_of _ hIH t (by omega)).1
    have hs : ctx.input.semi.getD i false = true := by
      simpa using hw.arrayType [] t.toks (n.toks 0 ++ .symbol "]" :: u :: R) (by simp)
        (TypeExpr.trans .none t).bal
    refine Runs.postfix_base (T := t.toks.length + (n.toks 0).length + 3)
      (u := .arrayType p t n) (pl := false)
      (Runs.mono (Runs.primary_arrayType hTt hp.1 (hIH n (by omega)) hp.2 ctx i f _ hw hs
        (by omega)) ?_) ?_
    · rintro r ⟨h1, h2, h3⟩
      exact ⟨⟨by simp [h2, Expr.erase], by omega⟩, h1⟩
    · intro n' f' hn hf'; exact hk n' f' hn (by omega)
  | case11 p =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    have hT : (Expr.unit p).toks 12 = [.symbol "(", .symbol ")"] := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [hT] at hw hf hk
    simp only [List.length_cons, List.length_nil] at hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    have hargs := Runs.args (xs := []) (Or.inl rfl) (allowEmpty := true) (top := false)
      (fun _ h => by cases h) (fun _ => rfl) ctx (i + 1) f (t :: R)
      (by simpa [Print.argToks] using hw.tail) (by simp [Print.argToks]; omega) (by simp)
    refine Runs.postfix_base (T := 2) (u := .unit p) (pl := false)
      (Runs.mono (Runs.primary_tuple (xs := []) hw.head (Or.inl hw.tail.head)
        (Runs.idx (by simp [Print.argToks]) hargs)) ?_) ?_
    · rintro r ⟨h1, h2, -, h4⟩
      exact ⟨⟨by simp [h2 rfl, Expr.erase], by simp [Print.argToks] at h4; omega⟩, h1⟩
    · intro n f' hn hf'; exact hk n f' hn (by simp; omega)
  | case12 p xs _ =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Bool.and_eq_true, Expr.printableAll_eq, List.all_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at hp
    obtain ⟨hne, hpxs⟩ := hp
    have hres : ∀ r : Node × Bool, r.1.expr.erase = .tuple Pos.zero (xs.map Expr.erase) →
        r.1.expr.erase = (Expr.tuple p xs).erase := fun r h => by
      simp [h, Expr.erase]
    by_cases h1 : xs.length = 1
    · obtain ⟨x, rfl⟩ : ∃ x, xs = [x] := by
        match xs, h1 with
        | [x], _ => exact ⟨x, rfl⟩
      have hT : (Expr.tuple p [x]).toks 12 =
          .symbol "(" :: (x.toks 0 ++ [.symbol ",", .symbol ")"]) := by
        simp [Expr.toks, Expr.level, postfixLevel, Print.argToks]
      rw [hT] at hw hf hk hIH hN
      simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
      simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      have hEx : EGoal x := hIH x (by omega)
      have hpx := hpxs x (by simp)
      have hta : ctx.input.comma.getD i false = true := by
        simpa using hw.tuple [] (x.toks 0) (.symbol ")" :: t :: R) (by simp)
          (Expr.trans .none x 0).bal
      have hargs := Runs.args_trail hEx hpx ctx (i + 1) f (t :: R) hw.tail (by omega)
      refine Runs.postfix_base (T := (x.toks 0).length + 3) (u := .tuple p [x]) (pl := false)
        (Runs.mono (Runs.primary_tuple (xs := [x]) hw.head (Or.inr hta)
          (Runs.idx (by omega) hargs)) ?_) ?_
      · rintro r ⟨h1, -, h3, h4⟩
        exact ⟨⟨hres r (h3 (by simp)), by omega⟩, h1⟩
      · intro n f' hn hf'; exact hk n f' hn (by omega)
    · have hT : (Expr.tuple p xs).toks 12 =
          .symbol "(" :: (argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"]) := by
        have : (xs.length == 1) = false := by simpa using h1
        simp [Expr.toks, Expr.level, postfixLevel, this]
      rw [hT] at hw hf hk hIH hN
      simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
      simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx =>
        ⟨hIH x (by have := argToks_mem hx; omega), hpxs x hx⟩
      obtain ⟨x, y, ys, rfl⟩ : ∃ x y ys, xs = x :: y :: ys := by
        match xs, hne, h1 with
        | x :: y :: ys, _, _ => exact ⟨x, y, ys, rfl⟩
        | [_], _, h => exact absurd rfl h
      have hta : ctx.input.comma.getD i false = true := by
        have e : Kind.symbol "(" :: (argToks ((x :: y :: ys).map (Expr.toks 0)) ++
            .symbol ")" :: t :: R) = [] ++ .symbol "(" :: (x.toks 0 ++ .symbol "," ::
              (y.toks 0 ++ commaToks ys ++ .symbol ")" :: t :: R)) := by
          rw [argToks_cons]; simp [commaToks]
        simpa using hw.tuple _ _ _ e (Expr.trans .none x 0).bal
      have hargs := Runs.args (Or.inl rfl) (allowEmpty := true) (top := false) hE
        (fun _ => rfl) ctx (i + 1) f (t :: R) hw.tail (by omega) (by simp)
      refine Runs.postfix_base (T := (argToks ((x :: y :: ys).map (Expr.toks 0))).length + 2)
        (u := .tuple p (x :: y :: ys)) (pl := false)
        (Runs.mono (Runs.primary_tuple (xs := x :: y :: ys) hw.head (Or.inr hta)
          (Runs.idx (by omega) hargs)) ?_) ?_
      · rintro r ⟨h1, -, h3, h4⟩
        exact ⟨⟨hres r (h3 (by simp)), by omega⟩, h1⟩
      · intro n f' hn hf'; exact hk n f' hn (by omega)
  | case13 p xs _ =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Expr.printableAll_eq, List.all_eq_true] at hp
    have hT : (Expr.array p xs).toks 12 =
        .symbol "[" :: (argToks (xs.map (Expr.toks 0)) ++ [.symbol "]"]) := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [hT] at hw hf hk hIH hN
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx =>
      ⟨hIH x (by have := argToks_mem hx; omega), hp x hx⟩
    have hs : ctx.input.semi.getD i false = false := by
      simpa using hw.semi [] _ (t :: R) (by simp) (SemiSeg.args xs)
    have hargs := Runs.args (Or.inr rfl) (allowEmpty := true) (top := false) hE
      (fun _ => rfl) ctx (i + 1) f (t :: R) hw.tail (by omega) (by simp)
    refine Runs.postfix_base (T := (argToks (xs.map (Expr.toks 0))).length + 2)
      (u := .array p xs) (pl := false)
      (Runs.mono (Runs.primary_array (xs := xs) hw.head hs (Win.array_ct hw.tail)
        (Runs.idx (by omega) hargs)) ?_) ?_
    · rintro r ⟨h1, h2, h4⟩
      exact ⟨⟨by simp [h2, Expr.erase], by omega⟩, h1⟩
    · intro n f' hn hf'; exact hk n f' hn (by omega)
  | case14 p b q k ihb =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Bool.and_eq_true] at hp
    have hT : (Expr.select p b q k).toks 12 = b.toks 12 ++ [.symbol ".", .number k] := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [hT] at hw hf hk hIH hN
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    refine ihb hp.1 (fun x hx => hIH x (by omega))
      (fun x hx => hN x (by omega)) ctx i f (.symbol ".") _ hw hb (by decide)
      (fun q b m _ => by decide) (by omega) l Q ?_
    intro n f' hn hf'
    obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    refine Runs.suffixes_select hw.drop fun pos => ?_
    have hres : (Expr.select (tokenAt ctx.input i).pos n.expr pos k).erase =
        (Expr.select p b q k).erase := by
      simp [Expr.erase, hn.1]
    exact Runs.start (by omega) (hk _ f'' ⟨hres, by have := hn.2; simp only; omega⟩ (by omega))
  | case1 p v =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    have hT : (Expr.num p v).toks 12 = [.number v] := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [hT] at hw hf hk
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by simp at hf; omega⟩
    refine Runs.postfix_base (T := 1) (u := .num p v) (pl := false)
      (Runs.mono (Runs.primary_num hw.head) ?_) ?_
    · rintro r ⟨h1, h2, h3⟩; exact ⟨⟨by simp [h3, Expr.erase], by omega⟩, h1⟩
    · intro n f' hn hf'; exact hk n f' hn (by simp; omega)
  | case2 p v =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    have hT : (Expr.bool p v).toks 12 = [.keyword (boolean v)] := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [hT] at hw hf hk
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by simp at hf; omega⟩
    refine Runs.postfix_base (T := 1) (u := .bool p v) (pl := false)
      (Runs.mono (Runs.primary_bool hw.head) ?_) ?_
    · rintro r ⟨h1, h2, h3⟩; exact ⟨⟨by simp [h3, Expr.erase], by omega⟩, h1⟩
    · intro n f' hn hf'; exact hk n f' hn (by simp; omega)
  | case3 p v =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    have hT : (Expr.str p v).toks 12 = [.string v] := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [hT] at hw hf hk
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by simp at hf; omega⟩
    refine Runs.postfix_base (T := 1) (u := .str p v) (pl := false)
      (Runs.mono (Runs.primary_str hw.head) ?_) ?_
    · rintro r ⟨h1, h2, h3⟩; exact ⟨⟨by simp [h3, Expr.erase], by omega⟩, h1⟩
    · intro n f' hn hf'; exact hk n f' hn (by simp; omega)
  | case4 p v =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    have hT : (Expr.name p v).toks 12 = [.ident v] := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [hT] at hw hf hk
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by simp at hf; omega⟩
    refine Runs.postfix_base (T := 1) (u := .name p v) (pl := true)
      (Runs.mono (Runs.primary_name hw.head (by rw [hw.tail.head]; exact ht)) ?_) ?_
    · rintro r ⟨h1, h2, h3⟩; exact ⟨⟨by simp [h3, Expr.erase], by omega⟩, h1⟩
    · intro n f' hn hf'; exact hk n f' hn (by simp; omega)
  | case18 p h ty v =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    cases h with
    | none =>
      have hT : (Expr.path p none ty v).toks 12 = [.ident ty.name, .symbol "::", .ident v.name] :=
        by simp [Expr.toks, Expr.level, postfixLevel, Print.headToks]
      rw [hT] at hw hf hk
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by simp at hf; omega⟩
      refine Runs.postfix_base (T := 3) (u := .path p none ty v) (pl := false)
        (Runs.mono (Runs.primary_path hw ht) ?_) ?_
      · rintro r ⟨h1, h2, h3⟩; exact ⟨⟨by simp [h3, Expr.erase, Ident.erase], by omega⟩, h1⟩
      · intro n f' hn hf'; exact hk n f' hn (by simp; omega)
    | some a =>
      have hT : (Expr.path p (some a) ty v).toks 12 =
          [.ident a.name, .symbol "::", .ident ty.name, .symbol "::", .ident v.name] := by
        simp [Expr.toks, Expr.level, postfixLevel, Print.headToks]
      rw [hT] at hw hf hk
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by simp at hf; omega⟩
      refine Runs.postfix_base (T := 5) (u := .path p (some a) ty v) (pl := false)
        (Runs.mono (Runs.primary_path3 hw ht) ?_) ?_
      · rintro r ⟨h1, h2, h3⟩; exact ⟨⟨by simp [h3, Expr.erase, Ident.erase], by omega⟩, h1⟩
      · intro n f' hn hf'; exact hk n f' hn (by simp; omega)
  | case5 p op a _ => exact Runs.postfix_paren _ (by simp [Expr.level, unaryLevel]) rfl
  | case6 p op l r _ _ =>
    exact Runs.postfix_paren _ (by simp [Expr.level]; have := BinOp.level_lt op; omega) rfl
  | case7 | case19 => exact Runs.postfix_paren _ (by simp [Expr.level]) rfl
  | case8 p g xs ihg _ =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Bool.and_eq_true, Expr.printableAll_eq, List.all_eq_true] at hp
    obtain ⟨hpg, hpxs⟩ := hp
    have hres : ∀ (n : Node) (ns : List Node) start, n.expr.erase = g.erase →
        ns.map (·.expr.erase) = xs.map Expr.erase →
        (Expr.call start n.expr (ns.map (·.expr))).erase = (Expr.call p g xs).erase := by
      intro n ns start h1 h2
      simp only [Expr.erase, h1, List.map_map, Function.comp_def]
      rw [← h2]
    by_cases hg : ∃ q b m, g = .field q b m
    · obtain ⟨q, b, m, rfl⟩ := hg
      rw [Expr.toks11_call_field] at hw hf hk hIH hN
      simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
      simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
      have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx =>
        ⟨hIH x (by have := argToks_mem hx; omega), hpxs x hx⟩
      obtain ⟨f, rfl⟩ : ∃ g', f = g' + 2 := ⟨f - 2, by omega⟩
      refine Runs.postfix_base (T := ((Expr.field q b m).toks 0).length + 2) (pl := false)
        (Runs.idx (by omega) (Runs.primary_paren (hIH _ (by omega)) hpg ctx i f _ hw
          (by omega))) ?_
      intro n f' hn hf'
      subst hf'
      have hw2 := hw.tail.drop.tail
      refine Runs.start (by omega) (Runs.suffixes_call hE hw2 (by omega) ?_)
      intro ns hns hh
      refine Runs.start (by omega) (hk _ f ⟨hres n ns _ hn.1 hns, ?_⟩ (by omega))
      refine Nat.le_trans (height_le (B := (Expr.toks 0 (Expr.field q b m)).length +
        (argToks (List.map (Expr.toks 0) xs)).length + 3) ?_) (by omega)
      intro x hx
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨m', hm', rfl⟩
      · have := hn.2; omega
      · have := hh m' hm'; omega
    · have hg' : ∀ q b m, g ≠ .field q b m := fun q b m h => hg ⟨q, b, m, h⟩
      rw [Expr.toks11_call p g xs hg'] at hw hf hk hIH hN
      simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
      simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
      have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx =>
        ⟨hIH x (by have := argToks_mem hx; omega), hpxs x hx⟩
      refine ihg hpg (fun x hx => hIH x (by omega))
        (fun x hx => hN x (by omega)) ctx i f (.symbol "(") _ hw hb (by decide)
        (fun q b m h => absurd h (hg' q b m)) (by omega) l Q ?_
      intro n f' hn hf'
      obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
      refine Runs.suffixes_call hE hw.drop (by omega) ?_
      intro ns hns hh
      refine Runs.start (by omega) (hk _ f'' ⟨hres n ns _ hn.1 hns, ?_⟩ (by omega))
      refine Nat.le_trans (height_le (B := (Expr.toks 12 g).length +
        (argToks (List.map (Expr.toks 0) xs)).length + 1) ?_) (by omega)
      intro x hx
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨m', hm', rfl⟩
      · have := hn.2; omega
      · have := hh m' hm'; omega
  | case9 p b xs ihb _ =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Bool.and_eq_true, Expr.printableAll_eq, List.all_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at hp
    obtain ⟨⟨hpb, hne⟩, hpxs⟩ := hp
    rw [Expr.toks11_index] at hw hf hk hIH hN
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx =>
      ⟨hIH x (by have := argToks_mem hx; omega), hpxs x hx⟩
    refine ihb hpb (fun x hx => hIH x (by omega))
      (fun x hx => hN x (by omega)) ctx i f (.symbol "[") _ hw hb (by decide)
      (fun q b m _ => by decide) (by omega) l Q ?_
    intro n f' hn hf'
    obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    refine Runs.suffixes_index hE hne hw.drop (by omega) ?_
    intro ns hns hh
    have hres : (Expr.index (tokenAt ctx.input i).pos n.expr (ns.map (·.expr))).erase =
        (Expr.index p b xs).erase := by
      simp only [Expr.erase, hn.1, List.map_map, Function.comp_def]
      rw [← hns]
    refine Runs.start (by omega) (hk _ f'' ⟨hres, ?_⟩ (by omega))
    refine Nat.le_trans (height_le (B := (Expr.toks 12 b).length +
      (argToks (List.map (Expr.toks 0) xs)).length + 1) ?_) (by omega)
    intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨m', hm', rfl⟩
    · have := hn.2; omega
    · have := hh m' hm'; omega
  | case21 p b x y ihb _ _ =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Bool.and_eq_true] at hp
    obtain ⟨⟨hpb, hpx⟩, hpy⟩ := hp
    rw [Expr.toks11_range] at hw hf hk hIH hN
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    refine ihb hpb (fun z hz => hIH z (by omega))
      (fun z hz => hN z (by omega)) ctx i f (.symbol "[") _ hw hb (by decide)
      (fun q b m _ => by decide) (by omega) l Q ?_
    intro n f' hn hf'
    obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    refine Runs.suffixes_range (hIH x (by omega)) hpx (hIH y (by omega)) hpy hw.drop (by omega) ?_
    intro a c ha hc
    have hres : (Expr.range (tokenAt ctx.input i).pos n.expr a.expr c.expr).erase =
        (Expr.range p b x y).erase := by
      simp only [Expr.erase, hn.1, ha.1, hc.1]
    refine Runs.start (by omega) (hk _ f'' ⟨hres, ?_⟩ (by omega))
    refine Nat.le_trans (height_le (B := (Expr.toks 12 b).length + (x.toks 0).length +
      (y.toks 0).length + 1) ?_) (by omega)
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · have := hn.2; omega
    · have := ha.2; omega
    · have := hc.2; omega
  | case10 p b m ihb =>
    intro hp hIH hN ctx i f t R hw hb ht hfield hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Bool.and_eq_true] at hp
    rw [Expr.toks11_field] at hw hf hk hIH hN
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    refine ihb hp.1 (fun x hx => hIH x (by omega))
      (fun x hx => hN x (by omega)) ctx i f (.symbol ".") _ hw hb (by decide)
      (fun q b m _ => by decide) (by omega) l Q ?_
    intro n f' hn hf'
    obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    refine Runs.suffixes_field hw.drop (hfield p b m rfl) ht fun pos => ?_
    have hres : (Expr.field (tokenAt ctx.input i).pos n.expr ⟨pos, m.name⟩).erase =
        (Expr.field p b m).erase := by
      simp [Expr.erase, hn.1, Ident.erase]
    exact Runs.start (by omega) (hk _ f'' ⟨hres, by have := hn.2; simp only; omega⟩ (by omega))
  | case23 p x lo hi b _ _ _ =>
    -- An array comprehension (F90): `[comptime`, the header, the body in braces, and `]`.
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    simp only [Expr.printable, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨hx, hlo⟩, hhi⟩, hbd⟩ := hp
    have hT : (Expr.compr p x lo hi b).toks 12 = .symbol "[" :: .keyword "comptime" ::
        .keyword "for" :: .ident x.name :: .keyword "in" :: (lo.toks lo.boundLevel ++
        .symbol ".." :: (hi.toks hi.boundLevel ++ .symbol "{" :: (b.toks 0 ++
        [.symbol "}", .symbol "]"]))) := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [hT] at hw hf hk hIH hN
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    have hl1 := Expr.toks_length_le lo lo.boundLevel
    have hl2 := Expr.toks_length_le hi hi.boundLevel
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 + 1 + 1 := ⟨f - 3, by omega⟩
    refine Runs.postfix_base (T := (lo.toks lo.boundLevel).length +
      (hi.toks hi.boundLevel).length + (b.toks 0).length + 9) (u := .compr p x lo hi b)
      (pl := false) ?_ ?_
    · rw [Parse.primary]
      refine Runs.peek_bind ?_
      simp only [hw.head]
      refine Runs.peekAt_bind ?_
      have h1 : isKw "comptime" (tokenAt ctx.input (i + 1)) = true := by
        simp [isKw, hw.tail.head]
      simp only [h1, ite_true]
      refine Runs.bump_bind (Runs.bump_bind ?_)
      rw [Parse.comprehension]
      have w := hw.tail.tail
      refine Runs.kw_bind w.head ?_
      refine Runs.bind (Runs.ident w.tail.head) fun id hid => ?_
      refine Runs.kw_bind w.tail.tail.head ?_
      have w1 := w.tail.tail.tail
      refine Runs.bind (hN lo (by omega) hlo ctx _ _ _ f w1 (Or.inl rfl) (by omega))
        fun nl hnl => ?_
      have w2 := w1.drop
      refine Runs.sym_bind w2.head ?_
      refine Runs.bind (hN hi (by omega) hhi ctx _ _ _ f w2.tail (Or.inr rfl) (by omega))
        fun nh hnh => ?_
      have w3 := w2.tail.drop
      refine Runs.sym_bind w3.head ?_
      refine Runs.bind (hIH b (by omega) hbd ctx _ _ _ f w3.tail After.rbrace (by omega))
        fun nb hnb => ?_
      have w4 := w3.tail.drop
      refine Runs.sym_bind w4.head (Runs.sym_bind w4.tail.head
        (Runs.idx (by omega) (Runs.pure ⟨⟨?_, ?_⟩, rfl⟩)))
      · have hid' : id.erase = x.erase := by simp [Ident.erase, hid]
        simp [Expr.erase, hid', hnl.1, hnh.1, hnb.1]
      · have := hnl.2; have := hnh.2; have := hnb.2
        refine Nat.le_trans (height_le (B := (lo.toks lo.boundLevel).length +
          (hi.toks hi.boundLevel).length + (b.toks 0).length) ?_) (by omega)
        intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> omega
    · intro n f' hn hf'
      exact Runs.start (by omega) (hk n f' ⟨hn.1, by have := hn.2; omega⟩ (by omega))

  | case22 p h fs b ihh _ _ =>
    intro hp hIH hN ctx i f t R hw hb ht _ hf l Q hk
    unfold SufK at hk
    have hr : ctx.records = true := by
      cases hc : ctx.records
      · exact absurd (hb hc) (by simp [Expr.bare])
      · rfl
    simp only [Expr.printable, Bool.and_eq_true, RecordEntry.printableAll_eq,
      Expr.printableBase_eq, List.all_eq_true] at hp
    obtain ⟨⟨⟨hhd, hph⟩, hpf⟩, hpb⟩ := hp
    rw [Expr.toks11_record] at hw hf hk hIH hN
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hk hIH hN
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    have hE : ∀ f v, RecordEntry.mk f v ∈ fs →
        EGoal v ∧ (RecordEntry.mk f v).printable = true := fun f v hm =>
      ⟨hIH v (by
        have := recordBody_mem (b := b) hm; have := RecordEntry.value_length f v; omega),
        hpf _ hm⟩
    have hB : ∀ x, b = some x → EGoal x ∧ x.printable = true := by
      rintro x rfl
      exact ⟨hIH x (by have := recordBody_base_le fs x; omega), hpb⟩
    refine ihh hph (fun x hx => hIH x (by omega))
      (fun x hx => hN x (by omega)) ctx i f (.symbol "{") _ hw
      (fun _ => Expr.bare_of_isHead hhd) (by decide) (fun q b m _ => by decide) (by omega) l Q ?_
    intro n f' hn hf'
    obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hnh : n.expr.isHead = true := by
      rw [← Expr.isHead_erase, hn.1, Expr.isHead_erase]; exact hhd
    refine Runs.suffixes_record hr hnh hE hB hw.drop (by omega) ?_
    intro es bn h1 h2 h3 h4
    have hres : (Expr.record (tokenAt ctx.input i).pos n.expr (es.map (·.1))
        (bn.map (·.expr))).erase = (Expr.record p h fs b).erase := by
      simp only [Expr.erase, Expr.eraseBase_eq, hn.1, List.map_map, Option.map_map]
      rw [← h1, ← h3]; rfl
    refine Runs.start (by omega) (hk _ f'' ⟨hres, ?_⟩ (by omega))
    refine Nat.le_trans (height_le (B := (h.toks 12).length + (recordBody fs b).length) ?_)
      (by omega)
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.mem_map, Option.mem_toList] at hx
    rcases hx with (rfl | ⟨y, hy, rfl⟩) | ⟨m, hm, rfl⟩
    · have := hn.2; omega
    · have := h2 y hy; omega
    · have := h4 m hm; omega

theorem Expr.toks11_length (u : Expr) : 1 ≤ (u.toks 12).length := by
  obtain ⟨k, hk, -⟩ := Expr.toks_head11 u
  obtain ⟨ks, hks⟩ := List.head?_eq_some_iff.1 hk
  simp [hks]

/-! A postfix form, then a kind that starts no suffix. -/
theorem Runs.postfix_end (u : Expr) (hp : u.printable = true)
    (hIH : ∀ x, (x.toks 0).length < (u.toks 12).length → EGoal x)
    (hN : ∀ x, (x.toks 0).length < (u.toks 12).length → NGoal x) (ctx : Ctx) (i f : Nat)
    (t : Kind) (R : List Kind) (hw : Win ctx.input i (u.toks 12 ++ t :: R))
    (hb : ctx.records = false → u.bare = false)
    (ht : suffixStart ctx.records t = false) (ht2 : t ≠ .symbol "::")
    (hf : 4 * (u.toks 12).length ≤ f + 2) :
    Runs (postfixExpr f) ctx i (i + (u.toks 12).length)
      (fun r => Res u (u.toks 12).length r.1 ∧ r.2 = u.place) := by
  have h1 := Expr.toks11_length u
  refine Runs.postfix u hp hIH hN ctx i f t R hw hb ht2 (fun _ _ _ _ h => ?_) hf _ _ ?_
  · subst h; simp [suffixStart] at ht
  · intro n f' hn hf'
    obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hw2 := hw.drop
    exact Runs.mono (Runs.suffixes_stop (by rw [hw2.head]; exact ht)) fun r hr => by
      subst hr; exact ⟨hn, rfl⟩

/-! ## Prefix operators -/

theorem Expr.level_le (e : Expr) : e.level ≤ 12 := by
  cases e with
  | binary _ op => have := BinOp.level_lt op; simp [Expr.level]; omega
  | _ => simp [Expr.level, unaryLevel, postfixLevel]

/-!
The kinds of a form at the context 12 start with a number only if the form starts with a number
literal (`Expr.numLead`).
-/
theorem Expr.numLead_of_head (e : Expr) :
    ∀ v, (e.toks 12).head? = some (.number v) → e.numLead = true := by
  induction e using Expr.ind with
  | case1 => intro _ _; rfl
  | case8 p f xs ihf _ =>
    intro v h
    rw [Expr.toks.eq_def] at h
    simp only [Expr.level, postfixLevel, Nat.lt_irrefl, ite_false] at h
    split at h
    · simp at h
    · rename_i hf
      obtain ⟨k, hk, -⟩ := Expr.toks_head11 f
      simp [List.head?_append, hk] at h
      subst h
      simp [Expr.numLead, ihf v hk]
  | case9 p b xs ihb _ =>
    intro v h
    obtain ⟨k, hk, -⟩ := Expr.toks_head11 b
    simp [Expr.toks, Expr.level, postfixLevel, List.head?_append, hk] at h
    subst h; simp [Expr.numLead, ihb v hk]
  | case10 p b f ihb =>
    intro v h
    obtain ⟨k, hk, -⟩ := Expr.toks_head11 b
    simp [Expr.toks, Expr.level, postfixLevel, List.head?_append, hk] at h
    subst h; simp [Expr.numLead, ihb v hk]
  | case14 p b q i ihb =>
    intro v h
    obtain ⟨k, hk, -⟩ := Expr.toks_head11 b
    simp [Expr.toks, Expr.level, postfixLevel, List.head?_append, hk] at h
    subst h; simp [Expr.numLead, ihb v hk]
  | case16 p r m xs ihr _ =>
    intro v h
    obtain ⟨k, hk, -⟩ := Expr.toks_head11 r
    simp [Expr.toks, Expr.level, postfixLevel, List.head?_append, hk] at h
    subst h; simp [Expr.numLead, ihr v hk]
  | case21 p b _ _ ihb _ _ =>
    intro v h
    obtain ⟨k, hk, -⟩ := Expr.toks_head11 b
    simp [Expr.toks, Expr.level, postfixLevel, List.head?_append, hk] at h
    subst h; simp [Expr.numLead, ihb v hk]
  | case22 p hd fs b ihh _ _ =>
    intro v h
    obtain ⟨k, hk, -⟩ := Expr.toks_head11 hd
    rw [Expr.toks11_record] at h
    simp [List.head?_append, hk] at h
    subst h; simp [Expr.numLead, ihh v hk]
  | case18 p h t v =>
    intro w hw
    cases h <;> simp [Expr.toks, Expr.level, postfixLevel, Print.headToks] at hw
  | case6 p op =>
    intro v h
    have := BinOp.level_lt op
    rw [Expr.toks_paren] at h
    simp [Expr.level, (by omega : op.level < 12)] at h
  | _ =>
    intro v h
    rw [Expr.toks_paren] at h
    simp [Expr.toks, Expr.level, unaryLevel, postfixLevel] at h

/-! A head number at the context 11 is a head number at the context 12. -/
theorem Expr.head12_of_head11 (e : Expr) (v : Nat) (h : (e.toks 11).head? = some (.number v)) :
    (e.toks 12).head? = some (.number v) := by
  rw [Expr.toks_paren] at h ⊢
  have hl := Expr.level_le e
  by_cases h12 : e.level = 12
  · simp [h12] at h ⊢; exact h
  · exfalso
    by_cases h11 : e.level < 11
    · simp [h11] at h
    · have : e.level = 11 := by omega
      simp only [this, Nat.lt_irrefl, ite_false] at h
      cases e <;> simp [Expr.level, unaryLevel, postfixLevel] at this
      all_goals (try (have := BinOp.level_lt ‹BinOp›; omega))
      all_goals simp [Expr.toks] at h

/-! `widthAt` is false when the token after `k0` is no number, or the next one is no `.`. -/
theorem widthAt_of {inp : Input} {i : Nat} {k0 k1 : Kind} {rest : List Kind}
    (hw : Win inp i (k0 :: k1 :: rest))
    (h : (∀ v, k1 ≠ .number v) ∨ (tokenAt inp (i + 2)).kind ≠ .symbol ".") :
    widthAt inp i = false := by
  have h1 : (tokenAt inp (i + 1)).kind = k1 := hw.kind 1 (by simp)
  rcases h with h | h
  · simp only [widthAt, h1]
    cases k1 <;> simp_all
  · simp [widthAt, h]

/-!
`widthAt` is false at a `-` whose operand prints in the context 11. Such an operand starts with
no number, or it is a number, and a kind that starts no suffix follows it.
-/
theorem widthAt_unary {inp : Input} {i : Nat} {a : Expr} {t : Kind} {R : List Kind}
    {r : Bool} (hw : Win inp i (.symbol "-" :: (a.toks 11 ++ t :: R)))
    (ht : suffixStart r t = false)
    (hl : UnOp.argLevel .neg a = 11) : widthAt inp i = false := by
  obtain ⟨k, hk, -⟩ := Expr.toks_head a 11
  obtain ⟨ks, hks⟩ := List.head?_eq_some_iff.1 hk
  rw [hks] at hw
  by_cases hn : ∃ v, k = .number v
  · obtain ⟨v, rfl⟩ := hn
    have hnl := Expr.numLead_of_head a v (Expr.head12_of_head11 a v (by rw [hks]; rfl))
    have hb : (UnOp.neg == UnOp.neg) = true := rfl
    have ha : ∃ q w, a = .num q w := by
      cases a with
      | num q w => exact ⟨q, w, rfl⟩
      | _ => simp [UnOp.argLevel, hb, hnl, postfixLevel] at hl
    obtain ⟨q, w, rfl⟩ := ha
    have hks' : ks = [] := by
      simp [Expr.toks, Expr.level, postfixLevel] at hks; exact hks.2
    subst hks'
    refine widthAt_of hw (.inr ?_)
    have h2 : (tokenAt inp (i + 2)).kind = t := hw.kind 2 (by simp)
    rw [h2]; rintro rfl; simp [suffixStart] at ht
  · refine widthAt_of hw (.inl fun v hv => hn ⟨v, hv⟩)

/-! `minusCheck` passes when `widthAt` is false or the operator is no `-`. -/
theorem Runs.minusCheck {ctx : Ctx} {i : Nat} {op : UnOp} {t : Token}
    (h : (op == .neg && widthAt ctx.input i) = false) :
    Runs (Parse.minusCheck op t) ctx i i (fun _ => True) := by
  unfold Parse.minusCheck
  refine Runs.bind (Q := fun s : St => s.next = i) (fun hh => ⟨⟨i, hh⟩, rfl, rfl⟩) fun s hs => ?_
  refine Runs.bind (Q := (· = ctx)) (fun _ => ⟨ctx, rfl, rfl⟩) fun c hc => ?_
  subst hc
  simp only [hs, h, Bool.false_eq_true, ite_false]
  exact Runs.pure trivial


/-! The prefix operators `ops`, in reverse order, around `u`. -/
def wrap (ops : List (Pos × UnOp)) (u : Expr) : Expr := ops.foldl (fun a x => .unary x.1 x.2 a) u

theorem wrap_erase (ops : List (Pos × UnOp)) :
    ∀ (n : Node) (u : Expr), n.expr.erase = u.erase →
      (ops.foldl (fun (a : Node) (x : Pos × UnOp) => match x with
        | (p, op) => (⟨.unary p op a.expr, a.height + 1⟩ : Node)) n).expr.erase =
        (wrap ops u).erase ∧
      (ops.foldl (fun (a : Node) (x : Pos × UnOp) => match x with
        | (p, op) => (⟨.unary p op a.expr, a.height + 1⟩ : Node)) n).height =
        n.height + ops.length := by
  induction ops with
  | nil => intro n u h; exact ⟨h, by simp⟩
  | cons x ops ih =>
    intro n u h
    obtain ⟨p, op⟩ := x
    have := ih ⟨.unary p op n.expr, n.height + 1⟩ (.unary p op u) (by simp [Expr.erase, h])
    simp only [List.foldl_cons, wrap] at this ⊢
    exact ⟨this.1, by rw [this.2]; simp; omega⟩

theorem wrap_congr (ops : List (Pos × UnOp)) :
    ∀ (x y : Expr), x.erase = y.erase → (wrap ops x).erase = (wrap ops y).erase := by
  induction ops with
  | nil => intro x y h; exact h
  | cons o ops ih =>
    intro x y h
    exact ih _ _ (by simp [Expr.erase, h])

/-! The precondition of `Runs.unary` on `u`. -/
def UGoal (u : Expr) : Prop :=
  ∀ cu, cu ≤ 11 → (u.level < cu ∨ 11 ≤ u.level) → u.printable = true →
    (∀ x, (x.toks 0).length < (u.toks cu).length → EGoal x) →
    (∀ x, (x.toks 0).length < (u.toks cu).length → NGoal x) →
    ∀ (ctx : Ctx) (i f : Nat) (t : Kind) (R : List Kind) (ops : List (Pos × UnOp)),
    Win ctx.input i (u.toks cu ++ t :: R) → (ctx.records = false → u.bare = false) →
    suffixStart ctx.records t = false → t ≠ .symbol "::" →
    4 * (u.toks cu).length ≤ f + 1 →
    Runs (unary f ops) ctx i (i + (u.toks cu).length)
      (fun n => n.expr.erase = (wrap ops u).erase ∧ n.height ≤ (u.toks cu).length + ops.length)

theorem Runs.unary_post (u : Expr) (hl : u.level ≠ 11) : UGoal u := by
  intro cu hcu hseed hp hIH hN ctx i f t R ops hw hb ht ht2 hf
  have h11 : u.toks cu = u.toks 12 := by
    rw [Expr.toks_paren, Expr.toks_paren (ctx := 12)]
    by_cases h : u.level < cu
    · simp [h, (by omega : u.level < 12)]
    · have : ¬ u.level < 12 := by omega
      simp [h, this]
  rw [h11] at hw hf hIH hN ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by have := Expr.toks11_length u; omega⟩
  obtain ⟨k, hk, hpk⟩ := Expr.toks_head11 u
  obtain ⟨ks, hks⟩ := List.head?_eq_some_iff.1 hk
  have hk0 : (tokenAt ctx.input i).kind = k := by
    have := hw; rw [hks] at this; exact this.head
  rw [Parse.unary]
  refine Runs.peek_bind ?_
  simp only [unOp_pstart (hk0 ▸ hpk), isKw_pstart (hk0 ▸ hpk), Bool.false_eq_true, ite_false]
  refine Runs.bind (Runs.postfix_end u hp hIH hN ctx i f t R hw hb ht ht2 (by omega)) ?_
  rintro ⟨n, pl⟩ ⟨hn, _⟩
  simp only at hn
  refine Runs.pure ?_
  have := wrap_erase ops n u hn.1
  exact ⟨this.1, by rw [this.2]; have := hn.2; omega⟩

theorem Runs.unary (u : Expr) : UGoal u := by
  induction u using Expr.ind with
  | case5 p op a iha =>
    intro cu hcu hseed hp hIH hN ctx i f t R ops hw hb ht ht2 hf
    have hT : (Expr.unary p op a).toks cu = .symbol op.text :: a.toks (op.argLevel a) := by
      rw [Expr.toks_paren, ite_eq_right (by simp [Expr.level, unaryLevel]; omega)]
      simp [Expr.toks]
    rw [hT] at hw hf hIH hN ⊢
    simp only [List.length_cons] at hf hIH hN ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Expr.printable] at hp
    rw [Parse.unary]
    refine Runs.peek_bind ?_
    simp only [unOp_text hw.head]
    have hal : op.argLevel a = 11 ∨ op.argLevel a = 13 := by
      have key : ∀ c : Bool, (if c = true then postfixLevel + 1 else unaryLevel) = 11 ∨
          (if c = true then postfixLevel + 1 else unaryLevel) = 13 := by
        intro c; cases c <;> simp [postfixLevel, unaryLevel]
      exact key _
    rcases hal with hal | hal
    · rw [hal] at hw hf hIH hN ⊢
      refine Runs.bind (Runs.minusCheck ?_) fun _ _ => ?_
      · by_cases hop : op = .neg
        · subst hop
          have := widthAt_unary (by simpa [UnOp.text] using hw) ht hal
          simp [this]
        · cases op <;> first | rfl | exact absurd rfl hop
      refine Runs.bump_bind ?_
      refine Runs.mono (Runs.idx (by omega) (iha 11 (Nat.le_refl _) (by omega) hp
        (fun x hx => hIH x (by omega))
        (fun x hx => hN x (by omega)) ctx (i + 1) f t R _ hw.tail hb ht ht2 (by omega))) ?_
      intro n hn
      refine ⟨?_, by simp only [List.length_cons] at hn; omega⟩
      rw [hn.1]
      exact wrap_congr ops _ _ (by simp [Expr.erase])
    · have hpar : a.toks 13 = .symbol "(" :: (a.toks 0 ++ [.symbol ")"]) := by
        rw [Expr.toks_paren]; have := Expr.level_le a; simp [(by omega : a.level < 13)]
      rw [hal, hpar] at hw hf hIH hN ⊢
      simp only [List.length_cons, List.length_append, List.length_nil] at hf hIH hN ⊢
      have hw' : Win ctx.input i
          (.symbol op.text :: .symbol "(" :: (a.toks 0 ++ .symbol ")" :: t :: R)) := by
        simpa using hw
      refine Runs.bind (Runs.minusCheck ?_) fun _ _ => ?_
      · have : widthAt ctx.input i = false := widthAt_of hw' (.inl fun v h => by cases h)
        simp [this]
      refine Runs.bump_bind ?_
      have hw1 := hw'.tail
      have hps : PStart (tokenAt ctx.input (i + 1)).kind := by rw [hw1.head]; rfl
      have hw3 := hw1.tail.drop.tail
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [Parse.unary]
      refine Runs.peek_bind ?_
      simp only [unOp_pstart hps, isKw_pstart hps, Bool.false_eq_true, ite_false]
      refine Runs.idx (j := i + 1 + ((a.toks 0).length + 2)) (by omega)
        (Runs.bind (j := i + 1 + ((a.toks 0).length + 2))
          (Q := fun r => Res a ((a.toks 0).length + 2) r.1) ?_ ?_)
      · obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
        refine Runs.postfix_base (T := (a.toks 0).length + 2) (pl := false)
          (Runs.idx (by omega) (Runs.primary_paren (hIH a (by omega)) hp ctx (i + 1) f _ hw1
            (by omega))) ?_
        intro n f' hn hf'
        subst hf'
        refine Runs.mono (Runs.suffixes_stop ?_) fun r hr => by subst hr; exact hn
        have : i + 1 + ((a.toks 0).length + 2) = i + 1 + 1 + (a.toks 0).length + 1 := by omega
        rw [this, hw3.head]
        exact ht
      · rintro ⟨n, pl⟩ hn
        try simp only [pure_bind]
        refine Runs.pure ?_
        have := wrap_erase (((tokenAt ctx.input i).pos, op) :: ops) n a hn.1
        have h2 : n.height ≤ (a.toks 0).length + 2 := hn.2
        refine ⟨?_, by rw [this.2]; simp only [List.length_cons]; omega⟩
        rw [this.1]
        exact wrap_congr ops _ _ (by simp [Expr.erase])
  | case6 p op => exact Runs.unary_post _ (by simp [Expr.level]; have := BinOp.level_lt op; omega)
  | case17 p ps r =>
    intro cu hcu _ hp hIH hN ctx i f t R ops hw _ ht ht2 hf
    have hT : (Expr.fnType p ps r).toks cu = (TypeExpr.fn p ps r).toks := by
      rw [Expr.toks_paren, ite_eq_right (by simp [Expr.level, unaryLevel]; omega)]
      simp [Expr.toks, TypeExpr.toks]
    rw [hT] at hw hf hIH hN ⊢
    have hlen : (TypeExpr.fn p ps r).toks.length =
        (argToks (ps.map FnParam.toks)).length + r.toks.length + 4 := by
      rw [TypeExpr.toks_fn]; simp; omega
    rw [hlen] at hf ⊢
    simp only [Expr.printable, Bool.and_eq_true] at hp
    have hty : ∀ t', t'.toks.length ≤ (TypeExpr.fn p ps r).toks.length →
        TGoal t' ∧ CGoal t' := fun t' h => Runs.type_of _ hIH t' h
    rw [TypeExpr.toks_fn] at hw
    simp only [List.cons_append, List.append_assoc] at hw
    simp only [suffixStart, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at ht
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.unary]
    refine Runs.peek_bind ?_
    have hun : unOp (tokenAt ctx.input i) = none := by
      unfold unOp; simp [isSym, hw.head, UnOp.text]
    simp only [hun, isKw, hw.head, beq_self_eq_true, ite_true]
    refine Runs.bind (Runs.fnHead ps (fun m t' h =>
      ⟨(hty t' (by have := FnParam.toks_mem h; omega)).1, FnParam.printable_mem hp.1 h⟩)
      ctx i f _ hw (by omega)) fun rs hrs => ?_
    have hw2 : Win ctx.input (i + (argToks (ps.map FnParam.toks)).length + 4)
        (r.toks ++ t :: R) := by
      have := hw.tail.tail.drop.tail.tail
      have e : i + 1 + 1 + (argToks (ps.map FnParam.toks)).length + 1 + 1 =
          i + (argToks (ps.map FnParam.toks)).length + 4 := by omega
      rw [e] at this
      exact this
    have hr := hty r (by omega)
    refine Runs.idx (j := i + (argToks (ps.map FnParam.toks)).length + 4 + r.toks.length)
      (by omega) (Runs.bind (Runs.fnTypes_any hr.1 hr.2 hp.2 ctx _ f t R []
      hw2 (TAfter.of_ne ht.1.1.2 ht.1.1.1 ht2) (by omega)) ?_)
    rintro res ⟨⟨xr, xh⟩, hx, hx1, hx2⟩
    simp only [fnFold, List.foldl_nil] at hx
    subst hx
    simp only [pure_bind]
    refine Runs.pure ?_
    have hn : (Expr.fnType (tokenAt ctx.input i).pos (rs.map (·.1)) xr).erase =
        (Expr.fnType p ps r).erase := by
      simp only [Expr.erase, hx1, List.map_map, Function.comp_def]
      rw [← hrs.1]
    have hh : height (xh :: rs.map (·.2)) ≤
        (argToks (ps.map FnParam.toks)).length + r.toks.length + 4 := by
      refine Nat.le_trans (height_le (B := (argToks (ps.map FnParam.toks)).length +
        r.toks.length) ?_) (by omega)
      intro y hy
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | ⟨m', hm', rfl⟩
      · simp only at hx2; omega
      · have := hrs.2 m' hm'; omega
    have := wrap_erase ops ⟨_, height (xh :: rs.map (·.2))⟩ _ hn
    exact ⟨this.1, by rw [this.2]; simp only; omega⟩
  | _ => exact Runs.unary_post _ (by simp [Expr.level, postfixLevel])


/-! ## Infix operators -/

/-! The context of the left operand of `op`. -/
def lhsLevel (op : BinOp) : Nat := if op.associative then op.level else op.level + 1

/-! An infix operator with its position and its right operand. -/
abbrev Pair := Pos × BinOp × Expr

/-! The left-nested binary nodes of `u` and the pairs `ps`. -/
def bfold (u : Expr) (ps : List Pair) : Expr := ps.foldl (fun a q => .binary q.1 q.2.1 a q.2.2) u

def pairToks (ps : List Pair) : List Kind :=
  ps.flatMap fun q => .symbol q.2.1.text :: q.2.2.toks (q.2.1.level + 1)

/-!
The left spine of `e` in the context `c`: the operand that the prefix parser reads, its context,
and the infix operators that follow it.
-/
def spine : Expr → Nat → Expr × Nat × List Pair
  | .binary p op l r, c =>
    if c ≤ op.level then
      let s := spine l (lhsLevel op)
      (s.1, s.2.1, s.2.2 ++ [(p, op, r)])
    else (.binary p op l r, c, [])
  | e, c => (e, c, [])

/-! Each pair binds at least as tight as each pair after it. -/
def Desc (ps : List Pair) : Prop := ps.Pairwise fun a b => lhsLevel b.2.1 ≤ a.2.1.level

theorem lhsLevel_ge (op : BinOp) : op.level ≤ lhsLevel op := by
  unfold lhsLevel; split <;> omega

theorem lhsLevel_le (op : BinOp) : lhsLevel op ≤ 11 := by
  have := BinOp.level_lt op; unfold lhsLevel; split <;> omega

theorem spine_spec (e : Expr) : ∀ c, 1 ≤ c → c ≤ 11 →
    bfold (spine e c).1 (spine e c).2.2 = e ∧
    e.toks c = (spine e c).1.toks (spine e c).2.1 ++ pairToks (spine e c).2.2 ∧
    (∀ q ∈ (spine e c).2.2, c ≤ q.2.1.level) ∧ Desc (spine e c).2.2 ∧
    ((spine e c).1.level < (spine e c).2.1 ∨ 11 ≤ (spine e c).1.level) ∧
    (spine e c).2.1 ≤ 11 ∧
    (e.printable = true → (spine e c).1.printable = true ∧
      ∀ q ∈ (spine e c).2.2, q.2.2.printable = true) := by
  induction e using Expr.ind with
  | case6 p op l r ihl _ =>
    intro c hc1 hc
    by_cases hle : c ≤ op.level
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ihl (lhsLevel op)
        (by have := BinOp.level_pos op; have := lhsLevel_ge op; omega) (lhsLevel_le op)
      simp only [spine, hle, ite_true]
      refine ⟨?_, ?_, ?_, ?_, h5, h6, ?_⟩
      · simp [bfold, List.foldl_append] at h1 ⊢; rw [h1]
      · rw [Expr.toks_paren, ite_eq_right (by simp [Expr.level]; omega)]
        simp only [Expr.toks, Nat.not_lt_zero, ite_false]
        rw [show (if op.associative = true then op.level else op.level + 1) = lhsLevel op
          from rfl, h2]
        simp [pairToks, List.flatMap_append]
      · intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · have := h3 q hq; have := lhsLevel_ge op; omega
        · exact hle
      · unfold Desc
        rw [List.pairwise_append]
        refine ⟨h4, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact h3 a ha
      · intro hp
        simp only [Expr.printable, Bool.and_eq_true] at hp
        obtain ⟨hu, hq⟩ := h7 hp.1
        refine ⟨hu, fun q hq' => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hq'
        rcases hq' with hq' | rfl
        · exact hq q hq'
        · exact hp.2
    · simp only [spine, hle, ite_false]
      refine ⟨rfl, by simp [pairToks], by simp, List.Pairwise.nil,
        Or.inl (by simp [Expr.level]; omega), hc, fun hp => ⟨hp, by simp⟩⟩
  | case7 | case19 =>
    intro c hc1 hc
    refine ⟨rfl, by simp [pairToks, spine], by simp [spine], List.Pairwise.nil,
      Or.inl (by simp [spine, Expr.level]; omega), hc,
      fun hp => ⟨hp, by simp [spine]⟩⟩
  | _ =>
    intro c hc1 hc
    refine ⟨rfl, by simp [pairToks, spine], by simp [spine], List.Pairwise.nil,
      Or.inr (by simp [spine, Expr.level, unaryLevel, postfixLevel]), hc,
      fun hp => ⟨hp, by simp [spine]⟩⟩


/-! `operand` reads the kinds of `e` in the context `c` back to `e`. -/
def OGoal (e : Expr) (c : Nat) : Prop :=
  e.printable = true → ∀ ctx i t R f, Win ctx.input i (e.toks c ++ t :: R) →
    (ctx.records = false → e.bare = false) → AfterR ctx.records c t →
    4 * (e.toks c).length ≤ f →
    Runs (operand f c) ctx i (i + (e.toks c).length) (Res e (e.toks c).length)

theorem pairToks_cons (q : Pair) (ps : List Pair) :
    pairToks (q :: ps) = .symbol q.2.1.text :: (q.2.2.toks (q.2.1.level + 1) ++ pairToks ps) := by
  simp [pairToks]

/-! The kind after the pairs `ps`: the next operator or `t`. -/
theorem pairToks_next {r : Bool} (k : Nat) (ps : List Pair) (t : Kind) (R : List Kind)
    (hl : ∀ q ∈ ps, q.2.1.level < k) (ht : AfterR r k t) :
    ∃ t' R', pairToks ps ++ t :: R = t' :: R' ∧ AfterR r k t' := by
  cases ps with
  | nil => exact ⟨t, R, rfl, ht⟩
  | cons q ps =>
    refine ⟨_, _, by rw [pairToks_cons]; rfl, AfterR.of_true (After.op (hl q (by simp)))⟩

/-! The left spine of `bfold u ps` holds a record literal if `u` or a right operand holds one. -/
theorem bfold_bare (u : Expr) (ps : List Pair) :
    (bfold u ps).bare = (u.bare || ps.any (·.2.2.bare)) := by
  induction ps generalizing u with
  | nil => simp [bfold]
  | cons q ps ih =>
    have := ih (.binary q.1 q.2.1 u q.2.2)
    simp only [bfold, List.foldl_cons] at this ⊢
    rw [this]
    simp [Expr.bare, Bool.or_assoc]

theorem Runs.infixOps (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 10) (ps : List Pair)
    (hl : ∀ q ∈ ps, q.2.1.level = k) (h6 : k = 6 → ps.length ≤ 1)
    (hO : ∀ q ∈ ps, OGoal q.2.2 (k + 1) ∧ q.2.2.printable = true) :
    ∀ (x : Node) (x0 : Expr) (ctx : Ctx) (i f : Nat) (start : Pos) (t : Kind) (R : List Kind),
    x.expr.erase = x0.erase → Win ctx.input i (pairToks ps ++ t :: R) →
    (ctx.records = false → ∀ q ∈ ps, q.2.2.bare = false) → AfterR ctx.records k t →
    4 * (pairToks ps).length + 1 ≤ f →
    Runs (Parse.infixOps f k start x) ctx i (i + (pairToks ps).length)
      (fun n => n.expr.erase = (bfold x0 ps).erase ∧
        n.height ≤ x.height + (pairToks ps).length) := by
  induction ps with
  | nil =>
    intro x x0 ctx i f start t R hx hw _ ht hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.infixOps]
    refine Runs.peek_bind ?_
    rw [opAt_none (by rw [hw.head]; exact ht)]
    exact Runs.pure ⟨hx, by simp [pairToks]⟩
  | cons q ps ih =>
    intro x x0 ctx i f start t R hx hw hbs ht hf
    obtain ⟨p, op, r⟩ := q
    have hop : op.level = k := hl (p, op, r) (by simp)
    obtain ⟨hOr, hpr⟩ := hO (p, op, r) (by simp)
    simp only at hOr hpr
    specialize ih (fun q hq => hl q (by simp [hq]))
      (fun h => by have := h6 h; simp only [List.length_cons] at this; omega)
      (fun q hq => hO q (by simp [hq]))
    subst hop
    rw [pairToks_cons] at hw hf ⊢
    simp only [List.length_cons, List.length_append] at hf ⊢
    simp only [List.cons_append, List.append_assoc] at hw
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.infixOps]
    refine Runs.peek_bind ?_
    rw [opAt_text hw.head]
    simp only
    refine Runs.bump_bind ?_
    obtain ⟨t', R', hR, ht'⟩ := pairToks_next (op.level + 1) ps t R
      (fun q hq => by have := hl q (by simp [hq]); omega) (ht.mono (by omega))
    have hw1 := hw.tail
    rw [hR] at hw1
    refine Runs.bind (hOr hpr ctx (i + 1) t' R' f hw1 (fun h => hbs h (p, op, r) (by simp)) ht'
      (by omega)) fun rhs hrhs => ?_
    have hres : (Expr.binary start op x.expr rhs.expr).erase = (Expr.binary p op x0 r).erase := by
      simp [Expr.erase, hx, hrhs.1]
    have hh : height [x.height, rhs.height] ≤ x.height + (r.toks (op.level + 1)).length + 1 := by
      have := hrhs.2
      refine Nat.le_trans (height_le (B := x.height + (r.toks (op.level + 1)).length) ?_) (by omega)
      intro y hy; simp at hy; omega
    by_cases ha : op.associative = true
    · simp only [ha, ite_true]
      have hw2 := (hR ▸ hw1).drop
      refine Runs.idx (by omega) (Runs.mono (ih _ (.binary p op x0 r) ctx _ f start t R hres hw2
        (fun h q hq => hbs h q (by simp [hq])) ht (by omega)) ?_)
      intro n hn
      refine ⟨by simpa [bfold] using hn.1, ?_⟩
      have := hn.2; simp only at this
      omega
    · simp only [ha, Bool.false_eq_true, ite_false]
      have hk6 : op.level = 6 := by
        simp [BinOp.associative] at ha; exact ha
      have hps : ps = [] := by
        have := h6 hk6; simp only [List.length_cons] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hps
      simp only [pairToks, List.flatMap_nil, List.nil_append] at hR hw1 ⊢
      obtain ⟨rfl, rfl⟩ := List.cons.inj hR
      refine Runs.peek_bind ?_
      have hw2 := hw1.drop
      rw [opAt_none (by rw [hw2.head]; exact ht)]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      refine Runs.idx (by simp; omega) (Runs.pure ⟨by simpa [bfold] using hres, ?_⟩)
      simp only [List.length_nil]; omega


/-! The levels from `j - 1` down to `c`, the order of `climb`. -/
def levels (j c : Nat) : List Nat := (List.range (j - c)).map (fun x => j - 1 - x)

theorem levels_succ (j c : Nat) (h : c ≤ j) : levels (j + 1) c = j :: levels j c := by
  unfold levels
  rw [show j + 1 - c = (j - c) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.add_sub_cancel, Nat.sub_zero, List.cons.injEq,
    true_and]
  apply List.map_congr_left
  intro x hx
  simp only [List.mem_range] at hx
  simp only [Function.comp_apply]
  omega

theorem climb_eq (f c : Nat) (start : Pos) (x : Node) :
    climb (f + 1) c start x = (levels 11 c).foldlM (fun e k => Parse.infixOps f k start e) x := by
  rw [Parse.climb]; rfl

theorem split_level (j : Nat) : ∀ ps : List Pair, (∀ q ∈ ps, q.2.1.level ≤ j) → Desc ps →
    ∃ ps1 ps2, ps = ps1 ++ ps2 ∧ (∀ q ∈ ps1, q.2.1.level = j) ∧ (∀ q ∈ ps2, q.2.1.level < j) := by
  intro ps
  induction ps with
  | nil => intro _ _; exact ⟨[], [], rfl, by simp, by simp⟩
  | cons q ps ih =>
    intro hl hd
    unfold Desc at hd
    rw [List.pairwise_cons] at hd
    by_cases hq : q.2.1.level = j
    · obtain ⟨ps1, ps2, rfl, h1, h2⟩ := ih (fun b hb => hl b (by simp [hb])) hd.2
      refine ⟨q :: ps1, ps2, rfl, ?_, h2⟩
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hq
      · exact h1 b hb
    · have hq' : q.2.1.level < j := by have := hl q (by simp); omega
      refine ⟨[], q :: ps, rfl, by simp, ?_⟩
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hq'
      · have := hd.1 b hb; have := lhsLevel_ge b.2.1; omega

theorem Runs.levels (c : Nat) (hc : 1 ≤ c) (j : Nat) (hcj : c ≤ j) (hj : j ≤ 11) :
    ∀ (ps : List Pair) (x : Node) (x0 : Expr) (ctx : Ctx) (i f : Nat) (start : Pos) (t : Kind)
    (R : List Kind),
    (∀ q ∈ ps, c ≤ q.2.1.level ∧ q.2.1.level < j) → Desc ps →
    (∀ q ∈ ps, OGoal q.2.2 (q.2.1.level + 1) ∧ q.2.2.printable = true) →
    x.expr.erase = x0.erase → Win ctx.input i (pairToks ps ++ t :: R) →
    (ctx.records = false → ∀ q ∈ ps, q.2.2.bare = false) → AfterR ctx.records c t →
    4 * (pairToks ps).length + 1 ≤ f →
    Runs ((levels j c).foldlM (fun e k => Parse.infixOps f k start e) x) ctx i
      (i + (pairToks ps).length)
      (fun n => n.expr.erase = (bfold x0 ps).erase ∧
        n.height ≤ x.height + (pairToks ps).length) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = c + d := ⟨j - c, by omega⟩
  clear hcj
  induction d with
  | zero =>
    intro ps x x0 ctx i f start t R hl _ _ hx _ _ _ _
    have : ps = [] := by
      cases ps with
      | nil => rfl
      | cons q _ => have := hl q (by simp); omega
    subst this
    simp only [ParsePrint.levels, Nat.add_zero, Nat.sub_self, List.range_zero, List.map_nil,
      List.foldlM_nil]
    exact Runs.pure ⟨hx, by simp [pairToks]⟩
  | succ d ih =>
    intro ps x x0 ctx i f start t R hl hd hO hx hw hbs ht hf
    specialize ih (by omega)
    have hcj : c ≤ c + d := by omega
    generalize hj' : c + d = j at ih hcj
    rw [show c + (d + 1) = j + 1 by omega] at hl ⊢
    rw [levels_succ j c hcj, List.foldlM_cons]
    obtain ⟨ps1, ps2, rfl, h1, h2⟩ :=
      split_level j ps (fun q hq => by have := hl q hq; omega) hd
    unfold Desc at hd
    rw [List.pairwise_append] at hd
    have hp2 : pairToks (ps1 ++ ps2) = pairToks ps1 ++ pairToks ps2 := by
      simp [pairToks, List.flatMap_append]
    rw [hp2] at hw hf ⊢
    rw [List.append_assoc] at hw
    simp only [List.length_append] at hf ⊢
    obtain ⟨t', R', hR, ht'⟩ := pairToks_next j ps2 t R h2 (ht.mono (by omega))
    have hw1 := hw
    rw [hR] at hw1
    have h6 : j = 6 → ps1.length ≤ 1 := by
      intro h6
      match ps1, hd.1, h1 with
      | [], _, _ => simp
      | [_], _, _ => simp
      | a :: b :: _, hd1, h1' =>
        rw [List.pairwise_cons] at hd1
        have hab := hd1.1 b (by simp)
        have ha := h1' a (by simp)
        have hb := h1' b (by simp)
        have : b.2.1.associative = false := by
          simp [BinOp.associative, hb, h6]
        have : lhsLevel b.2.1 = j + 1 := by simp [lhsLevel, this, hb]
        omega
    refine Runs.bind (Runs.infixOps j (by omega) (by omega) ps1 h1 h6
      (fun q hq => by have := hO q (by simp [hq]); rw [h1 q hq] at this; exact this)
      x x0 ctx i f start t' R' hx hw1 (fun h q hq => hbs h q (by simp [hq])) ht' (by omega))
      fun y hy => ?_
    refine Runs.idx (by omega) (Runs.mono (ih ps2 y (bfold x0 ps1) ctx _ f start t R
      (fun q hq => ⟨(hl q (by simp [hq])).1, h2 q hq⟩) hd.2.1
      (fun q hq => hO q (by simp [hq])) hy.1 hw.drop (fun h q hq => hbs h q (by simp [hq])) ht
      (by omega)) ?_)
    intro n hn
    refine ⟨by simpa [bfold, List.foldl_append] using hn.1, by have := hy.2; omega⟩


theorem pairToks_mem {ps : List Pair} {q : Pair} (hq : q ∈ ps) :
    (q.2.2.toks (q.2.1.level + 1)).length + 1 ≤ (pairToks ps).length := by
  induction ps with
  | nil => cases hq
  | cons a ps ih =>
    rw [pairToks_cons]
    simp only [List.mem_cons] at hq
    simp only [List.length_cons, List.length_append]
    rcases hq with rfl | hq
    · omega
    · have := ih hq; omega

/-! ## Patterns -/

theorem Pattern.binderToks_eq (o : Option Ident) :
    Pattern.binderToks o = [.ident (Pattern.binderText o)] := by
  cases o <;> rfl

/-! A binder of a variant pattern: a name, or `_` for none. -/
theorem Runs.binder {ctx : Ctx} {i : Nat} {o : Option Ident} (ho : binderOk o = true)
    (hk : (tokenAt ctx.input i).kind = .ident (Pattern.binderText o)) :
    Runs Parse.binder ctx i (i + 1) (fun r => r.map Ident.erase = o.map Ident.erase) := by
  unfold Parse.binder
  refine Runs.peek_bind ?_
  simp only [hk]
  refine Runs.bump_bind (Runs.pure ?_)
  cases o with
  | none => rfl
  | some x =>
    simp only [binderOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at ho
    simp [Pattern.binderText, ho.2, Ident.erase]

/-! The kinds of the binders after the first, each after its `,`. -/
def binderRest (bs : List (Option Ident)) : List Kind :=
  bs.flatMap fun o => [.symbol ",", .ident (Pattern.binderText o)]

theorem argToks_binders (b : Option Ident) (bs : List (Option Ident)) :
    argToks ((b :: bs).map Pattern.binderToks) =
      .ident (Pattern.binderText b) :: binderRest bs := by
  induction bs generalizing b with
  | nil => simp [Print.argToks, binderRest, Pattern.binderToks_eq]
  | cons c cs ih =>
    have := ih c
    simp only [List.map_cons] at this
    simp only [List.map_cons, Print.argToks, List.intercalate_cons_cons] at this ⊢
    rw [this]
    simp [binderRest, Pattern.binderToks_eq]

/-! `binders` reads the binders `b :: bs` up to their `)`. -/
theorem Runs.binders (b : Option Ident) (bs : List (Option Ident))
    (hb : ∀ o ∈ b :: bs, binderOk o = true) :
    ∀ (ctx : Ctx) (i f : Nat) (R : List Kind) (acc : List (Option Ident)),
    Win ctx.input i (.ident (Pattern.binderText b) :: binderRest bs ++ .symbol ")" :: R) →
    bs.length + 1 ≤ f →
    Runs (Parse.binders f acc) ctx i (i + 2 * bs.length + 2)
      (fun r => r.map (·.map Ident.erase) =
        (acc.reverse ++ b :: bs).map (·.map Ident.erase)) := by
  induction bs generalizing b with
  | nil =>
    intro ctx i f R acc hw hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.binders]
    refine Runs.bind (Runs.acceptSym_false (by rw [hw.head]; simp)) fun x hx => ?_
    subst hx
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.binder (hb b (by simp)) hw.head) fun o ho => ?_
    refine Runs.bind (Runs.acceptSym_true (by simpa [binderRest] using hw.tail.head))
      fun x hx => ?_
    subst hx
    exact Runs.pure (by simp [ho])
  | cons c cs ih =>
    intro ctx i f R acc hw hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hw1 : Win ctx.input i (.ident (Pattern.binderText b) :: .symbol "," ::
        .ident (Pattern.binderText c) :: (binderRest cs ++ .symbol ")" :: R)) := by
      simpa [binderRest] using hw
    rw [Parse.binders]
    refine Runs.bind (Runs.acceptSym_false (by rw [hw1.head]; simp)) fun x hx => ?_
    subst hx
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.binder (hb b (by simp)) hw1.head) fun o ho => ?_
    refine Runs.bind (Runs.acceptSym_false (by rw [hw1.tail.head]; simp)) fun x hx => ?_
    subst hx
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.peek_bind ?_
    simp only [isSym, hw1.tail.head, beq_self_eq_true, ite_true]
    refine Runs.bump_bind ?_
    refine Runs.idx (by simp; omega) (Runs.mono (ih c (fun x hx => hb x (by simp_all))
      ctx (i + 1 + 1) f R (o :: acc) hw1.tail.tail (by simp at hf ⊢; omega)) ?_)
    intro r hr
    rw [hr]
    simp [ho]

/-! The end of a variant pattern after its variant name: the binders in parentheses, if any. -/
def bindersToks (bs : List (Option Ident)) : List Kind :=
  if bs.isEmpty then [] else .symbol "(" :: argToks (bs.map Pattern.binderToks) ++ [.symbol ")"]

theorem Pattern.toks_variant (p : Pos) (h : Option Ident) (t v : Ident)
    (bs : List (Option Ident)) : (Pattern.variant p h t v bs).toks =
      headToks h ++ [.ident t.name, .symbol "::", .ident v.name] ++ bindersToks bs := rfl

theorem binderRest_length (bs : List (Option Ident)) : (binderRest bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [binderRest] at ih ⊢; omega

theorem bindersToks_cons (b : Option Ident) (bs : List (Option Ident)) :
    bindersToks (b :: bs) = .symbol "(" :: .ident (Pattern.binderText b) :: binderRest bs ++
      [.symbol ")"] := by
  have := argToks_binders b bs
  simp only [List.map_cons] at this
  simp [bindersToks, this]

theorem bindersToks_length (bs : List (Option Ident)) : bs.length ≤ (bindersToks bs).length := by
  cases bs with
  | nil => simp [bindersToks]
  | cons b bs => simp [bindersToks_cons, binderRest_length]; omega

/-! The head of a kind list at an index that is equal to the index of the window. -/
theorem Win.head_eq {inp : Input} {i j : Nat} {k : Kind} {ks : List Kind} (h : Win inp i (k :: ks))
    (e : i = j) : (tokenAt inp j).kind = k := e ▸ h.head

/-! The kind after a pattern of an arm: `=>`, or the `|` before the next pattern (ADR 0054). -/
def PatEnd (t : Kind) : Prop := t = .symbol "=>" ∨ t = .symbol "|"

theorem PatEnd.arrow : PatEnd (.symbol "=>") := Or.inl rfl

theorem PatEnd.bar : PatEnd (.symbol "|") := Or.inr rfl

theorem PatEnd.paren {t : Kind} (h : PatEnd t) : t ≠ .symbol "(" := by
  rcases h with rfl | rfl <;> simp

theorem PatEnd.path {t : Kind} (h : PatEnd t) : t ≠ .symbol "::" := by
  rcases h with rfl | rfl <;> simp

/-! The end of a variant pattern after its binders is `(` or the end of the pattern, so no `::`. -/
theorem bindersToks_head {ctx : Ctx} {i : Nat} {bs : List (Option Ident)} {R : List Kind}
    {t : Kind} (ht : PatEnd t) (hw : Win ctx.input i (bindersToks bs ++ t :: R)) :
    (tokenAt ctx.input i).kind ≠ .symbol "::" := by
  cases bs with
  | nil =>
    simp only [bindersToks, List.isEmpty_nil, ite_true, List.nil_append] at hw
    rw [hw.head]; exact ht.path
  | cons b bs =>
    rw [bindersToks_cons] at hw
    simp only [List.cons_append] at hw
    rw [hw.head]; simp

/-! A part after a `::` of a variant pattern: a name that is not `_`. -/
theorem Runs.variantPart {ctx : Ctx} {i : Nat} {v : String}
    (hk : (tokenAt ctx.input i).kind = .ident v) (hv : v ≠ "_") :
    Runs Parse.variantPart ctx i (i + 1) (fun id => id.name = v) := by
  unfold Parse.variantPart
  refine Runs.peek_bind ?_
  simp only [hk, beq_iff_eq, hv, ite_false]
  exact Runs.bump_bind (Runs.pure rfl)

/-! The binders of a variant pattern in parentheses, or none. -/
theorem Runs.variantBinders {ctx : Ctx} {i f : Nat} {bs : List (Option Ident)} {R : List Kind}
    {t : Kind} (hbs : ∀ o ∈ bs, binderOk o = true) (ht : PatEnd t)
    (hw : Win ctx.input i (bindersToks bs ++ t :: R)) (hf : bs.length + 1 ≤ f) :
    Runs (Parse.variantBinders f) ctx i (i + (bindersToks bs).length)
      (fun r => r.map (·.map Ident.erase) = bs.map (·.map Ident.erase)) := by
  unfold Parse.variantBinders
  cases bs with
  | nil =>
    simp only [bindersToks, List.isEmpty_nil, ite_true, List.nil_append, List.length_nil]
      at hw ⊢
    refine Runs.bind (Runs.acceptSym_false (by rw [hw.head]; exact ht.paren)) fun x hx => ?_
    subst hx
    simp only [Bool.false_eq_true, ite_false]
    exact Runs.idx (by omega) (Runs.pure rfl)
  | cons b bs =>
    rw [bindersToks_cons] at hw ⊢
    simp only [List.cons_append, List.append_assoc] at hw
    refine Runs.bind (Runs.acceptSym_true hw.head) fun x hx => ?_
    subst hx
    simp only [ite_true]
    refine Runs.idx (by simp [binderRest_length]; omega) (Runs.mono (Runs.binders b bs hbs ctx _
      f (t :: R) [] (by simpa using hw.tail) (by simp at hf; omega)) ?_)
    intro r hr
    simpa using hr

/-! A variant pattern `E::V` after its first name: `::`, the variant name, and the binders. -/
theorem Runs.variantPattern {ctx : Ctx} {i f : Nat} {start : Pos} {ty : Ident} {v : String}
    {bs : List (Option Ident)} {R : List Kind} {t : Kind} (hv : v ≠ "_")
    (hbs : ∀ o ∈ bs, binderOk o = true) (ht : PatEnd t)
    (hw : Win ctx.input i (.symbol "::" :: .ident v :: (bindersToks bs ++ t :: R)))
    (hf : bs.length + 1 ≤ f) :
    Runs (Parse.variantPattern f start ty) ctx i (i + 2 + (bindersToks bs).length)
      (fun r => r.erase =
        .variant Pos.zero none ty.erase ⟨Pos.zero, v⟩ (bs.map (·.map Ident.erase))) := by
  unfold Parse.variantPattern
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_self_eq_true, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.variantPart hw.tail.head hv) fun y hy => ?_
  refine Runs.peek_bind ?_
  simp only [beq_iff_eq, bindersToks_head ht hw.tail.tail, ite_false]
  refine Runs.idx (j := i + 1 + 1 + (bindersToks bs).length) (by omega) ?_
  refine Runs.bind (Runs.variantBinders hbs ht hw.tail.tail hf) fun r hr => Runs.pure ?_
  simp [Pattern.erase, Ident.erase, hy, hr]

/-! A variant pattern `a::E::V` after its first name: `::`, two names with a `::`, binders. -/
theorem Runs.variantPattern3 {ctx : Ctx} {i f : Nat} {start : Pos} {ty : Ident} {t v : String}
    {bs : List (Option Ident)} {R : List Kind} {e : Kind} (ht : t ≠ "_") (hv : v ≠ "_")
    (hbs : ∀ o ∈ bs, binderOk o = true) (he : PatEnd e)
    (hw : Win ctx.input i (.symbol "::" :: .ident t :: .symbol "::" :: .ident v ::
      (bindersToks bs ++ e :: R)))
    (hf : bs.length + 1 ≤ f) :
    Runs (Parse.variantPattern f start ty) ctx i (i + 4 + (bindersToks bs).length)
      (fun r => r.erase = .variant Pos.zero (some ty.erase) ⟨Pos.zero, t⟩ ⟨Pos.zero, v⟩
        (bs.map (·.map Ident.erase))) := by
  unfold Parse.variantPattern
  refine Runs.peek_bind ?_
  simp only [isSym, hw.head, beq_self_eq_true, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.variantPart hw.tail.head ht) fun y hy => ?_
  refine Runs.peek_bind ?_
  simp only [hw.tail.tail.head, beq_self_eq_true, ite_true]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.variantPart hw.tail.tail.tail.head hv) fun z hz => ?_
  refine Runs.peek_bind ?_
  simp only [beq_iff_eq, bindersToks_head he hw.tail.tail.tail.tail, ite_false]
  refine Runs.idx (j := i + 1 + 1 + 1 + 1 + (bindersToks bs).length) (by omega) ?_
  refine Runs.bind (Runs.variantBinders hbs he hw.tail.tail.tail.tail hf) fun r hr => Runs.pure ?_
  simp [Pattern.erase, Ident.erase, hy, hz, hr]

/-! A pattern before the `=>` of its arm or a `|` (ADR 0054). -/
theorem Runs.pattern {q : Pattern} (hq : q.printable = true) {ctx : Ctx} {i f : Nat}
    {R : List Kind} {e : Kind} (hw : Win ctx.input i (q.toks ++ e :: R)) (he : PatEnd e)
    (hf : q.toks.length ≤ f) :
    Runs (Parse.pattern f) ctx i (i + q.toks.length) (fun r => r.erase = q.erase) := by
  unfold Parse.pattern
  refine Runs.peek_bind ?_
  cases q with
  | wild p =>
    simp only [Pattern.toks, List.cons_append, List.nil_append] at hw
    simp only [hw.head]
    refine Runs.bump_bind ?_
    simp only [beq_self_eq_true, ite_true]
    refine Runs.bind (Runs.pure rfl) fun r hr => Runs.pure ?_
    subst hr; rfl
  | bool p v =>
    simp only [Pattern.toks, List.cons_append, List.nil_append] at hw
    cases v <;> simp only [hw.head, boolean] <;> refine Runs.bump_bind ?_ <;>
      refine Runs.bind (Runs.pure rfl) fun r hr => Runs.pure ?_ <;> subst hr <;> rfl
  | int p neg v =>
    cases neg
    · simp only [Pattern.toks, Bool.false_eq_true, ite_false, List.nil_append,
        List.cons_append] at hw ⊢
      simp only [hw.head]
      refine Runs.bump_bind ?_
      refine Runs.bind (Runs.pure rfl) fun r hr => Runs.pure ?_
      subst hr; rfl
    · simp only [Pattern.toks, ite_true, List.cons_append] at hw ⊢
      simp only [hw.head]
      refine Runs.bump_bind (Runs.peek_bind ?_)
      simp only [hw.tail.head]
      refine Runs.bump_bind ?_
      refine Runs.bind (Runs.pure rfl) fun r hr => Runs.idx (by simp) (Runs.pure ?_)
      subst hr; rfl
  | variant p h t v bs =>
    have hq' : h.all partOk = true ∧ t.name ≠ "_" ∧ v.name ≠ "_" ∧
        ∀ o ∈ bs, binderOk o = true := by
      simp only [Pattern.printable, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hq
      exact ⟨hq.1.1.1.1.1, hq.1.1.1.2, hq.1.2, hq.2⟩
    obtain ⟨hh, ht_, hv_, hbs⟩ := hq'
    rw [Pattern.toks_variant] at hw hf ⊢
    cases h with
    | none =>
      simp only [Print.headToks, List.cons_append, List.nil_append] at hw hf ⊢
      simp only [hw.head]
      refine Runs.bump_bind ?_
      simp only [beq_iff_eq, ht_, ite_false]
      refine Runs.bind (Runs.variantPattern hv_ hbs he hw.tail ?_) fun r hr => ?_
      · have := bindersToks_length bs; simp at hf; omega
      · refine Runs.idx ?_ (Runs.pure ?_)
        · simp; omega
        · rw [hr]; simp [Pattern.erase, Ident.erase]
    | some a =>
      simp only [Option.all, partOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
      simp only [Print.headToks, List.cons_append, List.nil_append] at hw hf ⊢
      simp only [hw.head]
      refine Runs.bump_bind ?_
      simp only [beq_iff_eq, hh.2, ite_false]
      refine Runs.bind (Runs.variantPattern3 ht_ hv_ hbs he hw.tail ?_) fun r hr => ?_
      · have := bindersToks_length bs; simp at hf; omega
      · refine Runs.idx ?_ (Runs.pure ?_)
        · simp; omega
        · rw [hr]; simp [Pattern.erase, Ident.erase]

/-! ## The arms of a `match` -/

theorem Pattern.toks_head (q : Pattern) : ∃ k ks, q.toks = k :: ks ∧ k ≠ .symbol "}" := by
  cases q with
  | int p neg v => cases neg <;> simp [Pattern.toks]
  | bool p v => cases v <;> simp [Pattern.toks, boolean]
  | variant p h t v bs => cases h <;> simp [Pattern.toks, Print.headToks]
  | wild => simp [Pattern.toks]

theorem Arm.toks_mk (qs : List Pattern) (v : Expr) :
    (Arm.mk qs v).toks = Pattern.listToks qs ++ .symbol "=>" :: (v.toks 0 ++ [.symbol ","]) := by
  simp [Arm.toks]

/-! The kinds of an arm are part of the kinds of the arms. -/
theorem armsToks_mem {as : List Arm} {q : List Pattern} {v : Expr} (h : Arm.mk q v ∈ as) :
    (v.toks 0).length + 2 ≤ (as.map Arm.toks).flatten.length := by
  induction as with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp only [List.map_cons, List.flatten_cons, List.length_append, Arm.toks_mk,
        List.length_cons]
      omega
    · have := ih h
      simp only [List.map_cons, List.flatten_cons, List.length_append]
      omega

/-! A pattern that a list can hold has no `S001` of a list (ADR 0054). -/
theorem patternError_none {q : Pattern} (h : q.listed = true) : patternError q = none := by
  cases q with
  | wild => simp [Pattern.listed] at h
  | variant p hd t v bs =>
    simp only [Pattern.listed, List.all_eq_true, Option.isNone_iff_eq_none] at h
    have : bs.findSome? id = none :=
      List.findSome?_eq_none_iff.mpr fun o ho => by simpa using h o ho
    simp [patternError, this]
  | int => rfl
  | bool => rfl

theorem listError_none {r : List Pattern} (h : r.length ≤ 1 ∨ r.all Pattern.listed = true) :
    listError r = none := by
  match r, h with
  | [], _ => rfl
  | [_], _ => rfl
  | q :: q' :: rs, h =>
    simp only [List.length_cons, List.all_eq_true] at h
    rcases h with h | h
    · omega
    · simp only [listError]
      exact List.findSome?_eq_none_iff.mpr fun x hx => patternError_none (h x hx)

/-! The parsed patterns of an arm erase to printable patterns, so the list has no `S001`. -/
theorem listError_erase {r qs : List Pattern} (he : r.map Pattern.erase = qs.map Pattern.erase)
    (h : (qs.length == 1 || qs.all Pattern.listed) = true) : listError r = none := by
  apply listError_none
  have hl : r.length = qs.length := by simpa using congrArg List.length he
  have ha : r.all Pattern.listed = qs.all Pattern.listed := by
    have := congrArg (·.all Pattern.listed) he
    simpa [List.all_map, Function.comp_def, Pattern.listed_erase] using this
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · left; omega
  · right; rw [ha]; exact h

/-!
`patterns` reads the patterns `q :: qs` of an arm with `|` between two, then its `=>` (ADR 0054).
The check of the list passes for each list that erases to the patterns read.
-/
theorem Runs.patterns : ∀ (qs : List Pattern) (q : Pattern), q.printable = true →
    (∀ x ∈ qs, x.printable = true) →
    ∀ (ctx : Ctx) (i f : Nat) (R : List Kind) (acc : List Pattern),
    Win ctx.input i (q.toks ++ (Pattern.barToks qs ++ .symbol "=>" :: R)) →
    q.toks.length + (Pattern.barToks qs).length + 1 ≤ f →
    (∀ r : List Pattern, r.map Pattern.erase =
      acc.reverse.map Pattern.erase ++ (q :: qs).map Pattern.erase → listError r = none) →
    Runs (Parse.patterns f acc) ctx i (i + q.toks.length + (Pattern.barToks qs).length + 1)
      (fun r => r.map Pattern.erase =
        acc.reverse.map Pattern.erase ++ (q :: qs).map Pattern.erase)
  | [], q, hq, _, ctx, i, f, R, acc, hw, hf, hc => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Pattern.barToks, List.nil_append, List.length_nil, Nat.add_zero] at hw hf ⊢
    rw [Parse.patterns]
    refine Runs.bind (Runs.pattern hq hw PatEnd.arrow (by omega)) fun p hp => ?_
    have w1 := hw.drop
    refine Runs.peek_bind ?_
    simp only [isSym, w1.head, beq_iff_eq, Kind.symbol.injEq, ite_true]
    refine Runs.bump_bind ?_
    have hr : listError (p :: acc).reverse = none := hc _ (by simp [hp])
    simp only [hr]
    exact Runs.pure (by simp [hp])
  | q' :: qs, q, hq, hqs, ctx, i, f, R, acc, hw, hf, hc => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Pattern.barToks, List.cons_append, List.append_assoc, List.length_cons,
      List.length_append] at hw hf ⊢
    rw [Parse.patterns]
    refine Runs.bind (Runs.pattern hq hw PatEnd.bar (by omega)) fun p hp => ?_
    have w1 := hw.drop
    refine Runs.peek_bind ?_
    simp only [isSym, w1.head, beq_self_eq_true, ite_true]
    refine Runs.bump_bind ?_
    have ih := Runs.patterns qs q' (hqs q' (by simp)) (fun x hx => hqs x (by simp [hx])) ctx
      (i + q.toks.length + 1) f R (p :: acc) w1.tail (by omega)
      (fun r hr => hc r (by rw [hr]; simp [hp]))
    refine Runs.idx (by omega) (Runs.mono ih fun r hr => ?_)
    rw [hr]; simp [hp]

/-! `arms` reads the arms `as` up to the `}` of the `match`. -/
theorem Runs.arms (as : List Arm)
    (hE : ∀ q v, Arm.mk q v ∈ as → EGoal v ∧ (Arm.mk q v).printable = true) :
    ∀ (ctx : Ctx) (i f B : Nat) (R : List Kind) (acc : List (Arm × Nat)),
    Win ctx.input i ((as.map Arm.toks).flatten ++ .symbol "}" :: R) →
    4 * (as.map Arm.toks).flatten.length + 1 ≤ f →
    (as.map Arm.toks).flatten.length ≤ B → (∀ x ∈ acc, x.2 ≤ B) →
    Runs (Parse.arms f acc) ctx i (i + (as.map Arm.toks).flatten.length + 1)
      (fun r => r.map (fun x => x.1.erase) = acc.reverse.map (fun x => x.1.erase) ++
        as.map Arm.erase ∧ ∀ x ∈ r, x.2 ≤ B) := by
  induction as with
  | nil =>
    intro ctx i f B R acc hw hf _ hacc
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.arms]
    refine Runs.bind (Runs.acceptSym_true (by simpa using hw.head)) fun b hb => ?_
    subst hb
    exact Runs.pure ⟨by simp, fun x hx => hacc x (by simpa using hx)⟩
  | cons a as ih =>
    intro ctx i f B R acc hw hf hB hacc
    obtain ⟨qs, v⟩ := a
    obtain ⟨hEv, hpa⟩ := hE qs v (by simp)
    simp only [Arm.printable, Bool.and_eq_true] at hpa
    obtain ⟨⟨⟨hne, hq⟩, hl⟩, hpv⟩ := hpa
    -- The precondition gives an arm at least one pattern.
    obtain ⟨q, qs, rfl⟩ : ∃ q qs', qs = q :: qs' := by
      cases qs with
      | nil => simp at hne
      | cons q qs => exact ⟨q, qs, rfl⟩
    simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hq
    specialize ih fun q' v' h => hE q' v' (by simp [h])
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.map_cons, List.flatten_cons, Arm.toks_mk, Pattern.listToks,
      List.length_append, List.length_cons, List.length_nil] at hw hf hB ⊢
    simp only [List.append_assoc, List.cons_append] at hw
    obtain ⟨k, ks, hks, hk⟩ := Pattern.toks_head q
    rw [Parse.arms]
    refine Runs.bind (Runs.acceptSym_false (by rw [hks] at hw; rw [hw.head]; exact hk))
      fun b hb => ?_
    subst hb
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.patterns qs q hq.1 hq.2 ctx i f _ [] hw (by omega)
      (fun r hr => listError_erase (qs := q :: qs) (by simpa using hr) hl)) fun ps hp => ?_
    have w1 := (hw.drop (a := q.toks)).drop.tail
    refine Runs.bind (hEv hpv ctx _ _ _ f w1 After.comma (by omega)) fun n hn => ?_
    have w2 := w1.drop
    refine Runs.bind (Runs.acceptSym_false (by rw [w2.head]; simp)) fun b hb => ?_
    subst hb
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.peek_bind ?_
    simp only [isSym, w2.head, beq_self_eq_true, ite_true]
    refine Runs.bump_bind ?_
    refine Runs.idx (by omega) (Runs.mono (ih ctx _ f B R ((.mk ps n.expr, n.height) :: acc)
      w2.tail (by omega) (by omega) ?_) ?_)
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have := hn.2; simp only; omega
      · exact hacc x hx
    · rintro r ⟨hr, hh⟩
      refine ⟨?_, hh⟩
      rw [hr]
      simp [Arm.erase, hp, hn.1]

/-! ## Expressions -/

theorem Runs.operand (e : Expr) (c : Nat) (hc1 : 1 ≤ c) (hc : c ≤ 11)
    (hIH : ∀ x, (x.toks 0).length < (e.toks c).length → EGoal x)
    (hO : ∀ x c', 1 ≤ c' → c' ≤ 11 → (x.toks c').length < (e.toks c).length → OGoal x c')
    (hN : ∀ x, (x.toks 0).length < (e.toks c).length → NGoal x) :
    OGoal e c := by
  intro hp ctx i t R f hw hb ht hf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := spine_spec e c hc1 hc
  generalize spine e c = s at h1 h2 h3 h4 h5 h6 h7
  obtain ⟨u, cu, ps⟩ := s
  simp only at h1 h2 h3 h4 h5 h6 h7
  obtain ⟨hpu, hpq⟩ := h7 hp
  subst h1
  have hbu : ctx.records = false → u.bare = false := fun h => by
    have := hb h; rw [bfold_bare] at this
    simp only [Bool.or_eq_false_iff] at this; exact this.1
  have hbs : ctx.records = false → ∀ q ∈ ps, q.2.2.bare = false := fun h q hq => by
    have := hb h; rw [bfold_bare] at this
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at this
    exact Bool.eq_false_iff.mpr (this.2 q hq)
  rw [h2] at hw hf hIH hO hN ⊢
  simp only [List.length_append] at hf hIH hO hN ⊢
  rw [List.append_assoc] at hw
  obtain ⟨k, hk, -⟩ := Expr.toks_head u cu
  have hTu : 1 ≤ (u.toks cu).length := by
    obtain ⟨ks, hks⟩ := List.head?_eq_some_iff.1 hk; simp [hks]
  obtain ⟨t', R', hR, ht'⟩ := pairToks_next 11 ps t R (fun q _ => BinOp.level_lt _)
    (ht.mono hc)
  have hw1 := hw
  rw [hR] at hw1
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.operand]
  refine Runs.peek_bind ?_
  refine Runs.bind (Runs.unary u cu h6 h5 hpu (fun x hx => hIH x (by omega))
    (fun x hx => hN x (by omega)) ctx i f t' R' []
    hw1 hbu ht'.1 ht'.2.1 (by omega)) fun n hn => ?_
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [climb_eq]
  have hO' : ∀ q ∈ ps, OGoal q.2.2 (q.2.1.level + 1) ∧ q.2.2.printable = true := by
    intro q hq
    refine ⟨hO _ _ (by omega) (by have := BinOp.level_lt q.2.1; omega) ?_, hpq q hq⟩
    have := pairToks_mem hq; omega
  refine Runs.idx (by omega) (Runs.mono (Runs.levels c hc1 11 hc (Nat.le_refl _) ps n u ctx _ f
    _ t R (fun q hq => ⟨h3 q hq, BinOp.level_lt _⟩) h4 hO' (by simpa [wrap] using hn.1) hw.drop
    hbs ht (by omega)) ?_)
  intro m hm
  refine ⟨hm.1, ?_⟩
  have := hn.2; have := hm.2; simp only [List.length_nil] at *; omega

/-!
The first kind of an expression is no keyword `w` outside the starts `true`, `false`, and `fn`.
At a level of 1 or more, a conditional has parentheses. Thus `if` and `match` are not first.
-/
theorem Expr.head_post_ne_kw (e : Expr) (hl : e.level = 12) (c : Nat) {w : String}
    (hw : w ∉ ["true", "false", "fn"]) : (e.toks c).head? ≠ some (.keyword w) := by
  obtain ⟨k, hk, hpk⟩ := Expr.toks_head11 e
  rw [Expr.toks_paren] at hk ⊢
  split
  · simp
  · simp only [hl, Nat.lt_irrefl, ite_false] at hk
    rw [hk]
    intro he
    simp only [Option.some.injEq] at he
    subst he
    simp_all [PStart]

theorem Expr.toks_head_ne_kw (e : Expr) {w : String} (hw : w ∉ ["true", "false", "fn"]) :
    ∀ c, 1 ≤ c → (e.toks c).head? ≠ some (.keyword w) := by
  induction e using Expr.ind with
  | case5 p op a _ =>
    intro c _; rw [Expr.toks_paren]; split
    · simp
    · simp [Expr.toks]
  | case6 p op l r ihl _ =>
    intro c hc; rw [Expr.toks_paren]; split
    · simp
    · have := ihl (lhsLevel op) (by have := BinOp.level_pos op; have := lhsLevel_ge op; omega)
      simp only [Expr.toks, Nat.not_lt_zero, ite_false]
      rw [show (if op.associative = true then op.level else op.level + 1) = lhsLevel op
        from rfl, List.head?_append]
      obtain ⟨k, hk, -⟩ := Expr.toks_head l (lhsLevel op)
      rw [hk] at this ⊢
      simpa using this
  | case7 | case19 =>
    intro c hc; rw [Expr.toks_paren, ite_eq_left (by simp [Expr.level]; omega)]; simp
  | case17 =>
    intro c _; rw [Expr.toks_paren]; split
    · simp
    · simp only [Expr.toks, Nat.not_lt_zero, ite_false, List.cons_append, List.head?_cons,
        ne_eq, Option.some.injEq, Kind.keyword.injEq]
      rintro rfl; simp at hw
  | _ => exact fun c _ => Expr.head_post_ne_kw _ (by simp [Expr.level, postfixLevel]) c hw

theorem Expr.toks_one (e : Expr) (h : 1 ≤ e.level) : e.toks 1 = e.toks 0 := by
  rw [Expr.toks_paren, ite_eq_right (by omega)]

/-!
`expr` reads a conditional, an `if` or a `match`. It ends at its `}`, so the lemma needs no
condition on the kind after it.
-/
theorem Runs.expr_cond (e : Expr) (hIH : ∀ x, (x.toks 0).length < (e.toks 0).length → EGoal x)
    (hl : e.level = 0) (hp : e.printable = true) (ctx : Ctx) (i : Nat) (t : Kind)
    (R : List Kind) (f : Nat) (hw : Win ctx.input i (e.toks 0 ++ t :: R))
    (hf : 4 * (e.toks 0).length + 1 ≤ f) :
    Runs (expr f) ctx i (i + (e.toks 0).length) (Res e (e.toks 0).length) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.expr]
  refine Runs.withReader ?_
  refine Runs.peek_bind ?_
  try dsimp only
  by_cases hm : ∃ p s as, e = .match p s as
  · obtain ⟨p, s, as, rfl⟩ := hm
    simp only [Expr.printable, Bool.and_eq_true, Arm.printableAll_eq, List.all_eq_true] at hp
    obtain ⟨hps, hpa⟩ := hp
    have hT : (Expr.match p s as).toks 0 = .keyword "match" :: .symbol "(" :: (s.toks 0 ++
        .symbol ")" :: .symbol "{" :: ((as.map Arm.toks).flatten ++ [.symbol "}"])) := by
      simp [Expr.toks]
    rw [hT] at hw hf hIH ⊢
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hIH ⊢
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    simp only [isKw, hw.head, beq_self_eq_true, ite_true]
    refine Runs.bump_bind (Runs.sym_bind hw.tail.head ?_)
    have w1 := hw.tail.tail
    refine Runs.bind (hIH s (by omega) hps _ _ _ _ f w1 (After.close (Or.inl rfl)) (by omega))
      fun ns hns => ?_
    have w2 := w1.drop
    refine Runs.sym_bind w2.head (Runs.sym_bind w2.tail.head ?_)
    have w3 := w2.tail.tail
    have hEa : ∀ q v, Arm.mk q v ∈ as → EGoal v ∧ (Arm.mk q v).printable = true :=
      fun q v h => ⟨hIH v (by have := armsToks_mem h; omega), hpa _ h⟩
    refine Runs.bind (Runs.arms as hEa _ _ f ((s.toks 0).length +
      (as.map Arm.toks).flatten.length) _ [] w3 (by omega) (by omega) (by simp))
      fun ms hms => ?_
    refine Runs.idx (by omega) (Runs.pure ⟨?_, ?_⟩)
    · have h1 := hms.1
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at h1
      simp [Expr.erase, hns.1, List.map_map, Function.comp_def, h1]
    · have := hns.2
      refine Nat.le_trans (height_le (B := (s.toks 0).length +
        (as.map Arm.toks).flatten.length) ?_) (by omega)
      intro x hx
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · omega
      · exact hms.2 y hy
  by_cases hc : ∃ p c y n, e = .cond p c y n
  · obtain ⟨p, c, y, n, rfl⟩ := hc
    simp only [Expr.printable, Bool.and_eq_true] at hp
    obtain ⟨⟨hpc, hpy⟩, hpn⟩ := hp
    have hT : (Expr.cond p c y n).toks 0 = .keyword "if" :: .symbol "(" :: (c.toks 0 ++
        .symbol ")" :: .symbol "{" :: (y.toks 0 ++ .symbol "}" :: .keyword "else" ::
        .symbol "{" :: (n.toks 0 ++ [.symbol "}"]))) := by
      simp [Expr.toks]
    rw [hT] at hw hf hIH ⊢
    simp only [List.length_cons, List.length_append, List.length_nil] at hf hIH ⊢
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hw
    simp only [isKw, hw.head, beq_self_eq_true, ite_true]
    have hEc := hIH c (by omega)
    have hEy := hIH y (by omega)
    have hEn := hIH n (by omega)
    have hcl : ∀ s : String, s = ")" ∨ s = "}" → After 0 (.symbol s) := by
      rintro s (rfl | rfl)
      · exact After.close (Or.inl rfl)
      · exact After.sym (fun op => by cases op <;> decide) (by decide)
    refine Runs.bump_bind ?_
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.ifChain]
    refine Runs.sym_bind hw.tail.head ?_
    have w1 := hw.tail.tail
    refine Runs.bind (hEc hpc _ _ _ _ f w1 (hcl _ (Or.inl rfl)) (by omega)) fun nc hnc => ?_
    have w2 := w1.drop
    refine Runs.sym_bind w2.head (Runs.sym_bind w2.tail.head ?_)
    have w3 := w2.tail.tail
    refine Runs.bind (hEy hpy _ _ _ _ f w3 (hcl _ (Or.inr rfl)) (by omega)) fun ny hny => ?_
    have w4 := w3.drop
    refine Runs.sym_bind w4.head (Runs.kw_bind w4.tail.head (Runs.peek_bind ?_))
    -- The printer writes the `else` arm in braces, so the chain ends after one link.
    have hif : ∀ j, (tokenAt ctx.input j).kind = .symbol "{" →
        isKw "if" (tokenAt ctx.input j) = false := fun j h => by unfold isKw; rw [h]; decide
    simp only [hif _ w4.tail.tail.head, Bool.false_eq_true, ite_false]
    refine Runs.symOr_bind w4.tail.tail.head ?_
    have w5 := w4.tail.tail.tail
    refine Runs.bind (hEn hpn _ _ _ _ f w5 (hcl _ (Or.inr rfl)) (by omega)) fun nn hnn => ?_
    have w6 := w5.drop
    refine Runs.sym_bind w6.head (Runs.idx (by omega) (Runs.pure ?_))
    simp only [condFold, List.foldl]
    refine ⟨?_, ?_⟩
    · simp [Expr.erase, hnc.1, hny.1, hnn.1]
    · have := hnc.2; have := hny.2; have := hnn.2
      refine Nat.le_trans (height_le (B := (c.toks 0).length + (y.toks 0).length +
        (n.toks 0).length) ?_) (by omega)
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · exfalso
    cases e with
    | binary _ op => simp [Expr.level] at hl; have := BinOp.level_pos op; omega
    | _ => simp_all [Expr.level, unaryLevel, postfixLevel]

/-!
`operand` reads an expression in parentheses in the context 1. No suffix and no infix operator
follow the `)`.
-/
theorem Runs.operand_paren (x : Expr) (hE : EGoal x) (hp : x.printable = true) (ctx : Ctx)
    (i f : Nat) (t : Kind) (R : List Kind)
    (hw : Win ctx.input i (.symbol "(" :: (x.toks 0 ++ .symbol ")" :: t :: R)))
    (ht : AfterR ctx.records 1 t) (hf : 4 * (x.toks 0).length + 7 ≤ f) :
    Runs (Parse.operand f 1) ctx i (i + ((x.toks 0).length + 2))
      (Res x ((x.toks 0).length + 2)) := by
  have h0 := hw.head
  have hps : PStart (tokenAt ctx.input i).kind := by rw [h0]; rfl
  have hw3 := hw.tail.drop.tail
  have ht3 : (tokenAt ctx.input (i + 1 + (x.toks 0).length + 1)).kind = t := hw3.head
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.operand]
  refine Runs.peek_bind ?_
  refine Runs.bind (Q := Res x ((x.toks 0).length + 2)) (j := i + ((x.toks 0).length + 2)) ?_
    fun n hn => ?_
  · obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.unary]
    refine Runs.peek_bind ?_
    simp only [unOp_pstart hps, isKw_pstart hps, Bool.false_eq_true, ite_false]
    refine Runs.bind (Q := fun r => Res x ((x.toks 0).length + 2) r.1)
      (j := i + ((x.toks 0).length + 2)) ?_ ?_
    · obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      refine Runs.postfix_base (T := (x.toks 0).length + 2) (pl := false)
        (Runs.idx (by omega) (Runs.primary_paren hE hp ctx i f _ hw
          (by omega))) ?_
      intro n f' hn hf'
      subst hf'
      refine Runs.mono (Runs.suffixes_stop ?_) fun r hr => by subst hr; exact hn
      have : i + ((x.toks 0).length + 2) = i + 1 + (x.toks 0).length + 1 := by omega
      rw [this, ht3]
      exact ht.1
    · rintro ⟨n, pl⟩ hn
      exact Runs.pure hn
  · obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [climb_eq]
    have hw4 : Win ctx.input (i + ((x.toks 0).length + 2)) (pairToks [] ++ t :: R) := by
      have : i + ((x.toks 0).length + 2) = i + 1 + (x.toks 0).length + 1 := by omega
      rw [this]
      simpa [pairToks] using hw3
    have hp0 : (pairToks []).length = 0 := by
      simp only [pairToks, List.flatMap_nil, List.length_nil]
    refine Runs.idx (by omega) (Runs.mono (Runs.levels 1 (Nat.le_refl _) 11 (by decide)
      (Nat.le_refl _) [] n x ctx _ f _ t R (by simp) List.Pairwise.nil (by simp) hn.1 hw4
      (fun _ _ h => by simp at h) ht (by omega)) ?_)
    intro m hm
    have h1 := hn.2
    have h2 := hm.2
    exact ⟨hm.1, by omega⟩

/-!
`boundNode` reads a bound of a loop header (F85) in its print context `e.boundLevel`, then `..` or
the `{` of the body. A conditional reads as an expression, which ends at its `}`. A bound with a
record literal on its spine prints in parentheses. Each other bound reads with no record literal.
-/
theorem Runs.boundNode_of (e : Expr)
    (hIH : ∀ x, (x.toks 0).length < (e.toks 0).length → EGoal x) (hE : EGoal e)
    (hO : 1 ≤ e.level → OGoal e 1) : NGoal e := by
  intro hp ctx i t R f hw ht hf
  have hat : AfterR false 1 t := by
    rcases ht with rfl | rfl <;>
      exact ⟨by simp [suffixStart], by decide, fun op _ => by cases op <;> decide⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.boundNode]
  refine Runs.peek_bind ?_
  by_cases hl0 : e.level = 0
  · have hb : e.bare = false := by
      cases e with
      | binary _ op => simp [Expr.level] at hl0; have := BinOp.level_pos op; omega
      | _ => simp_all [Expr.level, Expr.bare, unaryLevel, postfixLevel]
    have hbl : e.boundLevel = 0 := by simp [Expr.boundLevel, hb]
    rw [hbl] at hw hf ⊢
    have hkw : (isKw "if" (tokenAt ctx.input i) || isKw "match" (tokenAt ctx.input i)) = true := by
      cases e with
      | cond =>
        have h0 : (tokenAt ctx.input i).kind = .keyword "if" := hw.head' (by simp [Expr.toks])
        simp [isKw, h0]
      | «match» =>
        have h0 : (tokenAt ctx.input i).kind = .keyword "match" := hw.head' (by simp [Expr.toks])
        simp [isKw, h0]
      | binary _ op => simp [Expr.level] at hl0; have := BinOp.level_pos op; omega
      | _ => simp [Expr.level, unaryLevel, postfixLevel] at hl0
    simp only [hkw, ite_true]
    exact Runs.expr_cond e hIH hl0 hp ctx i t R f hw (by omega)
  · have hl : 1 ≤ e.level := by omega
    by_cases hb : e.bare = true
    · have hbl : e.boundLevel = 13 := by simp [Expr.boundLevel, hb, postfixLevel]
      have hpar : e.toks 13 = .symbol "(" :: (e.toks 0 ++ [.symbol ")"]) := by
        rw [Expr.toks_paren]; have := Expr.level_le e; simp [(by omega : e.level < 13)]
      rw [hbl, hpar] at hw hf ⊢
      simp only [List.length_cons, List.length_append, List.length_nil] at hf ⊢
      have hw' : Win ctx.input i (.symbol "(" :: (e.toks 0 ++ .symbol ")" :: t :: R)) := by
        simpa using hw
      have hkw : (isKw "if" (tokenAt ctx.input i) || isKw "match" (tokenAt ctx.input i)) =
          false := by simp [isKw, hw'.head]
      simp only [hkw, Bool.false_eq_true, ite_false]
      refine Runs.withReader ?_
      exact Runs.idx (by omega) (Runs.mono (Runs.operand_paren e hE hp _ i f t R hw' hat
        (by omega)) fun n hn => ⟨hn.1, by have := hn.2; omega⟩)
    · have hbl : e.boundLevel = 0 := by simp [Expr.boundLevel, hb]
      rw [hbl] at hw hf ⊢
      have h1 := Expr.toks_one e hl
      obtain ⟨k, hk, -⟩ := Expr.toks_head e 0
      have hk0 : (tokenAt ctx.input i).kind = k := by
        obtain ⟨ks, hks⟩ := List.head?_eq_some_iff.1 hk
        have := hw; rw [hks] at this; exact this.head
      have hne : ∀ w ∈ ["if", "match"], k ≠ .keyword w := by
        intro w hw
        have := Expr.toks_head_ne_kw e (w := w) (by simp at hw; rcases hw with rfl | rfl <;> decide)
          1 (Nat.le_refl _)
        rw [h1, hk] at this; simpa using this
      have hkw : (isKw "if" (tokenAt ctx.input i) || isKw "match" (tokenAt ctx.input i)) =
          false := by
        simp [isKw, hk0, hne "if" (by simp), hne "match" (by simp)]
      simp only [hkw, Bool.false_eq_true, ite_false]
      refine Runs.withReader ?_
      have := hO hl hp { ctx with records := false } i t R f (by rw [h1]; exact hw)
        (fun _ => by simpa using hb) hat (by rw [h1]; omega)
      rw [h1] at this
      exact this

theorem Runs.expr (e : Expr) (hIH : ∀ x, (x.toks 0).length < (e.toks 0).length → EGoal x)
    (hO : 1 ≤ e.level → OGoal e 1) : EGoal e := by
  intro hp ctx i t R f hw ht hf
  by_cases hl0 : e.level = 0
  · exact Runs.expr_cond e hIH hl0 hp ctx i t R f hw hf
  have hl : 1 ≤ e.level := by omega
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.expr]
  refine Runs.withReader ?_
  refine Runs.peek_bind ?_
  try dsimp only
  have h1 := Expr.toks_one e hl
  obtain ⟨k, hk, -⟩ := Expr.toks_head e 0
  obtain ⟨ks, hks⟩ := List.head?_eq_some_iff.1 hk
  have hk0 : (tokenAt ctx.input i).kind = k := by
    have := hw; rw [hks] at this; exact this.head
  have hne : ∀ w ∈ ["if", "match"], k ≠ .keyword w := by
    intro w hw
    have := Expr.toks_head_ne_kw e (w := w) (by simp at hw; rcases hw with rfl | rfl <;> decide)
      1 (Nat.le_refl _)
    rw [h1, hks] at this; simpa using this
  simp only [isKw, hk0, beq_iff_eq, hne "if" (by simp), hne "match" (by simp), ite_false]
  have := hO hl hp { ctx with records := true } i t R f (by rw [h1]; exact hw)
    (fun h => by simp at h) (ht.mono (by omega)) (by rw [h1]; omega)
  rw [h1] at this
  exact this

/-!
Each expression satisfies `EGoal`, `OGoal`, and `NGoal`, by induction on the number of its kinds.
-/
theorem goals (n : Nat) :
    (∀ x, (x.toks 0).length < n → EGoal x) ∧
    (∀ x c, 1 ≤ c → c ≤ 11 → (x.toks c).length < n → OGoal x c) ∧
    (∀ x, (x.toks 0).length < n → NGoal x) := by
  induction n with
  | zero =>
    exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have hO : ∀ x c, 1 ≤ c → c ≤ 11 → (x.toks c).length ≤ n → OGoal x c := by
      intro x c hc1 hc hn
      exact Runs.operand x c hc1 hc (fun y hy => ih.1 y (by omega))
        (fun y c' h1 h2 hy => ih.2.1 y c' h1 h2 (by omega)) (fun y hy => ih.2.2 y (by omega))
    have hE : ∀ x, (x.toks 0).length < n + 1 → EGoal x := by
      intro x hx
      refine Runs.expr x (fun y hy => ih.1 y (by omega)) fun hl => hO x 1 (Nat.le_refl _)
        (by decide) ?_
      rw [Expr.toks_one x hl]; omega
    refine ⟨hE, fun x c hc1 hc hx => hO x c hc1 hc (by omega), fun x hx => ?_⟩
    exact Runs.boundNode_of x (fun y hy => ih.1 y (by omega)) (hE x hx) fun hl =>
      hO x 1 (Nat.le_refl _) (by decide) (by rw [Expr.toks_one x hl]; omega)

/-!
The expression lemma: `expr` reads the kinds of a printable expression back to it, up to
positions. It reads exactly its kinds. Its height is at most the number of its kinds.
-/
theorem Runs.expr_print (e : Expr) : EGoal e := (goals _).1 e (Nat.lt_succ_self _)

theorem Runs.operand_print (e : Expr) (c : Nat) (hc1 : 1 ≤ c) (hc : c ≤ 11) : OGoal e c :=
  (goals _).2.1 e c hc1 hc (Nat.lt_succ_self _)

/-! The bound lemma: `boundNode` reads the kinds of a printable bound back to it. -/
theorem Runs.boundNode_print (e : Expr) : NGoal e := (goals _).2.2 e (Nat.lt_succ_self _)


/-! ## Outermost expressions and types -/

/-! `value` reads an outermost expression. Its height is at most the syntax depth. -/
theorem Runs.value (e : Expr) (hp : e.printable = true) (ctx : Ctx) (i f : Nat) (t : Kind)
    (R : List Kind) (hw : Win ctx.input i (e.toks 0 ++ t :: R)) (ht : After 0 t)
    (hf : 4 * (e.toks 0).length + 1 ≤ f) (hd : (e.toks 0).length ≤ ctx.depth) :
    Runs (Parse.value f) ctx i (i + (e.toks 0).length) (fun v => v.erase = e.erase) := by
  unfold Parse.value
  refine Runs.peek_bind ?_
  refine Runs.bind (Runs.expr_print e hp ctx i t R f hw ht hf) fun n hn => ?_
  exact Runs.bind (Runs.checkHeight (Nat.le_trans hn.2 hd)) fun _ _ => Runs.pure hn.1

theorem Runs.type (ty : TypeExpr) : TGoal ty :=
  (Runs.type_of _ (fun x _ => Runs.expr_print x) ty (Nat.le_refl _)).1

/-! A type, then a kind that can follow a type (`TAfter`). -/
theorem Runs.type_end (ty : TypeExpr) (hp : ty.printable = true) (ctx : Ctx) (i f : Nat)
    (u : Kind) (R : List Kind) (hw : Win ctx.input i (ty.toks ++ u :: R))
    (hu : TAfter u) (hf : 4 * ty.toks.length ≤ f) :
    Runs (typeExpr f) ctx i (i + ty.toks.length)
      (fun r => r.1.erase = ty.erase ∧ r.2 ≤ ty.toks.length) :=
  TGoal.type_end (Runs.type ty) hp ctx i f u R hw hu (by omega)

/-! `typeTop` reads an outermost type. Its height is at most the syntax depth. -/
theorem Runs.typeTop (ty : TypeExpr) (hp : ty.printable = true) (ctx : Ctx) (i f : Nat)
    (u : Kind) (R : List Kind) (hw : Win ctx.input i (ty.toks ++ u :: R))
    (hu : TAfter u) (hf : 4 * ty.toks.length ≤ f)
    (hd : ty.toks.length ≤ ctx.depth) :
    Runs (Parse.typeTop f) ctx i (i + ty.toks.length) (fun r => r.erase = ty.erase) := by
  unfold Parse.typeTop
  refine Runs.peek_bind ?_
  refine Runs.bind (Runs.type_end ty hp ctx i f u R hw hu hf) ?_
  rintro ⟨ty', h⟩ ⟨hty, hh⟩
  exact Runs.bind (Runs.checkHeight (Nat.le_trans hh hd)) fun _ _ => Runs.pure hty


/-! ## Expression statements -/

/-! The first kind of a statement that starts with a postfix form: a name or `@`. -/
def PostHead (k : Kind) : Prop := (∃ n, k = .ident n) ∨ k = .symbol "@"

theorem PostHead.ne_kw {w : String} (h : PostHead (.keyword w)) : False := by
  rcases h with ⟨_, h⟩ | h <;> cases h

theorem PostHead.sym {s : String} (h : PostHead (.symbol s)) : s = "@" := by
  rcases h with ⟨_, h⟩ | h <;> cases h; rfl

/-!
An expression statement that starts with a name or `@`: the statement parser reads a postfix
form, then the infix operators with `climb`.
-/
theorem Runs.postfix_climb (e : Expr) (hp : e.printable = true)
    (hid : ∃ k, (e.toks 0).head? = some k ∧ PostHead k) (ctx : Ctx) (i f : Nat) (t : Kind)
    (R : List Kind) (hw : Win ctx.input i (e.toks 0 ++ t :: R)) (ht : After 1 t)
    (hf : 4 * (e.toks 0).length ≤ f) (hRec : ctx.records = true) :
    ∃ T1, T1 ≤ (e.toks 0).length ∧
      ((tokenAt ctx.input (i + T1)).kind = t ∨
        ∃ op : BinOp, (tokenAt ctx.input (i + T1)).kind = .symbol op.text) ∧
      Runs (postfixExpr f) ctx i (i + T1) (fun r => r.1.height ≤ T1 ∧
        ∀ start, Runs (climb f 1 start r.1) ctx (i + T1) (i + (e.toks 0).length)
          (Res e (e.toks 0).length)) := by
  obtain ⟨k0, hnm, hpk⟩ := hid
  have hl : 1 ≤ e.level := by
    cases e with
    | cond => simp [Expr.toks] at hnm; subst hnm; exact hpk.ne_kw.elim
    | «match» => simp [Expr.toks] at hnm; subst hnm; exact hpk.ne_kw.elim
    | binary _ op => exact BinOp.level_pos op
    | _ => simp [Expr.level, unaryLevel, postfixLevel]
  have h01 := Expr.toks_one e hl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := spine_spec e 1 (Nat.le_refl _) (by decide)
  rw [h01] at h2
  generalize spine e 1 = s at h1 h2 h3 h4 h5 h6 h7
  obtain ⟨u, cu, ps⟩ := s
  simp only at h1 h2 h3 h4 h5 h6 h7
  obtain ⟨hpu, hpq⟩ := h7 hp
  subst h1
  rw [h2] at hw hf hnm ⊢
  simp only [List.length_append] at hf ⊢
  rw [List.append_assoc] at hw
  obtain ⟨k, hk, -⟩ := Expr.toks_head u cu
  obtain ⟨ks, hks⟩ := List.head?_eq_some_iff.1 hk
  rw [hks, List.cons_append, List.head?_cons] at hnm
  cases hnm
  have hu11 : u.toks cu = u.toks 12 := by
    have hlv := Expr.level_le u
    rw [Expr.toks_paren] at hks ⊢
    rw [Expr.toks_paren (ctx := 12)]
    by_cases hlt : u.level < cu
    · simp [hlt] at hks
      obtain ⟨rfl, -⟩ := hks
      exact absurd hpk.sym (by decide)
    · have h10 : u.level ≠ 11 := by
        intro h10
        cases u with
        | unary _ op =>
          simp [hlt, Expr.toks] at hks
          obtain ⟨rfl, -⟩ := hks
          exact absurd hpk.sym (by cases op <;> decide)
        | fnType =>
          simp [hlt, Expr.toks] at hks
          obtain ⟨rfl, -⟩ := hks
          exact hpk.ne_kw.elim
        | binary _ op => have := BinOp.level_lt op; simp [Expr.level] at h10; omega
        | _ => simp [Expr.level, postfixLevel] at h10
      rw [ite_eq_right hlt, ite_eq_right (by omega)]
  rw [hu11] at hw hf ⊢
  obtain ⟨t', R', hR, ht'⟩ := pairToks_next 11 ps t R (fun q _ => BinOp.level_lt _)
    (ht.mono (by decide))
  have hw1 := hw
  rw [hR] at hw1
  refine ⟨(u.toks 12).length, by omega, ?_, ?_⟩
  · have := hw1.drop.head
    cases ps with
    | nil => left; simp only [pairToks, List.flatMap_nil, List.nil_append] at hR
             obtain ⟨rfl, -⟩ := List.cons.inj hR; exact this
    | cons q ps => right; rw [pairToks_cons] at hR; obtain ⟨rfl, -⟩ := List.cons.inj hR
                   exact ⟨q.2.1, this⟩
  · refine Runs.mono (Runs.postfix_end u hpu (fun x _ => Runs.expr_print x)
      (fun x _ => Runs.boundNode_print x) ctx i f t' R' hw1
      (fun h => by simp [hRec] at h) (by rw [hRec]; exact ht'.1) ht'.2.1 (by omega)) ?_
    rintro ⟨n, pl⟩ ⟨hn, -⟩
    refine ⟨hn.2, fun start => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by
      have := Expr.toks11_length u; omega⟩
    rw [climb_eq]
    have hO' : ∀ q ∈ ps, OGoal q.2.2 (q.2.1.level + 1) ∧ q.2.2.printable = true := fun q hq =>
      ⟨Runs.operand_print _ _ (by omega) (by have := BinOp.level_lt q.2.1; omega), hpq q hq⟩
    refine Runs.idx (by omega) (Runs.mono (Runs.levels 1 (Nat.le_refl _) 11 (by decide)
      (Nat.le_refl _) ps n u ctx _ f start t R (fun q hq => ⟨h3 q hq, BinOp.level_lt _⟩) h4 hO'
      hn.1 hw.drop (fun h => by simp [hRec] at h) (AfterR.of_true ht)
      (by have := Expr.toks11_length u; omega)) ?_)
    intro m hm
    refine ⟨hm.1, ?_⟩
    have := hn.2; have := hm.2; simp only at *; omega

end Silicon.Source.ParsePrint
