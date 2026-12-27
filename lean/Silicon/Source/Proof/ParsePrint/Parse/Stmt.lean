-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Proof.ParsePrint.Parse.Expr

/-!
The parser lemma of `parse_print` for statements and blocks.

`Runs.stmt_print` gives `SGoal s` for each statement `s`:

```lean
s.printable = true → Win ctx.input i (s.toks ++ t :: R) →
  t ≠ .keyword "else" → 4 * s.toks.length + 4 ≤ f → s.toks.length ≤ ctx.depth →
  Runs (stmt f) ctx i (i + s.toks.length) (fun s' => s'.erase = s.erase)
```

The parser reads exactly the kinds of `s`, and the result is `s` up to positions. The kind
after a statement is never `else`, so a `comptime if` without `else` stops after its block.
The fuel is linear in the number of kinds, so a block needs no more than four units of fuel
for each of its kinds.

The proof is an induction on the number of kinds. A statement that starts with a name or `@`
reads a postfix form. A place gives the flag `true`, and `=` or `:=` follows it. Another form starts
an expression statement.
-/
namespace Silicon.Source.ParsePrint

open Lex Parse Print

/-! ## Monad steps -/

/-!
A kind that starts the domain annotation `in d` after the type of a declaration (slice 6b). The
kind after an annotation, and after a type without one, is out of this set.
-/
def domainStart (k : Kind) : Bool := k == .keyword "in"

theorem Runs.noDomain {ctx : Ctx} {i : Nat} (h : domainStart (tokenAt ctx.input i).kind = false) :
    Runs domain ctx i i (· = none) := by
  unfold Parse.domain
  refine Runs.peek_bind ?_
  have h' : isKw "in" (tokenAt ctx.input i) = false := h
  simp only [h', Bool.false_eq_true, ite_false]
  exact Runs.pure rfl

theorem Ident.erase_of_name {a b : Ident} (h : a.name = b.name) : a.erase = b.erase := by
  simp [Ident.erase, h]

/-! `typeAnnotation` reads `:` and an outermost type. -/
theorem Runs.typeAnnotation (ty : TypeExpr) (hp : ty.printable = true) (ctx : Ctx) (i f : Nat)
    (u : Kind) (R : List Kind) (hw : Win ctx.input i (.symbol ":" :: (ty.toks ++ u :: R)))
    (hu : TAfter u) (hf : 4 * ty.toks.length ≤ f)
    (hd : ty.toks.length ≤ ctx.depth) :
    Runs (Parse.typeAnnotation f) ctx i (i + 1 + ty.toks.length)
      (fun r => r.erase = ty.erase) := by
  unfold Parse.typeAnnotation
  exact Runs.sym_bind hw.head (Runs.typeTop ty hp ctx (i + 1) f u R hw.tail hu hf hd)

/-! ## The first kind of an expression -/

/-!
The kinds that start the text of an expression. A function type starts with `fn`, and a
`match` with its keyword.
-/
def EHead (k : Kind) : Bool :=
  PStart k || match k with
    | .keyword w => w == "if" || w == "fn" || w == "match"
    | .symbol s => s == "!" || s == "~" || s == "-"
    | _ => false

theorem Expr.headKind (e : Expr) : ∀ c, ∃ k, (e.toks c).head? = some k ∧ EHead k := by
  have post : ∀ e : Expr, e.level = 12 → ∀ c, ∃ k, (e.toks c).head? = some k ∧ EHead k := by
    intro e hl c
    obtain ⟨k, h, hk⟩ := Expr.toks_head11 e
    rw [Expr.toks_paren] at h ⊢
    split
    · exact ⟨.symbol "(", rfl, rfl⟩
    · simp only [hl, Nat.lt_irrefl, ite_false] at h
      exact ⟨k, h, by simp [EHead, hk]⟩
  induction e using Expr.ind with
  | case5 p op a _ =>
    intro c; rw [Expr.toks_paren]; split
    · exact ⟨.symbol "(", rfl, rfl⟩
    · exact ⟨.symbol op.text, by simp [Expr.toks], by cases op <;> rfl⟩
  | case6 p op l r ihl _ =>
    intro c; rw [Expr.toks_paren]; split
    · exact ⟨.symbol "(", rfl, rfl⟩
    · obtain ⟨k, h, hk⟩ := ihl (if op.associative then op.level else op.level + 1)
      exact ⟨k, by simp [Expr.toks, List.head?_append, h], hk⟩
  | case7 =>
    intro c; rw [Expr.toks_paren]; split
    · exact ⟨.symbol "(", rfl, rfl⟩
    · exact ⟨.keyword "if", by simp [Expr.toks], rfl⟩
  | case17 =>
    intro c; rw [Expr.toks_paren]; split
    · exact ⟨.symbol "(", rfl, rfl⟩
    · exact ⟨.keyword "fn", by simp [Expr.toks], rfl⟩
  | case19 =>
    intro c; rw [Expr.toks_paren]; split
    · exact ⟨.symbol "(", rfl, rfl⟩
    · exact ⟨.keyword "match", by simp [Expr.toks], rfl⟩
  | _ => exact post _ (by simp [Expr.level, postfixLevel])

theorem EHead.ne_kw {k : Kind} (h : EHead k) {w : String}
    (hw : w ≠ "if" ∧ w ≠ "true" ∧ w ≠ "false" ∧ w ≠ "fn" ∧ w ≠ "match") :
    k ≠ .keyword w := by
  rintro rfl
  simp_all [EHead, PStart]

theorem EHead.ne_sym {k : Kind} (h : EHead k) {s : String}
    (hs : s ≠ "(" ∧ s ≠ "[" ∧ s ≠ "!" ∧ s ≠ "~" ∧ s ≠ "-" ∧ s ≠ "@") : k ≠ .symbol s := by
  rintro rfl
  simp_all [EHead, PStart]

theorem EHead.ne_eof {k : Kind} (h : EHead k) : k ≠ .eof := by
  rintro rfl
  simp [EHead, PStart] at h

theorem EHead.ne_ident {k : Kind} (h : EHead k) (_hn : ∀ n, k ≠ .ident n) :
    ∀ w, k ≠ .keyword w ∨ w = "if" ∨ w = "true" ∨ w = "false" ∨ w = "fn" ∨ w = "match" := by
  intro w
  by_cases hw : w = "if" ∨ w = "true" ∨ w = "false" ∨ w = "fn" ∨ w = "match"
  · exact Or.inr hw
  · exact Or.inl (EHead.ne_kw h (by simp_all))

theorem Expr.toks_noparen {e : Expr} {c : Nat} (h : ¬ e.level < c) : e.toks c = e.toks 0 := by
  rw [Expr.toks_paren, ite_eq_right_iff.2 (fun h' => absurd h' h)]

theorem Expr.noparen_of_ident {e : Expr} {c : Nat} {n : String}
    (hh : (e.toks c).head? = some (.ident n)) : ¬ e.level < c := by
  intro hl
  rw [Expr.toks_paren] at hh
  simp [hl] at hh

theorem head?_append_of {a b : List Kind} {k : Kind} (h : a.head? = some k) :
    (a ++ b).head? = some k := by
  cases a with
  | nil => simp at h
  | cons x xs => simpa using h

theorem head?_append_ne {a b : List Kind} (h : a ≠ []) : (a ++ b).head? = a.head? := by
  cases a with
  | nil => exact absurd rfl h
  | cons x xs => rfl

theorem Expr.toks_ne_nil (e : Expr) (c : Nat) : e.toks c ≠ [] := by
  obtain ⟨k, hk, -⟩ := Expr.toks_head e c
  intro h; rw [h] at hk; simp at hk

theorem Runs.map_bind {α β γ : Type} {m : P α} {g : α → β} {k : β → P γ} {ctx : Ctx}
    {i j l : Nat} {Q : α → Prop} {R : γ → Prop} (hm : Runs m ctx i j Q)
    (hk : ∀ a, Q a → Runs (k (g a)) ctx j l R) : Runs (g <$> m >>= k) ctx i l R := by
  rw [map_eq_pure_bind, bind_assoc]
  exact Runs.bind hm fun a ha => by rw [pure_bind]; exact hk a ha

/-! ## Statements -/

/-! `stmt` reads the kinds of `s` back to `s`, up to positions. -/
def SGoal (s : Stmt) : Prop :=
  ∀ (ctx : Ctx) (i f : Nat) (t : Kind) (R : List Kind), s.printable = true →
    Win ctx.input i (s.toks ++ t :: R) → t ≠ .keyword "else" → 4 * s.toks.length + 4 ≤ f →
    s.toks.length ≤ ctx.depth →
    Runs (stmt f) ctx i (i + s.toks.length) (fun s' => s'.erase = s.erase)

/-! The window of a statement, with its kinds as a list of single kinds and parts. -/
macro "norm_win" : tactic => `(tactic| simp only [Stmt.toks, ite_true, ite_false,
  Bool.false_eq_true, Option.map, Option.getD, List.cons_append, List.nil_append,
  List.singleton_append, List.append_assoc, List.length_cons, List.length_append,
  List.length_nil, List.length_singleton] at *)

theorem isSym_of {tok : Token} {s : String} {k : Kind} (h : tok.kind = k) :
    isSym s tok = decide (k = .symbol s) := by
  simp only [isSym, h, Kind.beq_eq]

theorem isKw_of {tok : Token} {s : String} {k : Kind} (h : tok.kind = k) :
    isKw s tok = decide (k = .keyword s) := by
  simp only [isKw, h, Kind.beq_eq]

/-! Each lemma reduces the checks of the parser on a known kind. -/
macro "reduce_checks" : tactic => `(tactic| simp only [↓reduceIte, Kind.symbol.injEq,
  Kind.keyword.injEq, reduceCtorEq, String.reduceEq, decide_false, decide_true,
  Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true, Bool.or_false,
  Bool.false_or, Bool.or_true, Bool.true_or])

theorem After.semi {c : Nat} : After c (.symbol ";") :=
  After.sym (fun op => by cases op <;> decide) (by decide)

theorem After.eq {c : Nat} : After c (.symbol "=") :=
  After.sym (fun op => by cases op <;> decide) (by decide)

theorem Win.head' {inp : Input} {i : Nat} {a R : List Kind} {k : Kind} (h : Win inp i (a ++ R))
    (ha : a.head? = some k) : (tokenAt inp i).kind = k := by
  cases a with
  | nil => simp at ha
  | cons x xs => simp only [List.head?_cons, Option.some.injEq] at ha; subst ha; exact h.head

/-! `domain` reads the annotation `in d`, or nothing before a kind out of `domainStart`. -/
theorem Runs.domain (dm : Option Ident) {ctx : Ctx} {i : Nat} {u : Kind} {R : List Kind}
    (hw : Win ctx.input i (Print.domainToks dm ++ u :: R)) (hu : domainStart u = false) :
    Runs Parse.domain ctx i (i + (Print.domainToks dm).length)
      (fun r => r.map Ident.erase = dm.map Ident.erase) := by
  cases dm with
  | none =>
    simp only [Print.domainToks, List.nil_append, List.length_nil, Nat.add_zero] at hw ⊢
    exact Runs.mono (Runs.noDomain (by rw [hw.head]; exact hu)) fun r hr => by simp [hr]
  | some d =>
    simp only [Print.domainToks, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at hw ⊢
    unfold Parse.domain
    refine Runs.peek_bind ?_
    simp only [isKw_of hw.head]
    reduce_checks
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
    exact Runs.idx (by omega) (Runs.pure (by simp [Ident.erase_of_name (b := d) hid]))

/-! The kind after a type: `in` of the annotation `dm`, else the kind `u` after it. -/
theorem Win.typeIn {inp : Input} {j : Nat} {ty : TypeExpr} (dm : Option Ident) {u : Kind}
    {R : List Kind} (hu : TAfter u)
    (w : Win inp j (.symbol ":" :: (ty.toks ++ (Print.domainToks dm ++ u :: R)))) :
    ∃ v R', Win inp j (.symbol ":" :: (ty.toks ++ v :: R')) ∧ TAfter v := by
  cases dm with
  | none => exact ⟨u, R, w, hu⟩
  | some d => exact ⟨.keyword "in", _, w, by decide⟩

theorem Runs.stmt_local (p : Pos) (m : Bool) (n : Ident) (ty : Option TypeExpr) (v : Expr) :
    SGoal (.local p m n ty v) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨hn, hty⟩, hv⟩ := hp
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  have hk : (tokenAt ctx.input i).kind = .keyword "let" := hw.head' (by simp [Stmt.toks])
  simp only [hk]
  refine Runs.bump_bind ?_
  have hm : ∀ R', Win ctx.input (i + 1) ((if m then [Kind.keyword "mut"] else []) ++
      .ident n.name :: R') →
      Runs (acceptKw "mut") ctx (i + 1) (i + 1 + (if m then 1 else 0)) (· = m) := by
    intro R' w
    cases m
    · exact Runs.acceptKw_false (by rw [w.head]; simp)
    · exact Runs.acceptKw_true w.head
  have hw1 : Win ctx.input (i + 1) ((if m then [Kind.keyword "mut"] else []) ++ .ident n.name ::
      (((ty.map fun t => .symbol ":" :: t.toks).getD []) ++ .symbol "=" :: (v.toks 0 ++
      .symbol ";" :: t :: R))) := by
    have e : (Stmt.local p m n ty v).toks ++ t :: R = .keyword "let" ::
        ((if m then [Kind.keyword "mut"] else []) ++ .ident n.name ::
        (((ty.map fun t => .symbol ":" :: t.toks).getD []) ++ .symbol "=" :: (v.toks 0 ++
        .symbol ";" :: t :: R))) := by
      simp [Stmt.toks]
    rw [e] at hw
    exact hw.tail
  refine Runs.bind (hm _ hw1) fun b hb => ?_
  subst b
  have hw2 := hw1.drop
  have hlm : (if m then [Kind.keyword "mut"] else []).length = if m then 1 else 0 := by
    cases m <;> rfl
  rw [hlm] at hw2
  refine Runs.bind (Runs.ident hw2.head) fun id hid => ?_
  have hw3 := hw2.tail
  have hT : (Stmt.local p m n ty v).toks.length = 1 + (if m then 1 else 0) + 1 +
      ((ty.map fun t => .symbol ":" :: t.toks).getD []).length + 1 + (v.toks 0).length + 1 := by
    cases m <;> simp [Stmt.toks] <;> omega
  rw [hT] at hf hd ⊢
  have tail : ∀ (o : Option TypeExpr) (j : Nat), o.map TypeExpr.erase = ty.map TypeExpr.erase →
      Win ctx.input j (.symbol "=" :: (v.toks 0 ++ .symbol ";" :: t :: R)) →
      j = i + 1 + (if m then 1 else 0) + 1 +
        ((ty.map fun t => .symbol ":" :: t.toks).getD []).length →
      Runs (sym "=" >>= fun _ => Parse.value f >>= fun v => symOr ";" (afterValue v) >>= fun _ =>
          Pure.pure (Stmt.local (tokenAt ctx.input i).pos m id o v)) ctx j
        (i + (1 + (if m then 1 else 0) + 1 +
          ((ty.map fun t => .symbol ":" :: t.toks).getD []).length + 1 + (v.toks 0).length + 1))
        (fun s' => s'.erase = (Stmt.local p m n ty v).erase) := by
    intro o j ho w hj
    refine Runs.sym_bind w.head ?_
    refine Runs.bind (Runs.value v hv ctx _ f _ _ w.tail After.semi (by omega) (by omega))
      fun v' hv' => ?_
    refine Runs.symOr_bind w.tail.drop.head (Runs.idx (by omega) (Runs.pure ?_))
    simp [Stmt.erase, Ident.erase_of_name (b := n) hid, hv', ho]
  refine Runs.peek_bind ?_
  cases ty with
  | none =>
    simp only [Option.map, Option.getD] at hw3 tail ⊢
    simp only [List.nil_append] at hw3
    simp only [isSym_of hw3.head]
    reduce_checks
    exact Runs.bind (Runs.pure (Q := (· = none)) rfl) fun o ho => tail o _ (by rw [ho]) hw3
      (by simp)
  | some ty =>
    simp only [Option.map, Option.getD, Option.all] at hw3 tail hty ⊢
    simp only [List.cons_append] at hw3
    simp only [isSym_of hw3.head]
    reduce_checks
    refine Runs.map_bind (Runs.typeAnnotation ty hty ctx _ f _ _ hw3 (by decide)
      (by simp at hf; omega) (by simp at hd; omega)) fun ty' hty' => ?_
    exact tail _ _ (by simp [hty']) hw3.tail.drop (by simp; omega)


/-! ## A register and its reset value -/

/-! An expression whose kinds are the one name `_` is that name. -/
theorem Expr.isWild_of_toks {v : Expr} (h : v.toks 0 = [.ident "_"]) : v.isWild = true := by
  have hm : ∀ k, k ∈ v.toks 0 → k = .ident "_" := by
    intro k hk; rw [h] at hk; simpa using hk
  cases v with
  | name p n =>
    simp [Expr.toks, Expr.level, postfixLevel] at h
    simp [Expr.isWild, h]
  | unary p op a => exact absurd (hm (.symbol op.text) (by simp [Expr.toks])) (by simp)
  | binary p op l r => exact absurd (hm (.symbol op.text) (by simp [Expr.toks])) (by simp)
  | num | bool | str => simp [Expr.toks] at h
  | cond => exact absurd (hm (.symbol "(") (by simp [Expr.toks])) (by simp)
  | call p g xs =>
    have hc : Kind.symbol ")" ∈ Expr.toks 0 (.call p g xs) := by
      rw [Expr.toks.eq_def]
      simp only [Nat.not_lt_zero, ite_false]
      split <;> simp
    exact absurd (hm _ hc) (by simp)
  | unit => exact absurd (hm (.symbol "(") (by simp [Expr.toks])) (by simp)
  | tuple => exact absurd (hm (.symbol "(") (by simp [Expr.toks])) (by simp)
  | fnType => exact absurd (hm (.symbol "(") (by simp [Expr.toks])) (by simp)
  | «match» => exact absurd (hm (.symbol "(") (by simp [Expr.toks])) (by simp)
  | builtin => exact absurd (hm (.symbol "(") (by simp [Expr.toks])) (by simp)
  | index => exact absurd (hm (.symbol "[") (by simp [Expr.toks])) (by simp)
  | range => exact absurd (hm (.symbol "[") (by simp [Expr.toks])) (by simp)
  | array => exact absurd (hm (.symbol "[") (by simp [Expr.toks])) (by simp)
  | arrayType => exact absurd (hm (.symbol "[") (by simp [Expr.toks])) (by simp)
  | field => exact absurd (hm (.symbol ".") (by simp [Expr.toks])) (by simp)
  | select => exact absurd (hm (.symbol ".") (by simp [Expr.toks])) (by simp)
  | method => exact absurd (hm (.symbol ".") (by simp [Expr.toks])) (by simp)
  | path => exact absurd (hm (.symbol "::") (by simp [Expr.toks])) (by simp)
  | record p h fs b =>
    exact absurd (hm (.symbol "{") (by cases b <;> simp [Expr.toks])) (by simp)

/-!
A present reset value that is not the name `_` does not start with `_` and `;`. Its kinds start
with `_` only in a longer expression, and a `;` comes only inside brackets.
-/
theorem noReset_false {inp : Input} {j : Nat} {v : Expr} {R : List Kind}
    (hv : v.isWild = false) (w : Win inp j (v.toks 0 ++ .symbol ";" :: R)) :
    noReset (tokenAt inp j) (tokenAt inp (j + 1)) = false := by
  obtain ⟨k, hk, -⟩ := Expr.toks_head v 0
  obtain ⟨ks, hks⟩ := List.head?_eq_some_iff.1 hk
  rw [hks, List.cons_append] at w
  unfold noReset
  by_cases hk_ : k = .ident "_"
  · subst hk_
    cases ks with
    | nil =>
      have := Expr.isWild_of_toks hks
      rw [hv] at this
      cases this
    | cons k2 ks2 =>
      rw [List.cons_append] at w
      have hk2 : k2 ≠ .symbol ";" := by
        intro e
        subst e
        have tr := Expr.trans .semi v 0 0 []
        rw [hks] at tr
        simp [scan, OpenK, CloseK] at tr
      have h2 := w.tail.head
      simp only [isSym, w.head, h2, beq_self_eq_true, Bool.true_and]
      simpa using hk2
  · simp only [w.head, Bool.and_eq_false_iff]
    left
    simpa using hk_

/-!
`operand` reads an expression in parentheses in the context 1. No suffix and no infix operator
follow the `)`.
-/
theorem Runs.operand_paren (x : Expr) (hp : x.printable = true) (ctx : Ctx) (i f : Nat) (t : Kind)
    (R : List Kind) (hw : Win ctx.input i (.symbol "(" :: (x.toks 0 ++ .symbol ")" :: t :: R)))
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
        (Runs.idx (by omega) (Runs.primary_paren (Runs.expr_print x) hp ctx i f _ hw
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
`value` reads an expression in parentheses: the text of `Print` for a reset value that is the
name `_` (section 11.1).
-/
theorem Runs.value_paren (x : Expr) (hp : x.printable = true) (ctx : Ctx) (i f : Nat) (t : Kind)
    (R : List Kind) (hw : Win ctx.input i (.symbol "(" :: (x.toks 0 ++ .symbol ")" :: t :: R)))
    (ht : After 0 t) (hf : 4 * (x.toks 0).length + 8 ≤ f)
    (hd : (x.toks 0).length + 2 ≤ ctx.depth) :
    Runs (Parse.value f) ctx i (i + ((x.toks 0).length + 2)) (fun v => v.erase = x.erase) := by
  have h0 := hw.head
  have hm : isKw "match" (tokenAt ctx.input i) = false := by unfold isKw; rw [h0]; decide
  have hi : isKw "if" (tokenAt ctx.input i) = false := by unfold isKw; rw [h0]; decide
  unfold Parse.value
  refine Runs.peek_bind ?_
  refine Runs.bind (Q := Res x ((x.toks 0).length + 2)) ?_ fun n hn =>
    Runs.bind (Runs.checkHeight (Nat.le_trans hn.2 hd)) fun _ _ => Runs.pure hn.1
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.expr]
  refine Runs.withReader ?_
  refine Runs.peek_bind ?_
  try dsimp only
  simp only [hm, hi, Bool.false_eq_true, ite_false]
  exact Runs.operand_paren x hp _ i f t R hw (AfterR.of_true (ht.mono (by decide))) (by omega)

theorem Runs.stmt_reg (p : Pos) (n : Ident) (ty : TypeExpr) (dm : Option Ident)
    (v : Option Expr) : SGoal (.reg p n ty dm v) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hn, hty⟩, hv⟩, -⟩ := hp
  have e : (Stmt.reg p n ty dm v).toks ++ t :: R = .keyword "reg" :: .ident n.name ::
      .symbol ":" :: (ty.toks ++ (Print.domainToks dm ++ .symbol "=" :: (Print.resetToks v ++
        .symbol ";" :: t :: R))) := by
    simp [Stmt.toks]
  have hT : (Stmt.reg p n ty dm v).toks.length =
      ty.toks.length + (Print.domainToks dm).length + (Print.resetToks v).length + 5 := by
    simp only [Stmt.toks, List.length_append, List.length_cons, List.length_nil]
    omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
  have w := hw.tail.tail
  obtain ⟨u, R', wt, hu⟩ := Win.typeIn dm (u := .symbol "=") (by decide) w
  refine Runs.bind (Runs.typeAnnotation ty hty ctx _ f _ _ wt hu (by omega) (by omega))
    fun ty' hty' => ?_
  have w1 := w.tail.drop
  refine Runs.bind (Runs.domain dm w1 (by decide)) fun dm' hdm' => ?_
  have w2 := w1.drop
  refine Runs.symOr_bind w2.head ?_
  refine Runs.peek_bind (Runs.peekAt_bind ?_)
  have w3 := w2.tail
  cases v with
  | none =>
    simp only [Print.resetToks, List.cons_append, List.nil_append] at w3
    simp only [noReset, isSym, w3.head, w3.tail.head, beq_self_eq_true, Bool.and_self,
      ite_true]
    refine Runs.bump_bind (Runs.bump_bind (Runs.idx
      (by simp only [Print.resetToks, List.length_cons, List.length_nil]; omega) (Runs.pure ?_)))
    simp [Stmt.erase, Ident.erase_of_name (b := n) hid, hty', hdm']
  | some v =>
    simp only [Option.all_some] at hv
    by_cases hwd : v.isWild = true
    · simp only [Print.resetToks, hwd, ite_true, List.cons_append, List.append_assoc] at w3 hf hd ⊢
      have hne : (Kind.symbol "(" == Kind.ident "_") = false := by decide
      simp only [noReset, w3.head, hne, Bool.false_and, Bool.false_eq_true, ite_false]
      simp only [List.length_cons, List.length_append, List.length_nil] at hf hd ⊢
      refine Runs.bind (Runs.value_paren v hv ctx _ f _ _ w3 After.semi (by omega) (by omega))
        fun v' hv' => ?_
      have w4 := w3.tail.drop.tail
      refine Runs.start (by omega) (Runs.symOr_bind w4.head (Runs.idx (by omega) (Runs.pure ?_)))
      simp [Stmt.erase, Ident.erase_of_name (b := n) hid, hv', hty', hdm']
    · simp only [Bool.not_eq_true] at hwd
      simp only [Print.resetToks, hwd, Bool.false_eq_true, ite_false] at w3 hf hd ⊢
      simp only [noReset_false hwd w3, Bool.false_eq_true, ite_false]
      refine Runs.bind (Runs.value v hv ctx _ f _ _ w3 After.semi (by omega) (by omega))
        fun v' hv' => ?_
      refine Runs.symOr_bind w3.drop.head (Runs.idx (by omega) (Runs.pure ?_))
      simp [Stmt.erase, Ident.erase_of_name (b := n) hid, hv', hty', hdm']

theorem Runs.stmt_wire (p : Pos) (n : Ident) (ty : TypeExpr) (dm : Option Ident) :
    SGoal (.wire p n ty dm) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨hn, hty⟩, -⟩ := hp
  have e : (Stmt.wire p n ty dm).toks ++ t :: R = .keyword "wire" :: .ident n.name ::
      .symbol ":" :: (ty.toks ++ (Print.domainToks dm ++ .symbol ";" :: t :: R)) := by
    simp [Stmt.toks]
  have hT : (Stmt.wire p n ty dm).toks.length =
      ty.toks.length + (Print.domainToks dm).length + 4 := by
    simp [Stmt.toks] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
  have w := hw.tail.tail
  obtain ⟨u, R', wt, hu⟩ := Win.typeIn dm (u := .symbol ";") (by decide) w
  refine Runs.bind (Runs.typeAnnotation ty hty ctx _ f _ _ wt hu (by omega) (by omega))
    fun ty' hty' => ?_
  have w1 := w.tail.drop
  refine Runs.bind (Runs.domain dm w1 (by decide)) fun dm' hdm' => ?_
  have w2 := w1.drop
  refine Runs.symOr_bind w2.head (Runs.idx (by omega) (Runs.pure ?_))
  simp [Stmt.erase, Ident.erase_of_name (b := n) hid, hty', hdm']

/-! A memory: `mem`, a name, and `[T; N]`. The brackets belong to the statement. -/
theorem Runs.stmt_mem (p : Pos) (n : Ident) (ty : TypeExpr) (v : Expr) (dm : Option Ident) :
    SGoal (.mem p n ty v dm) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hn, hty⟩, hv⟩, -⟩ := hp
  have e : (Stmt.mem p n ty v dm).toks ++ t :: R = .keyword "mem" :: .ident n.name ::
      .symbol ":" :: .symbol "[" :: (ty.toks ++ .symbol ";" :: (v.toks 0 ++ .symbol "]" ::
      (Print.domainToks dm ++ .symbol ";" :: t :: R))) := by
    simp [Stmt.toks]
  have hT : (Stmt.mem p n ty v dm).toks.length =
      ty.toks.length + (v.toks 0).length + (Print.domainToks dm).length + 7 := by
    simp [Stmt.toks] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
  have w := hw.tail.tail
  refine Runs.sym_bind w.head (Runs.sym_bind w.tail.head ?_)
  have w2 := w.tail.tail
  refine Runs.bind (Runs.typeTop ty hty ctx _ f _ _ w2 (by decide) (by omega) (by omega))
    fun ty' hty' => ?_
  have w3 := w2.drop
  refine Runs.sym_bind w3.head ?_
  refine Runs.bind (Runs.value v hv ctx _ f _ _ w3.tail (After.close (Or.inr rfl)) (by omega)
    (by omega)) fun v' hv' => ?_
  have w4 := w3.tail.drop
  refine Runs.sym_bind w4.head ?_
  refine Runs.bind (Runs.domain dm w4.tail (by decide)) fun dm' hdm' => ?_
  refine Runs.sym_bind w4.tail.drop.head (Runs.idx (by omega) (Runs.pure ?_))
  simp [Stmt.erase, Ident.erase_of_name (b := n) hid, hv', hty', hdm']

/-! The kinds of the key of a port: `[`, the key, and `]`, or nothing for a scalar port. -/
def portKey (k : Option Expr) : List Kind :=
  (k.map fun e => .symbol "[" :: e.toks 0 ++ [.symbol "]"]).getD []

/-! The head of a port: the keyword, a name, and the key of a family entry. -/
theorem Runs.portHead {ctx : Ctx} {i f : Nat} {k : Kind} (n : Ident) (key : Option Expr)
    (hk : key.all Expr.printable = true) (R : List Kind)
    (hw : Win ctx.input i (k :: .ident n.name :: (portKey key ++ .symbol ":" :: R)))
    (hf : 4 * (portKey key).length + 1 ≤ f) (hd : (portKey key).length ≤ ctx.depth) :
    Runs (portHead f) ctx i (i + 2 + (portKey key).length)
      (fun h => h.1.name = n.name ∧ h.2.map Expr.erase = key.map Expr.erase) := by
  unfold Parse.portHead
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
  have w := hw.tail.tail
  cases key with
  | none =>
    simp only [portKey, Option.map, Option.getD, List.nil_append, List.length_nil] at w ⊢
    refine Runs.bind (Runs.acceptSym_false (by rw [w.head]; decide)) fun b hb => ?_
    subst b
    reduce_checks
    exact Runs.pure ⟨hid, rfl⟩
  | some e =>
    simp only [portKey, Option.map, Option.getD, Option.all_some, List.cons_append,
      List.append_assoc, List.length_cons, List.length_append, List.length_nil] at w hk hf hd ⊢
    refine Runs.bind (Runs.acceptSym_true w.head) fun b hb => ?_
    subst b
    reduce_checks
    refine Runs.bind (Runs.value e hk ctx _ f _ _ w.tail (After.close (Or.inr rfl)) (by omega)
      (by omega)) fun v hv => ?_
    exact Runs.sym_bind w.tail.drop.head (Runs.idx (by omega) (Runs.pure ⟨hid, by simp [hv]⟩))

/-!
The tail of a port: `:`, a type, the domain annotation, the `as` key, and `;`. `key` is the family
key that the head read. An `as` key comes only after the type of a port without a family key.
-/
theorem Runs.portTail {ctx : Ctx} {i f : Nat} (p : Pos) (n : Ident) (key : Option Expr)
    (k : PortForm Expr) (hk : k.printable = true)
    (hkey : key.map Expr.erase = k.index?.map Expr.erase) (ty : TypeExpr)
    (hty : ty.printable = true) (dm : Option Ident)
    (make : Pos → Ident → PortForm Expr → TypeExpr → Option Ident → Stmt)
    (t : Kind) (R : List Kind)
    (hw : Win ctx.input i (.symbol ":" :: (ty.toks ++ (Print.domainToks dm ++
      (k.asToks ++ .symbol ";" :: t :: R)))))
    (hf : 4 * ty.toks.length + 4 * k.asToks.length ≤ f)
    (hd : ty.toks.length + k.asToks.length ≤ ctx.depth) :
    Runs (portTail f p n key make) ctx i
      (i + (ty.toks.length + (Print.domainToks dm).length + k.asToks.length + 2))
      (fun s' => ∃ k' ty' dm', k'.map Expr.erase = k.map Expr.erase ∧ ty'.erase = ty.erase ∧
        dm'.map Ident.erase = dm.map Ident.erase ∧ s' = make p n k' ty' dm') := by
  unfold Parse.portTail
  cases k with
  | keyed e =>
    obtain rfl : key = none := by cases key <;> simp_all [PortForm.index?]
    simp only [PortForm.printable] at hk
    simp only [PortForm.asToks, List.cons_append, List.length_cons] at hw hf hd ⊢
    obtain ⟨u, R', wt, hu⟩ := Win.typeIn dm (u := .keyword "as") (by decide) hw
    refine Runs.bind (Runs.typeAnnotation ty hty ctx _ f _ _ wt hu (by omega)
      (by omega)) fun ty' hty' => ?_
    have w1 := hw.tail.drop
    refine Runs.bind (Runs.domain dm w1 (by decide)) fun dm' hdm' => ?_
    have w2 := w1.drop
    refine Runs.peek_bind ?_
    simp only [isKw_of w2.head, Option.isSome_none]
    reduce_checks
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.value e hk ctx _ f _ _ w2.tail After.semi (by omega) (by omega))
      fun v hv => ?_
    exact Runs.sym_bind w2.tail.drop.head (Runs.idx (by omega)
      (Runs.pure ⟨.keyed v, ty', dm', by simp [PortForm.map, hv], hty', hdm', rfl⟩))
  | scalar | indexed e =>
    simp only [PortForm.asToks, List.nil_append, List.length_nil, Nat.mul_zero, Nat.add_zero]
      at hw hf hd ⊢
    obtain ⟨u, R', wt, hu⟩ := Win.typeIn dm (u := .symbol ";") (by decide) hw
    refine Runs.bind (Runs.typeAnnotation ty hty ctx _ f _ _ wt hu hf hd)
      fun ty' hty' => ?_
    have w1 := hw.tail.drop
    refine Runs.bind (Runs.domain dm w1 (by decide)) fun dm' hdm' => ?_
    have w2 := w1.drop
    refine Runs.peek_bind ?_
    simp only [isKw_of w2.head]
    reduce_checks
    refine Runs.sym_bind w2.head
      (Runs.idx (by omega) (Runs.pure ⟨.ofIndex key, ty', dm', ?_, hty', hdm', rfl⟩))
    cases key <;> simp_all [PortForm.ofIndex, PortForm.map, PortForm.index?]

/-!
A port: `input` or `output`, a name, the key of a family entry, a type, the domain annotation, and
an `as` key.
-/
theorem Runs.port {ctx : Ctx} {i f : Nat} {kw : Kind} (n : Ident) (k : PortForm Expr)
    (hk : k.printable = true) (ty : TypeExpr) (hty : ty.printable = true) (dm : Option Ident)
    (make : Pos → Ident → PortForm Expr → TypeExpr → Option Ident → Stmt) (t : Kind)
    (R : List Kind)
    (hw : Win ctx.input i (kw :: .ident n.name :: (portKey k.index? ++ .symbol ":" ::
      (ty.toks ++ (Print.domainToks dm ++ (k.asToks ++ .symbol ";" :: t :: R))))))
    (hf : 4 * (portKey k.index?).length + 4 * ty.toks.length + 4 * k.asToks.length + 2 ≤ f)
    (hd : (portKey k.index?).length + ty.toks.length + k.asToks.length ≤ ctx.depth) :
    Runs (port f (tokenAt ctx.input i) make) ctx i
      (i + ((portKey k.index?).length + ty.toks.length + (Print.domainToks dm).length +
        k.asToks.length + 4))
      (fun s' => ∃ id k' ty' dm', id.name = n.name ∧ k'.map Expr.erase = k.map Expr.erase ∧
        ty'.erase = ty.erase ∧ dm'.map Ident.erase = dm.map Ident.erase ∧
        s' = make (tokenAt ctx.input i).pos id k' ty' dm') := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.port]
  have hi : k.index?.all Expr.printable = true := by
    cases k <;> simp_all [PortForm.index?, PortForm.printable]
  refine Runs.bind (Runs.portHead n k.index? hi _ hw (by omega) (by omega)) fun h hh => ?_
  have w := hw.tail.tail.drop
  refine Runs.start (by omega) (Runs.idx (by omega) (Runs.mono (Runs.portTail _ h.1 h.2 k hk
    hh.2 ty hty dm make t R w (by omega) (by omega)) ?_))
  rintro _ ⟨k', ty', dm', hk', hty', hdm', rfl⟩
  exact ⟨h.1, k', ty', dm', hh.1, hk', hty', hdm', rfl⟩

theorem Runs.stmt_input (p : Pos) (n : Ident) (k : PortForm Expr) (ty : TypeExpr)
    (dm : Option Ident) : SGoal (.input p n k ty dm) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hn, hk⟩, hty⟩, -⟩ := hp
  have e : (Stmt.input p n k ty dm).toks ++ t :: R = .keyword "input" :: .ident n.name ::
      (portKey k.index? ++ .symbol ":" :: (ty.toks ++ (Print.domainToks dm ++
        (k.asToks ++ .symbol ";" :: t :: R)))) := by
    simp [Stmt.toks, portKey]
  have hT : (Stmt.input p n k ty dm).toks.length = (portKey k.index?).length + ty.toks.length +
      (Print.domainToks dm).length + k.asToks.length + 4 := by
    simp [Stmt.toks, portKey] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.mono (Runs.port n k hk ty hty dm _ t R hw (by omega) (by omega)) ?_
  rintro _ ⟨id, k', ty', dm', hid, hk', hty', hdm', rfl⟩
  simp [Stmt.erase, Ident.erase_of_name (b := n) hid, hty', hk', hdm']

theorem Runs.stmt_output (p : Pos) (n : Ident) (k : PortForm Expr) (ty : TypeExpr)
    (dm : Option Ident) : SGoal (.output p n k ty dm) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hn, hk⟩, hty⟩, -⟩ := hp
  have e : (Stmt.output p n k ty dm).toks ++ t :: R = .keyword "output" :: .ident n.name ::
      (portKey k.index? ++ .symbol ":" :: (ty.toks ++ (Print.domainToks dm ++
        (k.asToks ++ .symbol ";" :: t :: R)))) := by
    simp [Stmt.toks, portKey]
  have hT : (Stmt.output p n k ty dm).toks.length = (portKey k.index?).length + ty.toks.length +
      (Print.domainToks dm).length + k.asToks.length + 4 := by
    simp [Stmt.toks, portKey] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.mono (Runs.port n k hk ty hty dm _ t R hw (by omega) (by omega)) ?_
  rintro _ ⟨id, k', ty', dm', hid, hk', hty', hdm', rfl⟩
  simp [Stmt.erase, Ident.erase_of_name (b := n) hid, hty', hk', hdm']

/-! The module of an `instance`: a name, or a path of two or three parts, then `(`. -/
theorem Runs.instModule {ctx : Ctx} {i : Nat} {qs : List Ident} {m : String} {R : List Kind}
    (hq : qs.length ≤ 2) (hw : Win ctx.input i (qualToks qs ++ .ident m :: .symbol "(" :: R)) :
    Runs Parse.instModule ctx i (i + (qualToks qs).length + 1)
      (fun r => r.1.map Ident.erase = qs.map Ident.erase ∧ r.2.name = m) := by
  unfold Parse.instModule
  rcases qs with _ | ⟨a, _ | ⟨q, _ | ⟨b, qs⟩⟩⟩
  · simp [Print.qualToks] at hw
    refine Runs.bind (Runs.ident hw.head) fun y hy => ?_
    refine Runs.peek_bind ?_
    simp only [isSym, hw.tail.head, beq_iff_eq, Kind.symbol.injEq,
      show ("(" = "::") = False from by decide, ite_false]
    exact Runs.idx (by first | rfl | simp [Print.qualToks]) (Runs.pure ⟨rfl, hy⟩)
  · simp [Print.qualToks] at hw
    refine Runs.bind (Runs.ident hw.head) fun y hy => ?_
    refine Runs.peek_bind ?_
    simp only [isSym, hw.tail.head, beq_self_eq_true, ite_true]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.pathRest_two hw.tail.tail (by decide)) fun r hr => ?_
    obtain ⟨h, x, z⟩ := r
    dsimp only at hr
    obtain ⟨rfl, rfl, hz⟩ := hr
    exact Runs.idx (by first | rfl | simp [Print.qualToks])
      (Runs.pure ⟨by simp [Ident.erase, hy], hz⟩)
  · simp [Print.qualToks] at hw
    refine Runs.bind (Runs.ident hw.head) fun y hy => ?_
    refine Runs.peek_bind ?_
    simp only [isSym, hw.tail.head, beq_self_eq_true, ite_true]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.pathRest_three hw.tail.tail (by decide)) fun r hr => ?_
    obtain ⟨h, x, z⟩ := r
    dsimp only at hr
    obtain ⟨rfl, hx, hz⟩ := hr
    exact Runs.idx (by first | rfl | simp [Print.qualToks])
      (Runs.pure ⟨by simp [Ident.erase, hy, hx], hz⟩)
  · simp at hq

/-!
`mapEntries` reads the entries of a domain map after its `{`, up to its `}` (slice 6b). A `,`
separates two entries, the separator of `Runs.listComma_bind`.
-/
theorem Runs.mapEntries (bs : List DomainBinding) : ∀ (ctx : Ctx) (i f : Nat) (R : List Kind)
    (acc : List DomainBinding),
    Win ctx.input i (argToks (bs.map DomainBinding.toks) ++ .symbol "}" :: R) →
    (argToks (bs.map DomainBinding.toks)).length + 1 ≤ f →
    Runs (mapEntries f acc) ctx i (i + (argToks (bs.map DomainBinding.toks)).length + 1)
      (fun r => ∃ ms, r = acc.reverse ++ ms ∧
        ms.map DomainBinding.erase = bs.map DomainBinding.erase) := by
  induction bs with
  | nil =>
    intro ctx i f R acc hw hf
    simp only [List.map_nil, Print.argToks, List.intercalate_nil, List.nil_append,
      List.length_nil] at hw hf ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.mapEntries]
    refine Runs.bind (Runs.acceptSym_true hw.head) fun b hb => ?_
    subst b
    exact Runs.pure ⟨[], by simp, rfl⟩
  | cons d ds ih =>
    intro ctx i f R acc hw hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.mapEntries]
    cases ds with
    | nil =>
      simp only [List.map_cons, List.map_nil, argToks_single, DomainBinding.toks,
        List.length_cons, List.length_nil, List.cons_append, List.nil_append] at hw hf ⊢
      refine Runs.bind (Runs.acceptSym_false (by rw [hw.head]; simp)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.ident hw.head) fun c hc => ?_
      refine Runs.sym_bind hw.tail.head ?_
      refine Runs.bind (Runs.ident hw.tail.tail.head) fun a ha => ?_
      refine Runs.bind (Runs.acceptSym_true hw.tail.tail.tail.head) fun b hb => ?_
      subst b
      reduce_checks
      exact Runs.idx (by omega) (Runs.pure ⟨[⟨c, a⟩], by simp, by
        simp [DomainBinding.erase, Ident.erase_of_name (b := d.formal) hc,
          Ident.erase_of_name (b := d.actual) ha]⟩)
    | cons d2 ds2 =>
      simp only [List.map_cons, argToks_cons_cons, DomainBinding.toks, List.cons_append,
        List.nil_append, List.length_cons] at hw hf ⊢
      refine Runs.bind (Runs.acceptSym_false (by rw [hw.head]; simp)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.ident hw.head) fun c hc => ?_
      refine Runs.sym_bind hw.tail.head ?_
      refine Runs.bind (Runs.ident hw.tail.tail.head) fun a ha => ?_
      refine Runs.bind (Runs.acceptSym_false (by rw [hw.tail.tail.tail.head]; simp))
        fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.listComma_bind hw.tail.tail.tail.head ?_
      have := ih ctx _ f R (⟨c, a⟩ :: acc)
        (by simpa [List.map_cons, argToks_cons_cons, DomainBinding.toks] using
          hw.tail.tail.tail.tail)
        (by simp [List.map_cons, DomainBinding.toks] at hf ⊢; omega)
      refine Runs.idx (by simp [List.map_cons, DomainBinding.toks]; omega)
        (Runs.mono this ?_)
      rintro r ⟨ms, rfl, hms⟩
      exact ⟨⟨c, a⟩ :: ms, by simp, by
        simp [DomainBinding.erase, Ident.erase_of_name (b := d.formal) hc,
          Ident.erase_of_name (b := d.actual) ha, hms]⟩

/-! `domainMap` reads the domain map of an `instance`, or nothing before its `;` (slice 6b). -/
theorem Runs.domainMap (map : Option (List DomainBinding)) {ctx : Ctx} {i f : Nat}
    {R : List Kind} (hw : Win ctx.input i (Print.mapToks map ++ .symbol ";" :: R))
    (hf : (Print.mapToks map).length ≤ f) :
    Runs (Parse.domainMap f) ctx i (i + (Print.mapToks map).length)
      (fun r => r.map (·.map DomainBinding.erase) = map.map (·.map DomainBinding.erase)) := by
  unfold Parse.domainMap
  rcases map with _ | bs
  · simp only [Print.mapToks, List.nil_append, List.length_nil, Nat.add_zero] at hw ⊢
    refine Runs.bind (Runs.acceptKw_false (by rw [hw.head]; simp)) fun b hb => ?_
    subst b
    reduce_checks
    exact Runs.pure rfl
  · simp only [Print.mapToks, List.cons_append, List.append_assoc, List.length_cons,
      List.length_append] at hw hf ⊢
    refine Runs.bind (Runs.acceptKw_true hw.head) fun b hb => ?_
    subst b
    reduce_checks
    refine Runs.sym_bind hw.tail.head ?_
    have := Runs.mapEntries bs ctx _ f (.symbol ";" :: R) [] hw.tail.tail (by omega)
    refine Runs.idx (j := i + 1 + 1 + (argToks (bs.map DomainBinding.toks)).length + 1)
      (by simp; omega) (Runs.bind this fun r hr => ?_)
    obtain ⟨ms, rfl, hms⟩ := hr
    exact Runs.pure (by simp [hms])

theorem Runs.stmt_inst (p : Pos) (n : Ident) (qs : List Ident) (m : Ident) (xs : List Expr)
    (map : Option (List DomainBinding)) : SGoal (.inst p n qs m xs map) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true, decide_eq_true_eq, Expr.printableAll_eq,
    List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨hn, hq⟩, hqs⟩, hm⟩, hxs⟩, -⟩ := hp
  have e : (Stmt.inst p n qs m xs map).toks ++ t :: R = .keyword "instance" :: .ident n.name ::
      .symbol "=" :: (qualToks qs ++ .ident m.name :: .symbol "(" ::
      (argToks (xs.map (Expr.toks 0)) ++ .symbol ")" ::
        (Print.mapToks map ++ .symbol ";" :: t :: R))) := by
    simp [Stmt.toks]
  have hT : (Stmt.inst p n qs m xs map).toks.length =
      (qualToks qs).length + (argToks (xs.map (Expr.toks 0))).length +
        (Print.mapToks map).length + 7 := by
    simp [Stmt.toks] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
  have w := hw.tail.tail
  refine Runs.sym_bind w.head ?_
  refine Runs.bind (Runs.instModule hq w.tail) fun r hr => ?_
  obtain ⟨qs', m'⟩ := r
  dsimp only at hr
  have w3 := w.tail.drop
  refine Runs.sym_bind w3.tail.head ?_
  have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx => ⟨Runs.expr_print x, hxs x hx⟩
  refine Runs.bind (Runs.args (Or.inl rfl) (allowEmpty := true) (top := true) hE (fun _ => rfl)
    ctx _ f _ w3.tail.tail (by omega) (fun _ => by omega)) fun ns hns => ?_
  have w2 := w3.tail.tail.drop.tail
  refine Runs.bind (Runs.domainMap map w2 (by omega)) fun mp hmp => ?_
  refine Runs.sym_bind w2.drop.head (Runs.idx (by omega) (Runs.pure ?_))
  simp [Stmt.erase, Ident.erase_of_name (b := n) hid, Ident.erase_of_name (b := m) hr.2, hr.1,
    List.map_map, Function.comp_def, hns.1, hmp]

theorem Runs.stmt_ret_none (p : Pos) : SGoal (.ret p none) := by
  intro ctx i f t R hp hw ht hf hd
  have e : (Stmt.ret p none).toks ++ t :: R = .keyword "return" :: .symbol ";" :: t :: R := by
    simp [Stmt.toks]
  rw [e] at hw
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Stmt.toks] at hf; omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.acceptSym_true hw.tail.head) fun b hb => ?_
  subst b
  reduce_checks
  exact Runs.idx (by simp [Stmt.toks]) (Runs.pure (by simp [Stmt.erase]))

theorem EHead.ne_semi {k : Kind} (h : EHead k) : k ≠ .symbol ";" := EHead.ne_sym h (by decide)

theorem Runs.stmt_ret_some (p : Pos) (v : Expr) : SGoal (.ret p (some v)) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Option.all] at hp
  have e : (Stmt.ret p (some v)).toks ++ t :: R =
      .keyword "return" :: (v.toks 0 ++ .symbol ";" :: t :: R) := by
    simp [Stmt.toks]
  have hT : (Stmt.ret p (some v)).toks.length = (v.toks 0).length + 2 := by
    simp [Stmt.toks]
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind ?_
  obtain ⟨k, hk, hek⟩ := Expr.headKind v 0
  refine Runs.bind (Runs.acceptSym_false (by rw [hw.tail.head' hk]; exact EHead.ne_semi hek))
    fun b hb => ?_
  subst b
  reduce_checks
  refine Runs.bind (Runs.value v hp ctx _ f _ _ hw.tail After.semi (by omega) (by omega))
    fun v' hv' => ?_
  refine Runs.symOr_bind hw.tail.drop.head (Runs.idx (by omega) (Runs.pure ?_))
  simp [Stmt.erase, hv']

/-! `block` reads the kinds of the body `b` back to `b`, up to positions. -/
def BGoal (b : List Stmt) : Prop :=
  ∀ (ctx : Ctx) (i f : Nat) (R : List Kind), Stmt.printableAll b = true →
    Win ctx.input i (Stmt.bodyToks b ++ R) → 4 * (Stmt.bodyToks b).length ≤ f →
    (Stmt.bodyToks b).length ≤ ctx.depth →
    Runs (block f) ctx i (i + (Stmt.bodyToks b).length)
      (fun r => r.map Stmt.erase = b.map Stmt.erase)

theorem After.rparen {c : Nat} : After c (.symbol ")") := After.close (Or.inl rfl)

theorem Runs.stmt_ctIf_none (p : Pos) (c : Expr) (y : List Stmt) (hB : BGoal y) :
    SGoal (.ctIf p c y none) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨hc, hy⟩ := hp
  have e : (Stmt.ctIf p c y none).toks ++ t :: R = .keyword "comptime" :: .keyword "if" ::
      .symbol "(" :: (c.toks 0 ++ .symbol ")" :: (Stmt.bodyToks y ++ t :: R)) := by
    simp [Stmt.toks]
  have hT : (Stmt.ctIf p c y none).toks.length =
      (c.toks 0).length + (Stmt.bodyToks y).length + 4 := by
    simp [Stmt.toks] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind (Runs.peek_bind ?_)
  simp only [isKw_of hw.tail.head]
  reduce_checks
  refine Runs.bump_bind (Runs.sym_bind hw.tail.tail.head ?_)
  have w := hw.tail.tail.tail
  refine Runs.bind (Runs.value c hc ctx _ f _ _ w After.rparen (by omega) (by omega))
    fun c' hc' => ?_
  have w2 := w.drop
  refine Runs.sym_bind w2.head ?_
  refine Runs.bind (hB ctx _ f _ hy w2.tail (by omega) (by omega)) fun y' hy' => ?_
  have w3 := w2.tail.drop
  refine Runs.bind (Runs.acceptKw_false (by rw [w3.head]; exact ht)) fun b hb => ?_
  subst b
  reduce_checks
  refine Runs.bind (Runs.pure (Q := (· = none)) rfl) fun o ho => ?_
  subst o
  refine Runs.idx (by omega) (Runs.pure ?_)
  simp [Stmt.erase, hc', hy']

theorem Runs.stmt_ctIf_some (p : Pos) (c : Expr) (y n : List Stmt) (hBy : BGoal y)
    (hBn : BGoal n) : SGoal (.ctIf p c y (some n)) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨hc, hy⟩, hn⟩ := hp
  have e : (Stmt.ctIf p c y (some n)).toks ++ t :: R = .keyword "comptime" :: .keyword "if" ::
      .symbol "(" :: (c.toks 0 ++ .symbol ")" :: (Stmt.bodyToks y ++ .keyword "else" ::
      (Stmt.bodyToks n ++ t :: R))) := by
    simp [Stmt.toks]
  have hT : (Stmt.ctIf p c y (some n)).toks.length =
      (c.toks 0).length + (Stmt.bodyToks y).length + (Stmt.bodyToks n).length + 5 := by
    simp [Stmt.toks] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind (Runs.peek_bind ?_)
  simp only [isKw_of hw.tail.head]
  reduce_checks
  refine Runs.bump_bind (Runs.sym_bind hw.tail.tail.head ?_)
  have w := hw.tail.tail.tail
  refine Runs.bind (Runs.value c hc ctx _ f _ _ w After.rparen (by omega) (by omega))
    fun c' hc' => ?_
  have w2 := w.drop
  refine Runs.sym_bind w2.head ?_
  refine Runs.bind (hBy ctx _ f _ hy w2.tail (by omega) (by omega)) fun y' hy' => ?_
  have w3 := w2.tail.drop
  refine Runs.bind (Runs.acceptKw_true w3.head) fun b hb => ?_
  subst b
  reduce_checks
  refine Runs.map_bind
    (Runs.ctElse_bind (Win.head' w3.tail (by simp [Stmt.bodyToks]))
      (hBn ctx _ f _ hn w3.tail (by omega) (by omega)))
    fun n' hn' => ?_
  refine Runs.idx (by omega) (Runs.pure ?_)
  simp [Stmt.erase, hc', hy', hn']

/-!
`bound` reads a bound of a `comptime for` (F85) in its print context `e.boundLevel`, then `..` or
the `{` of the body. A conditional reads as an expression, which ends at its `}`. A bound with a
record literal on its spine prints in parentheses. Each other bound reads with no record literal.
-/
theorem Runs.bound (e : Expr) (hp : e.printable = true) (ctx : Ctx) (i f : Nat) (t : Kind)
    (R : List Kind) (hw : Win ctx.input i (e.toks e.boundLevel ++ t :: R))
    (ht : t = .symbol ".." ∨ t = .symbol "{") (hf : 4 * (e.toks e.boundLevel).length + 8 ≤ f)
    (hd : (e.toks e.boundLevel).length ≤ ctx.depth) :
    Runs (Parse.bound f) ctx i (i + (e.toks e.boundLevel).length) (fun v => v.erase = e.erase) := by
  have hat : AfterR false 1 t := by
    rcases ht with rfl | rfl <;>
      exact ⟨by simp [suffixStart], by decide, fun op _ => by cases op <;> decide⟩
  unfold Parse.bound
  refine Runs.peek_bind ?_
  refine Runs.peek_bind ?_
  refine Runs.bind (Q := Res e (e.toks e.boundLevel).length) ?_ fun n hn =>
    Runs.bind (Runs.checkHeight (Nat.le_trans hn.2 hd)) fun _ _ =>
      Runs.pure (Q := fun v : Expr => v.erase = e.erase) hn.1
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
    exact Runs.expr_cond e (fun x _ => Runs.expr_print x) hl0 hp ctx i t R f hw (by omega)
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
      exact Runs.idx (by omega) (Runs.mono (Runs.operand_paren e hp _ i f t R hw' hat (by omega))
        fun n hn => ⟨hn.1, by have := hn.2; omega⟩)
    · have hbl : e.boundLevel = 0 := by simp [Expr.boundLevel, hb]
      rw [hbl] at hw hf ⊢
      have h1 := Expr.toks_one e hl
      obtain ⟨k, hk, -⟩ := Expr.toks_head e 0
      have hk0 := hw.head' hk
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
      have := Runs.operand_print e 1 (Nat.le_refl _) (by decide) hp { ctx with records := false }
        i t R f (by rw [h1]; exact hw) (fun _ => by simpa using hb) hat (by rw [h1]; omega)
      rw [h1] at this
      exact this

theorem Runs.stmt_ctFor (p : Pos) (x : Ident) (lo hi : Expr) (b : List Stmt) (hB : BGoal b) :
    SGoal (.ctFor p x lo hi b) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hx, hlo⟩, hhi⟩, hb⟩ := hp
  have e : (Stmt.ctFor p x lo hi b).toks ++ t :: R = .keyword "comptime" :: .keyword "for" ::
      .ident x.name :: .keyword "in" :: (lo.toks lo.boundLevel ++ .symbol ".." ::
      (hi.toks hi.boundLevel ++ .symbol "{" :: (Stmt.linesToks b ++ .symbol "}" :: t :: R))) := by
    simp [Stmt.toks, Stmt.bodyToks]
  have eb : Stmt.bodyToks b ++ t :: R =
      .symbol "{" :: (Stmt.linesToks b ++ .symbol "}" :: t :: R) := by
    simp [Stmt.bodyToks]
  have hT : (Stmt.ctFor p x lo hi b).toks.length = (lo.toks lo.boundLevel).length +
      (hi.toks hi.boundLevel).length + (Stmt.bodyToks b).length + 5 := by
    simp [Stmt.toks] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.bump_bind (Runs.peek_bind ?_)
  simp only [isKw_of hw.tail.head]
  reduce_checks
  refine Runs.bump_bind ?_
  refine Runs.bind (Runs.ident hw.tail.tail.head) fun id hid => ?_
  refine Runs.kw_bind hw.tail.tail.tail.head ?_
  have w := hw.tail.tail.tail.tail
  refine Runs.bind (Runs.bound lo hlo ctx _ f _ _ w (Or.inl rfl) (by omega) (by omega))
    fun lo' hlo' => ?_
  have w2 := w.drop
  refine Runs.sym_bind w2.head ?_
  refine Runs.bind (Runs.bound hi hhi ctx _ f _ _ w2.tail (Or.inr rfl) (by omega) (by omega))
    fun hi' hhi' => ?_
  have w3 := w2.tail.drop
  rw [← eb] at w3
  refine Runs.bind (hB ctx _ f _ hb w3 (by omega) (by omega)) fun b' hb' => ?_
  refine Runs.idx (by omega) (Runs.pure ?_)
  simp [Stmt.erase, Ident.erase_of_name (b := x) hid, hlo', hhi', hb']

theorem Runs.stmt_block (p : Pos) (b : List Stmt) (hB : BGoal b) : SGoal (.block p b) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable] at hp
  have hT : (Stmt.block p b).toks = Stmt.bodyToks b := by simp [Stmt.toks]
  rw [hT] at hw hf hd ⊢
  have hk : (tokenAt ctx.input i).kind = .symbol "{" := hw.head' (by simp [Stmt.bodyToks])
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hk]
  refine Runs.bind (hB ctx i f _ hp hw (by omega) hd) fun b' hb' => Runs.pure ?_
  simp [Stmt.erase, hb']

/-!
A statement that starts with an expression, with no name, and with no `@`: an expression
statement.
-/
theorem Runs.stmt_fallback {ctx : Ctx} {i f l : Nat} {k : Kind} {Q : Stmt → Prop}
    (hk : (tokenAt ctx.input i).kind = k) (hE : EHead k) (hn : ¬ PostHead k)
    (h : Runs (Parse.value f >>= fun e => symOr ";" (afterValue e) >>= fun _ =>
      Pure.pure (Stmt.expr (tokenAt ctx.input i).pos e)) ctx i l Q) :
    Runs (stmt (f + 1)) ctx i l Q := by
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  generalize (tokenAt ctx.input i).kind = K at hk
  subst hk
  split
  all_goals first
    | exact h
    | exact absurd rfl (EHead.ne_kw hE (by decide))
    | exact absurd rfl (EHead.ne_sym hE (by decide))
    | exact absurd (Or.inl ⟨_, rfl⟩) hn
    | exact absurd (Or.inr rfl) hn

/-! A statement that starts with a name or `@`. -/
theorem Runs.stmt_ident {ctx : Ctx} {i f j l : Nat} {Q : Stmt → Prop}
    {P' : Node × Bool → Prop} (hk : PostHead (tokenAt ctx.input i).kind)
    (hpost : Runs (postfixExpr f) { ctx with records := true } i j P')
    (hplace : ∀ e pl, P' (e, pl) →
      Runs (placeStmt f (tokenAt ctx.input i).pos e pl) { ctx with records := true } j l Q) :
    Runs (stmt (f + 1)) ctx i l Q := by
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  rcases hk with ⟨n, hk⟩ | hk <;> simp only [hk] <;>
  · refine Runs.withReader ?_
    refine Runs.bind hpost ?_
    rintro ⟨e, pl⟩ h
    exact hplace e pl h

theorem Runs.stmt_expr (p : Pos) (v : Expr) : SGoal (.expr p v) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable] at hp
  have e : (Stmt.expr p v).toks ++ t :: R = v.toks 0 ++ .symbol ";" :: t :: R := by
    simp [Stmt.toks]
  have hT : (Stmt.expr p v).toks.length = (v.toks 0).length + 1 := by simp [Stmt.toks]
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨k, hk, hek⟩ := Expr.headKind v 0
  have hk0 := hw.head' hk
  by_cases hid : PostHead k
  · obtain ⟨T1, hT1, htok, hpost⟩ :=
      Runs.postfix_climb v hp ⟨k, hk, hid⟩ { ctx with records := true } i f _ (t :: R) hw
        After.semi (by omega) rfl
    try dsimp only at htok
    refine Runs.stmt_ident (hk0 ▸ hid) hpost ?_
    rintro e pl ⟨-, hclimb⟩
    rw [Parse.placeStmt]
    refine Runs.peek_bind ?_
    try dsimp only
    have h1 : isSym "=" (tokenAt ctx.input (i + T1)) = false ∧
        isSym ":=" (tokenAt ctx.input (i + T1)) = false := by
      rcases htok with h | ⟨op, h⟩
      · simp [isSym, h]
      · simp only [isSym, h, Kind.beq_eq]; cases op <;> decide
    simp only [h1.1, h1.2, Bool.or_false, Bool.false_eq_true, ite_false]
    refine Runs.bind (hclimb _) fun n' hn' => ?_
    refine Runs.bind (Runs.checkHeight (by show _ ≤ ctx.depth; have := hn'.2; omega))
      fun _ _ => ?_
    refine Runs.sym_bind hw.drop.head (Runs.pure ?_)
    simp [Stmt.erase, hn'.1]
  · refine Runs.stmt_fallback hk0 hek hid ?_
    refine Runs.bind (Runs.value v hp ctx i f _ _ hw After.semi (by omega) (by omega))
      fun v' hv' => ?_
    refine Runs.symOr_bind hw.drop.head (Runs.pure ?_)
    simp [Stmt.erase, hv']

/-! A place holds no record literal. -/
theorem Expr.bare_of_place {e : Expr} (h : e.place = true) : e.bare = false := by
  induction e using Expr.ind <;> simp_all [Expr.place, Expr.bare]

theorem Expr.place_level {e : Expr} (h : e.place = true) : e.level = 12 := by
  cases e <;> simp_all [Expr.place, Expr.level, postfixLevel]

theorem Expr.toks_place {e : Expr} (h : e.place = true) (c : Nat) (hc : c ≤ 12) :
    e.toks c = e.toks 0 :=
  Expr.toks_noparen (by rw [Expr.place_level h]; omega)

theorem Expr.place_head (e : Expr) :
    e.place = true → ∃ k, (e.toks 0).head? = some k ∧ PostHead k := by
  induction e using Expr.ind with
  | case4 p n => intro _; exact ⟨.ident n, by simp [Expr.toks, Expr.level, postfixLevel],
      Or.inl ⟨n, rfl⟩⟩
  | case10 p b m ihb =>
    intro h
    simp only [Expr.place] at h
    obtain ⟨k, hn, hk⟩ := ihb h
    refine ⟨k, ?_, hk⟩
    rw [← Expr.toks_place (e := .field p b m) (by simpa [Expr.place] using h) 12 (Nat.le_refl _),
      Expr.toks11_field, Expr.toks_place h 12 (Nat.le_refl _)]
    exact head?_append_of hn
  | case9 p b xs ihb _ =>
    intro h
    simp only [Expr.place] at h
    obtain ⟨k, hn, hk⟩ := ihb h
    refine ⟨k, ?_, hk⟩
    rw [← Expr.toks_place (e := .index p b xs) (by simpa [Expr.place] using h) 12
      (Nat.le_refl _), Expr.toks11_index, Expr.toks_place h 12 (Nat.le_refl _)]
    exact head?_append_of hn
  | case21 p b x y ihb _ _ =>
    intro h
    simp only [Expr.place] at h
    obtain ⟨k, hn, hk⟩ := ihb h
    refine ⟨k, ?_, hk⟩
    rw [← Expr.toks_place (e := .range p b x y) (by simpa [Expr.place] using h) 12
      (Nat.le_refl _), Expr.toks11_range, Expr.toks_place h 12 (Nat.le_refl _)]
    exact head?_append_of hn
  | case14 p b q k ihb =>
    intro h
    simp only [Expr.place] at h
    obtain ⟨k', hn, hk⟩ := ihb h
    refine ⟨k', ?_, hk⟩
    have h11 : (Expr.select p b q k).toks 0 = b.toks 12 ++ [.symbol ".", .number k] := by
      simp [Expr.toks, Expr.level, postfixLevel]
    rw [h11, Expr.toks_place h 12 (Nat.le_refl _)]
    exact head?_append_of hn
  | case20 p a _ =>
    intro _
    exact ⟨.symbol "@", by simp [Expr.toks, Expr.level, postfixLevel], Or.inr rfl⟩
  | _ => intro h; simp [Expr.place] at h

/-! An assignment or a connection: a place, `=` or `:=`, a value, and `;`. -/
theorem Runs.stmt_place {ctx : Ctx} {i f : Nat} {t : Kind} {R : List Kind} (p : Pos)
    (tg v : Expr) (sy : String) (hsy : sy = "=" ∨ sy = ":=") (hpl : tg.place = true)
    (hpt : tg.printable = true) (hv : v.printable = true)
    (hw : Win ctx.input i (tg.toks 0 ++ .symbol sy :: (v.toks 0 ++ .symbol ";" :: t :: R)))
    (hf : 4 * ((tg.toks 0).length + (v.toks 0).length + 2) + 3 ≤ f)
    (hd : (tg.toks 0).length + (v.toks 0).length + 2 ≤ ctx.depth) :
    Runs (stmt (f + 1)) ctx i (i + ((tg.toks 0).length + (v.toks 0).length + 2))
      (fun s' => s'.erase =
        (if sy = "=" then Stmt.assign p tg v else Stmt.connect p tg v).erase) := by
  obtain ⟨k, hn, hpk⟩ := Expr.place_head tg hpl
  have hk0 := hw.head' hn
  have hsy' : (tokenAt ctx.input (i + (tg.toks 0).length)).kind = .symbol sy := hw.drop.head
  have h11 := Expr.toks_place hpl 12 (Nat.le_refl _)
  have hpost := Runs.postfix_end tg hpt (fun x _ => Runs.expr_print x)
    { ctx with records := true } i f (.symbol sy) _
    (by rw [h11]; exact hw) (fun _ => Expr.bare_of_place hpl)
    (by rcases hsy with rfl | rfl <;> simp [suffixStart])
    (by rcases hsy with rfl | rfl <;> decide) (by rw [h11]; omega)
  rw [h11] at hpost
  refine Runs.stmt_ident (hk0 ▸ hpk) hpost ?_
  rintro e pl ⟨hres, hpl'⟩
  simp only at hpl'
  subst pl
  rw [Parse.placeStmt]
  refine Runs.peek_bind ?_
  try dsimp only
  have hc : (isSym "=" (tokenAt ctx.input (i + (tg.toks 0).length)) ||
      isSym ":=" (tokenAt ctx.input (i + (tg.toks 0).length))) = true := by
    rcases hsy with rfl | rfl <;> simp [isSym, hsy']
  simp only [hc, hpl, ite_true]
  reduce_checks
  simp only at hres
  refine Runs.bind (Runs.checkHeight (by show _ ≤ ctx.depth; have := hres.2; omega))
    fun _ _ => ?_
  refine Runs.bump_bind ?_
  have w := hw.drop.tail
  refine Runs.bind (Runs.value v hv { ctx with records := true } _ f _ _ w After.semi (by omega)
    (by show _ ≤ ctx.depth; omega))
    fun v' hv' => ?_
  refine Runs.symOr_bind w.drop.head (Runs.idx (by omega) (Runs.pure ?_))
  rcases hsy with rfl | rfl
  · simp [isSym, hsy', Stmt.erase, hres.1, hv']
  · simp [isSym, hsy', Stmt.erase, hres.1, hv']

theorem Runs.stmt_assign (p : Pos) (tg v : Expr) : SGoal (.assign p tg v) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨hpl, hpt⟩, hv⟩ := hp
  have e : (Stmt.assign p tg v).toks ++ t :: R =
      tg.toks 0 ++ .symbol "=" :: (v.toks 0 ++ .symbol ";" :: t :: R) := by
    simp [Stmt.toks]
  have hT : (Stmt.assign p tg v).toks.length = (tg.toks 0).length + (v.toks 0).length + 2 := by
    simp [Stmt.toks] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simpa using Runs.stmt_place p tg v "=" (Or.inl rfl) hpl hpt hv hw (by omega) hd

theorem Runs.stmt_connect (p : Pos) (tg v : Expr) : SGoal (.connect p tg v) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨hpl, hpt⟩, hv⟩ := hp
  have e : (Stmt.connect p tg v).toks ++ t :: R =
      tg.toks 0 ++ .symbol ":=" :: (v.toks 0 ++ .symbol ";" :: t :: R) := by
    simp [Stmt.toks]
  have hT : (Stmt.connect p tg v).toks.length = (tg.toks 0).length + (v.toks 0).length + 2 := by
    simp [Stmt.toks] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simpa using Runs.stmt_place p tg v ":=" (Or.inr rfl) hpl hpt hv hw (by omega) hd

/-! `aliasDecl` reads `type N = T;` at an item or a statement. -/
theorem Runs.aliasDecl {α : Type} (n : Ident) (ty : TypeExpr) (hty : ty.printable = true)
    (ctx : Ctx) (i f : Nat) (start : Pos) (make : Pos → Ident → TypeExpr → α) (R : List Kind)
    (hw : Win ctx.input i (.keyword "type" :: .ident n.name :: .symbol "=" ::
      (ty.toks ++ .symbol ";" :: R)))
    (hf : 4 * ty.toks.length ≤ f) (hd : ty.toks.length ≤ ctx.depth) :
    Runs (aliasDecl f start make) ctx i (i + (ty.toks.length + 4))
      (fun r => ∃ id ty', id.name = n.name ∧ ty'.erase = ty.erase ∧ r = make start id ty') := by
  unfold Parse.aliasDecl
  refine Runs.kw_bind hw.head ?_
  refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
  refine Runs.sym_bind hw.tail.tail.head ?_
  have w := hw.tail.tail.tail
  refine Runs.bind (Runs.typeTop ty hty ctx _ f _ _ w (by decide) hf hd) fun ty' hty' => ?_
  exact Runs.sym_bind w.drop.head (Runs.idx (by omega) (Runs.pure ⟨id, ty', hid, hty', rfl⟩))

theorem Runs.stmt_alias (p : Pos) (n : Ident) (ty : TypeExpr) : SGoal (.alias p n ty) := by
  intro ctx i f t R hp hw ht hf hd
  simp only [Stmt.printable, Bool.and_eq_true] at hp
  have e : (Stmt.alias p n ty).toks ++ t :: R = .keyword "type" :: .ident n.name ::
      .symbol "=" :: (ty.toks ++ .symbol ";" :: t :: R) := by
    simp [Stmt.toks]
  have hT : (Stmt.alias p n ty).toks.length = ty.toks.length + 4 := by
    simp [Stmt.toks] <;> omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.stmt]
  refine Runs.peek_bind ?_
  simp only [hw.head]
  refine Runs.mono (Runs.aliasDecl n ty hp.2 ctx i f _ _ _ hw (by omega) (by omega)) ?_
  rintro _ ⟨id, ty', hid, hty', rfl⟩
  simp [Stmt.erase, Ident.erase_of_name (b := n) hid, hty']

/-! ## Blocks -/

/-! The first kind of a statement: no `else`, no `}`, and no `eof`. -/
theorem Stmt.headKind (s : Stmt) : ∃ k, s.toks.head? = some k ∧ k ≠ .keyword "else" ∧
    k ≠ .symbol "}" ∧ k ≠ .eof := by
  have hE : ∀ (e : Expr) (rest : List Kind), ∃ k, (e.toks 0 ++ rest).head? = some k ∧
      k ≠ .keyword "else" ∧ k ≠ .symbol "}" ∧ k ≠ .eof := by
    intro e rest
    obtain ⟨k, hk, he⟩ := Expr.headKind e 0
    exact ⟨k, head?_append_of hk, EHead.ne_kw he (by decide), EHead.ne_sym he (by decide),
      EHead.ne_eof he⟩
  cases s with
  | assign p t v => simpa [Stmt.toks] using hE t (.symbol "=" :: (v.toks 0 ++ [.symbol ";"]))
  | connect p t v => simpa [Stmt.toks] using hE t (.symbol ":=" :: (v.toks 0 ++ [.symbol ";"]))
  | expr p v => simpa [Stmt.toks] using hE v [.symbol ";"]
  | ctIf p c y o => cases o <;> simp [Stmt.toks]
  | block p b => simp [Stmt.toks, Stmt.bodyToks]
  | ret p o => cases o <;> simp [Stmt.toks]
  | _ => simp [Stmt.toks]

theorem Stmt.toks_ne_nil (s : Stmt) : s.toks ≠ [] := by
  obtain ⟨k, hk, -⟩ := Stmt.headKind s
  intro h; rw [h] at hk; simp at hk

theorem Stmt.linesToks_cons (s : Stmt) (ss : List Stmt) :
    Stmt.linesToks (s :: ss) = s.toks ++ Stmt.linesToks ss := by
  simp [Stmt.linesToks]

theorem Runs.stmts (b : List Stmt) (hS : ∀ s ∈ b, SGoal s) : ∀ (ctx : Ctx) (i f : Nat)
    (R : List Kind) (acc : List Stmt), Stmt.printableAll b = true →
    Win ctx.input i (Stmt.linesToks b ++ .symbol "}" :: R) →
    4 * (Stmt.linesToks b).length + 5 ≤ f → (Stmt.linesToks b).length ≤ ctx.depth →
    Runs (stmts f acc) ctx i (i + (Stmt.linesToks b).length + 1)
      (fun r => ∃ ms, r = acc.reverse ++ ms ∧ ms.map Stmt.erase = b.map Stmt.erase) := by
  induction b with
  | nil =>
    intro ctx i f R acc _ hw hf _
    simp only [Stmt.linesToks, List.nil_append, List.length_nil] at hw hf ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.stmts]
    refine Runs.peek_bind ?_
    simp only [isSym_of hw.head]
    reduce_checks
    exact Runs.bump_bind (Runs.pure ⟨[], by simp, rfl⟩)
  | cons s ss ih =>
    intro ctx i f R acc hp hw hf hd
    simp only [Stmt.printableAll, Bool.and_eq_true] at hp
    rw [Stmt.linesToks_cons, List.append_assoc] at hw
    simp only [Stmt.linesToks_cons, List.length_append] at hf hd ⊢
    have h1 : 1 ≤ s.toks.length := by
      have := Stmt.toks_ne_nil s; cases h : s.toks <;> simp_all
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨k, hk, hke, hkc, hkf⟩ := Stmt.headKind s
    have hk0 := hw.head' hk
    obtain ⟨t', R', hR, ht'⟩ : ∃ t' R', Stmt.linesToks ss ++ .symbol "}" :: R = t' :: R' ∧
        t' ≠ .keyword "else" := by
      cases ss with
      | nil => exact ⟨.symbol "}", R, by simp [Stmt.linesToks], by decide⟩
      | cons s2 ss2 =>
        obtain ⟨k2, hk2, hk2e, -⟩ := Stmt.headKind s2
        obtain ⟨ks2, hks2⟩ := List.head?_eq_some_iff.1 hk2
        exact ⟨k2, _, by rw [Stmt.linesToks_cons, hks2]; rfl, hk2e⟩
    rw [Parse.stmts]
    refine Runs.peek_bind ?_
    simp only [isSym_of hk0, hk0, decide_eq_false hkc, Bool.false_eq_true, ite_false]
    simp only [show (k == Kind.eof) = false from by rw [Kind.beq_eq]; exact decide_eq_false hkf,
      Bool.false_eq_true, ite_false]
    have hw1 := hw
    rw [hR] at hw1
    refine Runs.bind (hS s (by simp) ctx i f t' R' hp.1 hw1 ht' (by omega) (by omega))
      fun s' hs' => ?_
    have hw2 := hw.drop
    refine Runs.idx (by omega) (Runs.mono (ih (fun x hx => hS x (by simp [hx])) ctx _ f R
      (s' :: acc) hp.2 hw2 (by omega) (by omega)) ?_)
    rintro r ⟨ms, rfl, hms⟩
    exact ⟨s' :: ms, by simp, by simp [hs', hms]⟩

theorem Runs.block_of (b : List Stmt) (hS : ∀ s ∈ b, SGoal s) : BGoal b := by
  intro ctx i f R hp hw hf hd
  have e : Stmt.bodyToks b ++ R = .symbol "{" :: (Stmt.linesToks b ++ .symbol "}" :: R) := by
    simp [Stmt.bodyToks]
  have hT : (Stmt.bodyToks b).length = (Stmt.linesToks b).length + 2 := by
    simp [Stmt.bodyToks]
  rw [e] at hw
  rw [hT] at hf hd ⊢
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Parse.block]
  refine Runs.sym_bind hw.head ?_
  refine Runs.idx (by omega) (Runs.mono (Runs.stmts b hS ctx _ f R [] hp hw.tail (by omega)
    (by omega)) ?_)
  rintro r ⟨ms, rfl, hms⟩
  simpa using hms

theorem Stmt.toks_lt_body {b : List Stmt} {x : Stmt} (hx : x ∈ b) :
    x.toks.length < (Stmt.bodyToks b).length := by
  have : x.toks.length ≤ (Stmt.linesToks b).length := by
    induction b with
    | nil => simp at hx
    | cons s ss ih =>
      rw [Stmt.linesToks_cons, List.length_append]
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have := ih hx; omega
  simp [Stmt.bodyToks]; omega

theorem Runs.stmt_of (s : Stmt) (hIH : ∀ x : Stmt, x.toks.length < s.toks.length → SGoal x) :
    SGoal s := by
  have hB : ∀ b : List Stmt, (Stmt.bodyToks b).length ≤ s.toks.length → BGoal b :=
    fun b hb => Runs.block_of b fun x hx => hIH x (by have := Stmt.toks_lt_body hx; omega)
  cases s with
  | «local» p m n ty v => exact Runs.stmt_local p m n ty v
  | assign p t v => exact Runs.stmt_assign p t v
  | connect p t v => exact Runs.stmt_connect p t v
  | reg p n ty dm v => exact Runs.stmt_reg p n ty dm v
  | wire p n ty dm => exact Runs.stmt_wire p n ty dm
  | mem p n ty v dm => exact Runs.stmt_mem p n ty v dm
  | input p n k ty dm => exact Runs.stmt_input p n k ty dm
  | output p n k ty dm => exact Runs.stmt_output p n k ty dm
  | inst p n qs m xs map => exact Runs.stmt_inst p n qs m xs map
  | ret p o => cases o with
    | none => exact Runs.stmt_ret_none p
    | some v => exact Runs.stmt_ret_some p v
  | ctIf p c y o => cases o with
    | none => exact Runs.stmt_ctIf_none p c y (hB y (by simp [Stmt.toks]; omega))
    | some n =>
      exact Runs.stmt_ctIf_some p c y n (hB y (by simp [Stmt.toks]; omega))
        (hB n (by simp [Stmt.toks]; omega))
  | ctFor p x lo hi b => exact Runs.stmt_ctFor p x lo hi b (hB b (by simp [Stmt.toks]; omega))
  | block p b => exact Runs.stmt_block p b (hB b (by simp [Stmt.toks]))
  | expr p v => exact Runs.stmt_expr p v
  | alias p n ty => exact Runs.stmt_alias p n ty

theorem sgoals (n : Nat) : ∀ s : Stmt, s.toks.length < n → SGoal s := by
  induction n with
  | zero => intro s h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih => intro s hs; exact Runs.stmt_of s fun x hx => ih x (by omega)

/-!
The statement lemma: `stmt` reads the kinds of a printable statement back to it, up to
positions. It reads exactly its kinds.
-/
theorem Runs.stmt_print (s : Stmt) : SGoal s := sgoals _ s (Nat.lt_succ_self _)

/-! The block lemma: `block` reads the kinds of a printable body back to it. -/
theorem Runs.block_print (b : List Stmt) : BGoal b :=
  Runs.block_of b fun s _ => Runs.stmt_print s

end Silicon.Source.ParsePrint
