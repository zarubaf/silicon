-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Kernel.Widths
import Silicon.Core.Kernel.Proof.Check

/-!
`widthsOk` is sound against the rule `Widths`. A type of `tyOf` gives a typed expression, so a
checked statement has a typed form.
-/
namespace Silicon.Core.Kernel

open Rules

variable {ctx : Typed.Ctx} {look : Deps.Node → Option Typed.Kind}

/-! A type of `tyOf` gives a typed expression, when each hit of `look` is a hit of `ctx`. -/
theorem tyOf_sound (hl : ∀ n k, look n = some k → ctx.lookup n = some k) :
    ∀ (e : Expr) (ty : Ty), tyOf look e = some ty → Typed.HasExpr ctx ty e := by
  intro e
  induction e with
  | ref p n =>
    intro ty h
    simp only [tyOf] at h
    split at h <;> try contradiction
    all_goals cases h
    · exact ⟨.ref p (.name n) (hl _ _ ‹_›), rfl⟩
    · exact ⟨.clock p n (hl _ _ ‹_›), rfl⟩
  | port p i n =>
    intro ty h
    simp only [tyOf] at h
    split at h <;> try contradiction
    cases h
    exact ⟨.ref p (.port i n) (hl _ _ ‹_›), rfl⟩
  | const p w v =>
    intro ty h
    simp only [tyOf, Option.some.injEq] at h
    subst h
    exact ⟨.const p w v, rfl⟩
  | un p o a ih =>
    intro ty h
    simp only [tyOf, bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    cases h
    obtain ⟨t, ht⟩ := ih _ hx
    exact ⟨.un p o t, by simp only [Typed.Expr.erase, ht]⟩
  | bin p o a b ia ib =>
    intro ty h
    simp only [tyOf, bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, h⟩ := h
    split at h <;> try contradiction
    obtain ⟨ta, hta⟩ := ia _ hx
    obtain ⟨tb, htb⟩ := ib _ hy
    split at h
    next ho =>
      split at h <;> try contradiction
      next hb =>
        cases h
        subst ho
        exact ⟨.concat p ta tb hb, by simp only [Typed.Expr.erase, hta, htb]⟩
    next ho =>
      split at h <;> try contradiction
      next hw =>
        subst hw
        cases h
        exact ⟨.bin p o ho ta tb, by simp only [Typed.Expr.erase, hta, htb]⟩
  | icmp p o a b ia ib =>
    intro ty h
    simp only [tyOf, bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, h⟩ := h
    split at h <;> try contradiction
    obtain ⟨ta, hta⟩ := ia _ hx
    obtain ⟨tb, htb⟩ := ib _ hy
    split at h <;> try contradiction
    next hw =>
      subst hw
      cases h
      exact ⟨.icmp p o ta tb, by simp only [Typed.Expr.erase, hta, htb]⟩
  | mux p c a b ic ia ib =>
    intro ty h
    simp only [tyOf, bind, Option.bind_eq_some_iff] at h
    obtain ⟨tc, hc, x, hx, h⟩ := h
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨tb, hb, h⟩ := h
    split at h <;> try contradiction
    next hw =>
      obtain ⟨rfl, rfl⟩ := hw
      cases h
      obtain ⟨xc, hxc⟩ := ic _ hc
      obtain ⟨xa, hxa⟩ := ia _ hx
      obtain ⟨xb, hxb⟩ := ib _ hb
      exact ⟨.mux p xc xa xb, by simp only [Typed.Expr.erase, hxc, hxa, hxb]⟩
  | extract p a lo count ih =>
    intro ty h
    simp only [tyOf, bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    split at h <;> try contradiction
    next hb =>
      cases h
      obtain ⟨t, ht⟩ := ih _ hx
      exact ⟨.extract p t lo count hb, by simp only [Typed.Expr.erase, ht]⟩
  | replicate p a count ih =>
    intro ty h
    simp only [tyOf, bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    split at h <;> try contradiction
    next hb =>
      cases h
      obtain ⟨t, ht⟩ := ih _ hx
      exact ⟨.replicate p t count hb, by simp only [Typed.Expr.erase, ht]⟩
  | read p n a ih =>
    intro ty h
    simp only [tyOf] at h
    split at h <;> try contradiction
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨ta, ha, h⟩ := h
    split at h <;> try contradiction
    next hw =>
      subst hw
      cases h
      obtain ⟨t, ht⟩ := ih _ ha
      exact ⟨.read p n (hl _ _ ‹_›) t, by simp only [Typed.Expr.erase, ht]⟩

private theorem decide_sound (hl : ∀ n k, look n = some k → ctx.lookup n = some k)
    {e : Expr} {ty : Ty} (h : decide (tyOf look e = some ty) = true) : Typed.HasExpr ctx ty e :=
  tyOf_sound hl e ty (of_decide_eq_true h)

/-! A checked statement has a typed form. -/
theorem stmtOk_sound {d : Design} (hn : Names d)
    (hl : ∀ n k, look n = some k → ctx.lookup n = some k) (s : Stmt)
    (h : stmtOk look (itemTree d) s = true) : Typed.HasStmt ctx (Typed.portsOf d) s := by
  cases s with
  | let_ p n w e =>
    simp only [stmtOk] at h
    exact (Typed.hasStmt_let ..).mpr (decide_sound hl h)
  | reg p n w c r =>
    rw [Typed.hasStmt_reg]
    intro reset hr
    cases r with
    | none => simp at hr
    | some r =>
      simp only [Option.mem_def, Option.some.injEq] at hr
      subst hr
      simp only [stmtOk, Option.all_some, Bool.and_eq_true] at h
      exact ⟨decide_sound hl h.1, decide_sound hl h.2⟩
  | next p n e =>
    simp only [stmtOk] at h
    rw [Typed.hasStmt_next]
    split at h <;> try contradiction
    refine ⟨_, ?_, decide_sound hl h⟩
    simp only [Typed.valueTy, hl _ _ ‹look (.name n) = _›]
  | assign p n e =>
    simp only [stmtOk] at h
    rw [Typed.hasStmt_assign]
    split at h <;> try contradiction
    refine ⟨_, ?_, decide_sound hl h⟩
    simp only [Typed.valueTy, hl _ _ ‹look (.name n) = _›]
  | mem p n w depth c => exact Typed.hasStmt_mem ..
  | write p n index a v en =>
    simp only [stmtOk] at h
    rw [Typed.hasStmt_write]
    split at h <;> try contradiction
    simp only [Bool.and_eq_true] at h
    exact ⟨_, _, hl _ _ ‹_›, decide_sound hl h.1.1, decide_sound hl h.1.2, decide_sound hl h.2⟩
  | inst p n child xs =>
    rw [Typed.hasStmt_inst]
    intro x hx
    simp only [stmtOk, itemTree_get? hn] at h
    cases hf : findItem d child with
    | none =>
      simp only [hf, Option.map_none, List.isEmpty_iff] at h
      subst h
      cases hx
    | some i =>
      simp only [hf, Option.map_some, List.all_eq_true] at h
      have hx' := h x hx
      have hi : i ∈ d.items := List.mem_of_find?_eq_some hf
      rw [children_spec hn i hi] at hx'
      cases hq : (Item.ports i).find? (·.name == x.1) with
      | none => simp [hq] at hx'
      | some q =>
        simp only [hq, Option.any_some] at hx'
        refine ⟨q, ?_, ?_, decide_sound hl hx'⟩
        · show q ∈ ((findItem d child).map Item.ports).getD []
          rw [hf]
          exact List.mem_of_find?_eq_some hq
        · simpa using List.find?_some hq

/-! A hit of the tree of a context with distinct keys is a hit of the context. -/
theorem findK_sound {ctx : Typed.Ctx} (h : distinct (ctx.map fun e => nodeKey e.1) = true)
    (n : Deps.Node) (k : Typed.Kind) (hf : findK (contextTree ctx) n = some k) :
    ctx.lookup n = some k := by
  have hk := distinct_nodup h
  have keyed : ((ctx.map fun e => (nodeKey e.1, e)).map Prod.fst).Nodup := by
    simpa only [List.map_map, Function.comp_def] using hk
  have nodes : (ctx.map Prod.fst).Nodup :=
    List.pairwise_map.mpr ((List.pairwise_map.mp hk).imp fun hne he => hne (congrArg nodeKey he))
  unfold findK contextTree at hf
  rw [find?_ofKeys _ keyed] at hf
  cases hl : (ctx.map fun e => (nodeKey e.1, e)).lookup (nodeKey n) with
  | none => simp [hl] at hf
  | some e =>
    obtain ⟨a, b⟩ := e
    simp only [hl] at hf
    split at hf
    · rename_i heq
      cases hf
      have ha : a = n := by simpa using heq
      subst ha
      obtain ⟨e', he', hee⟩ := List.mem_map.mp (mem_of_lookup hl)
      simp only [Prod.mk.injEq] at hee
      obtain ⟨-, rfl⟩ := hee
      exact lookup_of_mem nodes he'
    · contradiction

private theorem portsK_eq {d : Design} (hn : Names d) :
    (fun c => (((itemTree d).get? c).map fun e => Item.ports e.1).getD []) = Typed.portsOf d := by
  funext c
  rw [itemTree_get? hn, Option.map_map]
  rfl

theorem widthsOk_sound {d : Design} (hn : Names d) (h : widthsOk d = true) : Widths d := by
  simp only [widthsOk, List.all_eq_true, Bool.and_eq_true] at h
  intro m hm s hs
  obtain ⟨hd, hb⟩ := h m hm
  have hctx : contextK (itemTree d) m = Typed.context d m := by
    unfold contextK Typed.context
    rw [portsK_eq hn]
  have hl : ∀ n k, findK (contextTree (contextK (itemTree d) m)) n = some k →
      (Typed.context d m).lookup n = some k := fun n k hf => by
    rw [← hctx]
    exact findK_sound hd n k hf
  exact stmtOk_sound hn hl s (hb s hs)

end Silicon.Core.Kernel
