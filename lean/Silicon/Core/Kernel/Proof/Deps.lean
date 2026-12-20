-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Check
import Silicon.Core.Kernel.Deps
import Silicon.Core.Kernel.Proof.Tree

/-!
`combinationalOk` is sound against the rule `Combinational`. The settled contracts contain the
contracts of `designDeps` for each fuel, so each graph of the rule is part of a checked graph.
-/
namespace Silicon.Core.Kernel

open Rules GraphReach
open Deps (Node)

/-! Each output of `a` is an output of `b`, and its inputs are inputs in `b`. -/
def Sub (a b : List (String × List String)) : Prop :=
  ∀ o ds, (o, ds) ∈ a → ∃ ds', (o, ds') ∈ b ∧ ∀ x ∈ ds, x ∈ ds'

def ChildSub (c c' : String → Option Deps) : Prop := ∀ n, Sub ((c n).getD []) ((c' n).getD [])

/-! Each row of `g` is part of a row of `g'` with the same node. -/
def GraphSub (g g' : List (Node × List Node)) : Prop :=
  ∀ row ∈ g, ∃ row' ∈ g', row'.1 = row.1 ∧ ∀ x ∈ row.2, x ∈ row'.2

private theorem sub_refl (a : List (String × List String)) : Sub a a :=
  fun _ ds h => ⟨ds, h, fun _ hx => hx⟩

private theorem equations_sub {c c' : String → Option Deps} (hc : ChildSub c c') (s : Stmt) :
    ∀ row ∈ Deps.equations c s, ∃ row' ∈ Deps.equations c' s,
      row'.1 = row.1 ∧ ∀ x ∈ row.2, x ∈ row'.2 := by
  intro row hrow
  cases s with
  | let_ => exact ⟨row, hrow, rfl, fun _ h => h⟩
  | assign => exact ⟨row, hrow, rfl, fun _ h => h⟩
  | inst p n child inputs =>
    simp only [Deps.equations] at hrow
    obtain ⟨⟨o, ds⟩, hmem, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨ds', hmem', hsub⟩ := hc child o ds hmem
    refine ⟨_, List.mem_map.mpr ⟨(o, ds'), hmem', rfl⟩, rfl, ?_⟩
    intro x hx
    simp only [List.mem_flatMap] at hx ⊢
    obtain ⟨y, hy, hx⟩ := hx
    exact ⟨y, hsub y hy, hx⟩
  | reg => simp [Deps.equations] at hrow
  | mem => simp [Deps.equations] at hrow
  | next => simp [Deps.equations] at hrow
  | write => simp [Deps.equations] at hrow

theorem graph_sub {c : String → Option Deps} {t : Tree Deps} (hc : ChildSub c t.get?)
    (m : Module) : GraphSub (Deps.graph m c) (rows t m) := by
  intro row hrow
  simp only [Deps.graph, List.mem_map, List.mem_flatMap] at hrow
  obtain ⟨⟨n, rs⟩, ⟨s, hs, he⟩, rfl⟩ := hrow
  obtain ⟨row', h', hk, hsub⟩ := equations_sub hc s _ he
  exact ⟨row', List.mem_flatMap.mpr ⟨s, hs, h'⟩, hk, fun x hx => hsub x (List.mem_filter.mp hx).1⟩

private theorem lookup_mem {g : List (Node × List Node)} {x : Node} {v : List Node}
    (h : g.lookup x = some v) : (x, v) ∈ g := by
  induction g with
  | nil => simp at h
  | cons a g ih =>
    rcases a with ⟨k, w⟩
    by_cases hk : x = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      simp [h]
    · have hb : (x == k) = false := by simpa using hk
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem ranksOk_edges {f : Node → Nat × Nat} {rs : List (Node × List Node)}
    (h : ranksOk f rs = true) : ∀ row ∈ rs, ∀ dep ∈ row.2, (f dep).1 < (f row.1).1 := by
  simpa only [ranksOk, List.all_eq_true, Nat.blt_eq] using h

private theorem graphOk_ranks {f : Node → Nat × Nat} {rs : List (Node × List Node)}
    {m : Module} (h : graphOk f rs m = true) : ranksOk f rs = true := by
  simp only [graphOk, Bool.and_eq_true] at h
  exact h.1.1

private theorem graphOk_masks {f : Node → Nat × Nat} {rs : List (Node × List Node)}
    {m : Module} (h : graphOk f rs m = true) : ∀ row ∈ rs, ∀ dep ∈ row.2,
      ((f dep).2 ||| (f row.1).2) = (f row.1).2 := by
  simp only [graphOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.1.2

private theorem graphOk_inputs {f : Node → Nat × Nat} {rs : List (Node × List Node)}
    {m : Module} (h : graphOk f rs m = true) :
    ∀ e ∈ (Deps.inputs m).zipIdx, (f (.name e.1)).2.testBit e.2 = true := by
  simp only [graphOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-! A walk keeps each input of the mask of its end in the mask of its start. -/
private theorem mask_walk {f : Node → Nat × Nat} {rs : List (Node × List Node)} {m : Module}
    {g : List (Node × List Node)} (h : graphOk f rs m = true) (hg : GraphSub g rs)
    {k : Nat} {x y : Node} (w : Walk g k x y) (j : Nat) :
    (f y).2.testBit j = true → (f x).2.testBit j = true := by
  induction w with
  | refl => exact id
  | @step a b _ _ hb _ ih =>
    intro hy
    cases hl : g.lookup a with
    | none => simp [hl] at hb
    | some ds =>
      rw [hl, Option.getD_some] at hb
      obtain ⟨row', hrow', hk, hsub⟩ := hg (a, ds) (lookup_mem hl)
      have edge := graphOk_masks h row' hrow' b (hsub b hb)
      rw [hk] at edge
      rw [← edge, Nat.testBit_or, ih hy, Bool.true_or]

private theorem mem_zipIdx {l : List String} {x : String} (h : x ∈ l) (n : Nat) :
    ∃ j, (x, j) ∈ l.zipIdx n := by
  induction l generalizing n with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨n, by simp [List.zipIdx_cons]⟩
    · obtain ⟨j, hj⟩ := ih h (n + 1)
      exact ⟨j, by simp [List.zipIdx_cons, hj]⟩

theorem moduleOk_some {t : Tree Deps} {m : Module} (h : moduleOk t m = true) :
    ∃ f, search t m = some f ∧ graphOk f (rows t m) m = true := by
  unfold moduleOk at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · contradiction

/-! A checked module has the contract of `Deps.infer`, or a larger one. -/
theorem infer_sub {c : String → Option Deps} {t : Tree Deps} (hc : ChildSub c t.get?)
    {m : Module} (h : moduleOk t m = true) : Sub (Deps.infer m c) (itemDeps t (.module m)) := by
  obtain ⟨f, hs, hok⟩ := moduleOk_some h
  intro o ds hmem
  have entry := Deps.infer_entry_inputs m c o ds hmem
  obtain ⟨p, hp, hsome⟩ := List.mem_filterMap.mp hmem
  split at hsome
  · rename_i hdir
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
    obtain ⟨rfl, -⟩ := hsome
    refine ⟨maskInputs m (f (.name p.name)).2, ?_, ?_⟩
    · simp only [itemDeps, hs]
      exact List.mem_filterMap.mpr ⟨p, hp, by simp [hdir]⟩
    · intro x hx
      obtain ⟨hin, len, w⟩ := (entry x).mp hx
      obtain ⟨j, hj⟩ := mem_zipIdx ((Deps.mem_inputs m x).mpr hin) 0
      have base := graphOk_inputs hok (x, j) hj
      have top := mask_walk hok (graph_sub hc m) w j base
      unfold maskInputs
      exact List.mem_filterMap.mpr ⟨(x, j), hj, by simp [top]⟩
  · contradiction

private theorem lookup_sub (items : List Item) (g h : Item → Deps)
    (hs : ∀ i ∈ items, Sub (g i) (h i)) (n : String) :
    Sub (((items.map fun i => (Item.name i, g i)).lookup n).getD [])
      (((items.map fun i => (Item.name i, h i)).lookup n).getD []) := by
  induction items with
  | nil => exact sub_refl _
  | cons i items ih =>
    by_cases hk : n = Item.name i
    · subst hk
      simp only [List.map_cons, List.lookup, beq_self_eq_true]
      exact hs i (by simp)
    · have hb : (n == Item.name i) = false := by simpa using hk
      simp only [List.map_cons, List.lookup, hb]
      exact ih fun j hj => hs j (List.mem_cons_of_mem _ hj)

theorem settle_some {d : Design} : ∀ {fuel : Nat} {table : List (String × Deps)} {t : Tree Deps},
    settle d fuel table = some t → ∃ table, t = Tree.ofList table ∧ nextTable d t = table
  | 0, _, _, h => by simp [settle] at h
  | fuel + 1, table, t, h => by
    simp only [settle] at h
    split at h
    · rename_i heq
      cases h
      exact ⟨table, rfl, heq⟩
    · exact settle_some h

/-! The settled contracts contain the contracts of `designDeps` for each fuel. -/
theorem designDeps_sub {d : Design} (hn : Names d) {t : Tree Deps}
    {table : List (String × Deps)} (ht : t = Tree.ofList table) (hround : nextTable d t = table)
    (hok : ∀ m ∈ Typed.modules d, moduleOk t m = true) :
    ∀ k, ChildSub (Typed.designDeps d k) t.get?
  | 0 => fun _ => by
    simp only [Typed.designDeps, Typed.dependencyTable, List.lookup]
    exact fun _ _ h => by cases h
  | k + 1 => fun n => by
    have names : (table.map Prod.fst).Nodup := by
      rw [← hround]
      simpa [nextTable, List.map_map, Function.comp_def] using hn.1.1
    have hget : t.get? n = table.lookup n := by
      rw [ht]
      exact get?_ofList table names n
    rw [hget, ← hround]
    simp only [Typed.designDeps, Typed.dependencyTable, nextTable]
    apply lookup_sub
    intro i hi
    cases i with
    | extern e => exact sub_refl _
    | module m =>
      exact infer_sub (designDeps_sub hn ht hround hok k)
        (hok m (List.mem_filterMap.mpr ⟨.module m, hi, rfl⟩))

private theorem lookup_self {l : List Node} {v : Node → Nat} {x : Node} (h : x ∈ l) :
    (l.map fun n => (n, v n)).lookup x = some (v x) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases hx : x = a
    · subst hx
      simp
    · have hb : (x == a) = false := by simpa using hx
      simp only [List.map_cons, List.lookup, hb]
      exact ih (by simpa [hx] using h)

/-! The ranks of the search rank each graph that is part of the checked graph. -/
theorem ranked_sub {f : Node → Nat × Nat} {rs : List (Node × List Node)}
    {g : List (Node × List Node)} (h : ranksOk f rs = true) (hg : GraphSub g rs) :
    ∃ r, Typed.Ranked g r := by
  let nodes := rs.flatMap fun row => row.1 :: row.2
  refine ⟨nodes.map fun n => (n, (f n).1), fun row hrow dep hdep => ?_⟩
  obtain ⟨row', h', hk, hsub⟩ := hg row hrow
  have hdep' := hsub dep hdep
  have edge := ranksOk_edges h row' h' dep hdep'
  have hrow' : row'.1 ∈ nodes := List.mem_flatMap.mpr ⟨row', h', List.mem_cons_self ..⟩
  have hdepn : dep ∈ nodes := List.mem_flatMap.mpr ⟨row', h', List.mem_cons_of_mem _ hdep'⟩
  simp only [Typed.rank, lookup_self hdepn, ← hk, lookup_self hrow', Option.getD_some]
  exact edge

theorem combinationalOk_sound {d : Design} (hn : Names d) (h : combinationalOk d = true) :
    Combinational d := by
  unfold combinationalOk at h
  split at h
  · rename_i t hs
    obtain ⟨table, ht, hround⟩ := settle_some hs
    have hok := List.all_eq_true.mp h
    have sub := designDeps_sub hn ht hround hok d.depsFuel
    intro m hm
    obtain ⟨f, -, hr⟩ := moduleOk_some (hok m hm)
    exact ranked_sub (graphOk_ranks hr) (graph_sub sub m)
  · contradiction

end Silicon.Core.Kernel
