-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Check
import Silicon.Core.Kernel.Deps
import Silicon.Core.Kernel.Proof.Tree

/-!
`combinationalOk` and `hierarchyOk` are sound against the rules `Combinational` and
`Hierarchy`. The settled contracts contain the contracts of `designDeps` for each fuel, so each
graph of the rule is part of a checked graph.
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
      obtain ⟨row', hrow', hk, hsub⟩ := hg (a, ds) (mem_of_lookup hl)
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

/-! A checked module has the contract of `Deps.infer`, or a larger one. -/
theorem infer_sub {c : String → Option Deps} {t : Tree Deps} (hc : ChildSub c t.get?)
    {m : Module} {f : Node → Nat × Nat} (hok : graphOk f (rows t m) m = true) :
    Sub (Deps.infer m c) (contract (.module m, some f)) := by
  intro o ds hmem
  have entry := Deps.infer_entry_inputs m c o ds hmem
  obtain ⟨p, hp, hsome⟩ := List.mem_filterMap.mp hmem
  split at hsome
  · rename_i hdir
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
    obtain ⟨rfl, -⟩ := hsome
    refine ⟨maskInputs m (f (.name p.name)).2, ?_, ?_⟩
    · simp only [contract]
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

/-! The table of the contracts of a round. -/
def table (r : List (Item × Option (Node → Nat × Nat))) : List (String × Deps) :=
  r.map fun e => (Item.name e.1, contract e)

private theorem outputs_congr (m : Module) (f g : Node → Nat × Nat) : ∀ ps : List Port,
    (ps.filterMap fun p => if p.dir == .output then some (f (.name p.name)).2 else none) =
      (ps.filterMap fun p => if p.dir == .output then some (g (.name p.name)).2 else none) →
    (ps.filterMap fun p =>
      if p.dir == .output then some (p.name, maskInputs m (f (.name p.name)).2) else none) =
      (ps.filterMap fun p =>
        if p.dir == .output then some (p.name, maskInputs m (g (.name p.name)).2) else none)
  | [], _ => rfl
  | p :: ps, h => by
    by_cases hp : (p.dir == .output) = true
    · simp only [List.filterMap_cons, hp, ↓reduceIte, List.cons.injEq] at h ⊢
      exact ⟨by rw [h.1], outputs_congr m f g ps h.2⟩
    · simp only [List.filterMap_cons, hp] at h ⊢
      exact outputs_congr m f g ps h

/-! Two rounds with the same masks have the same contracts. -/
private theorem table_congr (search search' : Item → Option (Node → Nat × Nat)) :
    ∀ items : List Item,
    (items.map fun i => (i, search i)).map masks = (items.map fun i => (i, search' i)).map masks →
    table (items.map fun i => (i, search i)) = table (items.map fun i => (i, search' i))
  | [], _ => rfl
  | i :: items, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [table, List.map_cons, List.cons.injEq] at ⊢
    refine ⟨?_, table_congr search search' items h.2⟩
    cases i with
    | extern e => rfl
    | module m =>
      cases hs : search (.module m) <;> cases hs' : search' (.module m) <;>
        simp only [masks, hs, hs', reduceCtorEq, Option.some.injEq] at h
      all_goals first
        | rfl
        | exact absurd h.1 id
        | simp only [contract, outputs_congr m _ _ _ h.1]

/-! A state of the rounds: the tree holds a table, and a round with the masks `ks` gives it. -/
def Settled (d : Design) (ks : List (Option (List Nat))) (t : Tree Deps) : Prop :=
  ∃ tb, t = Tree.ofList tb ∧ ((searches d t).map masks = ks → table (searches d t) = tb)

theorem settle_some {d : Design} : ∀ {fuel : Nat} {ks : List (Option (List Nat))}
    {t t' : Tree Deps} {r : List (Item × Option (Node → Nat × Nat))}, Settled d ks t →
    settle d fuel ks t = some (t', r) →
      r = searches d t' ∧ ∃ tb, t' = Tree.ofList tb ∧ table (searches d t') = tb
  | 0, _, _, _, _, _, h => by simp [settle] at h
  | fuel + 1, ks, t, t', r, ⟨tb, ht, hs⟩, h => by
    simp only [settle] at h
    split at h
    · rename_i heq
      cases h
      exact ⟨rfl, tb, ht, hs (by simpa using heq)⟩
    · refine settle_some ⟨table (searches d t), rfl, fun hk => ?_⟩ h
      exact table_congr _ _ d.items hk

private theorem settled_start (d : Design) : Settled d [] (Tree.ofList []) := by
  refine ⟨[], rfl, fun h => ?_⟩
  have : d.items = [] := by simpa [searches] using h
  simp [table, searches, this]

/-! The settled contracts contain the contracts of `designDeps` for each fuel. -/
theorem designDeps_sub {d : Design} (hn : Names d) {t : Tree Deps}
    {tb : List (String × Deps)} (ht : t = Tree.ofList tb) (hround : table (searches d t) = tb)
    (hok : ∀ m ∈ Typed.modules d, ∃ f, search t m = some f ∧ graphOk f (rows t m) m = true) :
    ∀ k, ChildSub (Typed.designDeps d k) t.get?
  | 0 => fun _ => by
    simp only [Typed.designDeps, Typed.dependencyTable, List.lookup]
    exact fun _ _ h => by cases h
  | k + 1 => fun n => by
    have names : (tb.map Prod.fst).Nodup := by
      rw [← hround]
      simpa [table, searches, List.map_map, Function.comp_def] using hn.1.1
    have hget : t.get? n = tb.lookup n := by
      rw [ht]
      exact get?_ofList tb names n
    rw [hget, ← hround]
    simp only [Typed.designDeps, Typed.dependencyTable, table, searches, List.map_map,
      Function.comp_def]
    apply lookup_sub
    intro i hi
    cases i with
    | extern e => exact sub_refl _
    | module m =>
      obtain ⟨f, hs, hg⟩ := hok m (List.mem_filterMap.mpr ⟨.module m, hi, rfl⟩)
      simp only [hs]
      exact infer_sub (designDeps_sub hn ht hround hok k) hg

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
  cases hs : settle d d.depsFuel [] (Tree.ofList []) with
  | none => simp [hs] at h
  | some p =>
    obtain ⟨t, r⟩ := p
    simp only [hs, List.all_eq_true] at h
    obtain ⟨rfl, tb, ht, hround⟩ := settle_some (settled_start d) hs
    have hok : ∀ m ∈ Typed.modules d, ∃ f, search t m = some f ∧
        graphOk f (rows t m) m = true := by
      intro m hm
      have hi : Item.module m ∈ d.items := by
        obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hm
        cases i with
        | module m' => cases he; exact hi
        | extern _ => cases he
      have := h (.module m, search t m) (List.mem_map.mpr ⟨_, hi, rfl⟩)
      cases hf : search t m with
      | none => simp [hf] at this
      | some f => exact ⟨f, rfl, by simpa [hf] using this⟩
    have sub := designDeps_sub hn ht hround hok d.depsFuel
    intro m hm
    obtain ⟨f, -, hr⟩ := hok m hm
    exact ranked_sub (graphOk_ranks hr) (graph_sub sub m)

theorem hierarchyOk_sound {d : Design} (h : hierarchyOk d = true) : Hierarchy d := by
  simp only [hierarchyOk] at h
  split at h
  · exact ranked_sub h fun row hrow => ⟨row, hrow, rfl, fun _ hx => hx⟩
  · contradiction

end Silicon.Core.Kernel
