-- SPDX-License-Identifier: Apache-2.0
import Std

/-! Distinct owners give disjoint lists of entries. -/
namespace List

theorem flatMap_nodup_owners {α β κ : Type} (xs : List α) (f : α → List β)
    (label : α → Option κ) (owner : β → κ)
    (labels : (xs.filterMap label).Nodup)
    (within : ∀ a ∈ xs, (f a).Nodup)
    (owns : ∀ a ∈ xs, ∀ b ∈ f a, label a = some (owner b)) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have wt : ∀ a ∈ xs, (f a).Nodup := fun a ha => within a (List.mem_cons_of_mem _ ha)
    have ot : ∀ a ∈ xs, ∀ b ∈ f a, label a = some (owner b) :=
      fun a ha => owns a (List.mem_cons_of_mem _ ha)
    have lt : (xs.filterMap label).Nodup := by
      cases hl : label a with
      | none => simpa [List.filterMap_cons, hl] using labels
      | some v => exact (List.nodup_cons.mp (by simpa [List.filterMap_cons, hl] using labels)).2
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨within a (List.mem_cons_self ..), ih lt wt ot, ?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
    have ha := owns a (List.mem_cons_self ..) x hx
    have hb := ot b hb x hxb
    simp only [List.filterMap_cons, ha, List.nodup_cons] at labels
    apply labels.1
    exact List.mem_filterMap.mpr ⟨b, by assumption, hb⟩

/-!
A structural insertion sort. The kernel reduces it, but not `mergeSort`, which uses well-founded
recursion. For a transitive and total order both give the same list.
-/
def orderedInsertBy {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: orderedInsertBy le a l

def insertionSortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: l => orderedInsertBy le a (insertionSortBy le l)

theorem orderedInsertBy_append {α : Type} (le : α → α → Bool) (a : α) (l₁ l₂ : List α)
    (before : ∀ b ∈ l₁, le a b = false) (after : ∀ b ∈ l₂, le a b = true) :
    orderedInsertBy le a (l₁ ++ l₂) = l₁ ++ a :: l₂ := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b l₂ => simp [orderedInsertBy, after b (by simp)]
  | cons b l₁ ih =>
    simp [orderedInsertBy, before b (by simp), ih (fun c hc => before c (by simp [hc]))]

theorem insertionSortBy_eq_mergeSort {α : Type} (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (l : List α) : insertionSortBy le l = l.mergeSort le := by
  induction l with
  | nil => simp [insertionSortBy]
  | cons a l ih =>
    obtain ⟨l₁, l₂, merged, rest, before⟩ := List.mergeSort_cons trans total a l
    have sorted := List.pairwise_mergeSort trans total (a :: l)
    rw [merged] at sorted
    have after : ∀ b ∈ l₂, le a b = true :=
      (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    simp only [insertionSortBy]
    rw [ih, rest, merged]
    exact orderedInsertBy_append le a l₁ l₂ (fun b hb => by simpa using before b hb) after

end List
