-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Kernel.Tree
import Silicon.Core.Kernel.Proof.Key

/-! The sort sorts, and the tree answers each look-up as the list does. -/
namespace Silicon.Core.Kernel

variable {α : Type}

theorem merge_eq (le : α → α → Bool) (xs ys : List α) :
    merge le xs ys = List.merge xs ys le := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [merge, mergeInto]
    | cons y ys ihy =>
      simp only [merge] at ihy ⊢
      simp only [mergeInto, List.cons_merge_cons]
      by_cases h : le x y
      · simp [h, ih]
      · simp [h, ihy]

private theorem split_perm : ∀ l : List α, List.Perm ((split l).1 ++ (split l).2) l
  | a :: b :: rest => by
    simp only [split, List.cons_append]
    exact List.Perm.cons a (List.perm_middle.trans (List.Perm.cons b (split_perm rest)))
  | [] => by simp [split]
  | [a] => by simp [split]

private theorem split_length : ∀ l : List α,
    (split l).1.length ≤ l.length ∧ (split l).2.length ≤ l.length
  | a :: b :: rest => by
    have := split_length rest
    simp only [split, List.length_cons]
    omega
  | [] => by simp [split]
  | [a] => by simp [split]

theorem sort_perm (le : α → α → Bool) : ∀ (n : Nat) (l : List α), List.Perm (sort le n l) l
  | n + 1, a :: b :: rest => by
    simp only [sort, merge_eq]
    refine (List.merge_perm_append le).trans ?_
    refine ((sort_perm le n _).append (sort_perm le n _)).trans ?_
    simp only [List.cons_append]
    exact List.Perm.cons a (List.perm_middle.trans (List.Perm.cons b (split_perm rest)))
  | 0, _ => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | _ + 1, [_] => List.Perm.refl _

theorem sort_sorted (le : α → α → Bool) (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) :
    ∀ (n : Nat) (l : List α), l.length ≤ n → (sort le n l).Pairwise (fun a b => le a b)
  | n + 1, a :: b :: rest, h => by
    have hs := split_length rest
    simp only [List.length_cons] at h
    simp only [sort, merge_eq]
    apply List.pairwise_merge trans total
    · exact sort_sorted le trans total n _ (by simp only [List.length_cons]; omega)
    · exact sort_sorted le trans total n _ (by simp only [List.length_cons]; omega)
  | 0, l, h => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)]
    exact List.Pairwise.nil
  | _ + 1, [], _ => List.Pairwise.nil
  | _ + 1, [_], _ => List.pairwise_singleton _ _

private theorem ascendingFrom_pairwise : ∀ {a : Nat} {l : List Nat},
    ascendingFrom a l = true → (a :: l).Pairwise (· < ·)
  | _, [], _ => List.pairwise_singleton _ _
  | a, b :: rest, h => by
    simp only [ascendingFrom, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := ascendingFrom_pairwise h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

private theorem ascending_pairwise : ∀ {l : List Nat}, ascending l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | _ :: _, h => ascendingFrom_pairwise h

theorem distinct_nodup {keys : List Nat} (h : distinct keys = true) : keys.Nodup :=
  List.Nodup.perm ((ascending_pairwise h).imp Nat.ne_of_lt) (sort_perm _ _ _)

theorem lookup_none {β γ : Type} [BEq β] [LawfulBEq β] {l : List (β × γ)} {q : β}
    (h : ∀ p ∈ l, p.1 ≠ q) : l.lookup q = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    have hq : (q == a) = false := by simpa using Ne.symm (h (a, b) (by simp))
    simp only [List.lookup_cons, hq]
    exact ih (fun p hp => h p (by simp [hp]))

theorem mem_of_lookup {β γ : Type} [BEq β] [LawfulBEq β] {l : List (β × γ)} {a : β} {b : γ}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rcases p with ⟨k, w⟩
    by_cases hk : a = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      simp [h]
    · have hb : (a == k) = false := by simpa using hk
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_of_mem {β γ : Type} [BEq β] [LawfulBEq β] {l : List (β × γ)}
    (h : (l.map Prod.fst).Nodup) {a : β} {b : γ} (hm : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => cases hm
  | cons p l ih =>
    rcases p with ⟨k, w⟩
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hm with he | hl
    · cases he
      simp
    · have hne : a ≠ k := fun hak => h.1 (List.mem_map.mpr ⟨(a, b), hl, hak⟩)
      have hb : (a == k) = false := by simpa using hne
      simp only [List.lookup_cons, hb]
      exact ih h.2 hl

theorem find_build : ∀ (n : Nat) (l : List (Nat × α)) (q : Nat), l.length ≤ n →
    l.Pairwise (fun a b => a.1 < b.1) → (Tree.build n l).find? q = l.lookup q
  | 0, l, q, h, _ => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)]
    rfl
  | n + 1, l, q, h, hp => by
    simp only [Tree.build]
    have whole := List.take_append_drop (l.length / 2) l
    generalize hd : l.drop (l.length / 2) = d at whole ⊢
    cases d with
    | nil =>
      have : l.length ≤ l.length / 2 := List.drop_eq_nil_iff.mp hd
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      rfl
    | cons e r =>
      rcases e with ⟨k, v⟩
      generalize l.take (l.length / 2) = L at whole ⊢
      subst whole
      simp only [List.length_append, List.length_cons] at h
      obtain ⟨hl, hr, hlr⟩ := List.pairwise_append.mp hp
      obtain ⟨hk, hr⟩ := List.pairwise_cons.mp hr
      have left := find_build n L q (by omega) hl
      have right := find_build n r q (by omega) hr
      show (Tree.node (Tree.build n L) k v (Tree.build n r)).find? q = _
      simp only [Tree.find?, List.lookup_append]
      by_cases h1 : q < k
      · have : (((k, v) :: r).lookup q) = none :=
          lookup_none fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact Nat.ne_of_gt h1
            · exact Nat.ne_of_gt (Nat.lt_trans h1 (hk p hp))
        simp [Nat.blt_eq, h1, left, this]
      · have hl' : L.lookup q = none :=
          lookup_none fun p hp => by
            have := hlr p hp (k, v) (by simp)
            simp only at this
            omega
        by_cases h2 : k < q
        · have hq : (q == k) = false := by simpa using Nat.ne_of_gt h2
          simp [Nat.blt_eq, h1, h2, right, hl', List.lookup_cons, hq]
        · have : q = k := by omega
          subst this
          simp [Nat.blt_eq, hl']

private theorem lookup_some {l : List (Nat × α)} (h : (l.map Prod.fst).Nodup) {k : Nat}
    {v : α} : l.lookup k = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hk : k = a
    · subst hk
      have : (k, v) ∉ l := fun hm => h.1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
      simp [this, eq_comm]
    · have hq : (k == a) = false := by simpa using hk
      simp [List.lookup_cons, hq, ih h.2, hk]

private theorem lookup_perm {l l' : List (Nat × α)} (p : List.Perm l l')
    (h : (l.map Prod.fst).Nodup) (k : Nat) : l.lookup k = l'.lookup k := by
  have h' : (l'.map Prod.fst).Nodup := h.perm (p.map _)
  ext v
  rw [lookup_some h, lookup_some h', p.mem_iff]

private theorem lookup_key (entries : List (String × α)) (n : String) :
    (entries.map fun e => (key e.1, e.2)).lookup (key n) = entries.lookup n := by
  induction entries with
  | nil => rfl
  | cons e entries ih =>
    rcases e with ⟨m, v⟩
    by_cases h : n = m
    · subst h
      simp
    · have hk : (key n == key m) = false := by
        simpa using fun e => h (key_injective e)
      have hn : (n == m) = false := by simpa using h
      simp only [List.map_cons, List.lookup_cons, hk, hn]
      exact ih

/-! With distinct keys, the tree answers each look-up as the list does. -/
theorem find?_ofKeys (entries : List (Nat × α)) (h : (entries.map Prod.fst).Nodup) (q : Nat) :
    (Tree.ofKeys entries).find? q = entries.lookup q := by
  let le := fun (a b : Nat × α) => Nat.ble a.1 b.1
  have perm := sort_perm le entries.length entries
  have sorted := sort_sorted le
    (fun a b c hab hbc => by simp only [le, Nat.ble_eq] at *; omega)
    (fun a b => by simp only [le, Bool.or_eq_true, Nat.ble_eq]; omega)
    entries.length entries (Nat.le_refl _)
  have hs : ((sort le entries.length entries).map Prod.fst).Nodup := h.perm (perm.map _).symm
  have strict : (sort le entries.length entries).Pairwise (fun a b => a.1 < b.1) := by
    refine (sorted.and (List.pairwise_map.mp hs)).imp ?_
    intro a b ⟨hab, hne⟩
    simp only [le, Nat.ble_eq] at hab
    omega
  change (Tree.build entries.length (sort le entries.length entries)).find? q = _
  rw [find_build _ _ _ (Nat.le_of_eq perm.length_eq) strict]
  exact lookup_perm perm hs _

/-! With distinct names, the tree answers each look-up as the list does. -/
theorem get?_ofList (entries : List (String × α)) (h : (entries.map Prod.fst).Nodup)
    (n : String) : (Tree.ofList entries).get? n = entries.lookup n := by
  have hk : ((entries.map fun e => (key e.1, e.2)).map Prod.fst).Nodup := by
    simp only [List.map_map]
    exact List.pairwise_map.mpr ((List.pairwise_map.mp h).imp fun hne e => hne (key_injective e))
  change (Tree.ofKeys _).find? (key n) = _
  rw [find?_ofKeys _ hk, lookup_key entries n]

end Silicon.Core.Kernel
