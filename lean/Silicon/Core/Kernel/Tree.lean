-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Kernel.Key

/-!
A sort and a search tree that the kernel reduces (#585). `List.mergeSort` and `List.merge` use
well-founded recursion, so the kernel does not reduce them well. `sort` is a merge sort with fuel,
and `merge` is structural. A search tree built from the sorted entries answers each look-up
with `Nat.blt`, in a number of steps that the logarithm of the size bounds.
-/
namespace Silicon.Core.Kernel

variable {α : Type}

/-! ## Merge sort -/

def split : List α → List α × List α
  | a :: b :: rest =>
    let p := split rest
    (a :: p.1, b :: p.2)
  | l => (l, [])
termination_by structural l => l

/-! `rest` is the merge of the tail of the left list, so each recursion is structural. -/
def mergeInto (le : α → α → Bool) (x : α) (xs : List α) (rest : List α → List α) :
    List α → List α
  | [] => x :: xs
  | y :: ys => if le x y then x :: rest (y :: ys) else y :: mergeInto le x xs rest ys
termination_by structural ys => ys

def merge (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => mergeInto le x xs (fun zs => merge le xs zs) ys
termination_by structural xs _ => xs

/-! The fuel `l.length` is enough to sort `l` (`sort_sorted`). -/
def sort (le : α → α → Bool) : Nat → List α → List α
  | n + 1, a :: b :: rest =>
    let p := split rest
    merge le (sort le n (a :: p.1)) (sort le n (b :: p.2))
  | _, l => l
termination_by structural n _ => n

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

/-! ## Distinct keys -/

/-! Each key after `a` is greater than the key before it. -/
def ascendingFrom (a : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => Nat.blt a b && ascendingFrom b rest
termination_by structural l => l

def ascending : List Nat → Bool
  | [] => true
  | a :: rest => ascendingFrom a rest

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

/-! The keys are distinct when the sorted keys ascend strictly. -/
def distinct (keys : List Nat) : Bool := ascending (sort Nat.ble keys.length keys)

theorem distinct_nodup {keys : List Nat} (h : distinct keys = true) : keys.Nodup :=
  List.Nodup.perm ((ascending_pairwise h).imp Nat.ne_of_lt) (sort_perm _ _ _)

/-! ## Search tree -/

inductive Tree (α : Type) where
  | leaf
  | node (left : Tree α) (key : Nat) (value : α) (right : Tree α)

def Tree.find? : Tree α → Nat → Option α
  | .leaf, _ => none
  | .node l k v r, q =>
    if Nat.blt q k then l.find? q else if Nat.blt k q then r.find? q else some v
termination_by structural t _ => t

/-! The middle entry of the sorted list is the root. The fuel `l.length` is enough. -/
def Tree.build : Nat → List (Nat × α) → Tree α
  | 0, _ => .leaf
  | n + 1, l =>
    match l.drop (l.length / 2) with
    | [] => .leaf
    | (k, v) :: r => .node (build n (l.take (l.length / 2))) k v (build n r)
termination_by structural n _ => n

theorem lookup_none {β γ : Type} [BEq β] [LawfulBEq β] {l : List (β × γ)} {q : β}
    (h : ∀ p ∈ l, p.1 ≠ q) : l.lookup q = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    have hq : (q == a) = false := by simpa using Ne.symm (h (a, b) (by simp))
    simp only [List.lookup_cons, hq]
    exact ih (fun p hp => h p (by simp [hp]))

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

/-! ## Maps from names -/

def Tree.ofList (entries : List (String × α)) : Tree α :=
  let keyed := entries.map fun e => (key e.1, e.2)
  Tree.build keyed.length (sort (fun a b => Nat.ble a.1 b.1) keyed.length keyed)

def Tree.get? (t : Tree α) (n : String) : Option α := t.find? (key n)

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

/-! With distinct names, the tree answers each look-up as the list does. -/
theorem get?_ofList (entries : List (String × α)) (h : (entries.map Prod.fst).Nodup)
    (n : String) : (Tree.ofList entries).get? n = entries.lookup n := by
  let keyed := entries.map fun e => (key e.1, e.2)
  let le := fun (a b : Nat × α) => Nat.ble a.1 b.1
  have hk : (keyed.map Prod.fst).Nodup := by
    simp only [keyed, List.map_map]
    exact List.pairwise_map.mpr ((List.pairwise_map.mp h).imp fun hne e => hne (key_injective e))
  have perm := sort_perm le keyed.length keyed
  have sorted := sort_sorted le
    (fun a b c hab hbc => by simp only [le, Nat.ble_eq] at *; omega)
    (fun a b => by simp only [le, Bool.or_eq_true, Nat.ble_eq]; omega)
    keyed.length keyed (Nat.le_refl _)
  have hs : ((sort le keyed.length keyed).map Prod.fst).Nodup := hk.perm (perm.map _).symm
  have strict : (sort le keyed.length keyed).Pairwise (fun a b => a.1 < b.1) := by
    refine (sorted.and (List.pairwise_map.mp hs)).imp ?_
    intro a b ⟨hab, hne⟩
    simp only [le, Nat.ble_eq] at hab
    omega
  change (Tree.build keyed.length (sort le keyed.length keyed)).find? (key n) = _
  rw [find_build _ _ _ (Nat.le_of_eq perm.length_eq) strict, ← lookup_key entries n]
  exact lookup_perm perm hs _

end Silicon.Core.Kernel
