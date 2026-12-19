-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Package

/-!
The fuel of the cycle check of pass 0 (section 6.2 of the front-end spec, "Walk of the cycle
check"). `walk` returns `.ok` also when its fuel runs out. Thus a fuel `Map.fuel` that is too
small could miss a cycle. `walk_root` and `walk_from` show that each walk of `checkCycle` ends
with an error or with an empty stack. `check_closed` gives their premise: each map that passes
`check` has the property `Map.Closed` of step 4 of pass 0.

The proof counts the steps that remain (`rest`). A node on the stack needs a step for each of
its next aliases. It also needs a step for its pop. A package that the walk did not visit yet
needs a step for each alias and a step for its pop. Each step of `walk` lowers `rest` by one.
A push moves the steps of a package from the packages that the walk did not visit to the
stack. At the start, `rest` is at most the number of the nodes plus the number of the aliases.
`Map.fuel` is larger.
-/
namespace Silicon.Source.Package

/-- Each alias of each table names an entry of the map. Step 4 of pass 0 checks it. -/
def Map.Closed (m : Map) : Prop :=
  ∀ node, ∀ a ∈ m.table node, a.index < m.entries.size

/-- The steps that a node on the stack still needs: its aliases from `k` on and its pop. -/
def nodeRest (m : Map) (e : Option Nat × Nat) : Nat := (m.table e.1).size - e.2 + 1

/-- The steps that the package `j` needs if the walk did not visit it yet. -/
def openRest (m : Map) (v : Array Bool) (j : Nat) : Nat :=
  if v[j]! then 0 else (m.table (some j)).size + 1

/-- The steps that the walk from `w` still needs before its stack is empty. -/
def rest (m : Map) (w : Walk) : Nat :=
  (w.stack.toList.map (nodeRest m)).sum +
    ((List.range m.entries.size).map (openRest m w.visited)).sum

/-! Facts about lists, arrays, and sums. -/

private theorem sum_drop (g g' : Nat → Nat) (a : Nat) (h0 : g' a = 0)
    (h : ∀ j, j ≠ a → g' j = g j) :
    ∀ n, a < n → ((List.range n).map g).sum = ((List.range n).map g').sum + g a := by
  intro n
  induction n with
  | zero => intro ha; omega
  | succ n ih =>
    intro ha
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    by_cases han : a = n
    · subst han
      have : (List.range a).map g = (List.range a).map g' := by
        apply List.map_congr_left
        intro j hj
        exact (h j (by simp at hj; omega)).symm
      rw [this, h0]
      omega
    · rw [ih (by omega), h n (Ne.symm han)]
      omega

private theorem sum_le (g g' : Nat → Nat) (h : ∀ j, g j ≤ g' j) :
    ∀ n, ((List.range n).map g).sum ≤ ((List.range n).map g').sum := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    have := h n
    omega

private theorem foldl_sum (f : α → Nat) :
    ∀ (l : List α) (b : Nat), l.foldl (fun s e => s + f e) b = b + (l.map f).sum := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih => intro b; simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

private theorem toList_back {s : Array α} {x : α} (h : s.back? = some x) :
    s.toList = s.pop.toList ++ [x] := by
  rcases s with ⟨l⟩
  simp only [Array.back?, Array.size] at h
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp (by simpa [List.getLast?_eq_getElem?] using h)
  simp

private theorem toList_setLast {s : Array α} {x y : α} (h : s.back? = some x) :
    (s.set! (s.size - 1) y).toList = s.pop.toList ++ [y] := by
  rcases s with ⟨l⟩
  simp only [Array.back?, Array.size] at h
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp (by simpa [List.getLast?_eq_getElem?] using h)
  simp

private theorem back_empty {s : Array α} (h : s.back? = none) : s = #[] := by
  rcases s with ⟨l⟩
  cases l with
  | nil => rfl
  | cons x l => simp [Array.back?] at h

private theorem get_set_ne (v : Array Bool) {a j : Nat} (h : j ≠ a) :
    (v.set! a true)[j]! = v[j]! := by
  simp [getElem!_def, Ne.symm h]

/-- The steps of the packages that the walk did not visit, at most all of them. -/
private theorem open_le (m : Map) (v : Array Bool) :
    ((List.range m.entries.size).map (openRest m v)).sum ≤
      m.entries.size + m.entries.foldl (fun s e => s + e.aliases.size) 0 := by
  have hall : ((List.range m.entries.size).map (fun j => (m.table (some j)).size + 1)).sum =
      m.entries.size + m.entries.foldl (fun s e => s + e.aliases.size) 0 := by
    rw [← Array.foldl_toList, foldl_sum]
    have : (List.range m.entries.size).map (fun j => (m.table (some j)).size) =
        m.entries.toList.map (fun e => e.aliases.size) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        have hi : i < m.entries.size := by simpa using h1
        simp [Map.table, Array.getElem?_eq_getElem hi]
    rw [← this]
    clear this
    generalize m.entries.size = n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      omega
  rw [← hall]
  apply sum_le
  intro j
  simp only [openRest]
  split <;> omega

/-- A visit of the package `a`: its steps move from the open packages to the stack. -/
private theorem open_visit (m : Map) (v : Array Bool) (a : Nat) (ha : a < v.size)
    (hn : v.size = m.entries.size) (hv : v[a]! = false) :
    ((List.range m.entries.size).map (openRest m v)).sum =
      ((List.range m.entries.size).map (openRest m (v.set! a true))).sum +
        ((m.table (some a)).size + 1) := by
  have := sum_drop (openRest m v) (openRest m (v.set! a true)) a
    (by simp [openRest, ha]) (by intro j hj; simp only [openRest, get_set_ne v hj]) m.entries.size
    (by omega)
  rw [this]
  simp [openRest, hv]

/-! The main lemma: each step of `walk` lowers `rest` by at least one. -/

theorem walk_rest (m : Map) (hm : m.Closed) :
    ∀ fuel (w : Walk), w.visited.size = m.entries.size → rest m w < fuel →
      (∃ e, walk m fuel w = .error e) ∨
        ∃ w', walk m fuel w = .ok w' ∧ w'.stack = #[] ∧ w'.visited.size = m.entries.size := by
  intro fuel
  induction fuel with
  | zero => intro w _ h; omega
  | succ fuel ih =>
    intro w hv hr
    rw [walk]
    cases hb : w.stack.back? with
    | none =>
      exact .inr ⟨w, rfl, back_empty hb, hv⟩
    | some top =>
      obtain ⟨node, k⟩ := top
      have hs := toList_back hb
      simp only
      cases ht : (m.table node)[k]? with
      | none =>
        simp only
        refine ih _ hv ?_
        have hk : (m.table node).size ≤ k := by simpa using ht
        simp only [rest, hs, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, nodeRest] at hr ⊢
        omega
      | some a =>
        simp only
        have hk : k < (m.table node).size := by
          rcases Array.getElem?_eq_some_iff.mp ht with ⟨hk, _⟩; exact hk
        have hai : a.index < m.entries.size :=
          hm node a (Array.mem_of_getElem? ht)
        have hs' := toList_setLast (y := (node, k + 1)) hb
        split
        · exact .inl ⟨_, rfl⟩
        · split
          · refine ih _ hv ?_
            simp only [rest, hs, hs', List.map_append, List.sum_append, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, nodeRest] at hr ⊢
            omega
          · rename_i hvis
            refine ih _ (by simp [hv]) ?_
            · have := open_visit m w.visited a.index (by omega) hv (by simpa using hvis)
              simp only [rest, hs, hs', Array.toList_push, List.map_append, List.sum_append,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nodeRest] at hr ⊢
              omega

/-! The two kinds of walks of `checkCycle`. -/

/-- The walk from the root table ends with an error or with an empty stack. -/
theorem walk_root (m : Map) (hm : m.Closed) :
    let none' := Array.replicate m.entries.size false
    (∃ e, walk m m.fuel { stack := #[(none, 0)], visited := none', onStack := none' } =
        .error e) ∨
      ∃ w', walk m m.fuel { stack := #[(none, 0)], visited := none', onStack := none' } =
        .ok w' ∧ w'.stack = #[] ∧ w'.visited.size = m.entries.size := by
  intro none'
  apply walk_rest m hm _ _ (by simp [none'])
  have := open_le m none'
  simp only [rest, nodeRest, Map.fuel, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Map.table] at this ⊢
  omega

/--
The walk from the package `i` that no earlier walk visited ends with an error or with an empty
stack. The state `w` is the end of the earlier walks: `walk_root` and this theorem give it the
size of `visited`.
-/
theorem walk_from (m : Map) (hm : m.Closed) (w : Walk) (hv : w.visited.size = m.entries.size)
    (i : Nat) (hi : i < m.entries.size) (hn : w.visited[i]! = false) :
    let w₀ : Walk := { stack := #[(some i, 0)], visited := w.visited.set! i true,
                       onStack := w.onStack.set! i true }
    (∃ e, walk m m.fuel w₀ = .error e) ∨
      ∃ w', walk m m.fuel w₀ = .ok w' ∧ w'.stack = #[] ∧ w'.visited.size = m.entries.size := by
  intro w₀
  apply walk_rest m hm _ _ (by simp [w₀, hv])
  have h1 := open_le m w.visited
  have h2 := open_visit m w.visited i (by omega) hv hn
  simp only [rest, nodeRest, Map.fuel, w₀, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at h1 h2 ⊢
  omega

/-! Each map that passes `check` has the property `Map.Closed`. -/

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem forIn_list {ε β : Type} (P : α → Prop) (f : α → β → Except ε (ForInStep β))
    (hf : ∀ a b r, f a b = .ok r → P a ∧ ∃ b', r = .yield b') :
    ∀ (l : List α) (b : β) (r : β), forIn l b f = .ok r → ∀ a ∈ l, P a := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro b r h
    simp only [List.forIn_cons] at h
    obtain ⟨s, hx, h⟩ := bind_ok h
    obtain ⟨hp, b', rfl⟩ := hf x b s hx
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hp
    · exact ih b' r h a ha

private theorem forIn_all {ε β : Type} (P : α → Prop) (f : α → β → Except ε (ForInStep β))
    (hf : ∀ a b r, f a b = .ok r → P a ∧ ∃ b', r = .yield b') (xs : Array α) (b r : β)
    (h : forIn xs b f = .ok r) : ∀ a ∈ xs, P a := by
  rw [← Array.forIn_toList] at h
  intro a ha
  exact forIn_list P f hf xs.toList b r h a (by simpa using ha)

/-- Step 4 of pass 0 for one table: each alias of a table that passes names an entry. -/
theorem checkTable_closed {n : Nat} {p : String} {as : Array Alias} {u : Unit}
    (h : checkTable n p as = .ok u) : ∀ a ∈ as, a.index < n := by
  unfold checkTable at h
  obtain ⟨r, hr, -⟩ := bind_ok h
  refine forIn_all (fun a : Alias => a.index < n) _ ?_ as _ _ hr
  intro a b r hf
  by_cases h1 : b.contains a.name <;> by_cases h2 : a.index < n <;>
    simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] <;>
    exact ⟨_, hf.symm⟩

/-- Each map that passes `check` has the property `Map.Closed` of `walk_root` and `walk_from`. -/
theorem check_closed {text : String} {m : Map} (h : check text = .ok m) : m.Closed := by
  unfold check at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hroot, h⟩ := bind_ok h
  obtain ⟨_, hfor, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  have hent : ∀ e ∈ m.entries, ∀ a ∈ e.aliases, a.index < m.entries.size := by
    refine forIn_all (fun e : Entry => ∀ a ∈ e.aliases, a.index < m.entries.size) _ ?_
      m.entries _ _ hfor
    intro e b r hf
    obtain ⟨_, ht, hf⟩ := bind_ok hf
    exact ⟨checkTable_closed ht, _, by cases hf; rfl⟩
  intro node a ha
  cases node with
  | none => exact checkTable_closed hroot a ha
  | some i =>
    simp only [Map.table] at ha
    cases he : m.entries[i]? with
    | none => simp [he] at ha
    | some e =>
      simp only [he, Option.map_some, Option.getD_some] at ha
      exact hent e (Array.mem_of_getElem? he) a ha

end Silicon.Source.Package
