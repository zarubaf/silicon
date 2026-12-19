-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Package

/-!
The fuel of the cycle check of pass 0 (section 6.2 of the front-end spec, "Walk of the cycle
check"). `walk` returns `.ok` also when its fuel runs out. Thus a fuel `Map.fuel` that is too
small could miss a cycle. `walk_root` and `walk_from` show that each walk of `checkCycle` ends
with an error or with an empty stack. `check_closed` gives their premise: each map that passes
`check` has the property `Map.Closed` of step 4 of pass 0.

`checkCycle_fuel` shows that a fuel larger than `Map.fuel` gives the same result. Thus no walk
stops early. `checkCycle_acyclic` and `check_acyclic` show that a map that passes has no cycle in
its alias graph (`Map.Cycle`).

The proof of the fuel counts the steps that remain (`rest`). A node on the stack needs a step
for each of its next aliases. It also needs a step for its pop. A package that the walk did not
visit yet needs a step for each alias and a step for its pop. Each step of `walk` lowers `rest`
by one. A push moves the steps of a package from the packages that the walk did not visit to the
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

/-!
The fuel of `checkCycle`. A walk that ends with an error or with an empty stack gives the same
result with more fuel (`walk_more`). `walk_root` and `walk_from` show that each walk ends so in
`Map.fuel`. Thus each larger fuel gives the same result (`checkCycle_fuel`).
-/

/-- The walk ended: it gave an error, or its stack is empty. -/
def Ended (r : Except Error Walk) : Prop :=
  (∃ e, r = .error e) ∨ ∃ w', r = .ok w' ∧ w'.stack = #[]

theorem walk_more (m : Map) :
    ∀ F G (w : Walk), F ≤ G → Ended (walk m F w) → walk m G w = walk m F w := by
  intro F
  induction F with
  | zero =>
    intro G w _ h
    rcases h with ⟨e, he⟩ | ⟨w', hw, hs⟩
    · simp [walk] at he
    · simp only [walk, Except.ok.injEq] at hw
      subst hw
      cases G with
      | zero => rfl
      | succ g => simp [walk, hs]
  | succ F ih =>
    intro G w hG h
    obtain ⟨g, rfl⟩ : ∃ g, G = g + 1 := ⟨G - 1, by omega⟩
    rw [walk] at h ⊢
    rw [walk]
    cases hb : w.stack.back? with
    | none => rfl
    | some top =>
      obtain ⟨node, k⟩ := top
      simp only [hb] at h ⊢
      cases ht : (m.table node)[k]? with
      | none =>
        simp only [ht] at h ⊢
        exact ih _ _ (by omega) h
      | some a =>
        simp only [ht] at h ⊢
        split
        · rfl
        · rename_i hon
          simp only [hon] at h
          split
          · rename_i hvis
            simp only [hvis] at h
            exact ih _ _ (by omega) h
          · rename_i hvis
            simp only [hvis] at h
            exact ih _ _ (by omega) h

private theorem ended_of (r : Except Error Walk) (n : Nat)
    (h : (∃ e, r = .error e) ∨ ∃ w', r = .ok w' ∧ w'.stack = #[] ∧ w'.visited.size = n) :
    Ended r := by
  rcases h with h | ⟨w', h, hs, -⟩
  · exact .inl h
  · exact .inr ⟨w', h, hs⟩

/-- The walk from one package gives the same result with each fuel of at least `Map.fuel`. -/
theorem walkFrom_fuel (m : Map) (hm : m.Closed) (F : Nat) (hF : m.fuel ≤ F) (w : Walk)
    (hv : w.visited.size = m.entries.size) (i : Nat) (hi : i < m.entries.size) :
    walkFrom m F w i = walkFrom m m.fuel w i := by
  unfold walkFrom
  split
  · rfl
  · rename_i hn
    exact walk_more m _ _ _ hF (ended_of _ _ (walk_from m hm w hv i hi (by simpa using hn)))

/-- The size of `visited` after the walk from one package. -/
private theorem walkFrom_size (m : Map) (hm : m.Closed) (w w' : Walk)
    (hv : w.visited.size = m.entries.size) (i : Nat) (hi : i < m.entries.size)
    (h : walkFrom m m.fuel w i = .ok w') : w'.visited.size = m.entries.size := by
  unfold walkFrom at h
  split at h
  · cases h; exact hv
  · rename_i hn
    rcases walk_from m hm w hv i hi (by simpa using hn) with ⟨e, he⟩ | ⟨w'', he, -, hs'⟩
    · rw [he] at h; cases h
    · rw [he] at h; cases h; exact hs'

private theorem fold_fuel (m : Map) (hm : m.Closed) (F : Nat) (hF : m.fuel ≤ F) :
    ∀ (l : List Nat) (w : Walk), w.visited.size = m.entries.size →
      (∀ i ∈ l, i < m.entries.size) →
      l.foldlM (walkFrom m F) w = l.foldlM (walkFrom m m.fuel) w := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons i l ih =>
    intro w hv hl
    have hi := hl i (by simp)
    simp only [List.foldlM_cons]
    rw [walkFrom_fuel m hm F hF w hv i hi]
    cases h : walkFrom m m.fuel w i with
    | error e => rfl
    | ok w' =>
      exact ih w' (walkFrom_size m hm w w' hv i hi h) (fun j hj => hl j (by simp [hj]))

/--
The cycle check of a closed map gives the same result with each fuel of at least `Map.fuel`.
Thus no walk of `checkCycle m` misses a back edge because its fuel ran out.
-/
theorem checkCycle_fuel (m : Map) (hm : m.Closed) (F : Nat) (hF : m.fuel ≤ F) :
    checkCycle m F = checkCycle m := by
  simp only [checkCycle]
  have hr := walk_root m hm
  simp only at hr
  rw [walk_more m _ _ _ hF (ended_of _ _ hr)]
  rcases hr with ⟨e, he⟩ | ⟨w, he, -, hv⟩
  · rw [he]; rfl
  · rw [he]
    show (discard (List.foldlM (walkFrom m F) w (List.range m.entries.size)) :
        Except Error Unit) = discard (List.foldlM (walkFrom m m.fuel) w (List.range m.entries.size))
    rw [fold_fuel m hm F hF _ w hv (fun i hi => by simpa using hi)]

/-!
The cycle check accepts no cycle. An edge of the alias graph goes from a table to the package
that one of its aliases names. The proof keeps an invariant of the depth-first walk (`Inv`). A
package is done if the walk visited it and it is not on the stack. `onStack` marks exactly the
packages on the stack, and no package is twice on it. Each alias of a done package names a done
package, and no done package reaches itself. Each alias before the next alias of a frame names a
done package or the package of the frame above it. A pop thus makes a package done that reaches
only done packages, so it reaches no package on the stack. At the end of `checkCycle`, each
package is done.
-/

/-- An edge of the alias graph: an alias of the table of the node `u` names the package `v`. -/
def Map.Edge (m : Map) (u v : Option Nat) : Prop := ∃ a ∈ m.table u, v = some a.index

/-- The node `u` reaches the node `v` in the alias graph by one or more edges. -/
inductive Map.Reach (m : Map) : Option Nat → Option Nat → Prop
  | edge {u v} : m.Edge u v → m.Reach u v
  | step {u v x} : m.Edge u v → m.Reach v x → m.Reach u x

/-- The alias graph of `m` has a cycle: a node reaches itself. -/
def Map.Cycle (m : Map) : Prop := ∃ u, m.Reach u u

/-- The walk visited the package `j`, and `j` is not on the stack. -/
def Done (w : Walk) (j : Nat) : Prop := w.visited[j]! = true ∧ w.onStack[j]! = false

/-- The nodes on the stack, bottom first. -/
def Walk.nodes (w : Walk) : List (Option Nat) := w.stack.toList.map Prod.fst

/--
The frames of a stack, top first. Each alias of a frame before its next alias names a package
that has the property `d`, or the package of the frame above it (`above`).
-/
def Frames (m : Map) (d : Nat → Prop) : Option (Option Nat) → List (Option Nat × Nat) → Prop
  | _, [] => True
  | above, (node, k) :: rest =>
    (∀ t a, t < k → (m.table node)[t]? = some a → d a.index ∨ above = some (some a.index)) ∧
      Frames m d (some node) rest

/-- The invariant of the cycle walk. -/
structure Inv (m : Map) (w : Walk) : Prop where
  sizeV : w.visited.size = m.entries.size
  sizeO : w.onStack.size = m.entries.size
  on : ∀ j : Nat, w.onStack[j]! = true ↔ some j ∈ w.nodes
  vis : ∀ j : Nat, some j ∈ w.nodes → w.visited[j]! = true
  nodup : w.nodes.Nodup
  closed : ∀ j, Done w j → ∀ a ∈ m.table (some j), Done w a.index
  acyclic : ∀ j, Done w j → ¬ m.Reach (some j) (some j)
  frames : Frames m (Done w) none w.stack.toList.reverse

private theorem get_set (v : Array Bool) (a j : Nat) (b : Bool) (ha : a < v.size) :
    (v.set! a b)[j]! = if j = a then b else v[j]! := by
  by_cases h : j = a
  · subst h; simp [ha]
  · simp [getElem!_def, Ne.symm h, h]

private theorem lt_of_get {v : Array Bool} {j : Nat} (h : v[j]! = true) : j < v.size := by
  by_cases hj : j < v.size
  · exact hj
  · simp [hj] at h

private theorem frames_mono (m : Map) {d d' : Nat → Prop} (h : ∀ j, d j → d' j) :
    ∀ l above, Frames m d above l → Frames m d' above l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons f l ih =>
    intro above hf
    obtain ⟨node, k⟩ := f
    refine ⟨fun t a ht ha => ?_, ih _ hf.2⟩
    rcases hf.1 t a ht ha with h1 | h1
    · exact .inl (h _ h1)
    · exact .inr h1

/-- A pop: the frames below the top lose the frame above them. -/
private theorem frames_pop (m : Map) {d d' : Nat → Prop} (h : ∀ j, d j → d' j) (u : Option Nat)
    (hu : ∀ j, u = some j → d' j) :
    ∀ l, Frames m d (some u) l → Frames m d' none l := by
  intro l hf
  cases l with
  | nil => trivial
  | cons f l =>
    obtain ⟨node, k⟩ := f
    refine ⟨fun t a ht ha => ?_, frames_mono m h _ _ hf.2⟩
    rcases hf.1 t a ht ha with h1 | h1
    · exact .inl (h _ h1)
    · exact .inl (hu _ (by simpa using h1))

/-- Each node that a done package reaches is a done package. -/
private theorem reach_done (m : Map) (w : Walk)
    (hc : ∀ j, Done w j → ∀ a ∈ m.table (some j), Done w a.index) :
    ∀ u v, m.Reach u v → ∀ j, u = some j → Done w j → ∃ x, v = some x ∧ Done w x := by
  intro u v h
  induction h with
  | edge he =>
    intro j hj hd
    obtain ⟨a, ha, rfl⟩ := he
    subst hj
    exact ⟨_, rfl, hc j hd a ha⟩
  | step he _ ih =>
    intro j hj hd
    obtain ⟨a, ha, rfl⟩ := he
    subst hj
    exact ih a.index rfl (hc j hd a ha)

/-- Each node that a node reaches is a package of the map. -/
private theorem reach_lt (m : Map) (hm : m.Closed) :
    ∀ u v, m.Reach u v → ∃ x, v = some x ∧ x < m.entries.size := by
  intro u v h
  induction h with
  | edge he =>
    obtain ⟨a, ha, rfl⟩ := he
    exact ⟨_, rfl, hm _ a ha⟩
  | step _ _ ih => exact ih

private theorem mem_table {as : Array Alias} {a : Alias} (h : a ∈ as) :
    ∃ t : Nat, as[t]? = some a := by
  obtain ⟨t, ht, rfl⟩ := Array.mem_iff_getElem.mp h
  exact ⟨t, by simp [ht]⟩

/-! The three steps of `walk` keep the invariant. -/

private theorem inv_pop (m : Map) (w : Walk) (node : Option Nat) (k : Nat)
    (hb : w.stack.back? = some (node, k)) (hk : (m.table node).size ≤ k) (hi : Inv m w) :
    Inv m { w with stack := w.stack.pop,
                   onStack := match (generalizing := false) node with
                     | some i => w.onStack.set! i false
                     | none => w.onStack } := by
  have hs := toList_back hb
  have hn : w.nodes = (w.stack.pop.toList.map Prod.fst) ++ [node] := by
    simp only [Walk.nodes]; rw [hs]; simp
  have hnd := hi.nodup
  rw [hn, List.nodup_append] at hnd
  have hfr := hi.frames
  rw [hs] at hfr
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Frames] at hfr
  -- Each alias of the top node names a done package.
  have htop : ∀ a ∈ m.table node, Done w a.index := by
    intro a ha
    obtain ⟨t, ht⟩ := mem_table ha
    have htk : t < k := by
      have := (Array.getElem?_eq_some_iff.mp ht).1; omega
    rcases hfr.1 t a htk ht with h1 | h1
    · exact h1
    · cases h1
  cases node with
  | none =>
    refine ⟨hi.sizeV, hi.sizeO, ?_, ?_, ?_, hi.closed, hi.acyclic, ?_⟩
    · intro j
      show w.onStack[j]! = true ↔ some j ∈ w.stack.pop.toList.map Prod.fst
      rw [hi.on j, hn]; simp
    · intro j hj; exact hi.vis j (by rw [hn]; exact List.mem_append_left _ hj)
    · exact hnd.1
    · exact frames_pop m (fun _ h => h) none (by simp) _ hfr.2
  | some u =>
    have hu : some u ∈ w.nodes := by rw [hn]; simp
    have hon : w.onStack[u]! = true := (hi.on u).mpr hu
    have hul : u < w.onStack.size := lt_of_get hon
    have hvu : w.visited[u]! = true := hi.vis u hu
    have hnu : some u ∉ w.stack.pop.toList.map Prod.fst := by
      intro h; exact hnd.2.2 _ h _ (by simp) rfl
    -- The done packages after the pop: the done packages before it and `u`.
    have hd : ∀ j, Done { w with stack := w.stack.pop, onStack := w.onStack.set! u false } j ↔
        Done w j ∨ j = u := by
      intro j
      simp only [Done, get_set _ _ _ _ hul]
      by_cases hj : j = u
      · subst hj; simp [hvu]
      · simp [hj]
    have hnotdone : ¬ Done w u := by simp [Done, hon]
    refine ⟨hi.sizeV, by simp [hi.sizeO], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      show (w.onStack.set! u false)[j]! = true ↔ some j ∈ w.stack.pop.toList.map Prod.fst
      rw [get_set _ _ _ _ hul]
      by_cases hj : j = u
      · subst hj; simpa using hnu
      · simp only [hj, ↓reduceIte]; rw [hi.on j, hn]; simp [hj]
    · intro j hj; exact hi.vis j (by rw [hn]; exact List.mem_append_left _ hj)
    · exact hnd.1
    · intro j hj a ha
      rcases (hd j).mp hj with h1 | rfl
      · exact (hd _).mpr (.inl (hi.closed j h1 a ha))
      · exact (hd _).mpr (.inl (htop a ha))
    · intro j hj
      rcases (hd j).mp hj with h1 | rfl
      · exact hi.acyclic j h1
      · intro hr
        cases hr with
        | edge he =>
          obtain ⟨a, ha, hau⟩ := he
          cases hau
          exact hnotdone (htop a ha)
        | step he hr =>
          obtain ⟨a, ha, rfl⟩ := he
          obtain ⟨x, hx, hdx⟩ := reach_done m w hi.closed _ _ hr a.index rfl (htop a ha)
          cases hx
          exact hnotdone hdx
    · exact frames_pop m (fun j h => (hd j).mpr (.inl h)) (some u)
        (by intro j hj; cases hj; exact (hd _).mpr (.inr rfl)) _ hfr.2

private theorem inv_skip (m : Map) (w : Walk) (node : Option Nat) (k : Nat) (a : Alias)
    (hb : w.stack.back? = some (node, k)) (ht : (m.table node)[k]? = some a)
    (hon : w.onStack[a.index]! = false) (hvis : w.visited[a.index]! = true) (hi : Inv m w) :
    Inv m { w with stack := w.stack.set! (w.stack.size - 1) (node, k + 1) } := by
  have hs := toList_back hb
  have hs' := toList_setLast (y := (node, k + 1)) hb
  have hn : ({ w with stack := w.stack.set! (w.stack.size - 1) (node, k + 1) } : Walk).nodes =
      w.nodes := by
    simp only [Walk.nodes]; rw [hs', hs]; simp
  have hfr := hi.frames
  rw [hs] at hfr
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Frames] at hfr
  refine ⟨hi.sizeV, hi.sizeO, ?_, ?_, ?_, hi.closed, hi.acyclic, ?_⟩
  · intro j; rw [hn]; exact hi.on j
  · intro j; rw [hn]; exact hi.vis j
  · rw [hn]; exact hi.nodup
  · simp only [hs', List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, Frames]
    refine ⟨fun t a' htk ha' => ?_, hfr.2⟩
    by_cases htk' : t < k
    · exact hfr.1 t a' htk' ha'
    · have : t = k := by omega
      subst this
      rw [ht] at ha'
      cases ha'
      exact .inl ⟨hvis, hon⟩

private theorem inv_push (m : Map) (w : Walk) (node : Option Nat) (k : Nat) (a : Alias)
    (hb : w.stack.back? = some (node, k)) (ht : (m.table node)[k]? = some a)
    (hvis : w.visited[a.index]! = false) (ha : a.index < m.entries.size) (hi : Inv m w) :
    Inv m { stack := (w.stack.set! (w.stack.size - 1) (node, k + 1)).push (some a.index, 0),
            visited := w.visited.set! a.index true,
            onStack := w.onStack.set! a.index true } := by
  have hs := toList_back hb
  have hs' := toList_setLast (y := (node, k + 1)) hb
  have hav : a.index < w.visited.size := by rw [hi.sizeV]; exact ha
  have hao : a.index < w.onStack.size := by rw [hi.sizeO]; exact ha
  have hn : ({ stack := (w.stack.set! (w.stack.size - 1) (node, k + 1)).push (some a.index, 0),
               visited := w.visited.set! a.index true,
               onStack := w.onStack.set! a.index true } : Walk).nodes =
      w.nodes ++ [some a.index] := by
    simp only [Walk.nodes, Array.toList_push]; rw [hs', hs]; simp
  have hd : ∀ j, Done { stack := (w.stack.set! (w.stack.size - 1) (node, k + 1)).push
                          (some a.index, 0),
                        visited := w.visited.set! a.index true,
                        onStack := w.onStack.set! a.index true } j ↔ Done w j := by
    intro j
    simp only [Done, get_set _ _ _ _ hav, get_set _ _ _ _ hao]
    by_cases hj : j = a.index
    · subst hj; simp [hvis]
    · simp [hj]
  have hnot : some a.index ∉ w.nodes := by
    intro h; rw [hi.vis _ h] at hvis; cases hvis
  have hfr := hi.frames
  rw [hs] at hfr
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Frames] at hfr
  refine ⟨by simp [hi.sizeV], by simp [hi.sizeO], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hn]
    simp only [get_set _ _ _ _ hao]
    by_cases hj : j = a.index
    · subst hj; simp
    · simp [hj, hi.on j]
  · intro j hj
    rw [hn] at hj
    show (w.visited.set! a.index true)[j]! = true
    rw [get_set _ _ _ _ hav]
    by_cases hj' : j = a.index
    · simp [hj']
    · simp only [hj', ↓reduceIte]
      exact hi.vis j (by simpa [hj'] using hj)
  · rw [hn, List.nodup_append]
    refine ⟨hi.nodup, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    intro h
    subst h
    exact hnot hx
  · intro j hj a' ha'
    exact (hd _).mpr (hi.closed j ((hd j).mp hj) a' ha')
  · intro j hj; exact hi.acyclic j ((hd j).mp hj)
  · simp only [Array.toList_push, hs', List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, Frames]
    refine ⟨fun t _ htk _ => absurd htk (by omega), fun t a' htk ha' => ?_,
      frames_mono m (fun j h => (hd j).mpr h) _ _ hfr.2⟩
    by_cases htk' : t < k
    · rcases hfr.1 t a' htk' ha' with h1 | h1
      · exact .inl ((hd _).mpr h1)
      · cases h1
    · have : t = k := by omega
      subst this
      rw [ht] at ha'
      cases ha'
      exact .inr rfl

/-- Each walk that gives `.ok` keeps the invariant. -/
theorem walk_inv (m : Map) (hm : m.Closed) :
    ∀ F (w w' : Walk), Inv m w → walk m F w = .ok w' → Inv m w' := by
  intro F
  induction F with
  | zero => intro w w' hi h; simp only [walk, Except.ok.injEq] at h; subst h; exact hi
  | succ F ih =>
    intro w w' hi h
    rw [walk] at h
    cases hb : w.stack.back? with
    | none => simp only [hb, Except.ok.injEq] at h; subst h; exact hi
    | some top =>
      obtain ⟨node, k⟩ := top
      simp only [hb] at h
      cases ht : (m.table node)[k]? with
      | none =>
        simp only [ht] at h
        exact ih _ _ (inv_pop m w node k hb (by simpa using ht) hi) h
      | some a =>
        simp only [ht] at h
        have hai : a.index < m.entries.size := hm node a (Array.mem_of_getElem? ht)
        split at h
        · cases h
        · rename_i hon
          split at h
          · rename_i hvis
            exact ih _ _ (inv_skip m w node k a hb ht (by simpa using hon) hvis hi) h
          · rename_i hvis
            exact ih _ _ (inv_push m w node k a hb ht (by simpa using hvis) hai hi) h

/-- A walk that gives `.ok` keeps each visited package visited. -/
theorem walk_visited (m : Map) (hm : m.Closed) :
    ∀ F (w w' : Walk), w.visited.size = m.entries.size → walk m F w = .ok w' →
      ∀ j : Nat, w.visited[j]! = true → w'.visited[j]! = true := by
  intro F
  induction F with
  | zero => intro w w' _ h; simp only [walk, Except.ok.injEq] at h; subst h; exact fun _ h => h
  | succ F ih =>
    intro w w' hv h
    rw [walk] at h
    cases hb : w.stack.back? with
    | none => simp only [hb, Except.ok.injEq] at h; subst h; exact fun _ h => h
    | some top =>
      obtain ⟨node, k⟩ := top
      simp only [hb] at h
      cases ht : (m.table node)[k]? with
      | none =>
        simp only [ht] at h
        have := ih _ _ (by exact hv) h
        exact this
      | some a =>
        simp only [ht] at h
        have hai : a.index < m.entries.size := hm node a (Array.mem_of_getElem? ht)
        split at h
        · cases h
        · split at h
          · have := ih _ _ (by exact hv) h
            exact this
          · intro j hj
            have hav : a.index < w.visited.size := by omega
            refine ih _ _ (by simp [hv]) h j ?_
            show (w.visited.set! a.index true)[j]! = true
            rw [get_set _ _ _ _ hav]
            split <;> simp_all

/-! The start states of the walks of `checkCycle` have the invariant. -/

private theorem inv_root (m : Map) :
    Inv m { stack := #[(none, 0)], visited := Array.replicate m.entries.size false,
            onStack := Array.replicate m.entries.size false } := by
  have hf : ∀ j : Nat, (Array.replicate m.entries.size false)[j]! = false := by
    intro j; by_cases hj : j < m.entries.size <;> simp [hj]
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; simp [hf, Walk.nodes]
  · intro j hj; simp [Walk.nodes] at hj
  · simp [Walk.nodes]
  · intro j hj; simp [Done, hf] at hj
  · intro j hj; simp [Done, hf] at hj
  · simp [Frames]

private theorem inv_from (m : Map) (w : Walk) (hi : Inv m w) (hs : w.stack = #[]) (i : Nat)
    (hl : i < m.entries.size) (hn : w.visited[i]! = false) :
    Inv m { stack := #[(some i, 0)], visited := w.visited.set! i true,
            onStack := w.onStack.set! i true } := by
  have hiv : i < w.visited.size := by rw [hi.sizeV]; exact hl
  have hio : i < w.onStack.size := by rw [hi.sizeO]; exact hl
  have hoff : ∀ j : Nat, w.onStack[j]! = false := by
    intro j
    have := hi.on j
    simp only [Walk.nodes, hs] at this
    simpa using this
  have hd : ∀ j, Done { stack := #[(some i, 0)], visited := w.visited.set! i true,
                        onStack := w.onStack.set! i true } j ↔ Done w j := by
    intro j
    simp only [Done, get_set _ _ _ _ hiv, get_set _ _ _ _ hio]
    by_cases hj : j = i
    · subst hj; simp [hn]
    · simp [hj]
  refine ⟨by simp [hi.sizeV], by simp [hi.sizeO], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    simp only [get_set _ _ _ _ hio, Walk.nodes]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hoff j]
  · intro j hj
    have hji : j = i := by simpa [Walk.nodes] using hj
    show (w.visited.set! i true)[j]! = true
    rw [get_set _ _ _ _ hiv]
    simp [hji]
  · simp [Walk.nodes]
  · intro j hj a ha
    exact (hd _).mpr (hi.closed j ((hd j).mp hj) a ha)
  · intro j hj; exact hi.acyclic j ((hd j).mp hj)
  · simp [Frames]

/-- The loop of `checkCycle` over the packages keeps the invariant and visits each package. -/
private theorem fold_inv (m : Map) (hm : m.Closed) :
    ∀ (l : List Nat) (w r : Walk), Inv m w → w.stack = #[] → (∀ i ∈ l, i < m.entries.size) →
      l.foldlM (walkFrom m m.fuel) w = .ok r →
      Inv m r ∧ r.stack = #[] ∧ (∀ j : Nat, w.visited[j]! = true → r.visited[j]! = true) ∧
        ∀ i ∈ l, r.visited[i]! = true := by
  intro l
  induction l with
  | nil =>
    intro w r hi hs _ h
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hi, hs, fun _ h => h, by simp⟩
  | cons i l ih =>
    intro w r hi hs hl h
    have hil := hl i (by simp)
    simp only [List.foldlM_cons] at h
    obtain ⟨w1, h1, h2⟩ := bind_ok h
    -- The state after the walk from `i`: the invariant, an empty stack, and `i` visited.
    have hw1 : Inv m w1 ∧ w1.stack = #[] ∧ (∀ j : Nat, w.visited[j]! = true →
        w1.visited[j]! = true) ∧
        w1.visited[i]! = true := by
      unfold walkFrom at h1
      split at h1
      · rename_i hv
        cases h1
        exact ⟨hi, hs, fun _ h => h, hv⟩
      · rename_i hv
        have hv' : w.visited[i]! = false := by simpa using hv
        rcases walk_from m hm w hi.sizeV i hil hv' with ⟨e, he⟩ | ⟨w'', he, hs'', -⟩
        · rw [he] at h1; cases h1
        · rw [he] at h1
          cases h1
          have hiv : i < w.visited.size := by rw [hi.sizeV]; exact hil
          have hmono := walk_visited m hm _ _ _ (by simp [hi.sizeV]) he
          refine ⟨walk_inv m hm _ _ _ (inv_from m w hi hs i hil hv') he, hs'', ?_, ?_⟩
          · intro j hj
            apply hmono
            show (w.visited.set! i true)[j]! = true
            rw [get_set _ _ _ _ hiv]
            split <;> simp_all
          · apply hmono
            show (w.visited.set! i true)[i]! = true
            rw [get_set _ _ _ _ hiv]
            simp
    obtain ⟨hi1, hs1, hm1, hv1⟩ := hw1
    obtain ⟨hr, hsr, hmr, hvr⟩ := ih w1 r hi1 hs1 (fun j hj => hl j (by simp [hj])) h2
    refine ⟨hr, hsr, fun j hj => hmr j (hm1 j hj), ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hmr _ hv1
    · exact hvr j hj

/--
If the cycle check of a closed map passes, the alias graph of the map has no cycle. With
`checkCycle_fuel`, this holds for each fuel of at least `Map.fuel`.
-/
theorem checkCycle_acyclic (m : Map) (hm : m.Closed) {u : Unit} (h : checkCycle m = .ok u) :
    ¬ m.Cycle := by
  simp only [checkCycle] at h
  obtain ⟨w, hw, h⟩ := bind_ok h
  rcases walk_root m hm with ⟨e, he⟩ | ⟨w', he, hs, -⟩
  · rw [he] at hw; cases hw
  rw [he] at hw
  cases hw
  have hi := walk_inv m hm _ _ _ (inv_root m) he
  cases hf : (List.range m.entries.size).foldlM (walkFrom m m.fuel) w with
  | error e => rw [hf] at h; cases h
  | ok r =>
    obtain ⟨hr, hsr, -, hvr⟩ := fold_inv m hm _ w r hi hs (by simp) hf
    rintro ⟨v, hv⟩
    obtain ⟨j, rfl, hj⟩ := reach_lt m hm _ _ hv
    have hoff : r.onStack[j]! = false := by
      have := hr.on j
      simp only [Walk.nodes, hsr] at this
      simpa using this
    exact hr.acyclic j ⟨hvr j (by simpa using hj), hoff⟩ hv

/-- The alias graph of each map that passes `check` has no cycle. -/
theorem check_acyclic {text : String} {m : Map} (h : check text = .ok m) : ¬ m.Cycle := by
  have hm := check_closed h
  unfold check at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hc, h⟩ := bind_ok h
  cases h
  exact checkCycle_acyclic _ hm hc

end Silicon.Source.Package
