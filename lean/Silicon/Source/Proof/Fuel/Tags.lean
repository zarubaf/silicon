-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Proof.Fuel.Flatten
import Silicon.Source.Proof.Fuel.Inst

/-!
The units of the charges of slice 6b (sections 5.6 and 7.5 of the front-end spec). `eval_cost`
holds for each run of `Cli.elabRun`, so it covers each of these charges: `tagCheck_f`,
`childDeps_f`, `externCrossings_f`, and `externPaths_f` give their budget boundary. This module
gives the number of units of each charge, for a run that succeeds.

- `tagCheck_units`: the tag check of a module with fewer than two domains charges nothing. Else
  it charges one unit for each core node of the module (`Tags.nodeCount`). Then each `inst` of a
  child without a map, in canonical order, pays the dependencies of the child and their read
  (`tagUnits`).
- `childDeps_units`: the dependencies of a child module that no run computed before cost the
  dependencies of its own children, one unit for each core node, the read of the dependencies of
  each `inst`, and the cone of each output (`depsUnits`). A child with dependencies costs nothing.
- `externCrossings_units`: one unit for each `crossing` field of the entry.
- `externPaths_units`: one unit for each pair of an output and an input of the extern.

The fuel of the fixed point of `Tags.check` bounds the definition, and it is no charge (section
9.6). These theorems do not show that the counts of `Tags` (`nodeCount`, `readUnits`, and
`coneUnits`) equal the counts of the prose.
-/
namespace Silicon.Source.Flatten.Fuel

/-- Each run of `x` that succeeds gives `a` and uses `u` units. -/
def Uses (x : FM α) (a : α) (u : Nat) : Prop :=
  ∀ s r s', x s = .ok (r, s') → r = a ∧ s.fuel = s'.fuel + u

/-- The units of a loop: the step `x` from the value `a` uses `c x a` and gives `g x a`. -/
def loopUnits (g : β → γ → γ) (c : β → γ → Nat) : List β → γ → Nat
  | [], _ => 0
  | x :: xs, a => c x a + loopUnits g c xs (g x a)

theorem loopUnits_const (c : β → Nat) :
    ∀ (xs : List β) (a : γ), loopUnits (fun _ a => a) (fun x _ => c x) xs a = (xs.map c).sum
  | [], _ => rfl
  | x :: xs, a => by simp [loopUnits, loopUnits_const c xs a]

theorem sum_ones (xs : List β) : (xs.map fun _ => 1).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

theorem foldl_const : ∀ (xs : List β) (a : γ), xs.foldl (fun a _ => a) a = a
  | [], _ => rfl
  | _ :: xs, a => foldl_const xs a

namespace Uses

theorem pure (a : α) : Uses (Pure.pure a : FM α) a 0 := by
  intro s r s' h
  cases h
  exact ⟨rfl, rfl⟩

theorem bind {x : FM α} {f : α → FM β} {a : α} {b : β} {u v w : Nat} (hx : Uses x a u)
    (hf : Uses (f a) b v) (e : u + v = w) : Uses (x >>= f) b w := by
  intro s r s'' h
  rw [bind_apply] at h
  split at h
  next a' s' hxs =>
    obtain ⟨rfl, e1⟩ := hx s a' s' hxs
    obtain ⟨rfl, e2⟩ := hf s' r s'' h
    exact ⟨rfl, by omega⟩
  next => cases h

theorem charge (p : Pos) (k : Nat) : Uses (Flatten.charge p k) () k := by
  intro s r s' h
  rw [charge_apply] at h
  split at h
  next hk =>
    cases h
    exact ⟨rfl, by dsimp only; omega⟩
  next => cases h

theorem defect (msg : String) (a : α) (u : Nat) : Uses (Flatten.defect msg : FM α) a u :=
  fun _ _ _ h => by cases h

theorem throw (e : Failure) (a : α) (u : Nat) : Uses (MonadExcept.throw e : FM α) a u :=
  fun _ _ _ h => by cases h

theorem forIn {f : β → γ → FM (ForInStep γ)} (g : β → γ → γ) (c : β → γ → Nat)
    (h : ∀ x a, Uses (f x a) (.yield (g x a)) (c x a)) :
    ∀ (xs : List β) (init : γ),
      Uses (ForIn.forIn xs init f) (xs.foldl (fun a x => g x a) init) (loopUnits g c xs init)
  | [], init => pure init
  | x :: xs, init => by
    rw [List.forIn_cons]
    exact bind (h x init) (forIn g c h xs (g x init)) rfl

/-- A loop over `[0:k]` whose step uses one unit uses `k` units. -/
theorem range {f : Nat → γ → FM (ForInStep γ)} (h : ∀ x a, Uses (f x a) (.yield a) 1)
    (k : Nat) (init : γ) : Uses (ForIn.forIn [0:k] init f) init k := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := forIn (fun _ a => a) (fun _ _ => 1) h (List.range' 0 [0:k].size 1) init
  rw [foldl_const, loopUnits_const (fun _ => 1), sum_ones] at this
  simpa [Std.Legacy.Range.size] using this

end Uses

/-! ## The dependencies of a child without a domain -/

/-- The step of the first loop of `childDeps`: the dependencies of the child of an `inst`. -/
def depsStep (rec : Std.HashMap String Tags.Child → String → Std.HashMap String Tags.Child × Nat)
    (s : Core.Stmt) (a : Std.HashMap String Tags.Child) : Std.HashMap String Tags.Child × Nat :=
  match s with
  | .inst _ _ cm _ => rec a cm
  | _ => (a, 0)

/-- The read of the dependencies of the child of an `inst` (section 7.5). -/
def readOf (known : String → Option (List (String × List String))) (s : Core.Stmt) : Nat :=
  match s with
  | .inst _ _ cm _ => Tags.readUnits ((known cm).getD [])
  | _ => 0

/-- The cone of an output port in the graph `g` of the charge (section 7.5). An input has none. -/
def coneOf (g : Std.HashMap Tags.Key (Nat × List Tags.Key)) (p : Core.Port) : Nat :=
  if p.dir == .output then Tags.coneUnits g p.name else 0

/--
The items and the units of `childDeps fuel items n` (section 7.5, "Computation of the
dependencies"). A child module without dependencies pays the dependencies of its own children in
canonical order, one unit for each core node, the read of the dependencies of each `inst`, and
the cone of each output in port order.
-/
def depsUnits : Nat → Std.HashMap String Tags.Child → String → Std.HashMap String Tags.Child × Nat
  | 0, items, _ => (items, 0)
  | fuel + 1, items, n =>
    match items[n]? with
    | none => (items, 0)
    | some c =>
      if c.deps.isSome then (items, 0) else
      match c.module with
      | none => (items, 0)
      | some m =>
        let st := depsStep fun a k => depsUnits fuel a k
        let insts := instsInOrder m.body
        let items' := insts.foldl (fun a s => (st s a).1) items
        let known := fun k => (items'[k]?).bind (·.deps)
        (items'.insert n { c with deps := some (Core.Deps.infer m known) },
          loopUnits (fun s a => (st s a).1) (fun s a => (st s a).2) insts items +
            Tags.nodeCount m + (insts.map (readOf known)).sum +
            (m.ports.map (coneOf (Tags.chargeGraph m known))).sum)

/-- A run of `childDeps` that succeeds gives the items and uses the units of `depsUnits`. -/
theorem childDeps_units (pos : Pos) (fuel : Nat) :
    ∀ (items : Std.HashMap String Tags.Child) (n : String),
      Uses (childDeps pos fuel items n) (depsUnits fuel items n).1 (depsUnits fuel items n).2 := by
  induction fuel with
  | zero => intro items n; rw [childDeps]; exact Uses.defect _ _ _
  | succ fuel ih =>
    intro items n
    rw [childDeps, depsUnits]
    cases hn : items[n]? with
    | none => exact Uses.pure _
    | some c =>
      dsimp only
      by_cases hd : c.deps.isSome = true
      · simp only [hd, ↓reduceIte]
        exact Uses.pure _
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        cases hm : c.module with
        | none => exact Uses.pure _
        | some m =>
          dsimp only
          let st := depsStep fun a k => depsUnits fuel a k
          let items' := (instsInOrder m.body).foldl (fun a s => (st s a).1) items
          let known := fun (k : String) => (items'[k]?).bind (fun x : Tags.Child => x.deps)
          refine Uses.bind (Uses.forIn (fun s a => (st s a).1) (fun s a => (st s a).2) ?_ _ items)
            (Uses.bind (Uses.charge _ _)
            (Uses.bind (Uses.forIn (fun _ a => a) (fun s _ => readOf known s) ?_ _ ())
            (Uses.bind (Uses.forIn (fun _ a => a)
              (fun p _ => coneOf (Tags.chargeGraph m known) p) ?_ _ ())
            (Uses.pure _) rfl) rfl) rfl) ?_
          · intro s a
            cases s <;> first
              | exact Uses.pure _
              | exact Uses.bind (ih a _) (Uses.pure _) (Nat.add_zero _)
          · intro s a
            cases s <;> first
              | exact Uses.pure _
              | exact Uses.bind (Uses.charge _ _) (Uses.pure _) (Nat.add_zero _)
          · intro p a
            unfold coneOf
            by_cases hp : (p.dir == .output) = true
            · simp only [hp, ↓reduceIte]
              exact Uses.bind (Uses.range (fun _ _ =>
                Uses.bind (Uses.charge _ _) (Uses.pure _) (Nat.add_zero _)) _ _)
                (Uses.pure _) (Nat.add_zero _)
            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
              exact Uses.pure _
          · rw [loopUnits_const, loopUnits_const]
            have e : ∀ a b c d c' d' : Nat, c = c' → d = d' →
                a + (b + (c + (d + 0))) = a + b + c' + d' := by intros; omega
            exact e _ _ _ _ _ _ rfl rfl

/-! ## The tag check -/

/-- The children of the `inst` statements with a domain map: they get no dependencies. -/
def mappedOf (info : Tags.Info) : Std.HashMap String Unit :=
  info.links.foldl (fun t l => if l.map.isEmpty then t else t.insert l.name ()) {}

/--
The step of the loop of `tagCheck`: an `inst` of a child without a map pays the dependencies of
the child, then their read.
-/
def tagStep (mapped : Std.HashMap String Unit) (s : Core.Stmt)
    (a : Std.HashMap String Tags.Child) : Std.HashMap String Tags.Child × Nat :=
  match s with
  | .inst _ u cm _ =>
    if mapped.contains u then (a, 0) else
      let r := depsUnits (a.size + 1) a cm
      (r.1, r.2 + Tags.readUnits (((r.1[cm]?).bind (·.deps)).getD []))
  | _ => (a, 0)

/--
The items and the units of `tagCheck` (section 7.5, "Charges"). A module with fewer than two
domains pays nothing. Else it pays one unit for each core node, then the step of each `inst` in
canonical order.
-/
def tagUnits (items : Std.HashMap String Tags.Child) (i : Elab.Inst) (m : Core.Module)
    (info : Tags.Info) : Std.HashMap String Tags.Child × Nat :=
  if i.body.domains.length < 2 then (items, 0) else
    let st := tagStep (mappedOf info)
    let insts := instsInOrder m.body
    (insts.foldl (fun a s => (st s a).1) items,
      Tags.nodeCount m + loopUnits (fun s a => (st s a).1) (fun s a => (st s a).2) insts items)

/-- A run of `tagCheck` that succeeds gives the items and uses the units of `tagUnits`. -/
theorem tagCheck_units (pos : Pos) (items : Std.HashMap String Tags.Child) (i : Elab.Inst)
    (m : Core.Module) (info : Tags.Info) :
    Uses (tagCheck pos items i m info) (tagUnits items i m info).1
      (tagUnits items i m info).2 := by
  unfold tagCheck tagUnits
  by_cases h : i.body.domains.length < 2
  · simp only [h, ↓reduceIte]
    exact Uses.pure _
  · simp only [h, ↓reduceIte]
    refine Uses.bind (Uses.charge _ _) (Uses.bind (Uses.forIn
      (fun s a => (tagStep (mappedOf info) s a).1) (fun s a => (tagStep (mappedOf info) s a).2)
      ?_ _ items) (b := (instsInOrder m.body).foldl (fun a s => (tagStep (mappedOf info) s a).1)
        items) (v := 0) ?_ rfl)
      (Nat.add_zero _ ▸ rfl)
    · intro s a
      cases s <;> try exact Uses.pure _
      rename_i u cm _
      dsimp only [tagStep]
      by_cases hu : (mappedOf info).contains u = true
      · simp only [mappedOf] at hu ⊢
        simp only [hu, ↓reduceIte]
        exact Uses.pure _
      · simp only [mappedOf, Bool.not_eq_true] at hu ⊢
        simp only [hu, Bool.false_eq_true, ↓reduceIte]
        exact Uses.bind (childDeps_units pos _ a cm)
          (Uses.bind (Uses.charge _ _) (Uses.pure _) (Nat.add_zero _)) rfl
    · split
      · exact Uses.pure _
      · exact Uses.throw _ _ _
      · exact Uses.defect _ _ _

end Silicon.Source.Flatten.Fuel

namespace Silicon.Source.Eval.Fuel

/-! ## The checks of an extern with more domains -/

/-- Each run of `x` that succeeds gives a value with `P` and uses `u` units. -/
def Units (x : M α) (P : α → Prop) (u : Nat) : Prop :=
  ∀ c s a s', x c s = .ok (a, s') → P a ∧ s.fuel = s'.fuel + u

/-- A step of a loop that does not stop early. -/
abbrev Yields (r : ForInStep γ) : Prop := ∃ a, r = .yield a

namespace Units

theorem pure {a : α} {P : α → Prop} (h : P a) : Units (Pure.pure a : M α) P 0 := by
  intro c s r s' hr
  rw [pure_apply] at hr
  cases hr
  exact ⟨h, rfl⟩

theorem fail (code : ErrorCode) (p : Pos) (m : String) (P : α → Prop) (u : Nat) :
    Units (Eval.fail code p m : M α) P u :=
  fun _ _ _ _ h => by cases h

theorem bind {x : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} {u v w : Nat}
    (hx : Units x P u) (hf : ∀ a, P a → Units (f a) Q v) (e : u + v = w) :
    Units (x >>= f) Q w := by
  intro c s r s'' h
  rw [bind_apply] at h
  split at h
  next a s' hxs =>
    obtain ⟨ha, e1⟩ := hx c s a s' hxs
    obtain ⟨hq, e2⟩ := hf a ha c s' r s'' h
    exact ⟨hq, by omega⟩
  next => cases h

theorem fail_bind (code : ErrorCode) (p : Pos) (m : String) (f : α → M β) (Q : β → Prop)
    (u : Nat) : Units (Eval.fail code p m >>= f) Q u :=
  bind (fail code p m (fun _ => False) 0) (fun _ h => h.elim) (Nat.zero_add u)

theorem charge (p : Pos) (k : Nat) : Units (Eval.charge p k) (fun _ => True) k := by
  intro c s r s' h
  rw [charge_apply] at h
  split at h
  next hk =>
    cases h
    exact ⟨trivial, by dsimp only; omega⟩
  next => cases h

theorem ite {c : Prop} [Decidable c] {t e : M α} {P : α → Prop} {u : Nat}
    (ht : c → Units t P u) (he : ¬c → Units e P u) : Units (if c then t else e) P u := by
  by_cases h : c
  · simpa [h] using ht h
  · simpa [h] using he h

theorem forIn {f : β → γ → M (ForInStep γ)} (k : β → Nat)
    (h : ∀ x a, Units (f x a) Yields (k x)) :
    ∀ (xs : List β) (init : γ), Units (ForIn.forIn xs init f) (fun _ => True) (xs.map k).sum
  | [], _ => pure trivial
  | x :: xs, init => by
    rw [List.forIn_cons]
    refine bind (v := (xs.map k).sum) (h x init) (fun r hr => ?_) (by simp)
    obtain ⟨a, rfl⟩ := hr
    exact forIn k h xs a

theorem forInArray {f : β → γ → M (ForInStep γ)} (k : β → Nat)
    (h : ∀ x a, Units (f x a) Yields (k x)) (xs : Array β) (init : γ) :
    Units (ForIn.forIn xs init f) (fun _ => True) (xs.toList.map k).sum := by
  rw [← Array.forIn_toList]
  exact forIn k h _ init

end Units

/--
Splits a goal `Units x P 0` of a step that charges nothing: an `if`, a `fail` with its rest,
and a `pure` of a step that does not stop early.
-/
macro "units_zero" : tactic => `(tactic| repeat' (first
  | exact Units.pure ⟨_, rfl⟩
  | exact Units.pure trivial
  | exact Units.fail_bind _ _ _ _ _ _
  | exact Units.fail _ _ _ _ _
  | (apply Units.ite <;> intro _)
  | dsimp only))

theorem sum_map_ite (xs : List β) (p : β → Bool) (k : Nat) :
    (xs.map fun x => if p x then 0 else k).sum = (xs.filter (!p ·)).length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : p x <;> simp [h, ih, Nat.succ_mul] <;> omega

/-- A run of `externCrossings` that succeeds uses one unit for each `crossing` field. -/
theorem externCrossings_units (pos : Pos) (m : String) (ds : List String) (x : Package.Extern)
    (b : Elab.Body) :
    Units (Elab.externCrossings pos m ds x b) (fun _ => True) x.crossings.size := by
  unfold Elab.externCrossings
  refine Units.bind (Units.forInArray (fun _ => 1) ?_ _ _) (fun _ _ => Units.pure trivial)
    (by simp [Flatten.Fuel.sum_ones])
  intro c a
  refine Units.bind (Units.charge _ _) (fun _ _ => ?_) (Nat.add_zero 1)
  units_zero

/-- A run of `externPaths` that succeeds uses one unit for each pair of an output and an input. -/
theorem externPaths_units (pos : Pos) (m : String) (ds : List String) (x : Package.Extern)
    (b : Elab.Body) (crossed : Std.TreeMap String Unit compare) :
    Units (Elab.externPaths pos m ds x b crossed) (fun _ => True)
      ((b.ports.toList.filter (!·.input)).length * (b.ports.toList.filter (·.input)).length) := by
  unfold Elab.externPaths
  refine Units.bind (Units.forInArray
    (fun o => if o.input then 0 else (b.ports.filter (·.input)).toList.length) ?_ _ _)
    (fun _ _ => Units.pure trivial) (by simp [sum_map_ite])
  intro o a
  apply Units.ite
  · intro ho
    simp only [ho, ↓reduceIte]
    exact Units.pure ⟨_, rfl⟩
  · intro ho
    simp only [ho, ↓reduceIte]
    refine Units.bind (Units.forInArray (fun _ => 1) ?_ _ _) (fun _ _ => Units.pure ⟨_, rfl⟩)
      (by simp [Flatten.Fuel.sum_ones])
    intro u a
    refine Units.bind (Units.charge _ _) (fun _ _ => ?_) (Nat.add_zero 1)
    units_zero

end Silicon.Source.Eval.Fuel
