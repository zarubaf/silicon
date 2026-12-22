-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract
import Silicon.Contract.Compositional

/-!
Representation transport and retiming helpers over `Silicon.Contract`. These stay completely
inside Lean 4's kernel: `WireEquiv` packages a bijection between wire representations,
`SchemaEquiv` lifts wire equivalences across schemas while preserving reset, and the `transport`
definitions move specs, machines, cycle refinements, and contracts across isomorphic layouts.

`RetimedCycle` relates a pipelined or retimed machine to a single-cycle specification modulo a
fixed cycle `latency` via an output FIFO queue.
-/
namespace Silicon.Contract

/-- A bijection between two Lean representations of a wire or aggregate value. -/
structure WireEquiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Identity equivalence. -/
def WireEquiv.refl (α : Type) : WireEquiv α α where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inverse equivalence. -/
def WireEquiv.symm {α β : Type} (e : WireEquiv α β) : WireEquiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of equivalences. -/
def WireEquiv.trans {α β γ : Type}
    (e₁ : WireEquiv α β) (e₂ : WireEquiv β γ) : WireEquiv α γ where
  toFun a := e₂.toFun (e₁.toFun a)
  invFun c := e₁.invFun (e₂.invFun c)
  left_inv a := by rw [e₂.left_inv, e₁.left_inv]
  right_inv c := by rw [e₁.right_inv, e₂.right_inv]

/-- Product congruence for equivalences. -/
def WireEquiv.prodCongr {α β γ δ : Type}
    (e₁ : WireEquiv α β) (e₂ : WireEquiv γ δ) : WireEquiv (α × γ) (β × δ) where
  toFun p := (e₁.toFun p.1, e₂.toFun p.2)
  invFun q := (e₁.invFun q.1, e₂.invFun q.2)
  left_inv p := Prod.ext (e₁.left_inv p.1) (e₂.left_inv p.2)
  right_inv q := Prod.ext (e₁.right_inv q.1) (e₂.right_inv q.2)

/-- Swap the components of a product wire. -/
def WireEquiv.prodSwap (α β : Type) : WireEquiv (α × β) (β × α) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reassociate a nested product wire. -/
def WireEquiv.prodAssoc (α β γ : Type) : WireEquiv ((α × β) × γ) (α × (β × γ)) where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun p := ((p.1, p.2.1), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Eliminate a trailing `Unit` component from a product wire. -/
def WireEquiv.unitRight (α : Type) : WireEquiv (α × Unit) α where
  toFun p := p.1
  invFun a := (a, ())
  left_inv p := by
    cases p with
    | mk _ u =>
      cases u
      rfl
  right_inv _ := rfl

private theorem getLsbD_extract (start len : Nat) {w : Nat} (x : BitVec w) (i : Nat) :
    (BitVec.extractLsb' start len x).getLsbD i =
      (decide (i < len) && x.getLsbD (start + i)) := by
  simp only [BitVec.extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
  rfl

/-- Packs two bitvectors `(hi, lo)` into `BitVec (m + n)` via `BitVec.append`. -/
def WireEquiv.packBitVec (m n : Nat) : WireEquiv (BitVec m × BitVec n) (BitVec (m + n)) where
  toFun p := BitVec.append p.1 p.2
  invFun x := (BitVec.extractLsb' n m x, BitVec.extractLsb' 0 n x)
  left_inv p := by
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hlt : ¬ (n + i < n) := by omega
      rw [getLsbD_extract, decide_eq_true hi, Bool.true_and,
        BitVec.append_eq, BitVec.getLsbD_append, if_neg hlt, Nat.add_sub_cancel_left]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [getLsbD_extract, decide_eq_true hi, Bool.true_and, Nat.zero_add,
        BitVec.append_eq, BitVec.getLsbD_append, if_pos hi]
  right_inv x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.append_eq, BitVec.getLsbD_append]
    by_cases h : i < n
    · rw [if_pos h, getLsbD_extract, decide_eq_true h, Bool.true_and, Nat.zero_add]
    · have him : i - n < m := by omega
      have hadd : n + (i - n) = i := by omega
      rw [if_neg h, getLsbD_extract, decide_eq_true him, Bool.true_and, hadd]

/-- An equivalence between two interface schemas preserving the reset predicate. -/
structure SchemaEquiv (σ₁ σ₂ : Schema) where
  inEquiv : WireEquiv σ₁.Input σ₂.Input
  outEquiv : WireEquiv σ₁.Output σ₂.Output
  reset_iff : ∀ i, σ₁.Reset i ↔ σ₂.Reset (inEquiv.toFun i)

/-- Identity schema equivalence. -/
def SchemaEquiv.refl (σ : Schema) : SchemaEquiv σ σ where
  inEquiv := WireEquiv.refl σ.Input
  outEquiv := WireEquiv.refl σ.Output
  reset_iff _ := Iff.rfl

/-- Inverse schema equivalence. -/
def SchemaEquiv.symm {σ₁ σ₂ : Schema} (e : SchemaEquiv σ₁ σ₂) : SchemaEquiv σ₂ σ₁ where
  inEquiv := e.inEquiv.symm
  outEquiv := e.outEquiv.symm
  reset_iff i₂ := by
    have h := e.reset_iff (e.inEquiv.invFun i₂)
    rw [e.inEquiv.right_inv i₂] at h
    exact h.symm

/-- Composition of schema equivalences. -/
def SchemaEquiv.trans {σ₁ σ₂ σ₃ : Schema}
    (e₁ : SchemaEquiv σ₁ σ₂) (e₂ : SchemaEquiv σ₂ σ₃) : SchemaEquiv σ₁ σ₃ where
  inEquiv := e₁.inEquiv.trans e₂.inEquiv
  outEquiv := e₁.outEquiv.trans e₂.outEquiv
  reset_iff i := (e₁.reset_iff i).trans (e₂.reset_iff (e₁.inEquiv.toFun i))

/-- Transports a `Spec` along a schema equivalence. -/
def Spec.transport {σ₁ σ₂ : Schema} (e : SchemaEquiv σ₁ σ₂) (S : Spec σ₁) : Spec σ₂ where
  State := S.State
  start := S.start
  next s i₂ := S.next s (e.inEquiv.invFun i₂)
  output s i₂ := e.outEquiv.toFun (S.output s (e.inEquiv.invFun i₂))
  allowed s i₂ := S.allowed s (e.inEquiv.invFun i₂)

/-- Transports a `Machine` along a schema equivalence. -/
def Machine.transport {σ₁ σ₂ : Schema} (e : SchemaEquiv σ₁ σ₂) (A : Machine σ₁) : Machine σ₂ where
  State := A.State
  next a i₂ := A.next a (e.inEquiv.invFun i₂)
  output a i₂ := e.outEquiv.toFun (A.output a (e.inEquiv.invFun i₂))

/-- Transports a `Cycle` refinement proof along a schema equivalence. -/
def Cycle.transport {σ₁ σ₂ : Schema} (e : SchemaEquiv σ₁ σ₂)
    {S : Spec σ₁} {A : Machine σ₁} (c : Cycle S A) :
    Cycle (S.transport e) (A.transport e) where
  R := c.R
  preserve a s i₂ hr hallow := c.preserve a s (e.inEquiv.invFun i₂) hr hallow
  output a s i₂ hr hallow := congrArg e.outEquiv.toFun
    (c.output a s (e.inEquiv.invFun i₂) hr hallow)
  reset_actual a i₂ hreset :=
    c.reset_actual a (e.inEquiv.invFun i₂) ((e.symm.reset_iff i₂).mp hreset)
  reset_spec s i₂ hreset :=
    c.reset_spec s (e.inEquiv.invFun i₂) ((e.symm.reset_iff i₂).mp hreset)

/-- Transports a `ModuleContract` along a schema equivalence. -/
def ModuleContract.transport {σ₁ σ₂ : Schema} (e : SchemaEquiv σ₁ σ₂)
    (C : ModuleContract σ₁) : ModuleContract σ₂ where
  requires i₂ := C.requires (e.inEquiv.invFun i₂)
  ensures i₂ o₂ := C.ensures (e.inEquiv.invFun i₂) (e.outEquiv.invFun o₂)

/-- Transports a `SatisfiesContract` proof along a schema equivalence. -/
def SatisfiesContract.transport {σ₁ σ₂ : Schema} (e : SchemaEquiv σ₁ σ₂)
    {A : Machine σ₁} {C : ModuleContract σ₁} (sat : SatisfiesContract A C) :
    SatisfiesContract (A.transport e) (C.transport e) where
  Inv := sat.Inv
  inv_reset a r₂ hr₂ :=
    sat.inv_reset a (e.inEquiv.invFun r₂) ((e.symm.reset_iff r₂).mp hr₂)
  inv_preserve a i₂ hinv hreq :=
    sat.inv_preserve a (e.inEquiv.invFun i₂) hinv hreq
  ensures_holds a i₂ hinv hreq := by
    change C.ensures (e.inEquiv.invFun i₂)
      (e.outEquiv.invFun (e.outEquiv.toFun (A.output a (e.inEquiv.invFun i₂))))
    rw [e.outEquiv.left_inv]
    exact sat.ensures_holds a (e.inEquiv.invFun i₂) hinv hreq

/--
A pipelined or retimed refinement of `A` against a single-cycle `Spec` `S` with fixed output
`latency`. The FIFO queue `q` tracks the `latency` buffered outputs ahead of `S`'s current step.
-/
structure RetimedCycle {σ : Schema} (latency : Nat) (S : Spec σ) (A : Machine σ) where
  R : A.State → S.State → List σ.Output → Prop
  pipe_len : ∀ a s q, R a s q → q.length = latency
  preserve : ∀ a s q i, R a s q → S.allowed s i = true →
    R (A.next a i) (S.next s i) (q ++ [S.output s i]).tail
  output : ∀ a s q i, R a s q → S.allowed s i = true →
    A.output a i = (q ++ [S.output s i]).head (by cases q <;> simp)
  reset_actual : ∀ a r, σ.Reset r → ∃ q₀, R (A.next a r) S.start q₀
  reset_spec : ∀ s i, σ.Reset i → S.next s i = S.start

/-- From related states with pipeline queue `q`, `A` emits `q ++ S.run s is` truncated to `is`. -/
theorem RetimedCycle.run_eq {σ : Schema} {latency : Nat} {S : Spec σ} {A : Machine σ}
    (c : RetimedCycle latency S A) (is : List σ.Input) :
    ∀ a s q, c.R a s q → S.allows s is →
      A.run a is = (q ++ S.run s is).take is.length := by
  induction is with
  | nil =>
    intro _ _ _ _ _
    rfl
  | cons i is ih =>
    intro a s q hr hallow
    cases hallow with
    | intro hi hrest =>
      have hnext := c.preserve a s q i hr hi
      have hout := c.output a s q i hr hi
      have hih := ih (A.next a i) (S.next s i) (q ++ [S.output s i]).tail hnext hrest
      change A.output a i :: A.run (A.next a i) is =
        (q ++ (S.output s i :: S.run (S.next s i) is)).take (is.length + 1)
      rw [hout, hih]
      cases q with
      | nil => rfl
      | cons o qs =>
        change o :: ((qs ++ [S.output s i]) ++ S.run (S.next s i) is).take is.length =
          o :: (qs ++ (S.output s i :: S.run (S.next s i) is)).take is.length
        rw [List.append_assoc]
        rfl

/-- Output stream equivalence after reset between `A` and `S` up to `latency` buffered outputs. -/
theorem RetimedCycle.trace {σ : Schema} {latency : Nat} {S : Spec σ} {A : Machine σ}
    (c : RetimedCycle latency S A)
    (a : A.State) (r : σ.Input) (hr : σ.Reset r)
    (is : List σ.Input) (hallow : S.allows S.start is) :
    ∃ q₀, q₀.length = latency ∧
      A.run (A.next a r) is = (q₀ ++ S.run S.start is).take is.length := by
  rcases c.reset_actual a r hr with ⟨q₀, hq₀⟩
  exact ⟨q₀, c.pipe_len _ _ _ hq₀, c.run_eq is _ _ q₀ hq₀ hallow⟩

end Silicon.Contract
