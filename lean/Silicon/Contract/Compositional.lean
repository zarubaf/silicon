-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract

/-!
Compositional assume-guarantee contracts over `Silicon.Contract`. A module satisfies a
`ModuleContract` when some invariant holds after every reset step, is preserved across every step
whose input satisfies `requires`, and guarantees `ensures` on the corresponding output.

A parent module proves its own contract using only the opaque `ModuleContract` of each child
(`OpaqueParent`). `compose_sound` lifts a child satisfaction proof and an opaque parent proof to
a satisfaction proof for the composed machine without exposing child state or internals.
-/
namespace Silicon.Contract

/-- An assume-guarantee behavioral contract on a module interface schema. -/
structure ModuleContract (σ : Schema) where
  requires : σ.Input → Prop
  ensures : σ.Input → σ.Output → Prop

/-- Proof that machine `A` satisfies contract `C` with inductive state invariant `Inv`. -/
structure SatisfiesContract {σ : Schema} (A : Machine σ) (C : ModuleContract σ) where
  Inv : A.State → Prop
  inv_reset : ∀ a r, σ.Reset r → Inv (A.next a r)
  inv_preserve : ∀ a i, Inv a → C.requires i → Inv (A.next a i)
  ensures_holds : ∀ a i, Inv a → C.requires i → C.ensures i (A.output a i)

/-- Inductive preservation of `Inv` along an input trace satisfying `C.requires`. -/
theorem SatisfiesContract.inv_run {σ : Schema} {A : Machine σ} {C : ModuleContract σ}
    (sat : SatisfiesContract A C) (is : List σ.Input) :
    ∀ a, sat.Inv a → (∀ i ∈ is, C.requires i) → sat.Inv (is.foldl A.next a) := by
  induction is with
  | nil =>
    intro _ ha _
    exact ha
  | cons i is ih =>
    intro a ha hreq
    change sat.Inv (is.foldl A.next (A.next a i))
    exact ih (A.next a i) (sat.inv_preserve a i ha (hreq i (List.Mem.head _)))
      (fun j hj => hreq j (List.Mem.tail _ hj))

/-- Every input-output pair produced from a state satisfying `Inv` obeys `C.ensures`. -/
theorem SatisfiesContract.run_ensures {σ : Schema} {A : Machine σ} {C : ModuleContract σ}
    (sat : SatisfiesContract A C) (is : List σ.Input) :
    ∀ a, sat.Inv a → (∀ i ∈ is, C.requires i) →
      ∀ p ∈ is.zip (A.run a is), C.ensures p.1 p.2 := by
  induction is with
  | nil =>
    intro _ _ _ _ hp
    cases hp
  | cons i is ih =>
    intro a ha hreq p hp
    change p ∈ (i, A.output a i) :: is.zip (A.run (A.next a i) is) at hp
    cases hp with
    | head =>
      exact sat.ensures_holds a i ha (hreq i (List.Mem.head _))
    | tail _ htail =>
      exact ih (A.next a i) (sat.inv_preserve a i ha (hreq i (List.Mem.head _)))
        (fun j hj => hreq j (List.Mem.tail _ hj)) p htail

/--
After any reset step `r`, every output produced along an input trace whose elements satisfy
`C.requires` satisfies `C.ensures` with its corresponding input.
-/
theorem SatisfiesContract.trace_ensures {σ : Schema} {A : Machine σ} {C : ModuleContract σ}
    (sat : SatisfiesContract A C) (a : A.State) (r : σ.Input) (hr : σ.Reset r)
    (is : List σ.Input) (hreq : ∀ i ∈ is, C.requires i) :
    ∀ p ∈ is.zip (A.run (A.next a r) is), C.ensures p.1 p.2 :=
  sat.run_ensures is (A.next a r) (sat.inv_reset a r hr) hreq

/--
A parent module verified strictly against the opaque interface contract `Cchild` of its child.
The child's implementation state and internals never appear in this structure.
-/
structure OpaqueParent {σc σp : Schema}
    (Cchild : ModuleContract σc) (Cparent : ModuleContract σp) where
  State : Type
  childIn : State → σp.Input → σc.Input
  parentNext : State → σp.Input → σc.Output → State
  parentOut : State → σp.Input → σc.Output → σp.Output
  Inv : State → Prop
  child_reset : ∀ s i, σp.Reset i → σc.Reset (childIn s i)
  child_req_holds : ∀ s i, Inv s → Cparent.requires i → Cchild.requires (childIn s i)
  inv_reset : ∀ s i, σp.Reset i → ∀ co, Inv (parentNext s i co)
  inv_preserve : ∀ s i co, Inv s → Cparent.requires i →
    Cchild.ensures (childIn s i) co → Inv (parentNext s i co)
  ensures_holds : ∀ s i co, Inv s → Cparent.requires i →
    Cchild.ensures (childIn s i) co → Cparent.ensures i (parentOut s i co)

/-- Composes an opaque parent with a concrete child machine on schema `σc`. -/
def composeMachine {σc σp : Schema}
    {Cchild : ModuleContract σc} {Cparent : ModuleContract σp}
    (P : OpaqueParent Cchild Cparent) (Achild : Machine σc) : Machine σp where
  State := P.State × Achild.State
  next s i :=
    let ci := P.childIn s.1 i
    let co := Achild.output s.2 ci
    (P.parentNext s.1 i co, Achild.next s.2 ci)
  output s i :=
    let ci := P.childIn s.1 i
    let co := Achild.output s.2 ci
    P.parentOut s.1 i co

/--
Compositional soundness: if `Achild` satisfies `Cchild` and `P` satisfies `Cparent` assuming only
`Cchild`, then `composeMachine P Achild` satisfies `Cparent` with the product invariant.
-/
def compose_sound {σc σp : Schema}
    {Cchild : ModuleContract σc} {Cparent : ModuleContract σp}
    {Achild : Machine σc} (satChild : SatisfiesContract Achild Cchild)
    (P : OpaqueParent Cchild Cparent) :
    SatisfiesContract (composeMachine P Achild) Cparent where
  Inv s := P.Inv s.1 ∧ satChild.Inv s.2
  inv_reset s r hr :=
    ⟨P.inv_reset s.1 r hr (Achild.output s.2 (P.childIn s.1 r)),
     satChild.inv_reset s.2 (P.childIn s.1 r) (P.child_reset s.1 r hr)⟩
  inv_preserve s i hinv hreq :=
    let creq := P.child_req_holds s.1 i hinv.1 hreq
    let cens := satChild.ensures_holds s.2 (P.childIn s.1 i) hinv.2 creq
    ⟨P.inv_preserve s.1 i (Achild.output s.2 (P.childIn s.1 i)) hinv.1 hreq cens,
     satChild.inv_preserve s.2 (P.childIn s.1 i) hinv.2 creq⟩
  ensures_holds s i hinv hreq :=
    let creq := P.child_req_holds s.1 i hinv.1 hreq
    let cens := satChild.ensures_holds s.2 (P.childIn s.1 i) hinv.2 creq
    P.ensures_holds s.1 i (Achild.output s.2 (P.childIn s.1 i)) hinv.1 hreq cens

/--
Embeds a `ModuleContract` into a `Silicon.Contract.Spec` using transition and output functions
proven to respect `C.requires` and `C.ensures` on every allowed step.
-/
def ModuleContract.toSpec {σ : Schema} (C : ModuleContract σ)
    (S : Type) (start : S)
    (next : S → σ.Input → S) (output : S → σ.Input → σ.Output)
    (allowed : S → σ.Input → Bool)
    (_h_req : ∀ s i, allowed s i = true → C.requires i)
    (_h_ens : ∀ s i, allowed s i = true → C.ensures i (output s i)) : Spec σ where
  State := S
  start := start
  next := next
  output := output
  allowed := allowed

/-- Every allowed step of `ModuleContract.toSpec` satisfies `C.requires`. -/
theorem ModuleContract.toSpec_requires {σ : Schema} (C : ModuleContract σ)
    (S : Type) (start : S)
    (next : S → σ.Input → S) (output : S → σ.Input → σ.Output)
    (allowed : S → σ.Input → Bool)
    (h_req : ∀ s i, allowed s i = true → C.requires i)
    (h_ens : ∀ s i, allowed s i = true → C.ensures i (output s i))
    (s : S) (i : σ.Input)
    (h : (C.toSpec S start next output allowed h_req h_ens).allowed s i = true) :
    C.requires i :=
  h_req s i h

/-- Every allowed step of `ModuleContract.toSpec` satisfies `C.ensures` on its output. -/
theorem ModuleContract.toSpec_sound {σ : Schema} (C : ModuleContract σ)
    (S : Type) (start : S)
    (next : S → σ.Input → S) (output : S → σ.Input → σ.Output)
    (allowed : S → σ.Input → Bool)
    (h_req : ∀ s i, allowed s i = true → C.requires i)
    (h_ens : ∀ s i, allowed s i = true → C.ensures i (output s i))
    (s : S) (i : σ.Input)
    (h : (C.toSpec S start next output allowed h_req h_ens).allowed s i = true) :
    C.ensures i ((C.toSpec S start next output allowed h_req h_ens).output s i) :=
  h_ens s i h

/-- Bridges a `Cycle` refinement proof into a `SatisfiesContract` proof. -/
def Cycle.toSatisfiesContract {σ : Schema} {S : Spec σ} {A : Machine σ}
    (c : Cycle S A) :
    SatisfiesContract A
      ({ requires := fun i => ∀ s, S.allowed s i = true
         ensures := fun i o => ∃ s, S.allowed s i = true ∧ o = S.output s i }
        : ModuleContract σ) where
  Inv a := ∃ s, c.R a s
  inv_reset a r hr := ⟨S.start, c.reset_actual a r hr⟩
  inv_preserve a i hinv hreq := by
    rcases hinv with ⟨s, hr⟩
    exact ⟨S.next s i, c.preserve a s i hr (hreq s)⟩
  ensures_holds a i hinv hreq := by
    rcases hinv with ⟨s, hr⟩
    exact ⟨s, hreq s, c.output a s i hr (hreq s)⟩

end Silicon.Contract
