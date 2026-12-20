-- SPDX-License-Identifier: Apache-2.0
import Demo.Counter
import Demo.CounterView
import Demo.Kernel
import Silicon.Contract.Proof.Eval
import SiliconActual.«Counter$4»

/-!
The proof that the incrementer `Counter(4)` refines `Demo.CounterStatus 4`. The register `count`
holds the count of the contract. The kernel evaluates one step of the actual machine for each
pair of the reset and `enable`. The proof holds for the width 4 only, and it ignores its
argument. The application `CounterUpProof(W)` at the type `Cycle` pins the width (contracts spec,
section 6.4).
-/
namespace Demo.CounterUp

open Silicon.Contract Silicon.Contract.Actual SiliconActual.«Counter$4»

kernel_rfl reset : ∀ (a : machine.State) (e : Bool),
  reg.«count» (evalNext design schema checked a (true, e, ())) = 0
kernel_rfl hold : ∀ (a : machine.State),
  reg.«count» (evalNext design schema checked a (false, false, ())) = reg.«count» a
kernel_rfl count : ∀ (a : machine.State),
  reg.«count» (evalNext design schema checked a (false, true, ())) = reg.«count» a + 1
kernel_rfl out : ∀ (a : machine.State) (i : schema.Input), evalOutput design schema checked a i =
  ((BitVec.ofBool (reg.«count» a == 15#4)).toNat != 0, (BitVec.ofNat 4 (reg.«count» a).toNat, ()))

theorem next_eq : machine.next = evalNext design schema checked :=
  machine_next design schema checked

theorem output_eq : machine.output = evalOutput design schema checked :=
  machine_output design schema checked

end Demo.CounterUp

namespace Demo

open Silicon.Contract SiliconActual.«Counter$4» CounterUp

noncomputable def CounterUpProof (_ : Nat) : Cycle (CounterStatus 4) machine where
  R a c := reg.«count» a = c
  preserve a c i h _ := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    subst h
    rw [next_eq]
    cases r <;> cases e
    · exact hold a
    · exact count a
    · exact reset a false
    · exact reset a true
  output a c i h _ := by
    subst h
    rw [output_eq]
    exact (out a i).trans (counterView _)
  reset_actual a i h := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    obtain ⟨rfl, -⟩ := h
    rw [next_eq]
    exact reset a e
  reset_spec c i h := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    obtain ⟨rfl, -⟩ := h
    rfl

end Demo
