-- SPDX-License-Identifier: Apache-2.0
import CounterSpec.Contract
import CounterSpec.Kernel
import Silicon.Contract.Proof.Eval
import SiliconActual.«Counter$4»

/-! The proof that `Counter(4)` of chapter 12 of the book refines `CounterSpec.Count 4`. -/
namespace CounterSpec

open Silicon.Contract Silicon.Contract.Actual SiliconActual.«Counter$4»

-- BEGIN steps
kernel_rfl step_reset : ∀ (a : machine.State) (e : Bool),
  reg.«count» (evalNext design schema checked a (true, e, ())) = 0
kernel_rfl step_hold : ∀ (a : machine.State),
  reg.«count» (evalNext design schema checked a (false, false, ())) = reg.«count» a
kernel_rfl step_count : ∀ (a : machine.State),
  reg.«count» (evalNext design schema checked a (false, true, ())) = reg.«count» a + 1
kernel_rfl outputs : ∀ (a : machine.State) (i : schema.Input),
  evalOutput design schema checked a i = (BitVec.ofNat 4 (reg.«count» a).toNat, ())
-- END steps

-- BEGIN glue
theorem next_eq : machine.next = evalNext design schema checked :=
  machine_next design schema checked

theorem output_eq : machine.output = evalOutput design schema checked :=
  machine_output design schema checked

theorem view (x : BitVec 4) : (BitVec.ofNat 4 x.toNat, ()) = (x, ()) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
-- END glue

-- BEGIN proof
noncomputable def CountProof (_ : Nat) : Cycle (Count 4) machine where
  R a c := reg.«count» a = c
  preserve a c i h _ := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    subst h
    rw [next_eq]
    cases r <;> cases e
    · exact step_hold a
    · exact step_count a
    · exact step_reset a false
    · exact step_reset a true
  output a c i h _ := by
    subst h
    rw [output_eq]
    exact (outputs a i).trans (view _)
  reset_actual a i h := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    obtain ⟨rfl, -⟩ := h
    rw [next_eq]
    exact step_reset a e
  reset_spec c i h := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    obtain ⟨rfl, -⟩ := h
    rfl
-- END proof

end CounterSpec
