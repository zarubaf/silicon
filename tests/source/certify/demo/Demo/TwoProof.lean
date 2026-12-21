-- SPDX-License-Identifier: Apache-2.0
import Demo.TwoStatus
import Demo.Kernel
import Silicon.Contract.Proof.Eval
import SiliconActual.«Two$8»

/-!
The proof that the top `Two(8)` with the domains `a` and `b` refines `Demo.TwoStatus 8`. The
registers `r` of `a` and `s` of `b` hold the two counts of the contract. The kernel evaluates one
step of the actual machine for each reset and each event of a domain, with the bits of the other
domain free. Thus the lemmas show the events: a register moves only with the edge of its domain,
and a reset without an edge leaves it.
-/
namespace Demo.Two

open Silicon.Contract Silicon.Contract.Actual SiliconActual.«Two$8»

kernel_rfl r_reset : ∀ (a : machine.State) (rb eb : Bool),
  reg.«r» (evalNext design schema checked a (true, rb, true, eb, ())) = 0
kernel_rfl r_count : ∀ (a : machine.State) (rb eb : Bool),
  reg.«r» (evalNext design schema checked a (false, rb, true, eb, ())) = reg.«r» a + 1
kernel_rfl r_hold : ∀ (a : machine.State) (ra rb eb : Bool),
  reg.«r» (evalNext design schema checked a (ra, rb, false, eb, ())) = reg.«r» a
kernel_rfl s_reset : ∀ (a : machine.State) (ra ea : Bool),
  reg.«s» (evalNext design schema checked a (ra, true, ea, true, ())) = 0
kernel_rfl s_count : ∀ (a : machine.State) (ra ea : Bool),
  reg.«s» (evalNext design schema checked a (ra, false, ea, true, ())) = reg.«s» a + 1
kernel_rfl s_hold : ∀ (a : machine.State) (ra rb ea : Bool),
  reg.«s» (evalNext design schema checked a (ra, rb, ea, false, ())) = reg.«s» a
kernel_rfl out : ∀ (a : machine.State) (i : schema.Input), evalOutput design schema checked a i =
  (BitVec.ofNat 8 (reg.«r» a).toNat, (BitVec.ofNat 8 (reg.«s» a).toNat, ()))

theorem next_eq : machine.next = evalNext design schema checked :=
  machine_next design schema checked

theorem output_eq : machine.output = evalOutput design schema checked :=
  machine_output design schema checked

theorem view (v : BitVec 8) : BitVec.ofNat 8 v.toNat = v := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! The count of `r` after a step, by the reset and the event of `a`. -/
theorem next_r (a : machine.State) (ra rb ea eb : Bool) :
    reg.«r» (machine.next a (ra, rb, ea, eb, ())) = tick ra ea (reg.«r» a) := by
  rw [next_eq]
  cases ea with
  | false => exact r_hold a ra rb eb
  | true => cases ra with
    | false => exact r_count a rb eb
    | true => exact r_reset a rb eb

/-! The count of `s` after a step, by the reset and the event of `b`. -/
theorem next_s (a : machine.State) (ra rb ea eb : Bool) :
    reg.«s» (machine.next a (ra, rb, ea, eb, ())) = tick rb eb (reg.«s» a) := by
  rw [next_eq]
  cases eb with
  | false => exact s_hold a ra rb ea
  | true => cases rb with
    | false => exact s_count a ra ea
    | true => exact s_reset a ra ea

end Demo.Two

namespace Demo

open Silicon.Contract Silicon.Contract.Actual SiliconActual.«Two$8» Demo.Two

noncomputable def TwoProof (_ : Nat) : Cycle (TwoStatus 8) machine where
  R a c := reg.«r» a = c.1 ∧ reg.«s» a = c.2
  preserve a c i h _ := by
    obtain ⟨ra, rb, ea, eb, ⟨⟩⟩ := i
    obtain ⟨h1, h2⟩ := h
    exact ⟨(next_r a ra rb ea eb).trans (congrArg (tick ra ea) h1),
      (next_s a ra rb ea eb).trans (congrArg (tick rb eb) h2)⟩
  output a c i h _ := by
    obtain ⟨h1, h2⟩ := h
    rw [output_eq, out a i, view, view, h1, h2]
    try rfl
  reset_actual a i h := by
    obtain ⟨ra, rb, ea, eb, ⟨⟩⟩ := i
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
    exact ⟨next_r a true true true true, next_s a true true true true⟩
  reset_spec c i h := by
    obtain ⟨ra, rb, ea, eb, ⟨⟩⟩ := i
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
    rfl

end Demo
