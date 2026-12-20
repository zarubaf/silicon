-- SPDX-License-Identifier: Apache-2.0
import Demo.Counter
import Demo.CounterView
import Demo.CounterNotStep

/-!
The proof that the complement counter `CounterNot(4)` refines `Demo.CounterStatus 4`. The
register `stored` holds the complement of the count of the contract: it starts at all ones, and
`enable` subtracts 1. This module imports the actual module only through `Demo.CounterNotStep`.
The proof holds for the width 4 only, and it ignores its argument. The application
`CounterNotProof(W)` at the type `Cycle` pins the width (contracts spec, section 6.4).
-/
namespace Demo.CounterNot

theorem not_sub (x : BitVec 4) : ~~~(x - 1#4) = ~~~x + 1#4 := by bv_omega

theorem not_full : ~~~(15#4) = (0 : BitVec 4) := by decide

end Demo.CounterNot

namespace Demo

open Silicon.Contract SiliconActual.«CounterNot$4» CounterNot

noncomputable def CounterNotProof (_ : Nat) : Cycle (CounterStatus 4) machine where
  R a c := ~~~reg.«stored» a = c
  preserve a c i h _ := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    rw [next_eq]
    cases r <;> cases e
    · exact (congrArg (~~~·) (hold a)).trans h
    · exact (congrArg (~~~·) (count a)).trans ((not_sub _).trans (by rw [h]; rfl))
    · exact (congrArg (~~~·) (reset a false)).trans not_full
    · exact (congrArg (~~~·) (reset a true)).trans not_full
  output a c i h _ := by
    rw [output_eq]
    refine (out a i).trans ?_
    rw [h]
    exact counterView c
  reset_actual a i h := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    obtain ⟨rfl, -⟩ := h
    rw [next_eq]
    exact (congrArg (~~~·) (reset a e)).trans not_full
  reset_spec c i h := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    obtain ⟨rfl, -⟩ := h
    rfl

end Demo
