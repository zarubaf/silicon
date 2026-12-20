-- SPDX-License-Identifier: Apache-2.0
import Demo.Shapes
import SiliconActual.«Counter$4»

/-! The proof that the counter of width 4 refines `Demo.Shapes 4`. -/
namespace Demo

open Silicon.Contract

/-! The color of a state of the actual machine: a value of each constructor occurs. -/
def colorOf : Nat → Color
  | 0 => .red
  | 1 => .green
  | 2 => .blue
  | _ => .black

noncomputable def ShapesProof (_ : Nat) :
    Cycle (Shapes 4) SiliconActual.«Counter$4».machine where
  R _ s := s.2.2 = colorOf 0 ∨ s.2.2 = colorOf 2
  preserve _ _ _ _ h := absurd h Bool.false_ne_true
  output _ _ _ _ h := absurd h Bool.false_ne_true
  reset_actual _ _ _ := Or.inl rfl
  reset_spec _ _ _ := rfl

end Demo
