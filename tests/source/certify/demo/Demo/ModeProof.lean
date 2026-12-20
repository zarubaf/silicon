-- SPDX-License-Identifier: Apache-2.0
import Demo.Mode
import SiliconActual.«Counter$4»

/-! The proof that the counter of width 4 refines `Demo.Moded 4`. -/
namespace Demo

open Silicon.Contract

noncomputable def ModedProof (_ : Nat) : Cycle (Moded 4) SiliconActual.«Counter$4».machine where
  R _ _ := True
  preserve _ _ _ _ h := absurd h Bool.false_ne_true
  output _ _ _ _ h := absurd h Bool.false_ne_true
  reset_actual _ _ _ := trivial
  reset_spec _ _ _ := rfl

end Demo
