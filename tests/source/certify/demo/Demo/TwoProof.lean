-- SPDX-License-Identifier: Apache-2.0
import Demo.TwoStatus
import SiliconActual.«Two$8»

/-! The proof that the top `Two` of width 8 with two domains refines `Demo.TwoStatus 8`. -/
namespace Demo

open Silicon.Contract

noncomputable def TwoProof (_ : Nat) : Cycle (TwoStatus 8) SiliconActual.«Two$8».machine where
  R _ _ := True
  preserve _ _ _ _ h := absurd h Bool.false_ne_true
  output _ _ _ _ h := absurd h Bool.false_ne_true
  reset_actual _ _ _ := trivial
  reset_spec _ _ _ := rfl

end Demo
