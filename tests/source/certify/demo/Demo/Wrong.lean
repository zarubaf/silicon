-- SPDX-License-Identifier: Apache-2.0
import Demo.Other
import SiliconActual.«Counter$4»

/-! A proof of the other contract `Demo.Other`, not of `Demo.Status`. -/
namespace Demo

open Silicon.Contract

noncomputable def Wrong (_ : Nat) : Cycle (Other 4) SiliconActual.«Counter$4».machine where
  R _ _ := True
  preserve _ _ _ _ h := absurd h Bool.false_ne_true
  output _ _ _ _ h := absurd h Bool.false_ne_true
  reset_actual _ _ _ := trivial
  reset_spec _ _ _ := rfl

end Demo
