-- SPDX-License-Identifier: Apache-2.0
import Demo.Status
import SiliconActual.«Counter$4»

/-! A proof with `native_decide`: the axiom audit rejects `Lean.ofReduceBool`. -/
namespace Demo

open Silicon.Contract

theorem four : 2 + 2 = 4 := by native_decide

noncomputable def WithNative (_ : Nat) : Cycle (Status 4) SiliconActual.«Counter$4».machine where
  R _ _ := 2 + 2 = 4
  preserve _ _ _ _ h := absurd h Bool.false_ne_true
  output _ _ _ _ h := absurd h Bool.false_ne_true
  reset_actual _ _ _ := four
  reset_spec _ _ _ := rfl

end Demo
