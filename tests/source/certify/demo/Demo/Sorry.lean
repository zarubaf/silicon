-- SPDX-License-Identifier: Apache-2.0
import Demo.Status
import SiliconActual.«Counter$4»

/-! A proof with `sorry`: the axiom audit rejects `sorryAx`. -/
namespace Demo

open Silicon.Contract

noncomputable def WithSorry (_ : Nat) : Cycle (Status 4) SiliconActual.«Counter$4».machine :=
  sorry

end Demo
