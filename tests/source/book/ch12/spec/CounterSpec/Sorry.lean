-- SPDX-License-Identifier: Apache-2.0
import CounterSpec.Contract
import SiliconActual.«Counter$4»

/-! A proof of chapter 12 of the book that is not done: the axiom audit rejects it. -/
namespace CounterSpec

open Silicon.Contract SiliconActual.«Counter$4»

-- BEGIN sorry
noncomputable def CountLater (_ : Nat) : Cycle (Count 4) machine :=
  sorry
-- END sorry

end CounterSpec
