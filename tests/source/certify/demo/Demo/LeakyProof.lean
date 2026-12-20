-- SPDX-License-Identifier: Apache-2.0
import Demo.Leaky
import Demo.Proof

/-! A proof of `Demo.Leaky`. -/
namespace Demo

open Silicon.Contract

noncomputable def LeakyProof (_ : Nat) : Cycle (Leaky 4) SiliconActual.«Counter$4».machine :=
  Proof 4

end Demo
