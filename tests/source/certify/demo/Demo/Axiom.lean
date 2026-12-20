-- SPDX-License-Identifier: Apache-2.0
import Demo.Status
import SiliconActual.«Counter$4»

/-! A proof from an axiom of the user: the axiom audit rejects it. -/
namespace Demo

open Silicon.Contract

axiom trustMe : False

noncomputable def WithAxiom (_ : Nat) : Cycle (Status 4) SiliconActual.«Counter$4».machine :=
  trustMe.elim

end Demo
