-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract

/-!
The contract of the test counter: one reset, the input `enable`, and the outputs `full` and
`value`. It allows no input, so its claim is empty. The tests of the checker need a contract and
a proof that the kernel accepts. The contract of the counter of the reference is phase 7a (#527).
-/
namespace Demo

open Silicon.Contract

def schema (w : Nat) : Schema :=
  ⟨1, 0, [⟨.bool, .domain 0⟩], [⟨.bool, .domain 0⟩, ⟨.uint w, .domain 0⟩]⟩

def zero (w : Nat) : Bool × (BitVec w × Unit) := (false, (0, ()))

def Status (w : Nat) : Spec (schema w) where
  State := Unit
  start := ()
  next _ _ := ()
  output _ _ := zero w
  allowed _ _ := false

end Demo
