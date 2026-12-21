-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract

/-!
The contract of a test top with two domains (contracts spec, section 11). Its input has the resets
of `a` and `b`, the events of `a` and `b`, and the inputs `x` and `z`. It allows no input, so its
claim is empty. The test shows that the checker builds and replays the actual module of a top with
events.
-/
namespace Demo

open Silicon.Contract

def twoSchema (w : Nat) : Schema :=
  ⟨2, 2, [⟨.uint w, .domain 0⟩, ⟨.uint w, .domain 1⟩],
    [⟨.uint w, .domain 0⟩, ⟨.uint w, .domain 1⟩]⟩

def zeros (w : Nat) : BitVec w × (BitVec w × Unit) := (0, (0, ()))

def TwoStatus (w : Nat) : Spec (twoSchema w) where
  State := Unit
  start := ()
  next _ _ := ()
  output _ _ := zeros w
  allowed _ _ := false

end Demo
