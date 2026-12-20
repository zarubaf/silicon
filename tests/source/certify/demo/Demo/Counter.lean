-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract

/-!
The contract of the counter of the reference (`doc/reference/README.md`). The schema has one
reset, the input `enable`, and the outputs `full` and `value`. The contract allows each input.

The claim of a certificate with this contract: after a reset step, the output `value` of each
cycle is the number of the earlier cycles with `enable` since the last reset, modulo 2^w. A reset
cycle starts the count again at 0. The output `full` is true exactly when `value` is 2^w - 1.
Each output shows the count before the edge of its cycle.
-/
namespace Demo

open Silicon.Contract

/-! The schema of the counter: the ports sort by name, so `full` comes before `value`. -/
def counterSchema (w : Nat) : Schema :=
  ⟨1, 0, [⟨.bool, .domain 0⟩], [⟨.bool, .domain 0⟩, ⟨.uint w, .domain 0⟩]⟩

/-! The reset of an input of the counter. -/
def resetOf {w : Nat} (i : (counterSchema w).Input) : Bool := i.1

/-! The input `enable` of an input of the counter. -/
def enableOf {w : Nat} (i : (counterSchema w).Input) : Bool := i.2.1

/-! The specification: its state is the count. -/
def CounterStatus (w : Nat) : Spec (counterSchema w) where
  State := BitVec w
  start := 0
  next c i := if resetOf i then 0 else if enableOf i then c + 1 else c
  output c _ := (c == BitVec.allOnes w, (c, ()))
  allowed _ _ := true

end Demo
