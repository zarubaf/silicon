-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract

/-!
A contract of the counter without the output `full`. Its schema has one output less than the
schema of the counter, so the kernel rejects its application.
-/
namespace Demo

open Silicon.Contract

/-! The schema of the counter without `full`. -/
def valueSchema (w : Nat) : Schema :=
  ⟨1, 0, [⟨.bool, .domain 0⟩], [⟨.uint w, .domain 0⟩]⟩

/-! The specification: its state is the count, and its output is `value` alone. -/
def CounterValue (w : Nat) : Spec (valueSchema w) where
  State := BitVec w
  start := 0
  next c i := bif i.1 then 0 else bif i.2.1 then c + 1 else c
  output c _ := (c, ())
  allowed _ _ := true

end Demo
