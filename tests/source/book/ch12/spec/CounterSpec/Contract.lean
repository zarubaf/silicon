-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract

/-! The contract of the counter of chapter 12 of the book. -/
namespace CounterSpec

open Silicon.Contract

-- BEGIN schema
def countSchema (w : Nat) : Schema :=
  ⟨1, 0, [⟨.bool, .domain 0⟩], [⟨.uint w, .domain 0⟩]⟩
-- END schema

-- BEGIN inputs
def resetOf {w : Nat} (i : (countSchema w).Input) : Bool := i.1

def enableOf {w : Nat} (i : (countSchema w).Input) : Bool := i.2.1
-- END inputs

-- BEGIN contract
def Count (w : Nat) : Spec (countSchema w) where
  State := BitVec w
  start := 0
  next c i := if resetOf i then 0 else if enableOf i then c + 1 else c
  output c _ := (c, ())
  allowed _ _ := true
-- END contract

end CounterSpec
