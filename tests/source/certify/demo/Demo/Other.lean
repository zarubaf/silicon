-- SPDX-License-Identifier: Apache-2.0
import Demo.Status

/-! A contract that differs from `Demo.Status` in its output. -/
namespace Demo

open Silicon.Contract

def one (w : Nat) : Bool × (BitVec w × Unit) := (true, (0, ()))

def Other (w : Nat) : Spec (schema w) where
  State := Unit
  start := ()
  next _ _ := ()
  output _ _ := one w
  allowed _ _ := false

end Demo
