-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract
import Demo.Status

/-!
A contract whose state is an inductive type of the user. Thus the replay compares the
constructors and the recursors of the kernel with those of the file. It allows no input.
-/
namespace Demo

open Silicon.Contract

inductive Mode where
  | idle
  | busy

def Moded (w : Nat) : Spec (schema w) where
  State := Mode
  start := .idle
  next _ _ := .idle
  output _ _ := zero w
  allowed _ _ := false

end Demo
