-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract
import Demo.Status

/-!
A contract whose state holds a mutual pair of inductive types, a nested inductive type, and a type
with four constructors. The file can list a constructor or a recursor before its type, and the
replay must wait for the type. It allows no input.
-/
namespace Demo

open Silicon.Contract

mutual
  inductive Even where
    | zero
    | next (o : Odd)

  inductive Odd where
    | next (e : Even)
end

inductive Tree where
  | leaf
  | node (children : List Tree)

inductive Color where
  | red
  | green
  | blue
  | black

def Shapes (w : Nat) : Spec (schema w) where
  State := Even × Tree × Color
  start := (.zero, .leaf, .red)
  next _ _ := (.zero, .leaf, .red)
  output _ _ := zero w
  allowed _ _ := false

end Demo
