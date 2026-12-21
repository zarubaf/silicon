-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract

/-!
The contract of a test top with two domains `a` and `b` (contracts spec, section 11). The input
has the resets of `a` and `b`, then the events of `a` and `b`. The outputs are `p` of `a` and `q`
of `b`. The contract allows each input, also a step with no edge or with one edge only.

A certificate with this contract claims this. After a reset step, `p` in each cycle counts the
earlier cycles with an edge of `a` since the last reset of `a`, modulo 2^w. `q` counts the edges
of `b` in the same way. A reset of a domain acts only in a cycle with an edge of that domain, and
then it starts its count again at 0. A cycle without an edge of a domain keeps its count.
-/
namespace Demo

open Silicon.Contract

def twoSchema (w : Nat) : Schema :=
  ⟨2, 2, [], [⟨.uint w, .domain 0⟩, ⟨.uint w, .domain 1⟩]⟩

/-! The count of one domain after a cycle with the reset `rst` and the edge `e`. -/
def tick {w : Nat} (rst e : Bool) (v : BitVec w) : BitVec w :=
  if e then (if rst then 0 else v + 1) else v

/-! The specification: its state is the count of `a` and the count of `b`. -/
def TwoStatus (w : Nat) : Spec (twoSchema w) where
  State := BitVec w × BitVec w
  start := (0, 0)
  next c i := (tick i.1 i.2.2.1 c.1, tick i.2.1 i.2.2.2.1 c.2)
  output c _ := (c.1, (c.2, ()))
  allowed _ _ := true

end Demo
