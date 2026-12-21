-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract.Actual.Proof.Kernel
import Silicon.Contract.Proof.Eval

/-!
These tests check the actual machine of `Silicon.Contract.Actual` (contracts spec, section 5) and
the kernel check `checkK`. A schema that does not fit the top module fails `accepts` before the
core check runs. The leaves of a value map to numbers and back, and the core input takes each
number at its data port. The projections find the registers of the top module. This module is
outside the imports of `silicon-check`.
-/

namespace Silicon.Contract.Test.Actual

open Silicon.Contract Silicon.Contract.Actual

/-! A counter of 4 bits with a reset and an enable. -/
def counter : Core.Design :=
  ⟨"C", [
    .module ⟨default, "C", [
      ⟨default, .input, "clk", .clock⟩,
      ⟨default, .input, "rst", (.bits 1)⟩,
      ⟨default, .input, "en", (.bits 1)⟩,
      ⟨default, .output, "v", (.bits 4)⟩], [
      .reg default "count" 4 "clk" (some ⟨.sync, (.ref default "rst"), (.const default 4 0)⟩),
      .next default "count" (.mux default (.ref default "en")
        (.bin default .add (.ref default "count") (.const default 4 1)) (.ref default "count")),
      .assign default "v" (.ref default "count")]⟩], default⟩

def schema : Schema := ⟨1, 0, [⟨.bool, .domain 0⟩], [⟨.uint 4, .domain 0⟩]⟩

/-! The schema of the counter fits, and the kernel finds it with lists alone. -/
example : fits counter schema = true := by decide +kernel
#guard accepts counter schema

/-!
`checkK` holds on each valid design, so a kernel check that wrongly rejects a valid design fails
here. `checkK_sound` is one-way, so only such a test shows it. In the second design, a child
has a clock input and a memory with a read and a write. A register holds the output of the child.
The proof of `accepts` has the form of `checked` of an actual module (contracts spec, section 5.1).
-/
example : checkK counter schema = true := by decide +kernel

def withChild : Core.Design :=
  ⟨"top", [
    .module ⟨default, "child", [
      ⟨default, .input, "clk", .clock⟩,
      ⟨default, .input, "a", (.bits 2)⟩,
      ⟨default, .input, "d", (.bits 8)⟩,
      ⟨default, .input, "we", (.bits 1)⟩,
      ⟨default, .output, "q", (.bits 8)⟩], [
      .mem default "cells" 8 4 "clk",
      .write default "cells" 0 (.ref default "a") (.ref default "d") (.ref default "we"),
      .assign default "q" (.read default "cells" (.ref default "a"))]⟩,
    .module ⟨default, "top", [
      ⟨default, .input, "clk", .clock⟩,
      ⟨default, .input, "rst", (.bits 1)⟩,
      ⟨default, .input, "a", (.bits 2)⟩,
      ⟨default, .input, "d", (.bits 8)⟩,
      ⟨default, .input, "we", (.bits 1)⟩,
      ⟨default, .output, "q", (.bits 8)⟩], [
      .inst default "u" "child" [("a", (.ref default "a")), ("clk", (.ref default "clk")),
        ("d", (.ref default "d")), ("we", (.ref default "we"))],
      .reg default "r" 8 "clk" (some ⟨.sync, (.ref default "rst"), (.const default 8 0)⟩),
      .next default "r" (.port default "u" "q"),
      .assign default "q" (.ref default "r")]⟩], default⟩

def withChildSchema : Schema :=
  ⟨1, 0, [⟨.uint 2, .domain 0⟩, ⟨.uint 8, .domain 0⟩, ⟨.bool, .domain 0⟩], [⟨.uint 8, .domain 0⟩]⟩

#guard accepts withChild withChildSchema
example : checkK withChild withChildSchema = true := by decide +kernel
example : accepts withChild withChildSchema = true := checkK_sound (by decide +kernel)

/-! A wrong width, a missing output, an extra input, and a missing reset do not fit. -/
example : fits counter ⟨1, 0, [⟨.bool, .domain 0⟩], [⟨.uint 3, .domain 0⟩]⟩ = false := by
  decide +kernel
example : fits counter ⟨1, 0, [⟨.bool, .domain 0⟩], []⟩ = false := by decide +kernel
example : fits counter
    ⟨1, 0, [⟨.bool, .domain 0⟩, ⟨.bool, .domain 0⟩], [⟨.uint 4, .domain 0⟩]⟩ = false := by
  decide +kernel
example : fits counter ⟨0, 0, [⟨.bool, .domain 0⟩], [⟨.uint 4, .domain 0⟩]⟩ = false := by
  decide +kernel

/-! A schema with one domain and an event does not fit (contracts spec, section 11). -/
example : fits counter ⟨1, 1, [⟨.bool, .domain 0⟩], [⟨.uint 4, .domain 0⟩]⟩ = false := by
  decide +kernel

/-! A design with an extern fails `accepts` in the kernel without the core check. -/
def withExtern : Core.Design :=
  { counter with items := counter.items ++ [.extern ⟨default, "x", [], []⟩] }

example : noExtern counter = true := by decide +kernel
example : accepts withExtern schema = false := by decide +kernel

/-! A schema that does not fit fails `accepts` in the kernel without the core check. -/
example : accepts counter ⟨1, 0, [⟨.bool, .domain 0⟩], []⟩ = false := by decide +kernel

/-! An event selects no port, and a record of an enum with an empty payload has one leaf less. -/
example : widthsAll [.tuple [.bool, .enum 2 0], .array (.uint 3) 2] = [1, 2, 3, 3] := by
  decide +kernel

/-! The leaves of a value map to numbers in packing order, and back. -/
example : nats (.tuple [.bool, .uint 3, .enum 2 5]) (true, 5#3, (2#2, 9#5), ()) = [1, 5, 2, 9] := by
  decide +kernel
example : ofNats (.tuple [.bool, .uint 3, .enum 2 0]) [1, 5, 2] = (true, 5#3, (2#2, 0#0), ()) :=
  rfl
example : ofNats (.array .bool 3) [0, 1, 1] = #v[false, true, true] := rfl

/-! The core input takes the number at the place of each data input, and 0 when none is left. -/
def ports : List Core.Port :=
  [⟨default, .input, "clk", .clock⟩, ⟨default, .input, "a", .bits 1⟩,
    ⟨default, .output, "q", .bits 4⟩, ⟨default, .input, "b", .bits 4⟩]

def b : Core.Semantics.PortRef ports .input := ⟨⟨default, .input, "b", .bits 4⟩, by decide, rfl⟩

example : coreInput ports [1, 7] b = (7#4 : BitVec 4) := rfl
example : coreInput ports [1] b = (0#4 : BitVec 4) := rfl
#guard outputNats ports (fun p => ofNat p.val.ty 9) == [9]

/-! The projections find the register of the top module by its name, and nothing else. -/
#guard ((top counter).map fun t => t.module.name) == some "C"
/-! Whether the module of the top of `d` has a cell that `find` finds by the name `x`. -/
def finds (d : Core.Design) (find : (m : Core.Typed.Module) → String →
    Option (Core.Semantics.EquationRef m)) (x : String) : Bool :=
  match top d with
  | some t => (find t.module x).isSome
  | none => false

#guard finds counter findReg "count"
#guard !finds counter findReg "v"
#guard !finds counter findMem "count"

/-!
A top with two domains (contracts spec, section 11): it fits with one event for each domain, and
with no other number of events. The event `j` gives the edge of the clock at the place `j` among
the clock inputs. A schema without an event gives an edge to each clock.
-/
def two : Core.Design :=
  ⟨"T", [
    .module ⟨default, "T", [
      ⟨default, .input, "a$0clk", .clock⟩,
      ⟨default, .input, "a$0rst", (.bits 1)⟩,
      ⟨default, .input, "b$0clk", .clock⟩,
      ⟨default, .input, "b$0rst", (.bits 1)⟩,
      ⟨default, .input, "x", (.bits 1)⟩,
      ⟨default, .output, "y", (.bits 1)⟩], [
      .assign default "y" (.ref default "x")]⟩], default⟩

def twoSchema (e : Nat) : Schema := ⟨2, e, [⟨.bool, .domain 0⟩], [⟨.bool, .domain 1⟩]⟩

example : fits two (twoSchema 2) = true := by decide +kernel
example : fits two (twoSchema 0) = false := by decide +kernel
example : fits two (twoSchema 1) = false := by decide +kernel
#guard accepts two (twoSchema 2)

def twoPorts : List Core.Port :=
  [⟨default, .input, "a$0clk", .clock⟩, ⟨default, .input, "a$0rst", .bits 1⟩,
    ⟨default, .input, "b$0clk", .clock⟩, ⟨default, .input, "b$0rst", .bits 1⟩,
    ⟨default, .input, "x", .bits 1⟩]

/-! The resets of `a` and `b`, the events of `a` and `b`, then `x`: only `b` has an edge. -/
def onlyB : (twoSchema 2).Input := (true, true, false, true, false, ())

example : inputEvent twoPorts (twoSchema 2) onlyB "a$0clk" = false := by decide +kernel
example : inputEvent twoPorts (twoSchema 2) onlyB "b$0clk" = true := by decide +kernel
example : inputEvent ports schema (true, true, ()) "clk" = true := by decide +kernel
/-! Each input of a schema without an event gives the full event. -/
example (i : schema.Input) : inputEvent ports schema i = Core.Semantics.Event.full :=
  inputEvent_full ports schema i rfl

/-! The reset predicate asks for each reset and each event. -/
example : (twoSchema 2).Reset (true, true, true, true, false, ()) :=
  ⟨rfl, rfl, rfl, rfl, trivial⟩
example : ¬ (twoSchema 2).Reset onlyB := fun h => Bool.false_ne_true h.2.2.1

end Silicon.Contract.Test.Actual
