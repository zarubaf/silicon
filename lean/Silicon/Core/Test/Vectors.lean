-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Vectors
import Silicon.Core.Text
import Silicon.Core.Check

/-! Input vectors use port order and decimal values within the port width. -/
namespace Silicon.Core.Test.Vectors

private def inputs (source line : String) : Option (List (String × Nat)) := do
  let d ← (parse source >>= check).toOption
  let m ← d.bodies.head?
  (parseInputLine m.ports line).toOption.map Prod.fst

private def counter := "(design top (module top
  (input rst (bits 1)) (input clk clock) (input en (bits 1))))"

#guard inputs counter "in=(rst 0 en 1)" == some [("rst", 0), ("en", 1)]
#guard inputs counter " \tin=(\trst\t000 en 01\t) " == some [("rst", 0), ("en", 1)]
#guard (inputs counter "in=(en 1 rst 0)").isNone
#guard (inputs counter "in=(rst 0)").isNone
#guard (inputs counter "in=(rst 0 en 1 x 1)").isNone
#guard (inputs counter "in=(rst 2 en 1)").isNone
#guard (inputs counter "").isNone
#guard (inputs counter "in=(rst 0 en 1)\r").isNone
#guard (inputs counter "in=(rst 0\nen 1)").isNone
#guard (inputs counter "in=(rst +0 en 1)").isNone
#guard (inputs counter "in=(rst 0 en 1) x").isNone
#guard (inputs counter "in = (rst 0 en 1)").isNone

private def wide := "(design top (module top (input x (bits 40))))"
#guard inputs wide "in=(x 1099511627775)" == some [("x", 1099511627775)]
#guard (inputs wide "in=(x 1099511627776)").isNone
#guard inputs "(design top (module top))" "in=()" == some []
#guard printOutputLine [("q", 0)] == "out=(q 0)\n"
#guard printOutputLine [("q", 12), ("r", 3)] == "out=(q 12 r 3)\n"
#guard printOutputLine [] == "out=()\n"
#guard errorLine ⟨.E004, ⟨0, 12, 5, []⟩, "width mismatch"⟩ ==
  "error[E004]: 12:5: width mismatch"
/-! A source design gives the path of a dependency file with `:` before the position. -/
#guard errorLine ⟨.E014, ⟨1, 4, 1, []⟩, "no environment for extern"⟩ "ram/lib.si:" ==
  "error[E014]: ram/lib.si:4:1: no environment for extern"

/-! The event field lists the clock inputs with an edge, in port order. Without the field, each
clock has an edge. These ports have two clocks, so they need no checked design. -/
private def clockPorts : List Port := [⟨⟨0, 1, 1, []⟩, .input, "a", .clock⟩,
  ⟨⟨0, 1, 1, []⟩, .input, "x", .bits 1⟩, ⟨⟨0, 1, 1, []⟩, .input, "b", .clock⟩,
  ⟨⟨0, 1, 1, []⟩, .output, "c", .clock⟩]

private def edges (line : String) : Option (List Bool) :=
  (parseInputLine clockPorts line).toOption.map fun (_, event) => ["a", "b"].map event

#guard edges "in=(x 1)" == some [true, true]
#guard edges "in=(x 1) ev=()" == some [false, false]
#guard edges "in=(x 1) ev=(b)" == some [false, true]
#guard edges "in=(x 1) ev=(a)" == some [true, false]
#guard edges " in=(x 1)\tev=( a\t b ) " == some [true, true]
#guard (parseInputLine clockPorts "in=(x 1) ev=(a)").toOption.map Prod.fst == some [("x", 1)]
#guard (edges "in=(x 1) ev=(b a)").isNone
#guard (edges "in=(x 1) ev=(a a)").isNone
#guard (edges "in=(x 1) ev=(x)").isNone
#guard (edges "in=(x 1) ev=(c)").isNone
#guard (edges "in=(x 1) ev=(d)").isNone
#guard (edges "in=(x 1)ev=(a)").isNone
#guard (edges "in=(x 1) ev=(a").isNone
#guard (edges "in=(x 1) ev=(a) x").isNone
#guard (edges "in=(x 1) ev(a)").isNone
#guard (edges "in=(x 1) ev=(a)\r").isNone
#guard (edges "in=(x 2) ev=(a)").isNone
#guard (edges "ev=(a) in=(x 1)").isNone

end Silicon.Core.Test.Vectors
