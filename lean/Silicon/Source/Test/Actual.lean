-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Test.Extern
import Silicon.Source.Test.Flatten

/-!
These tests check the command `schema` (slice 6a). It prints the binding schema of section 4.1
of the contracts spec, and with `--lean` the text of the actual module of section 5.1. The counter
is the example of both sections, so its texts are the texts of the spec. A design that reaches an
extern is `C002`.
-/

namespace Silicon.Source.Test.Actual

open Silicon.Source

def text := Flatten.text

/-! The output of `schema`, with `--lean` when `lean` holds. -/
def schema (src t : String) (lean : Bool := false) (es : List Package.Extern := []) : String :=
  Extern.outcome (Cli.schemaText { lean } (Extern.files src es) t)

/-! The counter with the attachment of section 1 of the contracts spec. -/
def counter : String := (Test.Elab.counter.splitOn "module Main").head!

#guard schema counter "Counter(4)" == text [
  "(schema 1",
  "  (top \"Counter$4\")",
  "  (domains \"clock\")",
  "  (events)",
  "  (timing before-edge)",
  "  (input",
  "    (reset \"clock\")",
  "    (port \"enable\" bool (in \"clock\")))",
  "  (output",
  "    (port \"full\" bool (in \"clock\"))",
  "    (port \"value\" (uint 4) (in \"clock\"))))"]

#guard schema counter "Counter(4)" (lean := true) == text [
  "import Silicon.Contract.Actual",
  "",
  "namespace SiliconActual.«Counter$4»",
  "",
  "def schema : Silicon.Contract.Schema :=",
  "  ⟨1, 0, [",
  "    ⟨.bool, (.domain 0)⟩], [",
  "    ⟨.bool, (.domain 0)⟩,",
  "    ⟨(.uint 4), (.domain 0)⟩]⟩",
  "",
  "def design : Silicon.Core.Design :=",
  "  ⟨\"Counter$4\", [",
  "    .module ⟨default, \"Counter$4\", [",
  "      ⟨default, .input, \"clock$0clk\", .clock⟩,",
  "      ⟨default, .input, \"clock$0rst\", (.bits 1)⟩,",
  "      ⟨default, .input, \"enable\", (.bits 1)⟩,",
  "      ⟨default, .output, \"full\", (.bits 1)⟩,",
  "      ⟨default, .output, \"value\", (.bits 4)⟩], [",
  "      .reg default \"count\" 4 \"clock$0clk\" (some ⟨.sync, (.ref default \"clock$0rst\"), " ++
    "(.const default 4 0)⟩),",
  "      .next default \"count\" (.mux default (.ref default \"enable\") (.bin default .add " ++
    "(.ref default \"count\") (.const default 4 1)) (.ref default \"count\")),",
  "      .assign default \"full\" (.icmp default .eq (.ref default \"count\") " ++
    "(.const default 4 15)),",
  "      .assign default \"value\" (.ref default \"count\")]⟩], default⟩",
  "",
  "theorem checked : Silicon.Contract.Actual.accepts design schema = true := by decide +kernel",
  "",
  "noncomputable def machine : Silicon.Contract.Machine schema :=",
  "  Silicon.Contract.Actual.machine design schema checked",
  "",
  "noncomputable def reg.«count» : machine.State → BitVec 4 :=",
  "  Silicon.Contract.Actual.reg design schema checked [\"count\"] 4",
  "",
  "end SiliconActual.«Counter$4»"]

/-! A projection path starts with the instance names from the top down. -/
#guard let o := schema Flatten.twoCounters "Main" (lean := true)
  Extern.has o ("noncomputable def reg.«a.count» : machine.State → BitVec 4 :=\n" ++
    "  Silicon.Contract.Actual.reg design schema checked [\"a\", \"count\"] 4") &&
  Extern.has o "noncomputable def reg.«b.count» : machine.State → BitVec 2 :=" &&
  Extern.has o "    .module ⟨default, \"Counter$2\", [" &&
  Extern.has o ".inst default \"a\" \"Counter$4\" [(\"clock$0clk\", (.ref default \"clock$0clk\"))"

/-!
An empty port keeps its place in the binding schema, a struct lists each field, and a
combinational top has the place `(comb)`.
-/
def shapes : String :=
  "struct P {\n  a: Bool,\n  e: (),\n  b: [UInt[3]; 2],\n}\n" ++
  "enum E: UInt[2] { X = 0, Y(UInt[5]) = 1 }\n" ++
  "module Top() domains() {\n  input p: P;\n  input u: ();\n  input e: E;\n" ++
  "  output y: (Bool, SInt[4]);\n  y := (p.a, 0);\n}\n"

#guard schema shapes "Top" == text [
  "(schema 1",
  "  (top \"Top\")",
  "  (domains)",
  "  (events)",
  "  (timing before-edge)",
  "  (input",
  "    (port \"e\" (enum 2 5) (comb))",
  "    (port \"p\" (record (\"a\" bool) (\"e\" (tuple)) (\"b\" (array (uint 3) 2))) (comb))",
  "    (port \"u\" (tuple) (comb)))",
  "  (output",
  "    (port \"y\" (tuple bool (sint 4)) (comb))))"]

#guard Extern.has (schema shapes "Top" (lean := true)) (text [
  "  ⟨0, 0, [",
  "    ⟨(.enum 2 5), .comb⟩,",
  "    ⟨(.tuple [.bool, (.tuple []), (.array (.uint 3) 2)]), .comb⟩,",
  "    ⟨(.tuple []), .comb⟩], [",
  "    ⟨(.tuple [.bool, (.sint 4)]), .comb⟩]⟩"])

/-!
A design that reaches an extern has no actual module: `C002` at the `module` keyword of a top
without an attachment. `schema` alone still prints the binding schema.
-/
#guard schema (Extern.sram ++ Extern.top) "Top" (lean := true) [Extern.withReset] ==
  "C002 5:1 the design of `Top` reaches the extern `sram`, which has no model; " ++
    "certify a module without an extern"
#guard Extern.has (schema (Extern.sram ++ Extern.top) "Top" (es := [Extern.withReset]))
  "(port \"d\" (uint 32) (in \"clock\"))"

end Silicon.Source.Test.Actual
