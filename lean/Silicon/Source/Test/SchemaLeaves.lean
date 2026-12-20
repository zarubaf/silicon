-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Test.Extern
import Silicon.Source.Proof.Schema

/-!
These tests show that the hypothesis `Counted` of `schema_leaves` holds on an elaborated design.
The top has a struct port, an enum port with a payload, an enum port without a payload, and an
array of structs. `Counted.check_sound` gives `Counted` from the check. The tests also compare
the leaves of each port with the types of its entries, as the theorem states.
-/

namespace Silicon.Source.Test.SchemaLeaves

open Silicon.Source

def src : String :=
  "struct Pair {\n  a: UInt[4],\n  b: Bool,\n}\n" ++
  "enum Op: UInt[2] {\n  Nop = 0,\n  Set(UInt[3]) = 1,\n}\n" ++
  "enum Mode: UInt[1] {\n  Off = 0,\n  On = 1,\n}\n" ++
  "module Top() {\n  input p: Pair;\n  input op: Op;\n  input m: Mode;\n" ++
  "  input ps: [Pair; 2];\n  output q: Pair;\n  q := p;\n}\n"

/-! The design of the top `t` of `src`, or `none` on an error. -/
def design (src t : String) : Option Elab.Design :=
  match Cli.elabChecked {} (Extern.files src []) t Names.sha16 with
  | .ok c => some c.elaborated
  | .error _ => none

/-! Each declared port of the top meets `Counted.check`, and the top has `n` ports. -/
def counted (src t : String) (n : Nat) : Bool :=
  match design src t with
  | some d => match d.insts[d.top]? with
    | some top => top.body.ports.size == n &&
        top.body.ports.all fun q => Schema.Counted.check d.parts q.ty.depth q.ty
    | none => false
  | none => false

/-! The leaves of the schema type of each port, and the types of its entries, as text. -/
def leaves (src t : String) : List (List String × List String) :=
  match design src t with
  | some d => match d.insts[d.top]? with
    | some top => top.body.ports.toList.map fun q =>
        ((Schema.leanTy d.parts q.ty.depth q.ty).leaves.map Schema.LeanTy.text,
         (Vectors.entries d q).toList.map fun e => (Schema.leafTy e.ty).text)
    | none => []
  | none => []

#guard counted src "Top()" 5
#guard (leaves src "Top()").all fun (a, b) => a == b
#guard (leaves src "Top()").map (·.1) ==
  [["(.uint 4)", ".bool"], ["(.uint 2)", "(.uint 3)"], ["(.uint 1)"],
   ["(.uint 4)", ".bool", "(.uint 4)", ".bool"], ["(.uint 4)", ".bool"]]

end Silicon.Source.Test.SchemaLeaves
