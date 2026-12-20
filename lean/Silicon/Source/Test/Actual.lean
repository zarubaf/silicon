-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Test.Extern
import Silicon.Source.Test.Flatten
import Silicon.Contract.Actual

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
  "import Silicon.Contract.Actual.Proof.Kernel",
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
  "theorem checked : Silicon.Contract.Actual.accepts design schema = true :=",
  "  Silicon.Contract.Actual.checkK_sound (by decide +kernel)",
  "",
  "noncomputable def machine : Silicon.Contract.Machine schema :=",
  "  Silicon.Contract.Actual.machine design schema checked",
  "",
  "noncomputable def reg.«count» : machine.State → BitVec 4 :=",
  "  Silicon.Contract.Actual.reg design schema checked \"Counter$4\" [] \"count\" 4",
  "",
  "end SiliconActual.«Counter$4»"]

/-!
Each instantiation of a generic module is its own module, so each gets its own projection. A
projection of a module other than the top takes the instance path as its argument.
-/
#guard let o := schema Flatten.twoCounters "Main" (lean := true)
  Extern.has o ("noncomputable def reg.«Counter$4.count» (p : List String) : " ++
    "machine.State → BitVec 4 :=\n" ++
    "  Silicon.Contract.Actual.reg design schema checked \"Counter$4\" p \"count\" 4") &&
  Extern.has o ("noncomputable def reg.«Counter$2.count» (p : List String) : " ++
    "machine.State → BitVec 2 :=") &&
  Extern.has o "    .module ⟨default, \"Counter$2\", [" &&
  Extern.has o ".inst default \"a\" \"Counter$4\" [(\"clock$0clk\", (.ref default \"clock$0clk\"))"

/-!
The projections of the top come first and take no path. `Leaf` has the register `r`, so it gets
one projection with a path argument, and a proof gives the path `["a", "b"]`. `Mid` and `Pure`
have no `reg` and no `mem`, so they get none. No instance reaches `Lonely`, so it is not in the
design. `tests/source/elab/schema_projection_paths.si` pins the same lines.
-/
def paths : String :=
  "module Leaf() {\n  input x: UInt[4];\n  output y: UInt[4];\n  reg r: UInt[4] = 0;\n" ++
  "  r := x;\n  y := r;\n}\n" ++
  "module Mid() {\n  input x: UInt[4];\n  output y: UInt[4];\n  instance b = Leaf();\n" ++
  "  b.x := x;\n  y := b.y;\n}\n" ++
  "module Pure() domains() {\n  input x: UInt[4];\n  output y: UInt[4];\n  y := x;\n}\n" ++
  "module Lonely() {\n  input x: UInt[4];\n  output y: UInt[4];\n  reg z: UInt[4] = 0;\n" ++
  "  z := x;\n  y := z;\n}\n" ++
  "module Top() {\n  input x: UInt[4];\n  output y: UInt[4];\n  output w: UInt[4];\n" ++
  "  instance a = Mid();\n  instance s = Pure();\n  reg t: UInt[4] = 0;\n" ++
  "  a.x := x;\n  s.x := x;\n  t := s.y;\n  y := a.y;\n  w := t;\n}\n"

#guard ((schema paths "Top" (lean := true)).splitOn "\n").filter
    (fun l => l.startsWith "noncomputable def" || l.startsWith "  Silicon.Contract.Actual.reg") == [
  "noncomputable def machine : Silicon.Contract.Machine schema :=",
  "noncomputable def reg.«t» : machine.State → BitVec 4 :=",
  "  Silicon.Contract.Actual.reg design schema checked \"Top\" [] \"t\" 4",
  "noncomputable def reg.«Leaf.r» (p : List String) : machine.State → BitVec 4 :=",
  "  Silicon.Contract.Actual.reg design schema checked \"Leaf\" p \"r\" 4"]

/-!
A child with state that two instances share at each level gets one projection, not one for each
of its 2^3 instance paths (#624).
-/
def shared : String :=
  "module Node(comptime d: Nat) {\n  input a: UInt[1];\n  output q: UInt[1];\n" ++
  "  comptime if (d == 0) {\n    reg r: UInt[1] = 0;\n    r := a;\n    q := r;\n" ++
  "  } else {\n    instance x = Node(d - 1);\n    instance y = Node(d - 1);\n" ++
  "    x.a := a;\n    y.a := x.q;\n    q := y.q;\n  }\n}\n"

#guard ((schema shared "Node(3)" (lean := true)).splitOn "\n").filter
    (fun l => l.startsWith "noncomputable def reg") ==
  ["noncomputable def reg.«Node$0.r» (p : List String) : machine.State → BitVec 1 :="]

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

/-!
The schema of the elaborated top as a value of `Silicon.Contract.Schema`, as `Schema.lean` prints
it. The tests below run `fits` of the library on designs and schemas that the front end made.
Thus the output of the generator fits before the kernel can check it (#581).
-/
def tyOf (parts : Schema.Parts) : Nat → Ty → Silicon.Contract.Ty
  | 0, _ => .tuple []
  | b + 1, t => match t with
    | .bool => .bool
    | .uint w => .uint w
    | .sint w => .sint w
    | .array e n => .array (tyOf parts b e) n
    | .tuple ⟨ts⟩ => .tuple (ts.map (tyOf parts b))
    | .struct .. => .tuple (((parts t).getD #[]).toList.map fun (_, u) => tyOf parts b u)
    | .enum .. =>
      let ps := (parts t).getD #[]
      .enum (Schema.enumWidth ps 0) (Schema.enumWidth ps 1)
    | _ => .tuple []

def schemaOf (d : Elab.Design) : Option Silicon.Contract.Schema := do
  let top ← d.insts[d.top]?
  let o := Schema.ports top.body.ports
  let place : Silicon.Contract.Place := if top.body.domains.isEmpty then .comb else .domain 0
  let port (q : Elab.PortDecl) : Silicon.Contract.Port := ⟨tyOf d.parts q.ty.depth q.ty, place⟩
  return ⟨top.body.domains.length, 0, o.inputs.map port, o.outputs.map port⟩

/-! `fits` of the canonical design of `src` with the top `t` and its schema, after `change`. -/
def fitsOf (src t : String) (change : Silicon.Contract.Schema → Silicon.Contract.Schema := id) :
    Bool :=
  match Cli.elabChecked {} (Extern.files src []) t Names.sha16 with
  | .ok c => match schemaOf c.elaborated with
    | some σ => Silicon.Contract.Actual.fits (Core.canonicalize c.design) (change σ)
    | none => false
  | .error _ => false

def memory : String :=
  "module Top() {\n  input ra: UInt[2];\n  input wa: UInt[2];\n  input w: UInt[8];\n" ++
  "  input we: Bool;\n  output data: UInt[8];\n  mem m: [UInt[8]; 4];\n" ++
  "  let r = m.read_port(ra, true);\n  write_port(m, wa, w, we);\n  data := r.data;\n}\n"

/-! A clocked top, a struct, an enum, and empty ports on a combinational top, a memory, a child. -/
#guard fitsOf counter "Counter(4)"
#guard fitsOf shapes "Top"
#guard fitsOf memory "Top"
#guard fitsOf Flatten.twoCounters "Main"

/-! A schema with another output order or another width does not fit. -/
#guard !fitsOf counter "Counter(4)" fun σ => { σ with outputs := σ.outputs.reverse }
#guard !fitsOf counter "Counter(4)" fun σ => { σ with inputs := [⟨.uint 2, .domain 0⟩] }

end Silicon.Source.Test.Actual
