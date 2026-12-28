-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.List

/-!
The records of `diagnostic` (sections 5.4, 6.2, and 8.2): the message, the text of the value
(`render`), and the record line. It also holds `data_bits(T)`. The Rust front end holds them in
`eval/observe.rs`.

Hardware values follow v0.1 sections 1 and 3:

- `diagnostic(message, value)` runs in the order of section 6.2, each error at the call
  (`diagnose`). The copies of the arguments charge first. An enclosing guard is `S016`. The
  message takes the `data` context and is a static `String`. A value that waits for its type is
  `S010`, and `S011` when its first part that waits is a select of integers. Then the measure
  charge of the value and the length of the record in bytes come before the record goes into
  `St.records`. A static part charges `Value.measureCharge`, and each rendered container node
  charges 1. A reference renders from its type metadata, and a part of it without a hardware
  leaf is its static zero with no charge. `render` is pure.
  A record names the emitted name of its instantiation (`Ctx.inst`) and its call frames
  (`Ctx.calls`). `invoke` adds a frame in one step, so the records share the frame list. A
  position in a dependency file prints its path in the map (`Ctx.files`), and the byte charge pays
  for it.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
`data_bits` at `p` with the arguments `vs`. It charges the size of the width that it copies from
the metadata of the type. `g` is the name of the callee.
-/
def dataBitsOf (p : Pos) (g : String) : List Val → M (Option Out)
  | [.static (.type t)] => do
    notHandle p t
    if t.info.data then
      charge p (intSize t.info.width)
      return some ⟨.static (.int t.info.width), false, none⟩
    else fail .S010 p (s!"`data_bits` needs a hardware data type, not `{t.text}`; only a " ++
      "fixed-width type has a bit count, for example `UInt[8]`")
  | [v] => fail .S010 p s!"`{g}` needs a type, not {v.text}"
  | vs => fail .S007 p s!"`{g}` takes 1 argument(s), but it has {vs.length}"

/-!
The message of `diagnostic` at the call `p`, in the `data` context (section 9.2). A register, a
wire, an output, and an own input read as hardware (`S011`). A child input is `S017`. A memory,
an instance, and a domain are `S010`. Then a hardware value is `S011`, and a static value other
than a `String` is `S010`. `g` is the name of the callee.
-/
def message (p : Pos) (g : String) : Val → M String
  | v@(.pending ..) => do
    waitFirst v
    fail .S010 p s!"the message of `{g}` is a String, not `[]` without a type"
  | m@(.handle (.res ..)) => fail .S011 p s!"the message of `{g}` is a static String, not {m.text}"
  | m => do
    match ← data p m with
    | .static (.str s) => return s
    | .static v => fail .S010 p s!"the message of `{g}` is a String, not {v.text}"
    | v => fail .S011 p s!"the message of `{g}` is a static String, not {v.text}"

/-!
The text of a value in a record (section 8.2). A static value is its canonical serialization,
a hardware scalar is `(hw <type>)`, an aggregate renders by `Agg.render`, and a handle by its
kind. `ids` gives the package tokens. It is pure and has no charge, because the measure charge
and the byte charge of the record come before it (section 5.4). It never calls the charged
`normalize`.
-/
def render (ids : Array Package.Id) (specs : Specs) : Val → String
  | .static v => v.serialize ids
  | .hw h => Print.node "hw" [h.ty.serialize ids]
  | .agg a => a.render ids specs
  | .handle h => h.render ids
  | .pending .. => "-"

/-!
The measure charge of a value in a record (section 5.4): `Value.measureCharge` of a static
value, and `Agg.renderCharge` of an aggregate. A hardware scalar and a handle have no container,
so they charge nothing.
-/
def Val.measureCharge (specs : Specs) : Val → Nat
  | .static v => v.measureCharge
  | .agg a => a.renderCharge specs
  | _ => 0

/-!
The fields of the position `p` in a record (section 8.2): the line and the column. A position in a
dependency file has the field `(file "<path>")` first, with the path in the map from `files`.
-/
def posFields (files : Array Package.FileInfo) (p : Pos) : List String :=
  let lc := [toString p.line, toString p.col]
  match Package.pathOf files p.file with
  | some f => Print.node "file" [Print.quote f] :: lc
  | none => lc

/-!
The line of a record (section 8.2) at the call `p`. `inst` is the emitted name of the
instantiation, and `calls` holds the call frames, innermost first. The line gives them outermost
first, each as `(call <name> <position>)`. `m` is the message, and `v` is the text of the value.
`files` gives the file field of each position in a dependency.
-/
def recordLine (files : Array Package.FileInfo) (p : Pos) (inst : String)
    (calls : List (String × Pos)) (m v : String) : Record :=
  let frames := calls.reverse.map fun (g, q) => Print.node "call" (g :: posFields files q)
  Print.node "record" (posFields files p ++
    [inst, Print.list frames, (Value.str m).serialize #[], v])

/-!
A call at `p` of `diagnostic` with the message `m` and the value `v`, after the copies of its
arguments charge (section 6.2). The effect rule (`S016`) comes first, then the message, then a
value that waits for its type (`S010`, or `S011` for a select of integers). Then the measure
charge of the value, then the length of the record in bytes. The record then goes into the list,
with the emitted name and the call frames of the context.
-/
def diagnose (p : Pos) (g : String) (m v : Val) : M (Option Out) := do
  if let some gd := (← read).guard then fail .S016 p (gd.effect g)
  let m ← message p g m
  if v matches .pending .. then
    waitFirst v
    fail .S010 p s!"the value of `{g}` needs a type; {v.text}"
  let specs := (← get).specs
  if over v.size then fail .S015 p recordLimitText
  charge p (v.measureCharge specs)
  let ctx ← read
  let line := recordLine ctx.files p ctx.inst ctx.calls m (render ctx.ids specs v)
  charge p line.utf8ByteSize
  -- Each record is one message, so it takes its own level of the package prefixes, and it
  -- prints as the file of the call reads it.
  let shown := Package.expandIn ctx.ids (Package.ownStem ctx.files p.file) line
  modify fun s => { s with records := s.records.push shown }
  return some ⟨.static .unit, false, none⟩

end Silicon.Source.Eval
