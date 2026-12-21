-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Layout

/-!
The binding schema of the top (contracts spec, section 4): the text of `silicon-check schema`,
and the Lean schema of the actual module (`Source.Actual`). Both walk the ports of the top in the
order of the port layout (`Layout.order`). An empty port keeps its place, unlike in the port
schema of the source vectors (`Source.Vectors`).

A schema type follows the source type. A struct lists each of its fields in field order (a
record), also a field without a leaf. An enum gives the width of its tag and of its payload, 0
for an empty payload. A walk over a type takes the depth of the type as its bound, as
`Layout.foldLeaves` does.
-/
namespace Silicon.Source.Schema

open Names Eval

/-! The named parts of a struct type or an enum type (`Specs.parts`), each with its type. -/
abbrev Parts := Ty → Option (Array (String × Ty))

/-! The width of the part `k` of an enum type, or 0 when the part does not exist. -/
def enumWidth (ps : Array (String × Ty)) (k : Nat) : Nat :=
  match ps[k]? with
  | some (_, .uint w) => w
  | _ => 0

/-!
The schema type of the type `t` in the text form of section 4.1. The bound `b` is the depth of
`t`. A type that is not hardware data does not occur in a port, and it gives `(tuple)`.
-/
def form (parts : Parts) : Nat → Ty → String
  | 0, _ => "(tuple)"
  | b + 1, t => match t with
    | .bool => "bool"
    | .uint w => s!"(uint {w})"
    | .sint w => s!"(sint {w})"
    | .array e n => s!"(array {form parts b e} {n})"
    | .tuple ⟨ts⟩ => Print.node "tuple" (ts.map (form parts b))
    | .struct .. =>
      Print.node "record" (((parts t).getD #[]).toList.map fun (x, u) =>
        s!"({Print.quote x} {form parts b u})")
    | .enum .. =>
      let ps := (parts t).getD #[]
      s!"(enum {enumWidth ps 0} {enumWidth ps 1})"
    | _ => "(tuple)"

/-!
A schema type of the Lean schema (contracts spec, section 4.2): the shape of
`Silicon.Contract.Ty`. A record is the tuple of its field types. This module does not import the
library, so it keeps its own copy of the shape. The text of the actual module and the `Expr` of the
checker both come from this value.
-/
inductive LeanTy where
  | bool
  | uint (width : Nat)
  | sint (width : Nat)
  | array (elem : LeanTy) (length : Nat)
  | tuple (elems : List LeanTy)
  | enum (tag payload : Nat)
  deriving Inhabited

/-! A port of the Lean schema: its type, and the index of its domain or `none` for `comb`. -/
structure LeanPort where
  ty : LeanTy
  domain : Option Nat

/-! The Lean schema of a top: the shape of `Silicon.Contract.Schema`. -/
structure LeanSchema where
  domains : Nat
  events : Nat
  inputs : List LeanPort
  outputs : List LeanPort

/-! The schema type of the type `t` in the Lean schema. The bound `b` is the depth of `t`. -/
def leanTy (parts : Parts) : Nat → Ty → LeanTy
  | 0, _ => .tuple []
  | b + 1, t => match t with
    | .bool => .bool
    | .uint w => .uint w
    | .sint w => .sint w
    | .array e n => .array (leanTy parts b e) n
    | .tuple ⟨ts⟩ => .tuple (ts.map (leanTy parts b))
    | .struct .. => .tuple (((parts t).getD #[]).toList.map fun (_, u) => leanTy parts b u)
    | .enum .. =>
      let ps := (parts t).getD #[]
      .enum (enumWidth ps 0) (enumWidth ps 1)
    | _ => .tuple []

/-! The Lean term of a schema type, as a term of `Silicon.Contract.Ty` (contracts spec, 5.1). -/
def LeanTy.text : LeanTy → String
  | .bool => ".bool"
  | .uint w => s!"(.uint {w})"
  | .sint w => s!"(.sint {w})"
  | .array e n => s!"(.array {e.text} {n})"
  | .tuple ts => "(.tuple [" ++ ", ".intercalate (ts.map LeanTy.text) ++ "])"
  | .enum w p => s!"(.enum {w} {p})"

/-! The declared ports `ps` of the top in layout order. -/
def ports (ps : Array Elab.PortDecl) : Layout.Ports Elab.PortDecl :=
  let o := Layout.order (ps.map fun q => (q, ()))
  ⟨o.inputs.map (·.1), o.outputs.map (·.1)⟩

/-!
A field of the schema text: its name alone, for example `(input)`, or its name and its entries.
Each entry stands on its own line with an indent of 4 spaces.
-/
def group (name : String) : List String → String
  | [] => s!"  ({name})"
  | es => s!"  ({name}" ++ String.join (es.map ("\n    " ++ ·)) ++ ")"

/-!
The text of the binding schema of the top of `d` (contracts spec, section 4.1), with its final
LF. The result is `none` when the top is not a done instantiation.
-/
def text (d : Elab.Design) : Option String := do
  let top ← d.insts[d.top]?
  let o := ports top.body.ports
  let dom := top.body.domains
  -- Each port has the place of its declared domain (contracts spec, section 11).
  let place (q : Elab.PortDecl) : String := match q.domain.bind fun j => dom[j]? with
    | some x => s!"(in {Print.quote x})"
    | none => "(comb)"
  let port (q : Elab.PortDecl) : String :=
    s!"(port {Print.quote (Layout.portEntry q)} {form d.parts q.ty.depth q.ty} {place q})"
  let resets := dom.map fun x => s!"(reset {Print.quote x})"
  -- A top with two or more domains has one event for each domain (F76).
  let events := if dom.length ≥ 2 then dom.map Print.quote else []
  let lines := [
    "(schema 1",
    s!"  (top {Print.quote (encode top.iface.name)})",
    "  " ++ Print.node "domains" (dom.map Print.quote),
    "  " ++ Print.node "events" events,
    "  (timing before-edge)",
    group "input" (resets ++ o.inputs.map port),
    group "output" (o.outputs.map port)]
  return "\n".intercalate lines ++ ")\n"

/-! A list of the actual module at the indent `k` (contracts spec, section 5.1). -/
def leanList (k : Nat) : List String → String
  | [] => "[]"
  | es => "[" ++ ",".intercalate (es.map fun e => "\n" ++ "".pushn ' ' k ++ e) ++ "]"

/-!
The port `q` of the Lean schema of `d`, in a top with the domains `dom`. Its place is the index of
its declared domain, or `none` in a top without a domain (contracts spec, section 11).
-/
def leanPort (d : Elab.Design) (dom : List String) (q : Elab.PortDecl) : LeanPort :=
  ⟨leanTy d.parts q.ty.depth q.ty, if dom.isEmpty then none else some (q.domain.getD 0)⟩

/-! The Lean schema of the top of `d`, or `none` when the top is not a done instantiation. -/
def leanSchema (d : Elab.Design) : Option LeanSchema := do
  let top ← d.insts[d.top]?
  let o := ports top.body.ports
  let dom := top.body.domains
  -- A top with two or more domains has one event for each domain (F76).
  let events := if 2 ≤ dom.length then dom.length else 0
  return ⟨dom.length, events, o.inputs.map (leanPort d dom), o.outputs.map (leanPort d dom)⟩

/-! The Lean term of a port of the Lean schema. -/
def LeanPort.text (p : LeanPort) : String :=
  let place := match p.domain with
    | some i => s!"(.domain {i})"
    | none => ".comb"
  s!"⟨{p.ty.text}, {place}⟩"

/-!
The Lean schema of the top of `d` as a term of `Silicon.Contract.Schema`, on the line after
`def schema ... :=` (contracts spec, section 5.1). It has no final LF.
-/
def lean (d : Elab.Design) : Option String := do
  let s ← leanSchema d
  return s!"  ⟨{s.domains}, {s.events}, {leanList 4 (s.inputs.map LeanPort.text)}, " ++
    s!"{leanList 4 (s.outputs.map LeanPort.text)}⟩"

end Silicon.Source.Schema
