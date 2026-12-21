-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Schema
import Silicon.Source.Vectors

/-!
The statements of `schema_ports` and `schema_leaves` (section 10.3 of the front-end spec). The
binding schema (contracts spec, section 4) binds the ports of the top to a contract. A port or a
leaf that it loses, doubles, or moves is a hole in a certificate. `Source.Proof.Schema` proves
the two propositions of this module:

- `Ports`: the ports of the schema are the declared ports, each exactly once. The inputs are the
  input ports, and the outputs are the output ports.
- `Leaves`: the Lean schema and the port schema of the source vectors list the same ports in the
  same order (`Schema.ports`, the order of the port layout). The Lean schema has the port
  `leanPort d dom q` where the vectors have the entries `Vectors.entries d q` of the same port
  `q`. Thus a swap of two ports of one type contradicts it, as a lost or a doubled port does.
  The leaves of the schema type of each port are the types of its entries, in order. Thus a lost
  or a doubled leaf contradicts it. The inputs of the vectors start with one `Bool` reset for
  each domain. The Lean schema has one event for each domain of a top with two or more domains,
  and no event else. Thus its input (`Schema.inputTypes`) holds one `Bool` for each event after
  the resets (contracts spec, section 11). An event has no entry in the vectors, because its edge is
  the field `ev=` of a vector line.

A leaf of the Lean schema is a scalar schema type: `bool`, `uint W`, or `sint W`. An enum type
`enum W P` has the leaves `uint W` and `uint P`, or only `uint W` when `P` is 0 (section 5.1).

`Leaves` takes the hypothesis `Counted` for each declared port of the top. Each struct type and
each enum type of the port has a done entry. Its stored leaf count is the sum of the leaf counts
of its parts. An enum type is not at the bound 1. The evaluator stores these counts when an entry
completes (`Meta.struct` and `Meta.enum`). No proof yet shows that each type of a port comes from
such an entry. `Counted.check` is a `Bool` form of the hypothesis for tests. `Leaves` covers the
Lean schema, not the text of the schema.
-/
namespace Silicon.Source.Schema

open Names Eval Elab

/-! The schema type of a leaf of the port layout: a scalar type. -/
def leafTy : Ty → LeanTy
  | .bool => .bool
  | .uint w => .uint w
  | .sint w => .sint w
  | _ => .tuple []

/-! The leaves of a schema type, in order. -/
mutual
def LeanTy.leaves : LeanTy → List LeanTy
  | .bool => [.bool]
  | .uint w => [.uint w]
  | .sint w => [.sint w]
  | .array e n => (List.replicate n e.leaves).flatten
  | .tuple ts => LeanTy.leavesAll ts
  | .enum w p => .uint w :: if p = 0 then [] else [.uint p]

def LeanTy.leavesAll : List LeanTy → List LeanTy
  | [] => []
  | t :: ts => t.leaves ++ LeanTy.leavesAll ts
end

/-!
The hypothesis of `schema_leaves` for a type at the bound `b`. Each struct type and each enum type
has its parts. Its stored leaf count is the sum of the leaf counts of its parts. An enum type
has a bound of at least 2, so that its parts have a bound.
-/
def Counted (parts : Parts) : Nat → Ty → Prop
  | 0, _ => True
  | b + 1, t =>
    match t with
    | .array e _ => Counted parts b e
    | .tuple ts => ∀ u ∈ ts.toList, Counted parts b u
    | .struct .. =>
      ∃ ps, parts t = some ps ∧ t.info.leaves = (ps.toList.map (·.2.info.leaves)).sum ∧
        ∀ x ∈ ps.toList, Counted parts b x.2
    | .enum .. =>
      ∃ ps, parts t = some ps ∧ t.info.leaves = (ps.toList.map (·.2.info.leaves)).sum ∧ 0 < b
    | _ => True

/-! The `Bool` form of `Counted`. -/
def Counted.check (parts : Parts) : Nat → Ty → Bool
  | 0, _ => true
  | b + 1, t =>
    match t with
    | .array e _ => Counted.check parts b e
    | .tuple ts => ts.toList.all (Counted.check parts b)
    | .struct .. =>
      match parts t with
      | some ps => t.info.leaves == (ps.toList.map (·.2.info.leaves)).sum &&
          ps.toList.all fun x => Counted.check parts b x.2
      | none => false
    | .enum .. =>
      match parts t with
      | some ps => t.info.leaves == (ps.toList.map (·.2.info.leaves)).sum && decide (0 < b)
      | none => false
    | _ => true

/-! The proposition of `schema_ports`. -/
def Ports : Prop :=
  ∀ qs : Array PortDecl, ((ports qs).inputs ++ (ports qs).outputs).Perm qs.toList ∧
    (∀ q ∈ (ports qs).inputs, q.input = true) ∧ ∀ q ∈ (ports qs).outputs, q.input = false

/-!
The proposition of `schema_leaves`. The design `d` has the leaf fields and the parts of the table
`specs`, as each design of `Elab.observe` has (`observe_parts`). Its top is `top`, and each
declared port of the top meets `Counted`. Let the Lean schema of the top be `s`, and the port
schema of the source vectors be `v`.
-/
def Leaves : Prop :=
  ∀ (specs : Specs) (d : Design), d.fields = fieldsOf specs (leafFields specs) →
    d.parts = specs.parts → ∀ (top : Inst), d.insts[d.top]? = some top →
    (∀ q ∈ top.body.ports.toList, Counted d.parts q.ty.depth q.ty) →
    ∀ (s : LeanSchema) (v : Vectors.Schema), leanSchema d = some s → Vectors.schema d = some v →
      v.inputs = Vectors.resets top.body ++
          (ports top.body.ports).inputs.flatMap (fun q => (Vectors.entries d q).toList) ∧
        v.outputs = (ports top.body.ports).outputs.flatMap (fun q => (Vectors.entries d q).toList) ∧
        s = ⟨top.body.domains.length,
          if 2 ≤ top.body.domains.length then top.body.domains.length else 0,
          (ports top.body.ports).inputs.map (leanPort d top.body.domains),
          (ports top.body.ports).outputs.map (leanPort d top.body.domains)⟩ ∧
        (∀ e ∈ Vectors.resets top.body, e.ty = .bool) ∧
        ∀ q ∈ top.body.ports.toList, (Vectors.entries d q).toList.map (fun e => leafTy e.ty) =
          (leanPort d top.body.domains q).ty.leaves

end Silicon.Source.Schema
