-- SPDX-License-Identifier: Apache-2.0
/-!
The library core of the contracts (contracts spec, sections 4.2, 6.1, and 7). A contract package
imports it, and so does the actual module. It imports no module of `Silicon.Source` and no
module of `Silicon.Core`, so a contract stays independent of the actual machine.

A Lean schema keeps only the shape of the binding schema. It has the number of domains and
events, and the type and the place of each port. It holds no name, so two tops with equal ports
have equal schemas. Each product of the schema is one flat product that ends in `Unit`, as a
tuple is.
-/
namespace Silicon.Contract

/-! A schema type. A record is the tuple of its field types. An enum has its two widths. -/
inductive Ty where
  | bool
  | uint (width : Nat)
  | sint (width : Nat)
  | array (elem : Ty) (length : Nat)
  | tuple (elems : List Ty)
  | enum (tag payload : Nat)

/-! The place of a port: the index of its domain, or `comb` for a combinational top. -/
inductive Place where
  | domain (index : Nat)
  | comb

/-! A port of the schema: its type and its place. -/
structure Port where
  ty : Ty
  place : Place

/-! The Lean schema of a top (contracts spec, section 4.2). -/
structure Schema where
  domains : Nat
  events : Nat
  inputs : List Port
  outputs : List Port

mutual
  /-- The Lean type of a schema type (contracts spec, section 4.2). -/
  def Ty.type : Ty → Type
    | .bool => Bool
    | .uint w | .sint w => BitVec w
    | .array t n => Vector t.type n
    | .tuple ts => Ty.product ts
    | .enum w p => BitVec w × BitVec p

  /-- The flat product of the Lean types of `ts`, which ends in `Unit`. -/
  def Ty.product : List Ty → Type
    | [] => Unit
    | t :: ts => t.type × Ty.product ts
end

/-! The list of `n` copies of `bool`: the resets of the domains, or the edges of the events. -/
def bools (n : Nat) : List Ty := List.replicate n .bool

/-!
The types of an input in schema order: one `Bool` for each reset, one `Bool` for each event, then
the type of each input port.
-/
def Schema.inputTypes (σ : Schema) : List Ty :=
  bools σ.domains ++ (bools σ.events ++ σ.inputs.map (·.ty))

/-! One input of a step of a machine with the schema `σ`. -/
abbrev Schema.Input (σ : Schema) : Type := Ty.product σ.inputTypes

/-! One output of a step: the value of each output port in schema order. -/
abbrev Schema.Output (σ : Schema) : Type := Ty.product (σ.outputs.map (·.ty))

/-!
The first `n` values of a product that starts with `n` copies of `Bool` are all `true`, and the
rest of the product meets `k`.
-/
def allTrue : (n : Nat) → (rest : List Ty) → (Ty.product rest → Prop) →
    Ty.product (bools n ++ rest) → Prop
  | 0, _, k, i => k i
  | n + 1, rest, k, i => i.1 = true ∧ allTrue n rest k i.2

/-!
The reset predicate (contracts spec, sections 4.2 and 11): each reset and each event of the input
`i` is `true`. A schema without a domain has no reset and no event, so its predicate is `True`.
-/
def Schema.Reset (σ : Schema) (i : σ.Input) : Prop :=
  allTrue σ.domains (bools σ.events ++ σ.inputs.map (·.ty))
    (allTrue σ.events (σ.inputs.map (·.ty)) fun _ => True) i

/-! The independent specification of a contract (contracts spec, section 6.1). -/
structure Spec (σ : Schema) where
  State : Type
  start : State
  next : State → σ.Input → State
  output : State → σ.Input → σ.Output
  allowed : State → σ.Input → Bool

/-! A machine with the schema `σ`: the actual machine has this type. -/
structure Machine (σ : Schema) where
  State : Type
  next : State → σ.Input → State
  output : State → σ.Input → σ.Output

/-! A cycle refinement of `A` to `S`: the obligations 2 to 5 of v0.1 section 7 (section 7). -/
structure Cycle {σ : Schema} (S : Spec σ) (A : Machine σ) where
  R : A.State → S.State → Prop
  preserve : ∀ a s i, R a s → S.allowed s i = true → R (A.next a i) (S.next s i)
  output : ∀ a s i, R a s → S.allowed s i = true → A.output a i = S.output s i
  reset_actual : ∀ a i, σ.Reset i → R (A.next a i) S.start
  reset_spec : ∀ s i, σ.Reset i → S.next s i = S.start

variable {σ : Schema}

/-! The outputs of a run of the machine `A` from a state on a list of inputs. -/
def Machine.run (A : Machine σ) : A.State → List σ.Input → List σ.Output
  | _, [] => []
  | a, i :: is => A.output a i :: A.run (A.next a i) is

/-! The outputs of a run of the specification `S` from a state on a list of inputs. -/
def Spec.run (S : Spec σ) : S.State → List σ.Input → List σ.Output
  | _, [] => []
  | s, i :: is => S.output s i :: S.run (S.next s i) is

/-! The run of `S` from a state allows each of its inputs. -/
def Spec.allows (S : Spec σ) : S.State → List σ.Input → Prop
  | _, [] => True
  | s, i :: is => S.allowed s i = true ∧ S.allows (S.next s i) is

end Silicon.Contract
