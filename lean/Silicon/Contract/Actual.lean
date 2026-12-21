-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract
import Silicon.Core.Semantics

/-!
The actual machine of a design (contracts spec, sections 5 and 11). The actual module of a top
imports this module alone. The machine is the core `step` of the top module of the checked design,
with the event of its input. Its input maps the resets and the leaves of the input ports, in the
port layout, to the core input ports other than the clocks. The `Bool` of the event `j` gives the
edge of the clock input at the place `j` among the clock inputs. A clock without an event has an
edge. Its output maps the core output ports back.

`accepts` holds when the design has no extern, `check` accepts it, and the schema fits the top
module (`fits`). The extern check repeats `C002` in the kernel, because each extern gets the
output 0 here.
The schema leaves and the core data ports then agree in count, order, and width. `checked` of an
actual module proves it, so no input or output of a certified machine falls back to 0. Each
definition is still total on each design and each schema. A core port without a schema leaf gets
0, and so does a schema leaf without a core port. A design without a top module gives a machine
with one state and the output 0. Each extern gets a model with one state and the output 0. A
design that reaches an extern has no actual module (`C002`), so that model never runs in a
certificate.

This module is outside the import closure of `silicon-check`.
-/
namespace Silicon.Contract.Actual

noncomputable section


/-! The top of a checked design: the certified design and its top module. -/
structure Top where
  design : Core.Semantics.CertifiedDesign
  module : Core.Typed.Module
  member : module ∈ design.design.bodies

/-! The top of the design `d`, when `check` accepts it and its top module exists. -/
def top (d : Core.Design) : Option Top :=
  match h : Core.check d with
  | .ok t =>
    match hm : t.bodies.find? (·.name == d.top) with
    | some m =>
      some ⟨Core.Semantics.CertifiedDesign.ofCheck d t h, m, List.mem_of_find?_eq_some hm⟩
    | none => none
  | .error _ => none

/-! The value of the core type `t` with the number `n`. A clock has no value. -/
def ofNat : (t : Core.Ty) → Nat → Core.Semantics.TyValue t
  | .clock, _ => ()
  | .bits w, n => BitVec.ofNat w n

/-! The number of a value of the core type `t`. A clock gives 0. -/
def toNat : (t : Core.Ty) → Core.Semantics.TyValue t → Nat
  | .clock, _ => 0
  | .bits _, v => v.toNat

/-! The model of each extern: one state, and the output 0. -/
def zeroEnv (d : Core.Typed.Design) : Core.Semantics.Env d := fun _ _ =>
  { State := Unit
    out := fun _ _ port => ofNat port.val.ty 0
    next := fun s _ _ => s
    out_respects := fun _ _ _ _ _ => rfl }

/-!
The core input of the ports `ports` from the numbers `ns`. Each input port other than a clock
takes the number at its place among these ports. A missing number gives 0.
-/
def coreInput (ports : List Core.Port) (ns : List Nat) :
    Core.Semantics.PortValues ports .input := fun port =>
  let data := ports.filter fun p => p.dir == .input && p.ty != .clock
  ofNat port.val.ty (ns.getD (data.idxOf port.val) 0)

/-! The numbers of the output ports other than a clock of `ports`, in port order. -/
def outputNats (ports : List Core.Port) (v : Core.Semantics.PortValues ports .output) :
    List Nat :=
  ports.attach.filterMap fun p =>
    if h : p.val.dir = .output ∧ p.val.ty ≠ .clock then
      some (toNat p.val.ty (v ⟨p.val, p.property, h.1⟩))
    else none

mutual
  /-- The widths of the leaves of a schema type, in packing order. A `Bool` has the width 1. -/
  def widths : Ty → List Nat
    | .bool => [1]
    | .uint w | .sint w => [w]
    | .array t n => (List.replicate n (widths t)).flatten
    | .tuple ts => widthsAll ts
    | .enum w p => w :: if p = 0 then [] else [p]

  def widthsAll : List Ty → List Nat
    | [] => []
    | t :: ts => widths t ++ widthsAll ts
end

/-! The widths of the data ports of the direction `dir` of the top module of `d`, in port order. -/
def coreWidths (d : Core.Design) (dir : Core.PortDir) : Option (List Nat) :=
  match d.items.find? (·.name == d.top) with
  | some (.module m) => some (m.ports.filterMap fun p =>
      match p.dir == dir, p.ty with
      | true, .bits w => some w
      | _, _ => none)
  | _ => none

/-! The number of clock inputs of the top module of `d`. -/
def coreClocks (d : Core.Design) : Option Nat :=
  match d.items.find? (·.name == d.top) with
  | some (.module m) => some (m.ports.filter fun p => p.dir == .input && p.ty == .clock).length
  | _ => none

/-!
The schema `σ` fits the design `d`. It has one event for each domain when it has two or more
domains, and no event else (contracts spec, section 11). The resets and the leaves of the input
ports have the widths of the data inputs of the top module, in order. The leaves of the output
ports have the widths of its outputs. The top module has one clock input for each domain. This
conjunct checks only the count of the clock inputs, not their names. Thus the event `j` drives the
clock input at the place `j`, by the port order of the lowering. The kernel reduces this check with
lists alone.
-/
def fits (d : Core.Design) (σ : Schema) : Bool :=
  σ.events == (if 2 ≤ σ.domains then σ.domains else 0) &&
    coreWidths d .input == some (List.replicate σ.domains 1 ++ widthsAll (σ.inputs.map (·.ty))) &&
    coreWidths d .output == some (widthsAll (σ.outputs.map (·.ty))) &&
    coreClocks d == some σ.domains

/-! The design `d` has no extern. -/
def noExtern (d : Core.Design) : Bool :=
  d.items.all fun
    | .module _ => true
    | .extern _ => false

/-!
The design has no extern, the schema fits the design, and the core checker accepts the design.
`checked` of an actual module proves it. The cheap list checks come first, so a design with
an extern or a schema that does not fit needs no `check`.
-/
def accepts (d : Core.Design) (σ : Schema) : Bool :=
  noExtern d && fits d σ && match Core.check d with
    | .ok _ => true
    | .error _ => false

mutual
  /-- The number of the leaves of a schema type. An empty enum payload has no leaf. -/
  def count : Ty → Nat
    | .bool | .uint _ | .sint _ => 1
    | .array t n => n * count t
    | .tuple ts => countAll ts
    | .enum _ p => if p = 0 then 1 else 2

  def countAll : List Ty → Nat
    | [] => 0
    | t :: ts => count t + countAll ts
end

mutual
  /-- The numbers of the leaves of the value `v` of the type `t`, in packing order. -/
  def nats : (t : Ty) → t.type → List Nat
    | .bool, b => [cond b 1 0]
    | .uint _, v => [v.toNat]
    | .sint _, v => [v.toNat]
    | .array t _, v => (v.toList.map fun x => nats t x).flatten
    | .tuple ts, v => natsAll ts v
    | .enum _ p, v => v.1.toNat :: if p = 0 then [] else [v.2.toNat]

  def natsAll : (ts : List Ty) → Ty.product ts → List Nat
    | [], _ => []
    | t :: ts, v => nats t v.1 ++ natsAll ts v.2
end

mutual
  /-- The value of the type `t` from the numbers of its leaves in packing order. -/
  def ofNats : (t : Ty) → List Nat → t.type
    | .bool, ns => ns.headD 0 != 0
    | .uint w, ns => BitVec.ofNat w (ns.headD 0)
    | .sint w, ns => BitVec.ofNat w (ns.headD 0)
    | .array t _, ns => Vector.ofFn fun i => ofNats t (ns.drop (i.val * count t))
    | .tuple ts, ns => ofNatsAll ts ns
    | .enum w p, ns => (BitVec.ofNat w (ns.headD 0), BitVec.ofNat p (ns.getD 1 0))

  def ofNatsAll : (ts : List Ty) → List Nat → Ty.product ts
    | [], _ => ()
    | t :: ts, ns => (ofNats t ns, ofNatsAll ts (ns.drop (count t)))
end

/-!
The core input of the top `t` from the input `i` of the schema `σ`. The `Bool` of each event
selects no core port, so it leaves the numbers.
-/
def Top.input (t : Top) (σ : Schema) (i : σ.Input) : Core.Semantics.Input t.module :=
  let ns := natsAll σ.inputTypes i
  coreInput t.module.ports (ns.take σ.domains ++ ns.drop (σ.domains + σ.events))

/-!
The core event of the input `i` of the schema `σ` for the clock inputs `ports` (contracts spec,
section 11). The clock at the place `j` among the clock inputs has an edge when the event `j` of
`i` is `true`. A clock without an event, and so each clock of a schema without an event, has an
edge.
-/
def inputEvent (ports : List Core.Port) (σ : Schema) (i : σ.Input) : Core.Semantics.Event :=
  let edges := ((natsAll σ.inputTypes i).drop σ.domains).take σ.events
  let clocks := (ports.filter fun p => p.dir == .input && p.ty == .clock).map (·.name)
  fun c => edges.getD (clocks.idxOf c) 1 != 0

/-! The core step of the top `t` with the event of the input `i`. -/
def Top.step (t : Top) (σ : Schema)
    (s : Core.Semantics.State t.design (zeroEnv t.design.design) t.module t.member)
    (i : σ.Input) :=
  Core.Semantics.step t.design (zeroEnv t.design.design) t.module t.member s (t.input σ i)
    (inputEvent t.module.ports σ i)

/-! The actual machine of the top `t` with the schema `σ`. -/
def Top.machine (t : Top) (σ : Schema) : Machine σ where
  State := Core.Semantics.State t.design (zeroEnv t.design.design) t.module t.member
  next s i := (t.step σ s i).1
  output s i := ofNatsAll _ (outputNats t.module.ports (t.step σ s i).2)

/-! The machine of an optional top. Without a top, it has one state and the output 0. -/
def machineOf (σ : Schema) : Option Top → Machine σ
  | some t => t.machine σ
  | none => ⟨Unit, fun s _ => s, fun _ _ => ofNatsAll _ []⟩

/-! The actual machine of the design `d` with the schema `σ` (contracts spec, section 5). -/
def machine (d : Core.Design) (σ : Schema) (_ : accepts d σ = true) : Machine σ :=
  machineOf σ (top d)

section Projections

variable (d : Core.Semantics.CertifiedDesign) (env : Core.Semantics.Env d.design)

/-! The equation of the register `name` of the module `m`. -/
def findReg (m : Core.Typed.Module) (name : String) : Option (Core.Semantics.EquationRef m) :=
  m.body.attach.find? fun e => match e.val with
    | .reg _ _ n .. => n == name
    | _ => false

/-! The equation of the memory `name` of the module `m`. -/
def findMem (m : Core.Typed.Module) (name : String) : Option (Core.Semantics.EquationRef m) :=
  m.body.attach.find? fun e => match e.val with
    | .mem _ _ n .. => n == name
    | _ => false

/-! The equation of the instance `name` of the module `m`. -/
def findInst (m : Core.Typed.Module) (name : String) : Option (Core.Semantics.EquationRef m) :=
  m.body.attach.find? fun e => match e.val with
    | .inst _ _ n .. => n == name
    | _ => false

/-! The value of the width `w` of the register equation `e` in the state `s`. -/
def regCell (m : Core.Typed.Module) (children : Core.Semantics.Children m)
    (s : Core.Semantics.LocalState m children) (w : Nat) :
    Core.Semantics.EquationRef m → Option (BitVec w)
  | ⟨.reg i p name width clock target reset ni np next, member⟩ =>
    let v : Core.Semantics.Value width :=
      s ⟨.reg i p name width clock target reset ni np next, member⟩
    if h : width = w then some (by subst h; exact v) else none
  | _ => none

/-! The words of the width `w` and the depth `n` of the memory equation `e` in the state `s`. -/
def memCell (m : Core.Typed.Module) (children : Core.Semantics.Children m)
    (s : Core.Semantics.LocalState m children) (w n : Nat) :
    Core.Semantics.EquationRef m → Option (Fin n → BitVec w)
  | ⟨.mem i p name width depth clock target writes, member⟩ =>
    let v : Fin depth → Core.Semantics.Value width :=
      s ⟨.mem i p name width depth clock target writes, member⟩
    if h : width = w ∧ depth = n then some (by obtain ⟨rfl, rfl⟩ := h; exact v) else none
  | _ => none

/-! The child module and the child state of the instance equation `e` in the state `s`. -/
def childCell (m : Core.Typed.Module) (hm : m ∈ d.design.bodies)
    (s : Core.Semantics.State d env m hm) :
    Core.Semantics.EquationRef m →
      Option ((c : Core.Typed.Module) ×' (hc : c ∈ d.design.bodies) ×'
        Core.Semantics.State d env c hc)
  | ⟨.inst i p name child inputs, member⟩ =>
    match found : d.design.bodies.find? (·.name == child) with
    | some c => some ⟨c, List.mem_of_find?_eq_some found,
        cast (Core.Semantics.State_inst_module d env m hm i p name child inputs member c found)
          (s ⟨.inst i p name child inputs, member⟩)⟩
    | none => none
  | _ => none

/-!
The cell of the instance at the path `path` in the state `s` of the module `m`. The path names the
instances from `m` down, and `cell` reads the cell in the module of the last instance.
-/
def walk (β : Type) (zero : β)
    (cell : (c : Core.Typed.Module) → (hc : c ∈ d.design.bodies) →
      Core.Semantics.State d env c hc → Option β) :
    List String → (m : Core.Typed.Module) → (hm : m ∈ d.design.bodies) →
      Core.Semantics.State d env m hm → β
  | [], m, hm, s => (cell m hm s).getD zero
  | u :: rest, m, hm, s =>
    match (findInst m u).bind (childCell d env m hm s) with
    | some ⟨c, hc, s'⟩ => walk β zero cell rest c hc s'
    | none => zero

end Projections

/-!
The register `x` of the width `w` of the instance of the module `mod` at the path `path` of the
state of a top, or 0. The instance must be an instance of `mod`.
-/
def regOf (σ : Schema) (mod : String) (path : List String) (x : String) (w : Nat) :
    (o : Option Top) → (machineOf σ o).State → BitVec w
  | some t, s =>
    walk t.design (zeroEnv t.design.design) (BitVec w) 0
      (fun c _ s => if c.name == mod then (findReg c x).bind (regCell c _ s w) else none)
      path t.module t.member s
  | none, _ => 0

/-! The memory `x` of the width `w` and the depth `n` of the instance of `mod` at `path`, or 0. -/
def memOf (σ : Schema) (mod : String) (path : List String) (x : String) (w n : Nat) :
    (o : Option Top) → (machineOf σ o).State → Fin n → BitVec w
  | some t, s =>
    walk t.design (zeroEnv t.design.design) (Fin n → BitVec w) (fun _ => 0)
      (fun c _ s => if c.name == mod then (findMem c x).bind (memCell c _ s w n) else none)
      path t.module t.member s
  | none, _ => fun _ => 0

/-!
The projection of the register `x` of the instance of the module `mod` at the instance path
`path` (contracts spec, section 5). The empty path is the top.
-/
def reg (d : Core.Design) (σ : Schema) (h : accepts d σ = true) (mod : String)
    (path : List String) (x : String) (w : Nat) : (machine d σ h).State → BitVec w :=
  regOf σ mod path x w (top d)

/-! The projection of the memory `x` of the instance of `mod` at `path` (contracts spec, 5). -/
def mem (d : Core.Design) (σ : Schema) (h : accepts d σ = true) (mod : String)
    (path : List String) (x : String) (w n : Nat) : (machine d σ h).State → Fin n → BitVec w :=
  memOf σ mod path x w n (top d)

end

end Silicon.Contract.Actual
