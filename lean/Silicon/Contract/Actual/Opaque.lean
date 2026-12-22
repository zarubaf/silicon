-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract.Actual.Kernel

/-!
Opaque single-module support over `Silicon.Contract.Actual`. A module design keeps child modules as
`extern` items with no child RTL. `checkOpaqueK` checks well-formedness without `noExtern` or a
binding schema. `constChildren` supplies free child output functions for kernel reduction.

This module is outside the import closure of `silicon-check`.
-/
namespace Silicon.Contract.Actual

open Silicon.Core Silicon.Core.Semantics Silicon.Core.Kernel

/-- Checks that `d` contains a module whose name equals `d.top`. -/
def hasTopModule (d : Core.Design) : Bool :=
  d.items.any fun
    | .module m => m.name == d.top
    | .extern _ => false

/-- Checks that `d` has a top module and that `Core.check` accepts `d`. -/
def acceptsOpaque (d : Core.Design) : Bool :=
  hasTopModule d && match Core.check d with
    | .ok _ => true
    | .error _ => false

/-- Kernel-reducible check for `acceptsOpaque`. Omits `noExtern` and `fits`. -/
def checkOpaqueK (d : Core.Design) : Bool :=
  hasTopModule d && namesOk d && resolvedOk d && clocksOk d && connectionsOk d &&
    widthsOk d && (Core.Check.e005 d).isEmpty && (Core.Check.e006 d).isEmpty &&
    (Core.Check.e007 d).isEmpty && combinationalOk d && hierarchyOk d &&
    (Core.Check.e012 d).isEmpty && (Core.Check.e013 d).isEmpty

/-- Checks that a typed module contains no memory equations. -/
def noMemories (m : Core.Typed.Module) : Bool :=
  m.body.all fun
    | .mem .. => false
    | _ => true

/-- Checks that the top module of `d` contains no memory statements. -/
def designNoMemories (d : Core.Design) : Bool :=
  match d.items.find? (·.name == d.top) with
  | some (.module m) => m.body.all fun
    | .mem .. => false
    | _ => true
  | _ => false

/-- Non-recursive child family returning free bitvector values from `childOut`. -/
def constChildren (m : Core.Typed.Module)
    (childOut : String → String → (w : Nat) → BitVec w) : Children m
  | ⟨.inst _ _ instName _ _, _⟩ =>
    { State := Unit
      out := fun _ _ p => match p.val.ty with
        | .clock => ()
        | .bits w => childOut instName p.val.name w
      next := fun _ _ _ => ()
      out_respects := fun _ _ _ _ _ => rfl }
  | ⟨.let_ .., _⟩ | ⟨.reg .., _⟩ | ⟨.mem .., _⟩ | ⟨.assign .., _⟩ => PUnit.unit

/-- Drops child state cells and keeps local register and memory cells. -/
def stripChildrenState (m : Core.Typed.Module) (children : Children m)
    (childOut : String → String → (w : Nat) → BitVec w)
    (state : LocalState m children) : LocalState m (constChildren m childOut)
  | ⟨.reg i p n w c t r ni np nxt, h⟩ => state ⟨.reg i p n w c t r ni np nxt, h⟩
  | ⟨.mem i p n w d c t ws, h⟩ => state ⟨.mem i p n w d c t ws, h⟩
  | ⟨.inst .., _⟩ | ⟨.let_ .., _⟩ | ⟨.assign .., _⟩ => ()

noncomputable section

/-- Reads input port `name` of width `w` from `input`, or returns `0`. -/
def inVal (m : Core.Typed.Module) (input : Input m) (name : String) (w : Nat) : BitVec w :=
  match m.ports.attach.find? (fun p => p.val.dir == .input && p.val.name == name) with
  | some ⟨p, hp⟩ =>
    if h : p.dir = .input ∧ p.ty = .bits w then
      cast (congrArg TyValue h.2) (input ⟨p, hp, h.1⟩)
    else 0
  | none => 0

/-- Reads output port `name` of width `w` from `output`, or returns `0`. -/
def outVal (m : Core.Typed.Module) (output : Output m) (name : String) (w : Nat) : BitVec w :=
  match m.ports.attach.find? (fun p => p.val.dir == .output && p.val.name == name) with
  | some ⟨p, hp⟩ =>
    if h : p.dir = .output ∧ p.ty = .bits w then
      cast (congrArg TyValue h.2) (output ⟨p, hp, h.1⟩)
    else 0
  | none => 0

/-- Reads register `name` of width `w` from `state`, or returns `0`. -/
def regVal (m : Core.Typed.Module) (children : Children m) (state : LocalState m children)
    (name : String) (w : Nat) : BitVec w :=
  ((findReg m name).bind (regCell m children state w)).getD 0

/-- Reads value node `name` of width `w` from `sol`, or returns `0`. -/
def nodeVal (m : Core.Typed.Module) (sol : Valuation m.ctx) (name : String) (w : Nat) :
    BitVec w :=
  match h : m.ctx.lookup (.name name) with
  | some (.value (.bits w')) =>
    if hw : w' = w then hw ▸ sol (.name name) w' h else 0
  | _ => 0

/-- Reads the connection driving input `portName` of instance `instName` from `sol` and `mems`. -/
def connValOf (d : CertifiedDesign) (m : Core.Typed.Module) (hm : m ∈ d.design.bodies)
    (sol : Valuation m.ctx) (mems : Memories m.ctx)
    (instName portName : String) (w : Nat) : BitVec w :=
  let conns := connectionValues d m hm sol mems
  match findInst m instName with
  | some ⟨.inst i p n child inputs, member⟩ =>
    match (m.interfaces child).attach.find?
        (fun q => q.val.dir == .input && q.val.name == portName) with
    | some ⟨q, hq⟩ =>
      if h : q.dir = .input ∧ q.ty = .bits w then
        cast (congrArg TyValue h.2)
          (conns ⟨.inst i p n child inputs, member⟩ ⟨q, hq, h.1⟩)
      else 0
    | none => 0
  | _ => 0

/-- Reads the connection driving input `portName` of instance `instName`. -/
def connVal (d : CertifiedDesign) (m : Core.Typed.Module) (hm : m ∈ d.design.bodies)
    (children : Children m) (state : LocalState m children) (input : Input m)
    (instName portName : String) (w : Nat) : BitVec w :=
  connValOf d m hm (localSolution d m hm children state input) (stateMemories m children state)
    instName portName w

/-- Reads output `portName` of width `w` from child instance `instName`. -/
def instOutVal (d : CertifiedDesign) (m : Core.Typed.Module) (hm : m ∈ d.design.bodies)
    (children : Children m) (state : LocalState m children) (input : Input m)
    (instName portName : String) (w : Nat) : BitVec w :=
  let sol := localSolution d m hm children state input
  let mems := stateMemories m children state
  let conns := connectionValues d m hm sol mems
  match findInst m instName with
  | some ⟨.inst i p n child inputs, member⟩ =>
    let e : EquationRef m := ⟨.inst i p n child inputs, member⟩
    match (m.interfaces child).attach.find?
        (fun q => q.val.dir == .output && q.val.name == portName) with
    | some ⟨q, hq⟩ =>
      if h : q.dir = .output ∧ q.ty = .bits w then
        cast (congrArg TyValue h.2) ((children e).out (state e) (conns e) ⟨q, hq, h.1⟩)
      else 0
    | none => 0
  | _ => 0

end

end Silicon.Contract.Actual
