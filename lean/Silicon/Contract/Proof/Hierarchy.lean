-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract.Proof.Opaque
import Silicon.Contract.Compositional

/-!
Hierarchical and extern opacity theorems over `Silicon.Core.Semantics`. Each module and each
extern carries a `PortContract` on its own port list. `OpaqueModuleObligations` proves one module
using only its local registers and the opaque contracts of its child instances, ordered by a
strict topological rank. `hierarchical_satisfies` lifts those local obligations and extern
contracts across the full module hierarchy to `Core.Semantics.step`.

This module is outside the import closure of `silicon-check`.
-/
namespace Silicon.Contract.Actual

open Silicon.Core Silicon.Core.Semantics

noncomputable section

/-- Reads input port `name` of width `w` from a port-value map, or returns `0`. -/
def portInVal (ports : List Core.Port) (inp : PortValues ports .input)
    (name : String) (w : Nat) : BitVec w :=
  match ports.attach.find? (fun p => p.val.dir == .input && p.val.name == name) with
  | some ⟨p, hp⟩ =>
    if h : p.dir = .input ∧ p.ty = .bits w then
      cast (congrArg TyValue h.2) (inp ⟨p, hp, h.1⟩)
    else 0
  | none => 0

/-- Reads output port `name` of width `w` from a port-value map, or returns `0`. -/
def portOutVal (ports : List Core.Port) (out : PortValues ports .output)
    (name : String) (w : Nat) : BitVec w :=
  match ports.attach.find? (fun p => p.val.dir == .output && p.val.name == name) with
  | some ⟨p, hp⟩ =>
    if h : p.dir = .output ∧ p.ty = .bits w then
      cast (congrArg TyValue h.2) (out ⟨p, hp, h.1⟩)
    else 0
  | none => 0

/-- Shows `portInVal` agrees with `inVal` on a module port list. -/
theorem portInVal_eq_inVal (m : Core.Typed.Module) (inp : Input m) (name : String) (w : Nat) :
    portInVal m.ports inp name w = inVal m inp name w := by
  unfold portInVal inVal
  cases m.ports.attach.find? (fun p => p.val.dir == .input && p.val.name == name) with
  | none => rfl
  | some p =>
    cases p with
    | mk pv ph => rfl

/-- Shows `portOutVal` agrees with `outVal` on a module port list. -/
theorem portOutVal_eq_outVal (m : Core.Typed.Module) (out : Output m) (name : String) (w : Nat) :
    portOutVal m.ports out name w = outVal m out name w := by
  unfold portOutVal outVal
  cases m.ports.attach.find? (fun p => p.val.dir == .output && p.val.name == name) with
  | none => rfl
  | some p =>
    cases p with
    | mk pv ph => rfl

end

/-- Assume-guarantee contract stated directly over a `Core.Port` list. -/
structure PortContract (ports : List Core.Port) where
  reset : PortValues ports .input → Event → Prop
  requires : PortValues ports .input → Prop
  ensures : PortValues ports .input → PortValues ports .output → Prop

/-- Transports a `PortContract` along a port-list equality. -/
def PortContract.transport {ports other : List Core.Port}
    (hp : ports = other) (C : PortContract ports) : PortContract other :=
  hp ▸ C

/-- Witness that a `Core.Semantics.Component` satisfies a `PortContract`. -/
structure ComponentSatisfies {ports : List Core.Port} {deps : Core.Deps}
    (comp : Component ports deps) (C : PortContract ports) where
  Inv : comp.State → Prop
  inv_reset : ∀ s inp ev, C.reset inp ev → Inv (comp.next s inp ev)
  inv_preserve : ∀ s inp ev, Inv s → C.requires inp → Inv (comp.next s inp ev)
  ensures_holds : ∀ s inp, Inv s → C.requires inp → C.ensures inp (comp.out s inp)

/-- Transports `ComponentSatisfies` along `transportComponent`. -/
def ComponentSatisfies.transport {ports other : List Core.Port} {deps otherDeps : Core.Deps}
    {comp : Component ports deps} {C : PortContract ports}
    (hp : ports = other) (hd : deps = otherDeps)
    (sat : ComponentSatisfies comp C) :
    ComponentSatisfies (transportComponent hp hd comp) (C.transport hp) := by
  cases hp
  cases hd
  exact sat

/-- Runs a component over a trace of `(input, event)` pairs and collects outputs. -/
def ComponentSatisfies.run {ports : List Core.Port} {deps : Core.Deps}
    (comp : Component ports deps) :
    comp.State → List (PortValues ports .input × Event) → List (PortValues ports .output)
  | _, [] => []
  | s, (inp, ev) :: rest =>
    comp.out s inp :: ComponentSatisfies.run comp (comp.next s inp ev) rest

/-- Final state after running a component over a trace of `(input, event)` pairs. -/
def ComponentSatisfies.runState {ports : List Core.Port} {deps : Core.Deps}
    (comp : Component ports deps) :
    comp.State → List (PortValues ports .input × Event) → comp.State
  | s, [] => s
  | s, (inp, ev) :: rest => ComponentSatisfies.runState comp (comp.next s inp ev) rest

/-- Preserves `Inv` along every trace whose inputs satisfy `C.requires`. -/
theorem ComponentSatisfies.inv_run {ports : List Core.Port} {deps : Core.Deps}
    {comp : Component ports deps} {C : PortContract ports}
    (sat : ComponentSatisfies comp C) (trace : List (PortValues ports .input × Event)) :
    ∀ s, sat.Inv s → (∀ step ∈ trace, C.requires step.1) →
      sat.Inv (ComponentSatisfies.runState comp s trace) := by
  induction trace with
  | nil =>
    intro _ hs _
    exact hs
  | cons hd tl ih =>
    intro s hs hreq
    exact ih (comp.next s hd.1 hd.2)
      (sat.inv_preserve s hd.1 hd.2 hs (hreq hd (List.Mem.head _)))
      (fun x hx => hreq x (List.Mem.tail _ hx))

/-- Checks that every `(input, output)` pair along a trace satisfies `C.ensures`. -/
theorem ComponentSatisfies.run_ensures {ports : List Core.Port} {deps : Core.Deps}
    {comp : Component ports deps} {C : PortContract ports}
    (sat : ComponentSatisfies comp C) (trace : List (PortValues ports .input × Event)) :
    ∀ s, sat.Inv s → (∀ step ∈ trace, C.requires step.1) →
      ∀ p ∈ (trace.map Prod.fst).zip (ComponentSatisfies.run comp s trace),
        C.ensures p.1 p.2 := by
  induction trace with
  | nil =>
    intro _ _ _ _ hp
    cases hp
  | cons hd tl ih =>
    intro s hs hreq p hp
    change p ∈ (hd.1, comp.out s hd.1) ::
      (tl.map Prod.fst).zip (ComponentSatisfies.run comp (comp.next s hd.1 hd.2) tl) at hp
    cases hp with
    | head =>
      exact sat.ensures_holds s hd.1 hs (hreq hd (List.Mem.head _))
    | tail _ htail =>
      exact ih (comp.next s hd.1 hd.2)
        (sat.inv_preserve s hd.1 hd.2 hs (hreq hd (List.Mem.head _)))
        (fun x hx => hreq x (List.Mem.tail _ hx)) p htail

/-- After a reset step satisfying `C.reset`, every trace step satisfies `C.ensures`. -/
theorem ComponentSatisfies.trace_ensures {ports : List Core.Port} {deps : Core.Deps}
    {comp : Component ports deps} {C : PortContract ports}
    (sat : ComponentSatisfies comp C) (s : comp.State)
    (r : PortValues ports .input) (evr : Event) (hr : C.reset r evr)
    (trace : List (PortValues ports .input × Event))
    (hreq : ∀ step ∈ trace, C.requires step.1) :
    ∀ p ∈ (trace.map Prod.fst).zip (ComponentSatisfies.run comp (comp.next s r evr) trace),
      C.ensures p.1 p.2 :=
  sat.run_ensures trace (comp.next s r evr) (sat.inv_reset s r evr hr) hreq

/-- Maps each instance equation of `m` to the `PortContract` on its child interface. -/
def ChildPortContract (m : Core.Typed.Module) : EquationRef m → Type
  | ⟨.inst _ _ _ child _, _⟩ => PortContract (m.interfaces child)
  | _ => PUnit

/-- Witnesses that every child instance of `m` satisfies its assigned `PortContract`. -/
def ChildrenSatisfy (m : Core.Typed.Module) (children : Children m)
    (C : (e : EquationRef m) → ChildPortContract m e) : Type :=
  (e : EquationRef m) → match e with
    | ⟨.inst i p inst child inputs, member⟩ =>
      ComponentSatisfies (children ⟨.inst i p inst child inputs, member⟩)
        (C ⟨.inst i p inst child inputs, member⟩)
    | _ => PUnit

/--
Opaque single-module obligations for `m`. The invariant reads only local registers via `regVal`.
Child obligations assume only child contracts with strictly smaller `instRank`.
-/
structure OpaqueModuleObligations (d : CertifiedDesign) (m : Core.Typed.Module)
    (hm : m ∈ d.design.bodies) (Cm : PortContract m.ports)
    (Cchild : (e : EquationRef m) → ChildPortContract m e) where
  LocalInv : (String → (w : Nat) → BitVec w) → Prop
  instRank : EquationRef m → Nat
  child_reset :
    ∀ (children : Children m) (s : LocalState m children) (inp : Input m) (ev : Event),
      Cm.reset inp ev →
      let sol := localSolution d m hm children s inp
      let mems := stateMemories m children s
      let conns := connectionValues d m hm sol mems
      ∀ (i : Nat) (p : Pos) (inst child : String)
        (inputs : List ((q : {q : Core.Port // q ∈ m.interfaces child}) ×
          Core.Typed.Expr m.ctx q.val.ty))
        (member : Core.Typed.Equation.inst i p inst child inputs ∈ m.body),
        let e : EquationRef m := ⟨.inst i p inst child inputs, member⟩
        (Cchild e).reset (conns e) (childEvent (Core.Typed.clockConnections inputs) ev)
  child_req_holds :
    ∀ (children : Children m) (s : LocalState m children) (inp : Input m),
      LocalInv (regVal m children s) →
      Cm.requires inp →
      let sol := localSolution d m hm children s inp
      let mems := stateMemories m children s
      let conns := connectionValues d m hm sol mems
      ∀ (i : Nat) (p : Pos) (inst child : String)
        (inputs : List ((q : {q : Core.Port // q ∈ m.interfaces child}) ×
          Core.Typed.Expr m.ctx q.val.ty))
        (member : Core.Typed.Equation.inst i p inst child inputs ∈ m.body),
        let e : EquationRef m := ⟨.inst i p inst child inputs, member⟩
        (∀ (i' : Nat) (p' : Pos) (inst' child' : String)
          (inputs' : List ((q : {q : Core.Port // q ∈ m.interfaces child'}) ×
            Core.Typed.Expr m.ctx q.val.ty))
          (member' : Core.Typed.Equation.inst i' p' inst' child' inputs' ∈ m.body),
          let e' : EquationRef m := ⟨.inst i' p' inst' child' inputs', member'⟩
          instRank e' < instRank e →
          (Cchild e').ensures (conns e') ((children e').out (s e') (conns e'))) →
        (Cchild e).requires (conns e)
  inv_reset :
    ∀ (children : Children m) (s : LocalState m children) (inp : Input m) (ev : Event),
      Cm.reset inp ev →
      let sol := localSolution d m hm children s inp
      let mems := stateMemories m children s
      let conns := connectionValues d m hm sol mems
      LocalInv (regVal m children (nextLocalState m children s sol mems conns ev))
  inv_preserve :
    ∀ (children : Children m) (s : LocalState m children) (inp : Input m) (ev : Event),
      LocalInv (regVal m children s) →
      Cm.requires inp →
      let sol := localSolution d m hm children s inp
      let mems := stateMemories m children s
      let conns := connectionValues d m hm sol mems
      (∀ (i : Nat) (p : Pos) (inst child : String)
        (inputs : List ((q : {q : Core.Port // q ∈ m.interfaces child}) ×
          Core.Typed.Expr m.ctx q.val.ty))
        (member : Core.Typed.Equation.inst i p inst child inputs ∈ m.body),
        let e : EquationRef m := ⟨.inst i p inst child inputs, member⟩
        (Cchild e).ensures (conns e) ((children e).out (s e) (conns e))) →
      LocalInv (regVal m children (nextLocalState m children s sol mems conns ev))
  ensures_holds :
    ∀ (children : Children m) (s : LocalState m children) (inp : Input m),
      LocalInv (regVal m children s) →
      Cm.requires inp →
      let sol := localSolution d m hm children s inp
      let mems := stateMemories m children s
      let conns := connectionValues d m hm sol mems
      (∀ (i : Nat) (p : Pos) (inst child : String)
        (inputs : List ((q : {q : Core.Port // q ∈ m.interfaces child}) ×
          Core.Typed.Expr m.ctx q.val.ty))
        (member : Core.Typed.Equation.inst i p inst child inputs ∈ m.body),
        let e : EquationRef m := ⟨.inst i p inst child inputs, member⟩
        (Cchild e).ensures (conns e) ((children e).out (s e) (conns e))) →
      Cm.ensures inp (outputValues d m hm sol)

/--
Composes opaque child satisfaction witnesses with local obligations for `m`. Strong induction on
`instRank` derives every child `requires` and `ensures` without exposing child state.
-/
def opaque_module_sound {d : CertifiedDesign} {m : Core.Typed.Module}
    {hm : m ∈ d.design.bodies} {Cm : PortContract m.ports}
    {Cchild : (e : EquationRef m) → ChildPortContract m e}
    (children : Children m) (hChildren : ChildrenSatisfy m children Cchild)
    (obl : OpaqueModuleObligations d m hm Cm Cchild) :
    ComponentSatisfies (localComponent d m hm children) Cm :=
  let prodInv : LocalState m children → Prop := fun s =>
    obl.LocalInv (regVal m children s) ∧
      ∀ (e : EquationRef m), match e with
        | ⟨.inst i p inst child inputs, member⟩ =>
          (hChildren ⟨.inst i p inst child inputs, member⟩).Inv
            (s ⟨.inst i p inst child inputs, member⟩)
        | _ => True
  let allChildReq : ∀ (s : LocalState m children) (inp : Input m),
      prodInv s → Cm.requires inp →
      ∀ (i : Nat) (p : Pos) (inst child : String)
        (inputs : List ((q : {q : Core.Port // q ∈ m.interfaces child}) ×
          Core.Typed.Expr m.ctx q.val.ty))
        (member : Core.Typed.Equation.inst i p inst child inputs ∈ m.body),
        let e : EquationRef m := ⟨.inst i p inst child inputs, member⟩
        let sol := localSolution d m hm children s inp
        let mems := stateMemories m children s
        let conns := connectionValues d m hm sol mems
        (Cchild e).requires (conns e) := by
    intro s inp hinv hreq
    have hbyRank : ∀ (n : Nat) (i : Nat) (p : Pos) (inst child : String)
        (inputs : List ((q : {q : Core.Port // q ∈ m.interfaces child}) ×
          Core.Typed.Expr m.ctx q.val.ty))
        (member : Core.Typed.Equation.inst i p inst child inputs ∈ m.body),
        obl.instRank ⟨.inst i p inst child inputs, member⟩ = n →
        let e : EquationRef m := ⟨.inst i p inst child inputs, member⟩
        let sol := localSolution d m hm children s inp
        let mems := stateMemories m children s
        let conns := connectionValues d m hm sol mems
        (Cchild e).requires (conns e) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro i p inst child inputs member hr
        exact obl.child_req_holds children s inp hinv.1 hreq i p inst child inputs member
          (fun i' p' inst' child' inputs' member' hlt =>
            let e' : EquationRef m := ⟨.inst i' p' inst' child' inputs', member'⟩
            have hlt' : obl.instRank e' < n := hr ▸ hlt
            have hreq' := ih (obl.instRank e') hlt' i' p' inst' child' inputs' member' rfl
            (hChildren e').ensures_holds (s e') _ (hinv.2 e') hreq')
    intro i p inst child inputs member
    exact hbyRank _ i p inst child inputs member rfl
  let allChildEns : ∀ (s : LocalState m children) (inp : Input m),
      prodInv s → Cm.requires inp →
      ∀ (i : Nat) (p : Pos) (inst child : String)
        (inputs : List ((q : {q : Core.Port // q ∈ m.interfaces child}) ×
          Core.Typed.Expr m.ctx q.val.ty))
        (member : Core.Typed.Equation.inst i p inst child inputs ∈ m.body),
        let e : EquationRef m := ⟨.inst i p inst child inputs, member⟩
        let sol := localSolution d m hm children s inp
        let mems := stateMemories m children s
        let conns := connectionValues d m hm sol mems
        (Cchild e).ensures (conns e) ((children e).out (s e) (conns e)) := by
    intro s inp hinv hreq i p inst child inputs member
    let e : EquationRef m := ⟨.inst i p inst child inputs, member⟩
    exact (hChildren e).ensures_holds (s e) _ (hinv.2 e)
      (allChildReq s inp hinv hreq i p inst child inputs member)
  { Inv := prodInv
    inv_reset := fun s inp ev hr =>
      ⟨obl.inv_reset children s inp ev hr, fun e => by
        cases e with
        | mk eq member =>
          cases eq with
          | inst i p inst child inputs =>
            exact (hChildren ⟨.inst i p inst child inputs, member⟩).inv_reset _ _ _
              (obl.child_reset children s inp ev hr i p inst child inputs member)
          | let_ | assign | reg | mem => trivial⟩
    inv_preserve := fun s inp ev hinv hreq =>
      ⟨obl.inv_preserve children s inp ev hinv.1 hreq (allChildEns s inp hinv hreq), fun e => by
        cases e with
        | mk eq member =>
          cases eq with
          | inst i p inst child inputs =>
            exact (hChildren ⟨.inst i p inst child inputs, member⟩).inv_preserve _ _ _
              (hinv.2 ⟨.inst i p inst child inputs, member⟩)
              (allChildReq s inp hinv hreq i p inst child inputs member)
          | let_ | assign | reg | mem => trivial⟩
    ensures_holds := fun s inp hinv hreq =>
      obl.ensures_holds children s inp hinv.1 hreq (allChildEns s inp hinv hreq) }

/-- Assigns a `PortContract` to every module body and every extern in `d`. -/
structure DesignContracts (d : CertifiedDesign) where
  modContract : (m : Core.Typed.Module) → m ∈ d.design.bodies → PortContract m.ports
  extContract : (x : Core.Extern) → x ∈ d.design.externs → PortContract x.ports

private theorem module_ports_eq (d : Core.Typed.Design) (wf : WellFormed d.erase)
    (m c : Core.Typed.Module) (hm : m ∈ d.bodies) (hc : c ∈ d.bodies)
    (child : String) (name : c.name = child) :
    c.ports = m.interfaces child := by
  rw [(d.environments m hm).1, ← name]
  exact (portsOf_item d.erase wf.1.1.1 (.module c.erase) (d.environments c hc).2.2).symm

private theorem extern_ports_eq (d : Core.Typed.Design) (wf : WellFormed d.erase)
    (m : Core.Typed.Module) (hm : m ∈ d.bodies) (e : Core.Extern)
    (he : Item.extern e ∈ d.erase.items) (child : String) (name : e.name = child) :
    e.ports = m.interfaces child := by
  rw [(d.environments m hm).1, ← name]
  exact (portsOf_item d.erase wf.1.1.1 (.extern e) he).symm

/-- Transports the contract of each child instance of `m` to `m.interfaces child`. -/
def childContractFor (d : CertifiedDesign) (dc : DesignContracts d)
    (m : Core.Typed.Module) (hm : m ∈ d.design.bodies) :
    (e : EquationRef m) → ChildPortContract m e
  | ⟨.inst index pos inst child inputs, member⟩ => by
    have stmt := instance_member m index pos inst child inputs member
    have resolved := (d.wellFormed.2.1.2 m.erase (module_mem d.design m hm) _ stmt).1
    have existsItem : ∃ item ∈ d.design.erase.items, Item.name item = child := by
      obtain ⟨item, found, _⟩ := resolved
      exact ⟨item, List.mem_of_find?_eq_some found, by
        simpa [Rules.findItem] using List.find?_some found⟩
    exact match found : d.design.bodies.find? (·.name == child) with
    | some c =>
      let hc := List.mem_of_find?_eq_some found
      let name : c.name = child := by simpa using List.find?_some found
      (dc.modContract c hc).transport (module_ports_eq d.design d.wellFormed m c hm hc child name)
    | none =>
      let existsExtern := external_exists d.design child existsItem found
      let x := (d.design.externs.find? (·.name == child)).get (by
        obtain ⟨x, hx, _⟩ := existsExtern; simp [hx])
      have selected : d.design.externs.find? (·.name == child) = some x := (Option.some_get _).symm
      have hx_erase : Item.extern x ∈ d.design.erase.items := by
        obtain ⟨other, selectedOther, mem⟩ := existsExtern
        rw [selected] at selectedOther
        exact Option.some.inj selectedOther ▸ mem
      let name : x.name = child := by simpa using List.find?_some selected
      (dc.extContract x (List.mem_of_find?_eq_some selected)).transport
        (extern_ports_eq d.design d.wellFormed m hm x hx_erase child name)
  | ⟨.let_ .., _⟩ | ⟨.assign .., _⟩ | ⟨.reg .., _⟩ | ⟨.mem .., _⟩ => PUnit.unit

private theorem childContractFor_module (d : CertifiedDesign) (dc : DesignContracts d)
    (m : Core.Typed.Module) (hm : m ∈ d.design.bodies)
    (index : Nat) (pos : Pos) (inst child : String)
    (inputs : List ((q : {q : Core.Port // q ∈ m.interfaces child}) ×
      Core.Typed.Expr m.ctx q.val.ty))
    (member : Core.Typed.Equation.inst index pos inst child inputs ∈ m.body)
    (c : Core.Typed.Module) (found : d.design.bodies.find? (·.name == child) = some c) :
    childContractFor d dc m hm ⟨.inst index pos inst child inputs, member⟩ =
      (dc.modContract c (List.mem_of_find?_eq_some found)).transport
        (module_ports_eq d.design d.wellFormed m c hm (List.mem_of_find?_eq_some found) child
          (by simpa using List.find?_some found)) := by
  simp only [childContractFor]
  split
  · rename_i c' hc'
    rw [found] at hc'
    cases Option.some.inj hc'
    rfl
  · rename_i hnone
    rw [found] at hnone
    cases hnone

private theorem childContractFor_extern (d : CertifiedDesign) (dc : DesignContracts d)
    (m : Core.Typed.Module) (hm : m ∈ d.design.bodies)
    (index : Nat) (pos : Pos) (inst child : String)
    (inputs : List ((q : {q : Core.Port // q ∈ m.interfaces child}) ×
      Core.Typed.Expr m.ctx q.val.ty))
    (member : Core.Typed.Equation.inst index pos inst child inputs ∈ m.body)
    (absent : d.design.bodies.find? (·.name == child) = none)
    (x : Core.Extern) (found : d.design.externs.find? (·.name == child) = some x)
    (hx : Item.extern x ∈ d.design.erase.items) :
    childContractFor d dc m hm ⟨.inst index pos inst child inputs, member⟩ =
      (dc.extContract x (List.mem_of_find?_eq_some found)).transport
        (extern_ports_eq d.design d.wellFormed m hm x hx child
          (by simpa using List.find?_some found)) := by
  simp only [childContractFor]
  split
  · rename_i c' hc'
    rw [absent] at hc'
    cases hc'
  · rename_i hnone
    let hget : ∀ (o : Option Core.Extern) (ho : o.isSome = true) (y : Core.Extern)
        (heq : o = some y) (hmem : o.get ho ∈ d.design.externs) (hy : y ∈ d.design.externs)
        (p1 : (o.get ho).ports = m.interfaces child) (p2 : y.ports = m.interfaces child),
        (dc.extContract (o.get ho) hmem).transport p1 = (dc.extContract y hy).transport p2 := by
      rintro _ _ y rfl hmem hy p1 p2
      rfl
    exact hget (d.design.externs.find? (·.name == child)) _ x found _ _ _ _

private def ComponentSatisfies.castEq {ports : List Core.Port} {deps : Core.Deps}
    {a b : Component ports deps} {Ca Cb : PortContract ports}
    (hcomp : a = b) (hC : Ca = Cb) (sat : ComponentSatisfies a Ca) :
    ComponentSatisfies b Cb := by
  subst hcomp
  subst hC
  exact sat

/--
Proves hierarchical and extern opacity over `Core.Semantics`. Given extern contract witnesses and
local opaque obligations for every module, every module satisfies its `PortContract`.
-/
def hierarchical_satisfies (d : CertifiedDesign) (env : Env d.design) (dc : DesignContracts d)
    (hExt : ∀ x hx, ComponentSatisfies (env x hx) (dc.extContract x hx))
    (hMod : ∀ m hm, OpaqueModuleObligations d m hm (dc.modContract m hm)
      (childContractFor d dc m hm))
    (m : Core.Typed.Module) (hm : m ∈ d.design.bodies) :
    ComponentSatisfies (localComponent d m hm (designChildren d env m hm)) (dc.modContract m hm) :=
  let hChildren : ChildrenSatisfy m (designChildren d env m hm) (childContractFor d dc m hm) :=
    fun e => match e with
      | ⟨.inst index pos inst child inputs, member⟩ => by
        have stmt := instance_member m index pos inst child inputs member
        have resolved := (d.wellFormed.2.1.2 m.erase (module_mem d.design m hm) _ stmt).1
        have existsItem : ∃ item ∈ d.design.erase.items, Item.name item = child := by
          obtain ⟨item, found, _⟩ := resolved
          exact ⟨item, List.mem_of_find?_eq_some found, by
            simpa [Rules.findItem] using List.find?_some found⟩
        exact match found : d.design.bodies.find? (·.name == child) with
        | some c =>
          let hc := List.mem_of_find?_eq_some found
          let childSat := hierarchical_satisfies d env dc hExt hMod c hc
          let lifted := childSat.transport
            (module_ports_eq d.design d.wellFormed m c hm hc child
              (by simpa using List.find?_some found))
            (by
              rw [(d.design.environments m hm).2.1,
                ← (by simpa using List.find?_some found : c.name = child)]
              change Deps.infer c.erase c.children =
                ((Core.Typed.designDeps d.design.erase d.design.erase.depsFuel c.name).getD [])
              rw [d.design.dependencies d.wellFormed c hc]
              rfl)
          lifted.castEq
            (designChildren_inst_module d env m hm index pos inst child inputs member c found).symm
            (childContractFor_module d dc m hm index pos inst child inputs member c found).symm
        | none =>
          let existsExtern := external_exists d.design child existsItem found
          let x := (d.design.externs.find? (·.name == child)).get (by
            obtain ⟨x, hx, _⟩ := existsExtern; simp [hx])
          have selected : d.design.externs.find? (·.name == child) = some x :=
            (Option.some_get _).symm
          have hx_erase : Item.extern x ∈ d.design.erase.items := by
            obtain ⟨other, selectedOther, mem⟩ := existsExtern
            rw [selected] at selectedOther
            exact Option.some.inj selectedOther ▸ mem
          let lifted := (hExt x (List.mem_of_find?_eq_some selected)).transport
            (extern_ports_eq d.design d.wellFormed m hm x hx_erase child
              (by simpa using List.find?_some selected))
            (by
              rw [(d.design.environments m hm).2.1,
                ← (by simpa using List.find?_some selected : x.name = child)]
              change Core.Typed.externDeps x =
                ((Core.Typed.designDeps d.design.erase d.design.erase.depsFuel x.name).getD [])
              rw [Core.Typed.designDeps_extern d.design.erase d.wellFormed.1.1.1 x hx_erase
                d.design.erase.items.length]
              rfl)
          lifted.castEq
            (designChildren_inst_extern d env m hm index pos inst child inputs member
              found x selected hx_erase).symm
            (childContractFor_extern d dc m hm index pos inst child inputs member
              found x selected hx_erase).symm
      | ⟨.let_ .., _⟩ | ⟨.assign .., _⟩ | ⟨.reg .., _⟩ | ⟨.mem .., _⟩ => PUnit.unit
  opaque_module_sound (designChildren d env m hm) hChildren (hMod m hm)
termination_by moduleLevel d.design.erase d.wellFormed m.name
decreasing_by
  have childMem : child ∈ Core.Typed.childNames m.erase :=
    List.mem_filterMap.mpr ⟨_, instance_member m index pos inst child inputs member, rfl⟩
  have named : c.name = child := by simpa using List.find?_some found
  simpa only [named, Core.Typed.Module.erase] using
    moduleLevel_lower d.design.erase d.wellFormed m.erase (module_mem d.design m hm) child childMem

/-- Runs `Core.Semantics.step` over a trace and returns the collected outputs. -/
def stepRun (d : CertifiedDesign) (env : Env d.design) (m : Core.Typed.Module)
    (hm : m ∈ d.design.bodies) :
    State d env m hm → List (Input m × Event) → List (Output m)
  | _, [] => []
  | s, (inp, ev) :: rest =>
    (Core.Semantics.step d env m hm s inp ev).2 ::
      stepRun d env m hm (Core.Semantics.step d env m hm s inp ev).1 rest

private theorem stepRun_eq_run (d : CertifiedDesign) (env : Env d.design) (m : Core.Typed.Module)
    (hm : m ∈ d.design.bodies) (s : State d env m hm) (trace : List (Input m × Event)) :
    stepRun d env m hm s trace =
      ComponentSatisfies.run (localComponent d m hm (designChildren d env m hm)) s trace := by
  induction trace generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    exact congrArg (List.cons _) (ih (Core.Semantics.step d env m hm s hd.1 hd.2).1)

/--
Trace soundness directly over `Core.Semantics.step`. After a reset step satisfying `reset`, every
output produced while inputs satisfy `requires` obeys `ensures`.
-/
theorem hierarchical_step_trace_ensures (d : CertifiedDesign) (env : Env d.design)
    (dc : DesignContracts d)
    (hExt : ∀ x hx, ComponentSatisfies (env x hx) (dc.extContract x hx))
    (hMod : ∀ m hm, OpaqueModuleObligations d m hm (dc.modContract m hm)
      (childContractFor d dc m hm))
    (m : Core.Typed.Module) (hm : m ∈ d.design.bodies)
    (s : State d env m hm) (r : Input m) (evr : Event)
    (hr : (dc.modContract m hm).reset r evr)
    (trace : List (Input m × Event))
    (hreq : ∀ st ∈ trace, (dc.modContract m hm).requires st.1) :
    ∀ p ∈ (trace.map Prod.fst).zip
        (stepRun d env m hm (Core.Semantics.step d env m hm s r evr).1 trace),
      (dc.modContract m hm).ensures p.1 p.2 := by
  rw [stepRun_eq_run]
  exact (hierarchical_satisfies d env dc hExt hMod m hm).trace_ensures s r evr hr trace hreq

private def componentSatisfies_to_machineOf {σ : Schema} (o : Option Top) (ho : o.isSome = true)
    (Cs : ModuleContract σ)
    (Cp : (t : Top) → o = some t → PortContract t.module.ports)
    (sat : ∀ t ht,
      ComponentSatisfies (localComponent t.design t.module t.member
        (designChildren t.design (zeroEnv t.design.design) t.module t.member)) (Cp t ht))
    (hReset : ∀ t ht r, σ.Reset r →
      (Cp t ht).reset (t.input σ r) (inputEvent t.module.ports σ r))
    (hReq : ∀ t ht i, Cs.requires i → (Cp t ht).requires (t.input σ i))
    (hEns : ∀ t ht i out,
      (Cp t ht).ensures (t.input σ i) out →
      Cs.ensures i (ofNatsAll _ (outputNats t.module.ports out))) :
    SatisfiesContract (machineOf σ o) Cs :=
  match o with
  | some t =>
    { Inv := (sat t rfl).Inv
      inv_reset := fun s r hr => (sat t rfl).inv_reset s _ _ (hReset t rfl r hr)
      inv_preserve := fun s i hinv hreq =>
        (sat t rfl).inv_preserve s _ _ hinv (hReq t rfl i hreq)
      ensures_holds := fun s i hinv hreq =>
        hEns t rfl i _ ((sat t rfl).ensures_holds s _ hinv (hReq t rfl i hreq)) }
  | none => by simp at ho

/-- Lifts a `ComponentSatisfies` proof for a schema-bound design to `Actual.machine`. -/
def componentSatisfies_to_actual {d : Core.Design} {σ : Schema} (h : accepts d σ = true)
    (Cs : ModuleContract σ)
    (Cp : (t : Top) → top d = some t → PortContract t.module.ports)
    (sat : ∀ t ht,
      ComponentSatisfies (localComponent t.design t.module t.member
        (designChildren t.design (zeroEnv t.design.design) t.module t.member)) (Cp t ht))
    (hReset : ∀ t ht r, σ.Reset r →
      (Cp t ht).reset (t.input σ r) (inputEvent t.module.ports σ r))
    (hReq : ∀ t ht i, Cs.requires i → (Cp t ht).requires (t.input σ i))
    (hEns : ∀ t ht i out,
      (Cp t ht).ensures (t.input σ i) out →
      Cs.ensures i (ofNatsAll _ (outputNats t.module.ports out))) :
    SatisfiesContract (Actual.machine d σ h) Cs :=
  componentSatisfies_to_machineOf (top d)
    (by obtain ⟨t, ht⟩ := accepts_top_isSome h; simp [ht])
    Cs Cp sat hReset hReq hEns

end Silicon.Contract.Actual
