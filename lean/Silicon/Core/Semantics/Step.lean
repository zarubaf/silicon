-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Semantics.Component
import Silicon.Core.Semantics.Hierarchy

/-!
A cycle uses the unique equation solution for the selected module in its design.
Each child component comes from its module equations or the supplied extern environment.
-/
namespace Silicon.Core.Semantics

def designChildren (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies) : Children m :=
  assembleChildren d.design d.wellFormed env
    (fun module member children => localComponent d module member children) m hm

theorem designChildren_inst_module (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies)
    (index : Nat) (pos : Pos) (inst child : String)
    (inputs : List ((p : {p : Port // p ∈ m.interfaces child}) × Typed.Expr m.ctx p.val.ty))
    (member : Typed.Equation.inst index pos inst child inputs ∈ m.body)
    (c : Typed.Module) (found : d.design.bodies.find? (·.name == child) = some c) :
    designChildren d env m hm ⟨.inst index pos inst child inputs, member⟩ =
      moduleChild d.design d.wellFormed m c hm (List.mem_of_find?_eq_some found) child
        (by simpa using List.find?_some found)
        (localComponent d c (List.mem_of_find?_eq_some found)
          (designChildren d env c (List.mem_of_find?_eq_some found))) :=
  assembleChildren_inst_module d.design d.wellFormed env _ m hm
    index pos inst child inputs member c found

theorem designChildren_inst_extern (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies)
    (index : Nat) (pos : Pos) (inst child : String)
    (inputs : List ((p : {p : Port // p ∈ m.interfaces child}) × Typed.Expr m.ctx p.val.ty))
    (member : Typed.Equation.inst index pos inst child inputs ∈ m.body)
    (absent : d.design.bodies.find? (·.name == child) = none)
    (e : Extern) (found : d.design.externs.find? (·.name == child) = some e)
    (he : Item.extern e ∈ d.design.erase.items) :
    designChildren d env m hm ⟨.inst index pos inst child inputs, member⟩ =
      externChild d.design d.wellFormed m hm e he child (by simpa using List.find?_some found)
        (env e (List.mem_of_find?_eq_some found)) :=
  assembleChildren_inst_extern d.design d.wellFormed env _ m hm
    index pos inst child inputs member absent e found he

abbrev State (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies) :=
  LocalState m (designChildren d env m hm)

@[simp] theorem State_inst_module (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies)
    (index : Nat) (pos : Pos) (inst child : String)
    (inputs : List ((p : {p : Port // p ∈ m.interfaces child}) × Typed.Expr m.ctx p.val.ty))
    (member : Typed.Equation.inst index pos inst child inputs ∈ m.body)
    (c : Typed.Module) (found : d.design.bodies.find? (·.name == child) = some c) :
    CellState m (.inst index pos inst child inputs)
      (designChildren d env m hm ⟨.inst index pos inst child inputs, member⟩) =
        State d env c (List.mem_of_find?_eq_some found) := by
  rw [designChildren_inst_module d env m hm index pos inst child inputs member c found]
  exact moduleChild_state _ _ _ _ _ _ _ _ _

@[simp] theorem State_inst_extern (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies)
    (index : Nat) (pos : Pos) (inst child : String)
    (inputs : List ((p : {p : Port // p ∈ m.interfaces child}) × Typed.Expr m.ctx p.val.ty))
    (member : Typed.Equation.inst index pos inst child inputs ∈ m.body)
    (absent : d.design.bodies.find? (·.name == child) = none)
    (e : Extern) (found : d.design.externs.find? (·.name == child) = some e)
    (he : Item.extern e ∈ d.design.erase.items) :
    CellState m (.inst index pos inst child inputs)
      (designChildren d env m hm ⟨.inst index pos inst child inputs, member⟩) =
        (env e (List.mem_of_find?_eq_some found)).State := by
  rw [designChildren_inst_extern d env m hm index pos inst child inputs member absent e found he]
  exact externChild_state _ _ _ _ _ _ _ _ _

def solution (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies) (state : State d env m hm)
    (input : Input m) : Valuation m.ctx :=
  localSolution d m hm (designChildren d env m hm) state input

def IsSolution (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies) (state : State d env m hm)
    (input : Input m) (values : Valuation m.ctx) : Prop :=
  IsLocalSolution d m hm (designChildren d env m hm) state input values

/-! Outputs and updates share one valuation of the current cycle. Only the update reads the
event, so the outputs do not depend on it. -/
def localStepWithValues (d : CertifiedDesign) (m : Typed.Module)
    (hm : m ∈ d.design.bodies) (children : Children m) (state : LocalState m children)
    (values : Valuation m.ctx) (event : Event) : LocalState m children × Output m :=
  let memories := stateMemories m children state
  (nextLocalState m children state values memories (connectionValues d m hm values memories)
      event,
    outputValues d m hm values)

def stepWithValues (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies) (state : State d env m hm)
    (values : Valuation m.ctx) (event : Event) : State d env m hm × Output m :=
  localStepWithValues d m hm (designChildren d env m hm) state values event

def step (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies) (state : State d env m hm)
    (input : Input m) (event : Event) : State d env m hm × Output m :=
  stepWithValues d env m hm state (solution d env m hm state input) event

/-! The step with the full event. The lowering proofs use it until the MLIR model reads the
edge bit of each clock (core spec section 12, phase 3). -/
def stepAll (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies) (state : State d env m hm)
    (input : Input m) : State d env m hm × Output m :=
  step d env m hm state input Event.full

theorem instance_child_exists (d : CertifiedDesign) (noExterns : d.design.externs = [])
    (m : Typed.Module) (hm : m ∈ d.design.bodies)
    (index : Nat) (pos : Pos) (name child : String)
    (inputs : List ((p : {p : Port // p ∈ m.interfaces child}) × Typed.Expr m.ctx p.val.ty))
    (member : Typed.Equation.inst index pos name child inputs ∈ m.body) :
    ∃ c, d.design.bodies.find? (·.name == child) = some c := by
  cases found : d.design.bodies.find? (·.name == child) with
  | some c => exact ⟨c, rfl⟩
  | none =>
    have stmt := instance_member m index pos name child inputs member
    have resolved := (d.wellFormed.2.1.2 m.erase (module_mem d.design m hm) _ stmt).1
    obtain ⟨item, hi, _⟩ := resolved
    have existsItem : ∃ i ∈ d.design.erase.items, Item.name i = child :=
      ⟨item, List.mem_of_find?_eq_some hi, by
        simpa [Rules.findItem] using List.find?_some hi⟩
    obtain ⟨e, he, _⟩ := external_exists d.design child existsItem found
    simp [noExterns] at he

private theorem Component.next_heq_of_eq {ports : List Port} {deps : Deps}
    (a b : Component ports deps) (models : a = b) (state : a.State) (state' : b.State)
    (states : HEq state state') (input : PortValues ports .input) (event : Event) :
    HEq (a.next state input event) (b.next state' input event) := by
  cases models
  cases states
  rfl

/-! The next state of a module child is the next state of the step of the child module. -/
theorem designChildren_next_heq (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies)
    (i : Nat) (p : Pos) (name child : String)
    (inputs : List ((p : {p : Port // p ∈ m.interfaces child}) × Typed.Expr m.ctx p.val.ty))
    (member : .inst i p name child inputs ∈ m.body) (c : Typed.Module)
    (found : d.design.bodies.find? (·.name == child) = some c)
    (state : CellState m (.inst i p name child inputs)
      (designChildren d env m hm ⟨.inst i p name child inputs, member⟩))
    (childState : State d env c (List.mem_of_find?_eq_some found))
    (states : HEq state childState)
    (input : PortValues (m.interfaces child) .input) (childInput : Input c)
    (sameInput : HEq input childInput) (event : Event) :
    HEq ((designChildren d env m hm ⟨.inst i p name child inputs, member⟩).next
      state input event)
      (step d env c (List.mem_of_find?_eq_some found) childState childInput event).1 := by
  let eq := designChildren_inst_module d env m hm i p name child inputs member c found
  let model := localComponent d c (List.mem_of_find?_eq_some found)
    (designChildren d env c (List.mem_of_find?_eq_some found))
  let transported := moduleChild d.design d.wellFormed m c hm
    (List.mem_of_find?_eq_some found) child (by simpa using List.find?_some found) model
  let intermediate : transported.State := cast (congrArg Component.State eq) state
  have middle : HEq intermediate childState := (cast_heq _ _).trans states
  exact (Component.next_heq_of_eq _ _ eq _ intermediate (cast_heq _ _).symm input event).trans
    (moduleChild_next d.design d.wellFormed m c hm (List.mem_of_find?_eq_some found) child
      (by simpa using List.find?_some found) model intermediate childState input childInput
      middle sameInput event)

theorem solution_unique (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies) (state : State d env m hm)
    (input : Input m) :
    ∃ values, IsSolution d env m hm state input values ∧
      ∀ other, IsSolution d env m hm state input other → other = values :=
  local_solution_unique d m hm (designChildren d env m hm) state input

/-! The design dependency table bounds which current inputs can affect each output. -/
theorem deps_sound (d : CertifiedDesign) (env : Env d.design)
    (m : Typed.Module) (hm : m ∈ d.design.bodies) (state : State d env m hm)
    (a b : Input m) (event : Event) (output : PortRef m.ports .output)
    (agree : ∀ input : PortRef m.ports .input,
      input.val.name ∈ (((Typed.designDeps d.design.erase d.design.erase.depsFuel
        m.name).getD []).lookup output.val.name).getD [] →
        a input = b input) :
    (step d env m hm state a event).2 output = (step d env m hm state b event).2 output := by
  apply (localComponent d m hm (designChildren d env m hm)).out_respects state a b output
  rw [d.design.dependencies d.wellFormed m hm] at agree
  exact agree

/-!
For a design without externs, the empty event is a hold step (core spec section 5.2). Each
register and each memory keeps its value, and each child takes the empty event. An extern can
change its state without an edge, so the theorem excludes externs.
-/
theorem step_hold (d : CertifiedDesign) (env : Env d.design)
    (noExterns : d.design.externs = []) (m : Typed.Module) (hm : m ∈ d.design.bodies)
    (state : State d env m hm) (input : Input m) :
    (step d env m hm state input Event.empty).1 = state := by
  funext e
  obtain ⟨equation, member⟩ := e
  cases equation with
  | let_ | assign | reg | mem => rfl
  | inst i p name child inputs =>
    change (designChildren d env m hm ⟨.inst i p name child inputs, member⟩).next
      (state ⟨.inst i p name child inputs, member⟩) _
      (childEvent (Typed.clockConnections inputs) Event.empty) = _
    rw [childEvent_empty]
    obtain ⟨c, found⟩ := instance_child_exists d noExterns m hm i p name child inputs member
    have hc := List.mem_of_find?_eq_some found
    have hold (model : ChildModel m (.inst i p name child inputs))
        (equal : model = moduleChild d.design d.wellFormed m c hm hc child
          (by simpa using List.find?_some found)
          (localComponent d c hc (designChildren d env c hc))) :
        ∀ s input, model.next s input Event.empty = s := by
      subst model
      exact moduleChild_hold d.design d.wellFormed m c hm hc child _ _ Event.empty
        (fun s input => step_hold d env noExterns c hc s input)
    exact hold _ (designChildren_inst_module d env m hm i p name child inputs member c found)
      _ _
termination_by moduleLevel d.design.erase d.wellFormed m.name
decreasing_by
  have childMem : child ∈ Typed.childNames m.erase :=
    List.mem_filterMap.mpr ⟨_, instance_member m i p name child inputs member, rfl⟩
  have named : c.name = child := by simpa using List.find?_some found
  simpa only [named, Typed.Module.erase] using
    moduleLevel_lower d.design.erase d.wellFormed m.erase (module_mem d.design m hm) child
      childMem

end Silicon.Core.Semantics
