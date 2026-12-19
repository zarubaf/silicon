-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Semantics.Interface

/-!
Each register, memory, and child instance has its own state cell.
Combinational equations carry no state.
-/
namespace Silicon.Core.Semantics

abbrev EquationRef (m : Typed.Module) := {equation // equation ∈ m.body}

def ChildModel (m : Typed.Module) : Typed.Equation m.ctx m.interfaces → Type 1
  | .inst _ _ _ child _ => Component (m.interfaces child) ((m.children child).getD [])
  | _ => PUnit

abbrev Children (m : Typed.Module) := (equation : EquationRef m) → ChildModel m equation.val

def CellState (m : Typed.Module) :
    (equation : Typed.Equation m.ctx m.interfaces) → ChildModel m equation → Type
  | .reg _ _ _ width .., _ => Value width
  | .mem _ _ _ width depth .., _ => Fin depth → Value width
  | .inst .., child => child.State
  | _, _ => Unit

abbrev LocalState (m : Typed.Module) (children : Children m) :=
  (equation : EquationRef m) → CellState m equation.val (children equation)

/-! Child inputs use values from the parent's current-cycle solution. -/
def ConnectionType (m : Typed.Module) : Typed.Equation m.ctx m.interfaces → Type
  | .inst _ _ _ child _ => PortValues (m.interfaces child) .input
  | _ => Unit

abbrev ConnectionValues (m : Typed.Module) :=
  (equation : EquationRef m) → ConnectionType m equation.val

/-!
The event of a child gives each clock input of the child the edge bit of the parent clock that
it connects to (core spec section 5.2). The checker connects each clock input of a child
exactly once (`E011`), so the `any` gives the bit of that one parent clock, in each order of the
connections. A name without a connection keeps the bit of the parent at the same name. Thus the
full event and the empty event map to themselves without a proof of `E011`.
-/
def childEvent (connections : List (String × String)) (event : Event) : Event := fun k =>
  if connections.any (·.1 == k) then connections.any fun c => c.1 == k && event c.2
  else event k

theorem childEvent_full (connections : List (String × String)) :
    childEvent connections Event.full = Event.full := by
  funext k
  unfold childEvent Event.full
  by_cases connected : connections.any (·.1 == k) = true
  · simp [connected]
  · simp [connected]

theorem childEvent_empty (connections : List (String × String)) :
    childEvent connections Event.empty = Event.empty := by
  funext k
  unfold childEvent Event.empty
  by_cases connected : connections.any (·.1 == k) = true
  · simp [connected]
  · simp [connected]

/-!
All state cells update together after the equations yield their current-cycle values.
A register or a memory updates only at an edge of its clock. Without an edge, it keeps its
value, and its reset has no effect. Each cell reads the old state, so simultaneous edges have
no order. A child takes its own event, and an extern takes the event of its clock inputs.
-/
def nextLocalState (m : Typed.Module) (children : Children m)
    (state : LocalState m children) (values : Valuation m.ctx) (memories : Memories m.ctx)
    (connections : ConnectionValues m) (event : Event) : LocalState m children
  | ⟨.reg i p name width clock target reset ni np next, member⟩ =>
    bif event clock then nextRegister values memories reset next
    else state ⟨.reg i p name width clock target reset ni np next, member⟩
  | ⟨.mem i p name width depth clock target writes, member⟩ =>
    bif event clock then
      nextMemory values memories
        (state ⟨.mem i p name width depth clock target writes, member⟩) writes
    else state ⟨.mem i p name width depth clock target writes, member⟩
  | ⟨.inst i p name child inputs, member⟩ =>
    let e : EquationRef m := ⟨.inst i p name child inputs, member⟩
    (children e).next (state e) (connections e)
      (childEvent (Typed.clockConnections inputs) event)
  | ⟨.let_ .., _⟩ | ⟨.assign .., _⟩ => ()

end Silicon.Core.Semantics
