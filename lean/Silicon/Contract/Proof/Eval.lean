-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract.Actual

/-!
A form of the actual machine that the kernel evaluates (contracts spec, section 5). The core
`solution` iterates the equations of a node as often as the rank of the node says. The rank reads
`Typed.Module.erase`, which sorts with `mergeSort`, and the kernel does not reduce `mergeSort`.
Each iteration count above each rank gives the same values (`EquationSolution.stable`).
`evalNext` and `evalOutput` iterate `rankBound` times, a count that the kernel computes from the
checked ranks.

A proof about the machine of an actual module rewrites with `machine_next` and `machine_output`.
Then the kernel can evaluate a step of a flat design without a memory on a state with free cells.
An `Eq.refl` proof can use this. The update of a memory sorts its writes with `mergeSort`. The
step of a child uses well-founded recursion. Thus the kernel does not reduce these steps yet.
This module is outside the imports of `silicon-check`.
-/
namespace Silicon.Contract.Actual

open Core.Semantics

/-! An iteration count above the rank of each node of the module `m`. -/
def rankBound (m : Core.Typed.Module) : Nat := (m.ranks.map (·.2)).foldr max 0 + 2

theorem rank_le (r : Core.Typed.Ranks) (n : Core.Deps.Node) :
    Core.Typed.rank r n ≤ (r.map (·.2)).foldr max 0 := by
  unfold Core.Typed.rank
  induction r with
  | nil => simp
  | cons p r ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.lookup, List.map_cons, List.foldr_cons]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem valueRank_lt (m : Core.Typed.Module) (node : Core.Deps.Node) :
    valueRank m node < rankBound m := by
  have := rank_le m.ranks node
  unfold valueRank valueRankWith rankBound
  split <;> omega

/-! The solution is each iteration above each rank. -/
theorem solution_eq_iterate {α : Type} {V : α → Type} (s : EquationSolution.System α V)
    (k : Nat) (h : ∀ n, s.rank n < k) :
    EquationSolution.solution s = EquationSolution.iterate s k :=
  funext fun n => EquationSolution.stable s _ _ n (Nat.lt_succ_self _) (h n)

/-!
A schema without an event gives the full event (contracts spec, section 11). Thus the machine of a
top with one domain or none steps each clock in each cycle, as before slice 6b.
-/
theorem inputEvent_full (ps : List Core.Port) (σ : Schema) (i : σ.Input) (h : σ.events = 0) :
    inputEvent ps σ i = Event.full := by
  funext c
  simp [inputEvent, h, Event.full]

noncomputable section

/-! The step of the top `t` with the event of the input and `rankBound` iterations. -/
def Top.evalStep (t : Top) (σ : Schema)
    (s : State t.design (zeroEnv t.design.design) t.module t.member) (i : σ.Input) :=
  stepWithValues t.design (zeroEnv t.design.design) t.module t.member s
    (curryValues (EquationSolution.iterate
      (localSystem t.design t.module t.member
        (designChildren t.design (zeroEnv t.design.design) t.module t.member) s (t.input σ i))
      (rankBound t.module))) (inputEvent t.module.ports σ i)

theorem Top.step_eq_evalStep (t : Top) (σ : Schema)
    (s : State t.design (zeroEnv t.design.design) t.module t.member) (i : σ.Input) :
    t.step σ s i = t.evalStep σ s i := by
  unfold Top.step Top.evalStep Core.Semantics.step solution localSolution
  rw [solution_eq_iterate _ (rankBound t.module) (fun ref => valueRank_lt t.module ref.node)]

/-! The next state and the output of the machine of an optional top, with `Top.evalStep`. -/
def evalOf (σ : Schema) : (o : Option Top) → (machineOf σ o).State → σ.Input →
    (machineOf σ o).State × σ.Output
  | some t, s, i =>
    let r := t.evalStep σ s i
    (r.1, ofNatsAll _ (outputNats t.module.ports r.2))
  | none, s, _ => (s, ofNatsAll _ [])

theorem machineOf_next (σ : Schema) (o : Option Top) (a : (machineOf σ o).State)
    (i : σ.Input) : (machineOf σ o).next a i = (evalOf σ o a i).1 := by
  cases o with
  | none => rfl
  | some t => exact congrArg Prod.fst (t.step_eq_evalStep σ a i)

theorem machineOf_output (σ : Schema) (o : Option Top) (a : (machineOf σ o).State)
    (i : σ.Input) : (machineOf σ o).output a i = (evalOf σ o a i).2 := by
  cases o with
  | none => rfl
  | some t =>
    exact congrArg (fun r => ofNatsAll _ (outputNats t.module.ports r.2))
      (t.step_eq_evalStep σ a i)

/-! The next state of the actual machine, in the form that the kernel evaluates. -/
def evalNext (d : Core.Design) (σ : Schema) (h : accepts d σ = true) :
    (machine d σ h).State → σ.Input → (machine d σ h).State :=
  fun a i => (evalOf σ (top d) a i).1

/-! The output of the actual machine, in the form that the kernel evaluates. -/
def evalOutput (d : Core.Design) (σ : Schema) (h : accepts d σ = true) :
    (machine d σ h).State → σ.Input → σ.Output :=
  fun a i => (evalOf σ (top d) a i).2

theorem machine_next (d : Core.Design) (σ : Schema) (h : accepts d σ = true) :
    (machine d σ h).next = evalNext d σ h :=
  funext fun a => funext fun i => machineOf_next σ (top d) a i

theorem machine_output (d : Core.Design) (σ : Schema) (h : accepts d σ = true) :
    (machine d σ h).output = evalOutput d σ h :=
  funext fun a => funext fun i => machineOf_output σ (top d) a i

end

end Silicon.Contract.Actual
