-- SPDX-License-Identifier: Apache-2.0
import Lean
import Silicon.Contract.Actual.Opaque
import Silicon.Contract.Actual.Proof.Kernel
import Silicon.Contract.Proof.Eval
import Silicon.Contract.Compositional

/-!
Kernel-reducible bridge between `Silicon.Core.Semantics.step` and `bv_decide` for single-module
opaque verification. `silicon_kernel_rfl` emits pure `Eq.refl` reduction theorems checked by the
Lean kernel and replayed by `Certify.replay`.

The theorems `step_outVal_eq`, `step_nextReg_eq`, `step_connVal_eq`, and `step_nodeVal_eq` connect
normative `Core.Semantics` values directly to `constChildren` evaluators.

This module is outside the import closure of `silicon-check`.
-/
namespace Silicon.Contract.Actual

open Silicon.Core Silicon.Core.Semantics Silicon.Core.Kernel

open Lean Elab Command Term Meta in
syntax (name := siliconKernelRfl) "silicon_kernel_rfl " ident " : " term : command

open Lean Elab Command Term Meta in
/-- Adds theorem `ident` proving a universal equality by pure kernel `Eq.refl`. -/
@[command_elab siliconKernelRfl] def elabSiliconKernelRfl : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[1].getId
  liftTermElabM do
    let type ← elabType stx[3]
    synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    if type.hasMVar || type.hasFVar then
      throwError "silicon_kernel_rfl: statement has unresolved metavariables"
    let value ← forallTelescope type fun xs body => do
      let some (_, lhs, _) := body.eq?
        | throwError "silicon_kernel_rfl: statement must be an equality"
      mkLambdaFVars xs (← mkEqRefl lhs)
    addDecl (.thmDecl { name, levelParams := [], type, value })

/-- Soundness of `checkOpaqueK` for `acceptsOpaque`. -/
theorem checkOpaqueK_sound {d : Core.Design} (h : checkOpaqueK d = true) :
    acceptsOpaque d = true := by
  simp only [checkOpaqueK, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htop, hn⟩, hr⟩, hc⟩, hco⟩, hw⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩, h12⟩, h13⟩ := h
  have names := namesOk_sound hn
  have wf : Core.WellFormed d :=
    ⟨names, resolvedOk_sound names hr, widthsOk_sound names hw, (Core.Check.e005_spec d).mp h5,
      (Core.Check.e006_spec d).mp h6, (Core.Check.e007_spec d).mp h7,
      combinationalOk_sound names h8, clocksOk_sound names hc, hierarchyOk_sound h10,
      connectionsOk_sound names hco, (Core.Check.e012_spec d).mp h12,
      (Core.Check.e013_spec d).mp h13⟩
  obtain ⟨t, ht⟩ := Core.check_complete d wf
  unfold acceptsOpaque
  rw [htop, ht]
  rfl

/-- An accepted opaque design has a checked `Top`. -/
theorem top_isSome_of_acceptsOpaque {d : Core.Design} (h : acceptsOpaque d = true) :
    ∃ t, top d = some t := by
  simp only [acceptsOpaque, Bool.and_eq_true] at h
  obtain ⟨htop, hchk⟩ := h
  unfold top
  split
  · rename_i td hc
    split
    · rename_i m hf
      exact ⟨_, rfl⟩
    · rename_i hf
      exfalso
      simp only [hasTopModule, List.any_eq_true] at htop
      obtain ⟨item, hmem, hname⟩ := htop
      cases item with
      | extern e => simp at hname
      | module cm =>
        have heq : cm.name = d.top := by simpa using hname
        have hmem' : Item.module cm ∈ td.erase.items := by
          rw [check_sound_erase d td hc]
          exact hmem
        obtain ⟨m, hm, _⟩ := erased_module_found td cm hmem'
        rw [heq] at hm
        rw [hm] at hf
        cases hf
  · rename_i e hc
    simp [hc] at hchk

/-- An accepted schema-bound design has a checked `Top`. -/
theorem accepts_top_isSome {d : Core.Design} {σ : Schema} (h : accepts d σ = true) :
    ∃ t, top d = some t := by
  simp only [accepts, Bool.and_eq_true] at h
  obtain ⟨⟨_, hfits⟩, hchk⟩ := h
  unfold top
  split
  · rename_i td hc
    split
    · rename_i m hf
      exact ⟨_, rfl⟩
    · rename_i hf
      exfalso
      simp only [fits, Bool.and_eq_true, beq_iff_eq] at hfits
      have hcw := hfits.1.1.2
      unfold coreWidths at hcw
      cases hfind : d.items.find? (·.name == d.top) with
      | none => simp [hfind] at hcw
      | some item =>
        cases item with
        | extern e => simp [hfind] at hcw
        | module cm =>
          have hmem : Item.module cm ∈ td.erase.items := by
            rw [check_sound_erase d td hc]
            exact List.mem_of_find?_eq_some hfind
          have heq : cm.name = d.top := by
            simpa [Item.name] using List.find?_some hfind
          obtain ⟨m, hm, _⟩ := erased_module_found td cm hmem
          rw [heq] at hm
          rw [hm] at hf
          cases hf
  · rename_i e hc
    simp [hc] at hchk

private theorem find?_item_of_nodup (items : List Core.Item) (hn : (items.map Core.Item.name).Nodup)
    (name : String) (item : Core.Item) (hmem : item ∈ items) (hname : Core.Item.name item = name) :
    items.find? (·.name == name) = some item := by
  induction items with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hmem with rfl | hx
    · simp [hname]
    · have hne : Core.Item.name x ≠ name := fun heq =>
        hn.1 (heq ▸ hname ▸ List.mem_map.mpr ⟨item, hx, rfl⟩)
      simpa [List.find?_cons, hne] using ih hn.2 hx

/-- Transfers `designNoMemories` to the checked top module. -/
theorem noMemories_of_designNoMemories {d : Core.Design} {t : Top}
    (hd : designNoMemories d = true) (ht : top d = some t) :
    noMemories t.module = true := by
  unfold top at ht
  split at ht
  · rename_i td hc
    split at ht
    · rename_i m hf
      have hteq := Option.some.inj ht
      subst hteq
      have hname : m.name = d.top := by simpa using List.find?_some hf
      have hmem : Item.module m.erase ∈ d.items := by
        rw [← check_sound_erase d td hc]
        exact (td.environments m (List.mem_of_find?_eq_some hf)).2.2
      have hnodup : (d.items.map Item.name).Nodup := (check_sound d td hc).1.1.1.1
      have hfind : d.items.find? (·.name == d.top) = some (.module m.erase) :=
        find?_item_of_nodup d.items hnodup d.top (.module m.erase) hmem hname
      unfold designNoMemories at hd
      rw [hfind] at hd
      dsimp only at hd
      unfold noMemories
      rw [List.all_eq_true] at hd ⊢
      intro eq heq
      cases eq with
      | mem index pos name width depth clock target writes =>
        have hstmt : Core.Stmt.mem pos name width depth clock ∈ m.erase.body :=
          (Ownership.mem_equationsErase m.body _).mpr
            ⟨_, heq, index, .mem pos name width depth clock,
              by simp [Core.Typed.Equation.parts], rfl⟩
        have := hd _ hstmt
        simp at this
      | let_ => rfl
      | reg => rfl
      | assign => rfl
      | inst => rfl
    · cases ht
  · cases ht

private theorem find?_attach_of_unique {α : Type} (l : List α) (pred : α → Bool)
    (a : α) (ha : a ∈ l) (hp : pred a = true)
    (huniq : ∀ b ∈ l, pred b = true → b = a) :
    ∃ h, l.attach.find? (fun x => pred x.val) = some ⟨a, h⟩ := by
  cases hf : l.attach.find? (fun x => pred x.val) with
  | none =>
    have := List.find?_eq_none.mp hf ⟨a, ha⟩ (by simp)
    simp [hp] at this
  | some x =>
    have hsat : pred x.val = true :=
      List.find?_some (p := fun y : { z // z ∈ l } => pred y.val) hf
    have heq : x.val = a := huniq x.val x.property hsat
    cases x with
    | mk xv xh =>
      dsimp at heq
      subst heq
      exact ⟨xh, rfl⟩

theorem stateMemories_eq_of_noMemories (m : Core.Typed.Module) (hnomem : noMemories m = true)
    (c1 c2 : Children m) (s1 : LocalState m c1) (s2 : LocalState m c2) :
    stateMemories m c1 s1 = stateMemories m c2 s2 := by
  funext name width depth found
  unfold stateMemories
  cases hdec : decodeMemory m name width depth found with
  | mem i p n w dep clk tgt ws hmem =>
    exfalso
    simp only [noMemories, List.all_eq_true] at hnomem
    have := hnomem _ hmem
    simp at this

noncomputable section

/-- Builds a local state for `constChildren` from `regVals`. -/
def evalOpaqueState (m : Core.Typed.Module)
    (childOut : String → String → (w : Nat) → BitVec w)
    (regVals : String → (w : Nat) → BitVec w) : LocalState m (constChildren m childOut)
  | ⟨.reg _ _ n rw .., _⟩ => regVals n rw
  | ⟨.mem _ _ _ mw .., _⟩ => fun _ => BitVec.ofNat mw 0
  | ⟨.inst .., _⟩ | ⟨.let_ .., _⟩ | ⟨.assign .., _⟩ => ()

/-- Builds a typed input map from `inVals`. -/
def evalOpaqueInput (m : Core.Typed.Module)
    (inVals : String → (w : Nat) → BitVec w) : Input m :=
  fun p => match p.val.ty with
    | .clock => ()
    | .bits pw => inVals p.val.name pw

/-- Evaluates the opaque equation solution by `rankBound` iterations. -/
def evalOpaqueSol (t : Top)
    (childOut : String → String → (w : Nat) → BitVec w)
    (inVals regVals : String → (w : Nat) → BitVec w) : Valuation t.module.ctx :=
  let children := constChildren t.module childOut
  let state := evalOpaqueState t.module childOut regVals
  let input := evalOpaqueInput t.module inVals
  curryValues (EquationSolution.iterate
    (localSystem t.design t.module t.member children state input)
    (rankBound t.module))

/-- Evaluates output port `outName` of the opaque top module. -/
def evalOpaqueOut (d : Core.Design)
    (childOut : String → String → (w : Nat) → BitVec w)
    (inVals regVals : String → (w : Nat) → BitVec w)
    (outName : String) (w : Nat) : BitVec w :=
  match top d with
  | none => 0
  | some t =>
    let sol := evalOpaqueSol t childOut inVals regVals
    outVal t.module (outputValues t.design t.module t.member sol) outName w

/-- Evaluates register `regName` after one opaque step with event `ev`. -/
def evalOpaqueNextReg (d : Core.Design)
    (childOut : String → String → (w : Nat) → BitVec w)
    (inVals regVals : String → (w : Nat) → BitVec w)
    (ev : Event) (regName : String) (w : Nat) : BitVec w :=
  match top d with
  | none => 0
  | some t =>
    let children := constChildren t.module childOut
    let state := evalOpaqueState t.module childOut regVals
    let sol := evalOpaqueSol t childOut inVals regVals
    let mems := stateMemories t.module children state
    let nextS := nextLocalState t.module children state sol mems
      (connectionValues t.design t.module t.member sol mems) ev
    regVal t.module children nextS regName w

/-- Evaluates the connection driving input `portName` of instance `instName`. -/
def evalOpaqueConn (d : Core.Design)
    (childOut : String → String → (w : Nat) → BitVec w)
    (inVals regVals : String → (w : Nat) → BitVec w)
    (instName portName : String) (w : Nat) : BitVec w :=
  match top d with
  | none => 0
  | some t =>
    let children := constChildren t.module childOut
    let state := evalOpaqueState t.module childOut regVals
    let sol := evalOpaqueSol t childOut inVals regVals
    let mems := stateMemories t.module children state
    connValOf t.design t.module t.member sol mems instName portName w

/-- Evaluates local value node `nodeName` of the opaque top module. -/
def evalOpaqueNode (d : Core.Design)
    (childOut : String → String → (w : Nat) → BitVec w)
    (inVals regVals : String → (w : Nat) → BitVec w)
    (nodeName : String) (w : Nat) : BitVec w :=
  match top d with
  | none => 0
  | some t => nodeVal t.module (evalOpaqueSol t childOut inVals regVals) nodeName w

private theorem inVal_eq_input (d : CertifiedDesign) (m : Core.Typed.Module)
    (hm : m ∈ d.design.bodies) (input : Input m) :
    evalOpaqueInput m (inVal m input) = input := by
  funext ⟨p, hp, hd⟩
  dsimp only [evalOpaqueInput, inVal]
  rcases p with ⟨ppos, pdir, pname, pty⟩
  cases pty with
  | clock => exact Subsingleton.elim _ _
  | bits w =>
    dsimp only
    have hdir : pdir = .input := hd
    subst hdir
    have hnodup := Check.module_ports_nodup d.design.erase m.erase d.wellFormed
      (module_mem d.design m hm)
    let p : Core.Port := ⟨ppos, .input, pname, .bits w⟩
    obtain ⟨hp', hf⟩ := find?_attach_of_unique m.ports
      (fun q => q.dir == .input && q.name == pname) p hp
      (by simp [p])
      (fun q hq hsat => by
        have hqn : q.name = pname := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          exact hsat.2
        exact Check.named_port_eq m.ports q p hnodup hq hp hqn)
    rw [hf]
    simp [p]

private theorem regVal_eq_cell (d : CertifiedDesign) (m : Core.Typed.Module)
    (hm : m ∈ d.design.bodies) (children : Children m) (state : LocalState m children)
    (i : Nat) (pos : Pos) (name : String) (w : Nat) (clk : String)
    (target : Core.Typed.valueTy m.ctx name = some (.bits w))
    (reset : Option (Core.Typed.Reset m.ctx w)) (ni : Nat) (np : Pos)
    (next : Core.Typed.Expr m.ctx (.bits w))
    (hmem : .reg i pos name w clk target reset ni np next ∈ m.body) :
    regVal m children state name w =
      state ⟨.reg i pos name w clk target reset ni np next, hmem⟩ := by
  unfold regVal
  let e : Core.Typed.Equation m.ctx m.interfaces :=
    .reg i pos name w clk target reset ni np next
  have hsat : (match e with | .reg _ _ n .. => n == name | _ => false) = true := by
    simp [e]
  obtain ⟨hmem', hf⟩ := find?_attach_of_unique m.body
    (fun eq => match eq with | .reg _ _ n .. => n == name | _ => false) e hmem hsat
    (fun b hb hbs => by
      cases b with
      | reg j q nb wb cb tb rb nij npj nextj =>
        have hnb : nb = name := by simpa using hbs
        exact equation_unique d.design d.wellFormed m hm _ _ hb hmem
          (by simp [equationName, e, hnb])
      | let_ => simp at hbs
      | assign => simp at hbs
      | mem => simp at hbs
      | inst => simp at hbs)
  have heq : findReg m name = some ⟨e, hmem'⟩ := hf
  rw [heq]
  simp only [Option.bind_some, regCell, e, ↓reduceDIte]
  all_goals rfl

private theorem evalOpaqueState_eq_strip (d : CertifiedDesign) (m : Core.Typed.Module)
    (hm : m ∈ d.design.bodies) (children : Children m) (state : LocalState m children)
    (childOut : String → String → (w : Nat) → BitVec w)
    (hnomem : noMemories m = true) :
    evalOpaqueState m childOut (regVal m children state) =
      stripChildrenState m children childOut state := by
  funext ⟨eq, hmem⟩
  cases eq with
  | reg i pos name w clk target reset ni np next =>
    exact regVal_eq_cell d m hm children state i pos name w clk target reset ni np next hmem
  | mem i pos name w dep clk target writes =>
    exfalso
    simp only [noMemories, List.all_eq_true] at hnomem
    have := hnomem _ hmem
    simp at this
  | let_ => rfl
  | assign => rfl
  | inst => rfl

private theorem instOutVal_eq_out (d : CertifiedDesign) (m : Core.Typed.Module)
    (hm : m ∈ d.design.bodies) (children : Children m) (state : LocalState m children)
    (input : Input m)
    (i : Nat) (p : Pos) (instName child : String)
    (inputs : List ((q : {q : Core.Port // q ∈ m.interfaces child}) ×
      Core.Typed.Expr m.ctx q.val.ty))
    (member : .inst i p instName child inputs ∈ m.body)
    (port : Core.Port) (portMem : port ∈ m.interfaces child) (dir : port.dir = .output)
    (w : Nat) (bits : port.ty = .bits w) :
    instOutVal d m hm children state input instName port.name w =
      cast (congrArg TyValue bits)
        ((children ⟨.inst i p instName child inputs, member⟩).out
          (state ⟨.inst i p instName child inputs, member⟩)
          (connectionValues d m hm (localSolution d m hm children state input)
            (stateMemories m children state) ⟨.inst i p instName child inputs, member⟩)
          ⟨port, portMem, dir⟩) := by
  unfold instOutVal
  let e : Core.Typed.Equation m.ctx m.interfaces := .inst i p instName child inputs
  obtain ⟨hmem', hf⟩ := find?_attach_of_unique m.body
    (fun eq => match eq with | .inst _ _ n .. => n == instName | _ => false) e member
    (by simp [e])
    (fun b hb hbs => by
      cases b with
      | inst j q nb cb ib =>
        have hnb : nb = instName := by simpa using hbs
        exact equation_unique d.design d.wellFormed m hm _ _ hb member
          (by simp [equationName, e, hnb])
      | let_ => simp at hbs
      | reg => simp at hbs
      | mem => simp at hbs
      | assign => simp at hbs)
  have hfi : findInst m instName = some ⟨e, hmem'⟩ := hf
  rw [hfi]
  dsimp only [e]
  have hiu := Check.interface_unique d.design.erase d.wellFormed.1 child
  have hintf : m.interfaces = Core.Typed.portsOf d.design.erase := (d.design.environments m hm).1
  rw [← hintf] at hiu
  obtain ⟨hpm, hfp⟩ := find?_attach_of_unique (m.interfaces child)
    (fun q => q.dir == .output && q.name == port.name) port portMem
    (by simp [dir])
    (fun q hq hsat => by
      have hqn : q.name = port.name := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        exact hsat.2
      exact hiu q hq port portMem hqn)
  rw [hfp]
  simp only [dir, bits, and_self, ↓reduceDIte]

/--
Replaces arbitrary child machines with their opaque current-cycle outputs (`instOutVal`) and
computes the exact same equation solution via kernel-reducible `EquationSolution.iterate`.
-/
theorem opaque_solution_eq (d : CertifiedDesign) (m : Core.Typed.Module)
    (hm : m ∈ d.design.bodies) (children : Children m) (state : LocalState m children)
    (input : Input m) (hnomem : noMemories m = true) :
    let childOut := instOutVal d m hm children state input
    localSolution d m hm children state input =
      curryValues (EquationSolution.iterate
        (localSystem d m hm (constChildren m childOut)
          (evalOpaqueState m childOut (regVal m children state))
          (evalOpaqueInput m (inVal m input)))
        (rankBound m)) := by
  intro childOut
  rw [inVal_eq_input d m hm input]
  rw [evalOpaqueState_eq_strip d m hm children state childOut hnomem]
  rw [← solution_eq_iterate _ (rankBound m) (fun ref => valueRank_lt m ref.node)]
  change localSolution d m hm children state input =
    localSolution d m hm (constChildren m childOut)
      (stripChildrenState m children childOut state) input
  obtain ⟨_, _, huniq⟩ := local_solution_unique d m hm (constChildren m childOut)
    (stripChildrenState m children childOut state) input
  have h1 := huniq (localSolution d m hm children state input) (by
    intro node width found driver
    have orig := localSolution_isSolution d m hm children state input node width found driver
    rw [orig]
    have hmemEq := stateMemories_eq_of_noMemories m hnomem
      (constChildren m childOut) children (stripChildrenState m children childOut state) state
    cases driver with
    | input => rfl
    | reg => rfl
    | let_ => simp only [ValueDriver.eval, hmemEq]
    | assign => simp only [ValueDriver.eval, hmemEq]
    | inst i p instName child inputs member port portMem dir bits =>
      have hc := instOutVal_eq_out d m hm children state input i p instName child inputs member
        port portMem dir width bits
      simp only [ValueDriver.eval, constChildren]
      cases port with
      | mk pp pd pn pt =>
        cases bits
        exact hc.symm)
  have h2 := huniq _ (localSolution_isSolution d m hm (constChildren m childOut)
    (stripChildrenState m children childOut state) input)
  exact h1.trans h2.symm

/-- Connects a normative `Core.Semantics.step` output port to `evalOpaqueOut`. -/
theorem step_outVal_eq {d : Core.Design} {t : Top} (ht : top d = some t)
    (hnomem : noMemories t.module = true)
    (env : Env t.design.design) (s : State t.design env t.module t.member)
    (inp : Input t.module) (ev : Event) (outName : String) (w : Nat) :
    outVal t.module (Core.Semantics.step t.design env t.module t.member s inp ev).2 outName w =
      evalOpaqueOut d
        (instOutVal t.design t.module t.member
          (designChildren t.design env t.module t.member) s inp)
        (inVal t.module inp)
        (regVal t.module (designChildren t.design env t.module t.member) s)
        outName w := by
  unfold evalOpaqueOut evalOpaqueSol
  rw [ht]
  dsimp only
  unfold Core.Semantics.step stepWithValues localStepWithValues Core.Semantics.solution
  dsimp only
  rw [opaque_solution_eq t.design t.module t.member
    (designChildren t.design env t.module t.member) s inp hnomem]

/-- Connects a normative `Core.Semantics.solution` local node to `evalOpaqueNode`. -/
theorem step_nodeVal_eq {d : Core.Design} {t : Top} (ht : top d = some t)
    (hnomem : noMemories t.module = true)
    (env : Env t.design.design) (s : State t.design env t.module t.member)
    (inp : Input t.module) (nodeName : String) (w : Nat) :
    nodeVal t.module (Core.Semantics.solution t.design env t.module t.member s inp) nodeName w =
      evalOpaqueNode d
        (instOutVal t.design t.module t.member
          (designChildren t.design env t.module t.member) s inp)
        (inVal t.module inp)
        (regVal t.module (designChildren t.design env t.module t.member) s)
        nodeName w := by
  unfold evalOpaqueNode evalOpaqueSol
  rw [ht]
  dsimp only
  unfold Core.Semantics.solution
  rw [opaque_solution_eq t.design t.module t.member
    (designChildren t.design env t.module t.member) s inp hnomem]

/-- Connects a normative child input connection to `evalOpaqueConn`. -/
theorem step_connVal_eq {d : Core.Design} {t : Top} (ht : top d = some t)
    (hnomem : noMemories t.module = true)
    (env : Env t.design.design) (s : State t.design env t.module t.member)
    (inp : Input t.module) (instName portName : String) (w : Nat) :
    connVal t.design t.module t.member (designChildren t.design env t.module t.member) s inp
        instName portName w =
      evalOpaqueConn d
        (instOutVal t.design t.module t.member
          (designChildren t.design env t.module t.member) s inp)
        (inVal t.module inp)
        (regVal t.module (designChildren t.design env t.module t.member) s)
        instName portName w := by
  unfold connVal evalOpaqueConn evalOpaqueSol
  rw [ht]
  dsimp only
  have hsol := opaque_solution_eq t.design t.module t.member
    (designChildren t.design env t.module t.member) s inp hnomem
  have hmemEq := stateMemories_eq_of_noMemories t.module hnomem
    (designChildren t.design env t.module t.member)
    (constChildren t.module (instOutVal t.design t.module t.member
      (designChildren t.design env t.module t.member) s inp))
    s
    (evalOpaqueState t.module
      (instOutVal t.design t.module t.member
        (designChildren t.design env t.module t.member) s inp)
      (regVal t.module (designChildren t.design env t.module t.member) s))
  dsimp only at hsol
  rw [hsol, hmemEq]

/-- Connects a normative next-cycle register value to `evalOpaqueNextReg`. -/
theorem step_nextReg_eq {d : Core.Design} {t : Top} (ht : top d = some t)
    (hnomem : noMemories t.module = true)
    (env : Env t.design.design) (s : State t.design env t.module t.member)
    (inp : Input t.module) (ev : Event) (regName : String) (w : Nat) :
    regVal t.module (designChildren t.design env t.module t.member)
        (Core.Semantics.step t.design env t.module t.member s inp ev).1 regName w =
      evalOpaqueNextReg d
        (instOutVal t.design t.module t.member
          (designChildren t.design env t.module t.member) s inp)
        (inVal t.module inp)
        (regVal t.module (designChildren t.design env t.module t.member) s)
        ev regName w := by
  unfold evalOpaqueNextReg evalOpaqueSol
  rw [ht]
  dsimp only
  unfold Core.Semantics.step stepWithValues localStepWithValues Core.Semantics.solution
  dsimp only
  have hsol := opaque_solution_eq t.design t.module t.member
    (designChildren t.design env t.module t.member) s inp hnomem
  dsimp only at hsol
  have hmemEq := stateMemories_eq_of_noMemories t.module hnomem
    (designChildren t.design env t.module t.member)
    (constChildren t.module (instOutVal t.design t.module t.member
      (designChildren t.design env t.module t.member) s inp))
    s
    (evalOpaqueState t.module
      (instOutVal t.design t.module t.member
        (designChildren t.design env t.module t.member) s inp)
      (regVal t.module (designChildren t.design env t.module t.member) s))
  have hsEq := evalOpaqueState_eq_strip t.design t.module t.member
    (designChildren t.design env t.module t.member) s
    (instOutVal t.design t.module t.member
      (designChildren t.design env t.module t.member) s inp)
    hnomem
  have hreg_eq : ∀ (c1 c2 : Children t.module) (s1 : LocalState t.module c1)
      (s2 : LocalState t.module c2) (sol : Valuation t.module.ctx) (mems : Memories t.module.ctx)
      (conns1 conns2 : ConnectionValues t.module),
      (∀ (i : Nat) (p : Pos) (n : String) (rw : Nat) (clk : String)
        (target : Core.Typed.valueTy t.module.ctx n = some (.bits rw))
        (reset : Option (Core.Typed.Reset t.module.ctx rw)) (ni : Nat) (np : Pos)
        (next : Core.Typed.Expr t.module.ctx (.bits rw))
        (hmem : .reg i p n rw clk target reset ni np next ∈ t.module.body),
        s1 ⟨.reg i p n rw clk target reset ni np next, hmem⟩ =
          s2 ⟨.reg i p n rw clk target reset ni np next, hmem⟩) →
      regVal t.module c1 (nextLocalState t.module c1 s1 sol mems conns1 ev) regName w =
        regVal t.module c2 (nextLocalState t.module c2 s2 sol mems conns2 ev) regName w := by
    intro c1 c2 s1 s2 sol mems conns1 conns2 hagree
    unfold regVal
    cases findReg t.module regName with
    | none => rfl
    | some eq =>
      cases eq with
      | mk val hmem =>
        cases val with
        | reg i p n rw clk target reset ni np next =>
          simp only [Option.bind_some, regCell, nextLocalState]
          have hst := hagree i p n rw clk target reset ni np next hmem
          by_cases hrw : rw = w
          · subst hrw
            simp only [↓reduceDIte]
            cases ev clk
            · exact hst
            · rfl
          · simp [hrw]
        | let_ => rfl
        | assign => rfl
        | mem => rfl
        | inst => rfl
  rw [hsol, hmemEq]
  exact hreg_eq _ _ _ _ _ _ _ _ fun i p n rw clk target reset ni np next hmem => by
    have hst := congrFun hsEq ⟨.reg i p n rw clk target reset ni np next, hmem⟩
    exact hst.symm

/-- Normalizes `Core.Semantics.shiftAmount` for left shifts before `bv_decide`. -/
theorem shiftAmount_shl {w : Nat} (a b : BitVec w) : a <<< shiftAmount b = a <<< b := by
  have := evalOp_shl (by decide) a b
  simpa [evalOp] using this

/-- Normalizes `Core.Semantics.shiftAmount` for logical right shifts before `bv_decide`. -/
theorem shiftAmount_shru {w : Nat} (a b : BitVec w) : a >>> shiftAmount b = a >>> b := by
  have := evalOp_shru (by decide) a b
  simpa [evalOp] using this

/-- Normalizes `Core.Semantics.shiftAmount` for arithmetic right shifts before `bv_decide`. -/
theorem shiftAmount_shrs {w : Nat} (a b : BitVec w) :
    a.sshiftRight (shiftAmount b) = a.sshiftRight' b := by
  have := evalOp_shrs (by decide) a b
  simpa [evalOp, BitVec.sshiftRight'] using this

/-- Simplifies redundant `BitVec.ofNat w x.toNat` round-trips. -/
theorem ofNat_toNat_bv (w : Nat) (x : BitVec w) : BitVec.ofNat w x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private def satisfiesContract_machineOf {σ : Schema} (o : Option Top) (ho : o.isSome = true)
    (C : ModuleContract σ)
    (Inv : (t : Top) → o = some t →
      State t.design (zeroEnv t.design.design) t.module t.member → Prop)
    (inv_reset : ∀ t ht s r, σ.Reset r → Inv t ht (t.step σ s r).1)
    (inv_preserve : ∀ t ht s i, Inv t ht s → C.requires i → Inv t ht (t.step σ s i).1)
    (ensures_holds : ∀ t ht s i, Inv t ht s → C.requires i →
      C.ensures i (ofNatsAll _ (outputNats t.module.ports (t.step σ s i).2))) :
    SatisfiesContract (machineOf σ o) C :=
  match o with
  | some t =>
    { Inv := Inv t rfl
      inv_reset := inv_reset t rfl
      inv_preserve := inv_preserve t rfl
      ensures_holds := ensures_holds t rfl }
  | none => by simp at ho

/--
Builds `SatisfiesContract (Actual.machine d σ h) C` from obligations stated on `Top.step`.
-/
def satisfiesContract_of_step {d : Core.Design} {σ : Schema} (h : accepts d σ = true)
    (C : ModuleContract σ)
    (Inv : (t : Top) → top d = some t →
      State t.design (zeroEnv t.design.design) t.module t.member → Prop)
    (inv_reset : ∀ t ht s r, σ.Reset r → Inv t ht (t.step σ s r).1)
    (inv_preserve : ∀ t ht s i, Inv t ht s → C.requires i → Inv t ht (t.step σ s i).1)
    (ensures_holds : ∀ t ht s i, Inv t ht s → C.requires i →
      C.ensures i (ofNatsAll _ (outputNats t.module.ports (t.step σ s i).2))) :
    SatisfiesContract (Actual.machine d σ h) C :=
  satisfiesContract_machineOf (top d)
    (by obtain ⟨t, ht⟩ := accepts_top_isSome h; simp [ht])
    C Inv inv_reset inv_preserve ensures_holds

/-- Normalizes `BitVec.ofNat 1 (cond b 1 0)` to `BitVec.ofBool b`. -/
theorem ofNat_cond_bool (b : Bool) : BitVec.ofNat 1 (cond b 1 0) = BitVec.ofBool b := by
  cases b <;> rfl

/-- Kernel-reducible reader for an input port of a schema-bound `Top`. -/
def schemaInVal (d : Core.Design) (σ : Schema) (i : σ.Input)
    (name : String) (w : Nat) : BitVec w :=
  match top d with
  | some t => inVal t.module (t.input σ i) name w
  | none => 0

/-- Connects `inVal t.module (t.input σ i)` to `schemaInVal`. -/
theorem inVal_top_input_eq {d : Core.Design} {t : Top} (ht : top d = some t)
    (σ : Schema) (i : σ.Input) (name : String) (w : Nat) :
    inVal t.module (t.input σ i) name w = schemaInVal d σ i name w := by
  unfold schemaInVal
  rw [ht]

/-- Kernel-reducible reader for the clock event of a schema-bound `Top`. -/
def schemaEvent (d : Core.Design) (σ : Schema) (i : σ.Input) (clk : String) : Bool :=
  match top d with
  | some t => inputEvent t.module.ports σ i clk
  | none => true

/-- Connects `inputEvent t.module.ports σ i` to `schemaEvent`. -/
theorem inputEvent_eq_schemaEvent {d : Core.Design} {t : Top} (ht : top d = some t)
    (σ : Schema) (i : σ.Input) (clk : String) :
    inputEvent t.module.ports σ i clk = schemaEvent d σ i clk := by
  unfold schemaEvent
  rw [ht]

private theorem output_eq_of_outVal (d : CertifiedDesign) (m : Core.Typed.Module)
    (hm : m ∈ d.design.bodies) (output : Output m) :
    (fun p : PortRef m.ports .output =>
      match p.val.ty with
      | .clock => ()
      | .bits pw => outVal m output p.val.name pw) = output := by
  funext ⟨p, hp, hd⟩
  dsimp only [outVal]
  rcases p with ⟨ppos, pdir, pname, pty⟩
  cases pty with
  | clock => exact Subsingleton.elim _ _
  | bits w =>
    dsimp only
    have hdir : pdir = .output := hd
    subst hdir
    have hnodup := Check.module_ports_nodup d.design.erase m.erase d.wellFormed
      (module_mem d.design m hm)
    let p : Core.Port := ⟨ppos, .output, pname, .bits w⟩
    obtain ⟨hp', hf⟩ := find?_attach_of_unique m.ports
      (fun q => q.dir == .output && q.name == pname) p hp
      (by simp [p])
      (fun q hq hsat => by
        have hqn : q.name = pname := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          exact hsat.2
        exact Check.named_port_eq m.ports q p hnodup hq hp hqn)
    rw [hf]
    simp [p]

/-- Kernel-reducible constructor for a schema output tuple from `outVals`. -/
def schemaOutTuple (d : Core.Design) (σ : Schema)
    (outVals : String → (w : Nat) → BitVec w) : σ.Output :=
  match top d with
  | some t =>
    ofNatsAll _ (outputNats t.module.ports fun p =>
      match p.val.ty with
      | .clock => ()
      | .bits pw => outVals p.val.name pw)
  | none => ofNatsAll _ []

/-- Connects `ofNatsAll _ (outputNats t.module.ports output)` to `schemaOutTuple`. -/
theorem outputNats_eq_schemaOutTuple {d : Core.Design} {t : Top} (ht : top d = some t)
    (σ : Schema) (output : Output t.module) :
    ofNatsAll _ (outputNats t.module.ports output) =
      schemaOutTuple d σ (outVal t.module output) := by
  unfold schemaOutTuple
  rw [ht]
  dsimp only
  rw [output_eq_of_outVal t.design t.module t.member output]

end

end Silicon.Contract.Actual
