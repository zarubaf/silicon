-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract.Proof.Hierarchy

/-!
Test that exercises `hierarchical_satisfies` and `hierarchical_step_trace_ensures` on a small
design combining one submodule (`SubInc`), one extern (`ExtInc`), and one parent module (`Top`)
that chains `u1 : SubInc` into `u2 : ExtInc`.

This module is outside the import closure of `silicon-check`.
-/
namespace Silicon.Contract.Test.Hierarchy

open Silicon.Core Silicon.Core.Semantics Silicon.Contract.Actual

private def p0 : Pos := ⟨0, 0, 0, []⟩

private def extInc : Core.Extern :=
  { pos := p0
    name := "ExtInc"
    ports :=
      [ ⟨p0, .input, "x", .bits 3⟩,
        ⟨p0, .output, "y", .bits 3⟩ ]
    deps := [⟨p0, "y", ["x"]⟩] }

private def subInc : Core.Module :=
  { pos := p0
    name := "SubInc"
    ports :=
      [ ⟨p0, .input, "x", .bits 3⟩,
        ⟨p0, .output, "y", .bits 3⟩ ]
    body :=
      [ .assign p0 "y" (.bin p0 .add (.ref p0 "x") (.const p0 3 1)) ] }

private def topMod : Core.Module :=
  { pos := p0
    name := "Top"
    ports :=
      [ ⟨p0, .input, "a", .bits 3⟩,
        ⟨p0, .output, "z", .bits 3⟩ ]
    body :=
      [ .inst p0 "u1" "SubInc" [("x", .ref p0 "a")],
        .inst p0 "u2" "ExtInc" [("x", .port p0 "u1" "y")],
        .assign p0 "z" (.port p0 "u2" "y") ] }

private def hierDesign : Core.Design :=
  { top := "Top"
    items := [.extern extInc, .module subInc, .module topMod] }

private theorem hier_checked : acceptsOpaque hierDesign = true :=
  checkOpaqueK_sound (by decide +kernel)

private theorem hier_top_isSome : ∃ t, top hierDesign = some t :=
  top_isSome_of_acceptsOpaque hier_checked

private noncomputable def hierTop : Top :=
  Classical.choose hier_top_isSome

private theorem hierTop_eq : top hierDesign = some hierTop :=
  Classical.choose_spec hier_top_isSome

private theorem hierTop_check_externs : hierTop.design.design.externs = [extInc] := by
  have htop := hierTop_eq
  unfold top at htop
  split at htop
  · rename_i td hc
    split at htop
    · rename_i m hf
      have htd : hierTop.design.design = td := by
        have := Option.some.inj htop
        rw [← this]
        rfl
      rw [htd]
      have helab : Core.Typed.elaborateDesign hierDesign = some td := by
        unfold Core.check at hc
        split at hc
        · cases hc
        · split at hc
          · cases hc
            assumption
          · rename_i ht
            obtain ⟨_, hacc⟩ := Check.elaborate_complete hierDesign
              ((Check.no_errors hierDesign).mp (by assumption))
            rw [ht] at hacc
            cases hacc
      unfold Core.Typed.elaborateDesign at helab
      repeat (split at helab)
      · cases helab
        rfl
      all_goals cases helab
    · cases htop
  · cases htop

private noncomputable def extIncModel : ExternSem extInc where
  State := Unit
  out := fun _ inp port =>
    if h : port.val.ty = .bits 3 then
      cast (congrArg TyValue h.symm) (portInVal extInc.ports inp "x" 3 + 1#3)
    else ofNat port.val.ty 0
  next := fun s _ _ => s
  out_respects := by
    intro _ a b output agree
    rcases output with ⟨⟨pos, dir, name, ty⟩, hmem, hdir⟩
    cases ty with
    | clock => rfl
    | bits w =>
      by_cases hw : w = 3
      · subst hw
        have hx : portInVal extInc.ports a "x" 3 = portInVal extInc.ports b "x" 3 := by
          unfold portInVal
          have hfind : extInc.ports.attach.find?
              (fun p => p.val.dir == .input && p.val.name == "x") =
              some ⟨⟨p0, .input, "x", .bits 3⟩, by simp [extInc]⟩ := by
            simp [extInc]
          rw [hfind]
          dsimp only
          have hname : name = "y" := by
            simp only [extInc, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h1 | h2
            · cases h1
              cases hdir
            · cases h2
              rfl
          subst hname
          have hdep : "x" ∈ ((Core.Typed.externDeps extInc).lookup "y").getD [] := by
            simp [Core.Typed.externDeps, extInc]
          exact agree ⟨⟨p0, .input, "x", .bits 3⟩, by simp [extInc], rfl⟩ hdep
        simp [hx]
      · simp [hw]

private noncomputable def hierEnv : Env hierTop.design.design :=
  fun x _ =>
    if h : x = extInc then
      h ▸ extIncModel
    else
      { State := Unit
        out := fun _ _ p => ofNat p.val.ty 0
        next := fun s _ _ => s
        out_respects := fun _ _ _ _ _ => rfl }

private def incContract (ports : List Core.Port) : PortContract ports where
  reset := fun _ _ => True
  requires := fun inp => (portInVal ports inp "x" 3).toNat < 7
  ensures := fun inp out => portOutVal ports out "y" 3 = portInVal ports inp "x" 3 + 1#3

private def topContract (ports : List Core.Port) : PortContract ports where
  reset := fun _ _ => True
  requires := fun inp => (portInVal ports inp "a" 3).toNat < 6
  ensures := fun inp out => portOutVal ports out "z" 3 = portInVal ports inp "a" 3 + 2#3

private def hierContracts : DesignContracts hierTop.design where
  modContract := fun m _ =>
    if m.name == "SubInc" then incContract m.ports else topContract m.ports
  extContract := fun x _ => incContract x.ports

private def ext_satisfies :
    ∀ x hx, ComponentSatisfies (hierEnv x hx) (hierContracts.extContract x hx) := by
  intro x hx
  have hxeq : x = extInc := by
    rw [hierTop_check_externs] at hx
    simpa using hx
  subst hxeq
  refine
    { Inv := fun _ => True
      inv_reset := fun _ _ _ _ => trivial
      inv_preserve := fun _ _ _ _ _ => trivial
      ensures_holds := fun _ inp _ _ => by
        simp only [hierEnv, hierContracts, incContract, portOutVal]
        have hfind : extInc.ports.attach.find?
            (fun p => p.val.dir == .output && p.val.name == "y") =
            some ⟨⟨p0, .output, "y", .bits 3⟩, by simp [extInc]⟩ := by
          simp [extInc]
        rw [hfind]
        simp [extIncModel] }

/-- Composes `hierEnv` and `ext_satisfies` through `hierarchical_step_trace_ensures`. -/
theorem hier_trace_sound
    (hMod : ∀ m hm, OpaqueModuleObligations hierTop.design m hm (hierContracts.modContract m hm)
      (childContractFor hierTop.design hierContracts m hm))
    (s : State hierTop.design hierEnv hierTop.module hierTop.member)
    (r : Input hierTop.module) (evr : Event)
    (hr : (hierContracts.modContract hierTop.module hierTop.member).reset r evr)
    (trace : List (Input hierTop.module × Event))
    (hreq : ∀ st ∈ trace, (hierContracts.modContract hierTop.module hierTop.member).requires st.1) :
    ∀ p ∈ (trace.map Prod.fst).zip
        (stepRun hierTop.design hierEnv hierTop.module hierTop.member
          (Core.Semantics.step hierTop.design hierEnv hierTop.module hierTop.member s r evr).1
          trace),
      (hierContracts.modContract hierTop.module hierTop.member).ensures p.1 p.2 :=
  hierarchical_step_trace_ensures hierTop.design hierEnv hierContracts ext_satisfies hMod
    hierTop.module hierTop.member s r evr hr trace hreq

end Silicon.Contract.Test.Hierarchy
