-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
The command `kernel_rfl n : ∀ xs, l = r` adds the theorem `n` with the proof
`fun xs => Eq.refl l`. The elaborator does not compare `l` and `r`. Only the kernel compares them,
so a step of an actual machine reduces with the speed of the kernel. The checker replays the
theorem in the kernel again.
-/
namespace CounterSpec

open Lean Elab Command Term Meta

syntax (name := kernelRfl) "kernel_rfl " ident " : " term : command

/-! The elaborator of `kernel_rfl`. -/
@[command_elab kernelRfl] def elabKernelRfl : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[1].getId
  liftTermElabM do
    let type ← elabType stx[3]
    synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    if type.hasMVar || type.hasFVar then throwError "kernel_rfl: the statement has a hole"
    let value ← forallTelescope type fun xs body => do
      let some (_, lhs, _) := body.eq? | throwError "kernel_rfl: the statement is no equality"
      mkLambdaFVars xs (← mkEqRefl lhs)
    addDecl (.thmDecl { name, levelParams := [], type, value })

end CounterSpec
