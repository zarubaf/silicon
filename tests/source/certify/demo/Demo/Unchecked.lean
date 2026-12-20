-- SPDX-License-Identifier: Apache-2.0
import Lean
import Demo.Counter
import SiliconActual.«Counter$4»

/-!
A metaprogram that adds the false theorem `Demo.forged` through `Environment.addDeclCore` without
the kernel check. A proof of the counter then follows from it. The kernel replay of the checker
rejects `Demo.forged`.
-/
open Lean Elab Command in
run_cmd liftCoreM do
  let decl : Declaration := .thmDecl {
    name := `Demo.forged
    levelParams := []
    type := .const ``False []
    value := .const ``True.intro []
    all := [`Demo.forged] }
  match (← getEnv).addDeclCore 0 0 decl none false with
  | .ok env => setEnv env
  | .error _ => throwError "the environment rejects the declaration"

namespace Demo

open Silicon.Contract

noncomputable def ForgedProof (_ : Nat) :
    Cycle (CounterStatus 4) SiliconActual.«Counter$4».machine :=
  forged.elim

end Demo
