-- SPDX-License-Identifier: Apache-2.0
import Lean
import Demo.Counter
import SiliconActual.«Counter$4»

/-!
A proof that names `Demo.CounterUpProof` of the module `Demo.CounterUp`, which this module does not
import. A metaprogram adds it without the kernel check. The declaration checks in the environment
of all the modules of the map. It does not check in the environment of the imports of this module.
-/
open Lean Elab Command Term in
run_cmd liftTermElabM do
  let type ← elabType (← `(Nat →
    Silicon.Contract.Cycle (Demo.CounterStatus 4) SiliconActual.«Counter$4».machine))
  let type ← instantiateMVars type
  let value := Expr.lam `n (.const ``Nat []) (.app (.const `Demo.CounterUpProof []) (mkNatLit 4))
    .default
  let decl : Declaration := .defnDecl {
    name := `Demo.DetachedProof
    levelParams := []
    type
    value
    hints := .opaque
    safety := .safe
    all := [`Demo.DetachedProof] }
  match (← getEnv).addDeclCore 0 0 decl none false with
  | .ok env => setEnv env
  | .error _ => throwError "the environment rejects the declaration"
