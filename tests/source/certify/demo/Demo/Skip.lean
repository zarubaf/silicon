-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
A metaprogram that adds a false theorem without the kernel check. The kernel replay of the
checker rejects it.
-/
open Lean Elab Command

def Demo.badDecl : Declaration := .thmDecl {
  name := `Demo.bad
  levelParams := []
  type := .const ``False []
  value := .const ``True.intro []
  all := [`Demo.bad] }

set_option debug.skipKernelTC true in
run_cmd liftCoreM (addDecl Demo.badDecl)
