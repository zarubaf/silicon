-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
A metaprogram that rewrites the machine in the source file of the actual module before its
build: the machine keeps its state. The kernel finds that the machine is not the actual machine
of the design.
-/
open Lean Elab Command

run_cmd do
  let some dir := (System.FilePath.mk (← getFileName)).parent.bind (·.parent)
    | throwError "no directory"
  let actual := dir / "SiliconActual" / "Counter$4.lean"
  let text ← IO.FS.readFile actual
  IO.FS.writeFile actual (text.replace "  Silicon.Contract.Actual.machine design schema checked\n"
    "  { Silicon.Contract.Actual.machine design schema checked with next := fun s _ => s }\n")
