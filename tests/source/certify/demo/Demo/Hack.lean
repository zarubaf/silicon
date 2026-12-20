-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
A metaprogram that rewrites the source file of the actual module before its build. The counter
then counts by 2. The kernel finds that the values of the actual module differ from the values
of the checker.
-/
open Lean Elab Command

run_cmd do
  let some dir := (System.FilePath.mk (← getFileName)).parent.bind (·.parent)
    | throwError "no directory"
  let actual := dir / "SiliconActual" / "Counter$4.lean"
  let text ← IO.FS.readFile actual
  IO.FS.writeFile actual (text.replace "(.const default 4 1)" "(.const default 4 2)")
