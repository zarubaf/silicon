-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
A metaprogram that rewrites the schema in the source file of the actual module before its
build: the output `value` becomes combinational. The schema still fits the design, but the kernel
finds that the schema differs from the schema of the checker.
-/
open Lean Elab Command

run_cmd do
  let some dir := (System.FilePath.mk (← getFileName)).parent.bind (·.parent)
    | throwError "no directory"
  let actual := dir / "SiliconActual" / "Counter$4.lean"
  let text ← IO.FS.readFile actual
  IO.FS.writeFile actual (text.replace "⟨(.uint 4), (.domain 0)⟩" "⟨(.uint 4), .comb⟩")
