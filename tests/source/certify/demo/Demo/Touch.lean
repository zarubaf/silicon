-- SPDX-License-Identifier: Apache-2.0
import Lean
import Demo.Status

/-!
A metaprogram that appends a byte to the built file of `Demo.Status` after its build. The checker
builds each module before it loads one, so the load of `Demo.Status` finds a changed file.
-/
open Lean Elab Command

run_cmd do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "no directory"
  let h ← IO.FS.Handle.mk (dir / "Status.olean") .append
  h.write (ByteArray.mk #[0])
  h.flush
