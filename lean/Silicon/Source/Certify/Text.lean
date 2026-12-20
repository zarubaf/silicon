-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Print

/-!
The text of the certificate `OUT.cert` (contracts spec, section 9). It is one S-expression with
one field on each line, with an indent of 2 spaces, and it ends with one LF. It holds no time and
no host path, so two runs on equal inputs give equal bytes.
-/
namespace Silicon.Source.Certify

/-! The digests of a certificate: each one is 64 lowercase hexadecimal digits. -/
structure Digests where
  checker : String
  library : String
  map : String
  sil : String
  schema : String
  actual : String
  /-- The digest of the root file. -/
  root : String
  /-- The path in the map and the digest of each package file. -/
  files : List (String × String)
  /-- The module name and the digest of each Lean source file of the map. -/
  leans : List (String × String)

/-! The fields of a certificate before its digests. -/
structure Claim where
  top : String
  /-- The part `(contract TOKEN "N.C" ARGS)` of the line of `contract`. -/
  contract : String
  /-- The part `(proof TOKEN "M.P" ARGS)` of the line of `contract`. -/
  proof : String
  machine : String
  axioms : List String
  toolchain : String

/-! The pairs `ps` in the byte order of their first parts. -/
def byFirst (ps : List (String × String)) : List (String × String) :=
  ps.mergeSort fun a b => a.1 ≤ b.1

/-!
The text of the library digest (section 9): one line for each `.olean` file of the library. A
line has the module name, a space, and the SHA-256 of the file. The lines sort by module name.
-/
def libraryText (files : List (String × String)) : String :=
  String.join ((byFirst files).map fun (n, d) => s!"{n} {d}\n")

/-! The text of the certificate (section 9). -/
def certificateText (c : Claim) (d : Digests) : String :=
  let q := Print.quote
  let fields := [
    s!"(top {q c.top})",
    "(profile cycle)",
    "(policy base)",
    c.contract,
    c.proof,
    s!"(machine {q c.machine})",
    Print.node "axioms" ((c.axioms.mergeSort (· ≤ ·)).map q),
    s!"(toolchain {q c.toolchain})",
    s!"(digest checker {d.checker})",
    s!"(digest library {d.library})",
    s!"(digest map {d.map})",
    s!"(digest sil {d.sil})",
    s!"(digest schema {d.schema})",
    s!"(digest actual {d.actual})",
    s!"(digest file root {d.root})"] ++
    (byFirst d.files).map (fun (p, h) => s!"(digest file {q p} {h})") ++
    (byFirst d.leans).map (fun (n, h) => s!"(digest lean {q n} {h})")
  "(certificate 1" ++ String.join (fields.map ("\n  " ++ ·)) ++ ")\n"

end Silicon.Source.Certify
