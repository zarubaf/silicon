-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Certify

/-!
These tests check the parts of the checker `certify` that need no build (contracts spec, sections
6.2, 8, and 9). They check the `Expr` of each row of the argument table and the build order. They
also check the skip of a module and the text of the certificate.
-/
namespace Silicon.Source.Test.Certify

open Silicon.Source Silicon.Source.Certify

/-! A structure of the row "Another structure", with a field that depends on an earlier one. -/
structure Config where
  width : Nat
  init : BitVec width
  name : String

structure Proofy where
  n : Nat
  ok : n = n

def takes (_ : Bool) (n : Nat) (_ : Int) (_ : BitVec 4) (_ : String) (_ : Unit)
    (_ : Vector Bool 2) (_ : Nat × Bool × String) (_ : Config) : Nat := n

def implicitTakes {n : Nat} (_ : BitVec n) : Nat := n

def optTakes (n : Nat := 3) : Nat := n

def universeTakes.{u} (α : Sort u) : Sort u := α

def propTakes (_ : Proofy) : Nat := 0

def bits (w n : Nat) : Value := .uint w (BitVec.ofNat w n)

def good : List Value := [.bool true, .int 3, .int (-2), bits 4 9, .str "x", .unit,
  .array .bool #[.bool true, .bool false], .tuple #[.int 1, .bool false, .str "y"],
  .record .bool #[.int 8, bits 8 255, .str "c"]]

/-! The result of `applicationExpr` on the environment of this file: `ok` or the reason. -/
def check (name : Lean.Name) (args : List Value) : Lean.MetaM String := do
  match applicationExpr (← Lean.getEnv).toKernelEnv name args with
  | .ok e =>
    -- The kernel must accept the term: its type is the type after the arguments.
    let _ ← Lean.Meta.inferType e
    match Lean.Kernel.isDefEq (← Lean.getEnv) {} e e with
    | .ok true => return "ok"
    | _ => return "kernel"
  | .error why => return why

/-! Checks that `name` applied to `args` gives `want`: `ok`, or a prefix of the reason. -/
def expect (name : Lean.Name) (args : List Value) (want : String) : Lean.MetaM Unit := do
  let got ← check name args
  unless got.startsWith want do
    throwError s!"{name}: expected `{want}`, got `{got}`"

#eval expect ``takes good "ok"
/- A value of one kind never fits a row of another kind. -/
#eval expect ``takes [.int 1] "an integer does not fit"
#eval expect ``takes [.bool true, .int (-1)] "an integer does not fit"
#eval expect ``takes [.bool true, .int 1, .int 1, bits 5 1] "a `UInt[5]` does not fit"
#eval expect ``takes [.bool true, .int 1, .int 1, .int 1] "an integer does not fit"
#eval expect ``takes [.bool true, .int 1, .int 1, bits 4 1, .str "", .unit,
  .array .bool #[.bool true]] "an array does not fit"
/- A tuple of one element matches no row. -/
#eval expect ``takes [.bool true, .int 1, .int 1, bits 4 1, .str "", .unit,
  .array .bool #[.bool true, .bool true], .tuple #[.int 1]] "a tuple does not fit"
#eval expect ``takes ((good.take 8) ++ [.record .bool #[.int 8, bits 8 1]])
  "the record has fewer values"
#eval expect ``takes ((good.take 8) ++ [.record .bool #[.int 8, bits 7 1, .str ""]])
  "a `UInt[7]` does not fit"
#eval expect ``takes (good ++ [.int 1]) "`Silicon.Source.Test.Certify.takes` takes fewer"
#eval expect ``implicitTakes [bits 4 1] "a binder of"
#eval expect ``optTakes [.int 1] "a binder of"
#eval expect ``universeTakes [.unit] "`Silicon.Source.Test.Certify.universeTakes` has a universe"
#eval expect ``propTakes [.record .bool #[.int 1, .record .bool #[]]] "a field of"
#eval expect `missing [] "`missing` is not a declaration"

/-! The import headers of three modules: `B` imports `A`, and `C` imports a foreign actual. -/
def hdr (n : String) (is : List String) : Header :=
  ⟨⟨moduleName n, "", some 0⟩, (is.map moduleName).toArray, false⟩

def names (hs : Array Header) : List String := hs.toList.map (key ·.unit.name)

#guard (match buildOrder #[hdr "D.B" ["D.A"], hdr "D.A" ["Init"], hdr "D.C" []] with
  | .ok o => names o == ["D.A", "D.B", "D.C"]
  | .error _ => false)
#guard (match buildOrder #[hdr "D.B" ["D.A"], hdr "D.A" ["D.C"], hdr "D.C" ["D.B"]] with
  | .ok _ => false
  | .error n => key n == "D.A")
#guard (skipped #[hdr "D.P" ["SiliconActual.X"], hdr "D.Q" ["D.P"], hdr "D.R" ["SiliconActual.Y"]]
  (moduleName "SiliconActual.Y")).toList.map key == ["D.P", "D.Q"] ||
  (skipped #[hdr "D.P" ["SiliconActual.X"], hdr "D.Q" ["D.P"], hdr "D.R" ["SiliconActual.Y"]]
  (moduleName "SiliconActual.Y")).toList.map key == ["D.Q", "D.P"]
#guard key (Lean.Name.mkStr `SiliconActual "Counter$4") == "SiliconActual.Counter$4"
#guard (Lean.Name.mkStr `SiliconActual "Counter$4").toString == "SiliconActual.«Counter$4»"
#guard (modulePath "OUT.lean" (moduleName "Demo.Counter") "olean").toString ==
  "OUT.lean/Demo/Counter.olean"
#guard firstError "f.lean" "f.lean:1:1: warning: w\nf.lean:2:3: error: bad\n  more\nf.lean:3:1: e"
  == "f.lean:2:3: error: bad\n  more"
/-! The first error ends with its last line that is not empty, also for an output without one. -/
#guard firstError "f.lean" "f.lean:2:3: error: bad\n  more\n\n" == "f.lean:2:3: error: bad\n  more"
#guard firstError "f.lean" "no message\n" == "no message"
/-! The `C006` text of a proof that a skipped module of its package can hold (section 8.6). -/
#guard proofSkippedText "D.P" "demo" "D.Proof" "P" "SiliconActual.«M$8»" ==
  "`D.P` is not a declaration of a built Lean module of the package `demo`; the run skips " ++
  "`D.Proof`, which holds the name `P` and depends on the actual module of another top; write " ++
  "a proof about `SiliconActual.«M$8»`, certify the top of the skipped module, or fix the path"
/-! The checker names a skipped module only if its text holds the name as a whole word. -/
#guard holdsWord "def CountProof (_ : Nat) : Cycle" "CountProof"
#guard holdsWord "theorem x : P" "P"
#guard holdsWord "open D in\nP'" "P'"
#guard !holdsWord "def CountProofs := 1" "CountProof"
#guard !holdsWord "def MyCountProof := 1" "CountProof"
#guard !holdsWord "def x := 1" ""
/-! A detail text prints up to its last line that is not empty, so no output ends with one. -/
#guard detailLines "a\n  b\n\n" == ["a", "  b"]
#guard detailLines "a\n\nb" == ["a", "", "b"]
#guard detailLines "a" == ["a"]

/-! The certificate of section 9, with short digests. -/
#guard certificateText
  { top := "Counter$4", contract := "(contract (package \"demo\") \"Demo.C\" ((int 4)))",
    proof := "(proof (package \"demo\") \"Demo.P\" ((int 4)))",
    machine := "SiliconActual.«Counter$4».machine",
    axioms := ["propext", "Quot.sound", "Classical.choice"],
    toolchain := "4.x.y" }
  { checker := "c", library := "l", map := "m", sil := "s", schema := "h", actual := "a",
    root := "r", files := [("z/lib.si", "2"), ("demo/lib.si", "1")],
    leans := [("Demo.P", "4"), ("Demo.Counter", "3")] } ==
  "(certificate 1\n  (top \"Counter$4\")\n  (profile cycle)\n  (policy base)\n" ++
  "  (contract (package \"demo\") \"Demo.C\" ((int 4)))\n" ++
  "  (proof (package \"demo\") \"Demo.P\" ((int 4)))\n" ++
  "  (machine \"SiliconActual.«Counter$4».machine\")\n" ++
  "  (axioms \"Classical.choice\" \"Quot.sound\" \"propext\")\n" ++
  "  (toolchain \"4.x.y\")\n  (digest checker c)\n  (digest library l)\n  (digest map m)\n" ++
  "  (digest sil s)\n  (digest schema h)\n  (digest actual a)\n  (digest file root r)\n" ++
  "  (digest file \"demo/lib.si\" 1)\n  (digest file \"z/lib.si\" 2)\n" ++
  "  (digest lean \"Demo.Counter\" 3)\n  (digest lean \"Demo.P\" 4))\n"
#guard libraryText [("Silicon.Contract", "b"), ("Silicon.Core.Syntax", "a")] ==
  "Silicon.Contract b\nSilicon.Core.Syntax a\n"

/-! The build fixes the toolchain of the install: it holds the `lean` that compiles this file. -/
#eval show IO Unit from do
  unless ← (buildSysroot / "bin" / "lean").pathExists do
    throw (IO.userError s!"no `lean` at the sysroot `{buildSysroot}` of the build")

end Silicon.Source.Test.Certify
