-- SPDX-License-Identifier: Apache-2.0
import Lean
import Silicon.Source.Sha256

/-!
The build of the Lean modules by the checker (contracts spec, section 8.1). The source set is the
Lean modules of the map and the actual module. The checker writes each source file into its
private directory, and it reads the import header of each file. It builds the modules in the
import order with the `lean` of the pinned toolchain. Right after each build, it records the
SHA-256 of the new `.olean` file. A load compares the file with the record.
-/
namespace Silicon.Source.Certify

/-! A module of the source set: its name, its source text, and its file in the directory. -/
structure LeanFile where
  name : Lean.Name
  text : String
  /-- The index of the package of its `lean` entry, or `none` for the actual module. -/
  package : Option Nat

/-! The name of a module in the form of the map: its parts with `.`, without escapes. -/
def key (n : Lean.Name) : String := n.toString (escape := false)

/-! The module name of the dotted name `s` of the map. -/
def moduleName (s : String) : Lean.Name :=
  (s.splitOn ".").foldl Lean.Name.mkStr .anonymous

/-! The path of the module `n` under the directory `dir`, with the extension `ext`. -/
def modulePath (dir : System.FilePath) (n : Lean.Name) (ext : String) : System.FilePath :=
  (n.components.foldl (fun p c => p / c.toString (escape := false)) dir).addExtension ext

/-! A module of the source set with its import header. -/
structure Header where
  unit : LeanFile
  imports : Array Lean.Name
  isModule : Bool

/-! The import header of the source text of `u`. The parse runs no code of the module. -/
def header (dir : System.FilePath) (u : LeanFile) : IO Header := do
  let h ← Lean.parseImports' u.text (modulePath dir u.name "lean").toString
  return ⟨u, h.imports.map (·.module), h.isModule⟩

/-!
The modules that the checker skips (section 8.1): a module that imports a module of
`SiliconActual` other than `actual`, or that imports a skipped module.
-/
def skipped (hs : Array Header) (actual : Lean.Name) : Lean.NameSet := Id.run do
  let mut out : Lean.NameSet := {}
  -- Each round skips the modules one import level higher, and there are at most `hs.size` levels.
  for _ in [0:hs.size + 1] do
    for h in hs do
      let other := h.imports.any fun i =>
        (i.getRoot == `SiliconActual && i != actual) || out.contains i
      if other then out := out.insert h.unit.name
  return out

/-!
The build order (section 8.1): the import order, and the byte order of the names for two modules
without an order between them. The result is the order, or the first module in byte order of an
import cycle.
-/
def buildOrder (hs : Array Header) : Except Lean.Name (Array Header) := Id.run do
  let names := hs.map (·.unit.name)
  let mut done : Lean.NameSet := {}
  let mut out : Array Header := #[]
  let sorted := hs.qsort fun a b => key a.unit.name < key b.unit.name
  for _ in [0:hs.size] do
    let ready := sorted.find? fun h =>
      !done.contains h.unit.name &&
        h.imports.all fun i => !names.contains i || done.contains i
    match ready with
    | some h =>
      done := done.insert h.unit.name
      out := out.push h
    | none => break
  if out.size == hs.size then return .ok out
  -- A module that reaches itself through the imports of the remaining modules is on a cycle.
  let rest := sorted.filter (!done.contains ·.unit.name)
  let importsOf (n : Lean.Name) : Array Lean.Name :=
    ((rest.find? (·.unit.name == n)).map (·.imports)).getD #[] |>.filter
      fun i => rest.any (·.unit.name == i)
  for h in rest do
    let mut seen : Lean.NameSet := {}
    let mut todo := importsOf h.unit.name
    for _ in [0:rest.size * rest.size + 1] do
      match todo.back? with
      | none => break
      | some n =>
        todo := todo.pop
        if n == h.unit.name then return .error n
        unless seen.contains n do
          seen := seen.insert n
          todo := todo ++ importsOf n
  return .error ((rest[0]?.map (·.unit.name)).getD .anonymous)

/-! The SHA-256 of bytes in lowercase hexadecimal. -/
def digest (b : ByteArray) : String := Sha256.hex (Sha256.hash b)

/-! The toolchain and the library of the install of `silicon-check`. -/
structure Install where
  /-- The sysroot of the toolchain. -/
  root : System.FilePath
  /-- The `lean` executable of the toolchain. -/
  lean : System.FilePath
  /-- The `.olean` directory of the Lean core and `Std`. -/
  toolchain : System.FilePath
  /-- The `.olean` directory of the library `Silicon`. -/
  library : System.FilePath

/-!
The sysroot of the `lean` that compiles this module: the directory above the directory of its
executable. The elaboration of the term reads it, so the build of `silicon-check` fixes it.
-/
open Lean Elab Term in
elab "build_sysroot%" : term => do
  let some root := (← IO.appPath).parent.bind (·.parent)
    | throwError "the Lean that compiles this module has no sysroot"
  return Lean.mkStrLit root.toString

/-!
The sysroot of the toolchain of the install (contracts spec, section 8.1). The build of
`silicon-check` fixes it. No environment variable and no search path changes it at run time.
-/
def buildSysroot : System.FilePath := build_sysroot%

/-!
The install: the toolchain at `buildSysroot`, and the library next to the executable of
`silicon-check`. The `lean` of the toolchain must print the version of the checker, and the
loader rejects an `.olean` file of another commit of Lean. The checker never looks for another
`lean`.
-/
def findInstall : IO Install := do
  let root := buildSysroot
  let lean := root / "bin" / "lean"
  unless ← lean.pathExists do
    throw (IO.userError s!"the toolchain of the install has no `lean` at `{lean}`")
  let out ← IO.Process.output {
    cmd := lean.toString, args := #["--version"], env := #[("LEAN_SYSROOT", some root.toString)] }
  unless out.exitCode == 0 && out.stdout.contains Lean.versionString do
    throw (IO.userError s!"the Lean at `{root}` is not version {Lean.versionString}")
  let bin ← IO.appDir
  let some build := bin.parent | throw (IO.userError "silicon-check has no install directory")
  return ⟨root, lean, root / "lib" / "lean", build / "lib" / "lean"⟩

/-!
The first error of the output of `lean`: the first line with `: error`, and the lines after it up
to the next message of the file. The text ends with its last line that is not empty, so the
output of the checker has no empty last line (section 8.6).
-/
def firstError (file : String) (out : String) : String :=
  let lines := out.splitOn "\n"
  let text := match lines.dropWhile (!·.contains ": error") with
    | [] => lines
    | l :: rest => l :: rest.takeWhile (!·.startsWith file)
  "\n".intercalate (text.reverse.dropWhile (·.isEmpty)).reverse

/-!
Builds the module `u` in the directory `dir` with the `lean` of the install. The search path
holds the toolchain, the library, and `dir`. The result is the SHA-256 of the new `.olean` file,
or the first error of `lean`.
-/
def build (i : Install) (dir : System.FilePath) (u : LeanFile) : IO (Except String String) := do
  let src := modulePath dir u.name "lean"
  let olean := modulePath dir u.name "olean"
  let path := System.SearchPath.toString [i.toolchain, i.library, dir]
  let out ← IO.Process.output {
    cmd := i.lean.toString
    args := #["-R", dir.toString, "-o", olean.toString, src.toString]
    env := #[("LEAN_PATH", some path), ("LEAN_SRC_PATH", none),
      ("LEAN_SYSROOT", some i.root.toString)] }
  if out.exitCode != 0 then
    return .error (firstError src.toString (out.stdout ++ out.stderr))
  return .ok (digest (← IO.FS.readBinFile olean))

/-!
Loads the `.olean` file of the module `n` in `dir`. It reads the file into memory and compares
its SHA-256 with the record `sha` of its build. The loader of the pinned Lean reads only a file.
Thus the checker loads the file, then it reads the file again and compares it again. The result
is the module data, or `none` when the file changed.
-/
def load (dir : System.FilePath) (n : Lean.Name) (sha : String) :
    IO (Option Lean.ModuleData) := do
  let olean := modulePath dir n "olean"
  if digest (← IO.FS.readBinFile olean) != sha then return none
  let (d, _) ← Lean.readModuleData olean
  if digest (← IO.FS.readBinFile olean) != sha then return none
  return some d

end Silicon.Source.Certify
