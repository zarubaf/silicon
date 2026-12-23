-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Cli

/-!
The file rules of `certify` (contracts spec, section 9). The command removes only a file that it
can show to be its own (`foreign`). It clears only a directory `OUT.lean` that it can show to be
its own (`foreignDir`). It also writes or removes no path that meets an input file.
The input files are the root file, the map, and each source file and Lean file of the map. The
Rust driver has the same rules (`refuse_input`, `refuse_foreign`, and `refuse_foreign_folder` in
`crates/driver/src/cli.rs`).
-/
namespace Silicon.Source.Certify

/-!
Whether no file is at `path`: the path or a directory of it does not exist. Another failure of
the question, for example a directory without permission, is an error.
-/
def missing (path : System.FilePath) : IO Bool := do
  try
    let _ ← path.symlinkMetadata
    return false
  catch e =>
    match e with
    | .noFileOrDirectory .. => return true
    | .inappropriateType .. => return true
    | _ => throw e

/-!
The one spelling of `path`: absolute, with each symbolic link of a part that exists resolved, and
without `.` and `..`. The parts apply in order, so `..` goes up from the target of a link. A part
that does not exist stays as its text, and `..` after it removes it. A part that exists and does
not resolve is an error, so no rule passes a path that the command cannot see.
-/
def resolved (path : System.FilePath) : IO System.FilePath := do
  let folder ← IO.currentDir
  let absolute := if path.isAbsolute then path else folder / path
  let mut out : System.FilePath := "/"
  for part in absolute.components do
    if part == ".." then
      out := out.parent.getD "/"
    else if part != "" && part != "." then
      out := out / part
      let real? ← (try some <$> IO.FS.realPath out catch _ => pure none :
        IO (Option System.FilePath))
      match real? with
      | some real => out := real
      | none =>
        unless ← missing out do
          throw (IO.userError s!"{out}: the command cannot resolve the path")
  return out

/-!
How the resolved path `path` meets the resolved file `input`: it is the file, it is a directory
above the file, or it lies under the file. `none` when the two are apart.
-/
def meets (path input : System.FilePath) : Option String :=
  let (p, i) := (path.components, input.components)
  if p == i then some "is"
  else if p.isPrefixOf i then some "holds"
  else if i.isPrefixOf p then some "lies under"
  else none

/-!
The input files that the arguments name, before pass 0 runs. They are the root file and the map,
and the files that the map lists. The list comes from the syntax of the map alone
(`Package.parseMap`). Thus a map that fails a later check of pass 0 still protects its files. A
map that does not read or does not parse lists no file.
-/
def namedInputs (file : String) (deps : Option String) : IO (List String) := do
  let some map := deps | return [file]
  let listed ← (try
      match Package.parseMap (← IO.FS.readFile map) with
      | .ok m => pure ((m.entries.map (·.path) ++ m.leanModules.map (·.path)).toList.map
          (Cli.underMap map))
      | .error _ => pure []
    catch _ => pure [] : IO (List String))
  return file :: map :: listed

/-!
The usage error for the first path of `paths` that meets a file of `inputs`, or `none`. A write
or a delete at such a path would destroy an input.
-/
def refusal (paths inputs : List String) : IO (Option String) := do
  let inputs ← inputs.mapM fun i => return (i, ← resolved ⟨i⟩)
  for path in paths do
    let spelling ← resolved ⟨path⟩
    for (input, file) in inputs do
      if let some how := meets spelling file then
        return some s!"{path}: the output path {how} an input file: {input}"
  return none

/-!
Whether `start`, the first bytes of a file, is the header of a certificate (contracts spec,
section 9). The header is the bytes `(certificate `, the digits of a format version, and an LF.
Each version counts, so the header also knows a certificate of another format version.
-/
def certificateHeader (start : ByteArray) : Bool :=
  let magic := "(certificate ".toUTF8.toList
  let digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
  let rest := start.toList.drop magic.length
  start.toList.take magic.length == magic && rest.head?.any digit &&
    (rest.dropWhile digit).head? == some 10

/-!
The usage error for a file at `path` that the command did not write, or `none`. The command
removes only a file that it can show to be its own: a file with the header of a certificate.
With `stopped`, an empty file is the rest of a stopped write, and it is a file of the command
too. No file at `path` is `none`.
-/
def foreign (path : String) (stopped : Bool := false) : IO (Option String) := do
  unless ← System.FilePath.pathExists ⟨path⟩ do return none
  let start ← IO.FS.withFile ⟨path⟩ .read (·.read 64)
  if certificateHeader start || (stopped && start.isEmpty) then return none
  return some (s!"{path}: the file is not a certificate, and the command removes no file that " ++
    "it did not write; remove the file, or give another output prefix")

/-!
The name of the marker file in the directory `OUT.lean` (contracts spec, section 9). No module
file has this name, because a module file ends with an extension of Lean.
-/
def markerName : String := "silicon-certify.marker"

/-! The bytes of the marker. The `1` is the format version of the directory. -/
def markerText : String := "silicon-certify 1\n"

/-!
Whether `text`, all bytes of a file, is a marker (contracts spec, section 9). A marker is the bytes
`silicon-certify `, the digits of a format version, and an LF, with no other byte. Each version
counts, as for the certificate, so a directory of another checker version stays a directory of
the command.
-/
def isMarker (text : ByteArray) : Bool :=
  let magic := "silicon-certify ".toUTF8.toList
  let digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
  let rest := text.toList.drop magic.length
  text.toList.take magic.length == magic && rest.head?.any digit && rest.dropWhile digit == [10]

/-!
The usage error for a path `dir` that the command did not make, or `none`. The command clears
only a directory that it can show to be its own. Such a directory holds no entry, or its marker is
a regular file with the bytes of a marker (`isMarker`). A directory with an empty marker and no
other entry is the rest of a stopped write of the marker. It is a directory of the command too. A
symbolic link is never one, so no delete goes through a link. No file at `dir` is `none`.
-/
def foreignDir (dir : String) : IO (Option String) := do
  let path : System.FilePath := ⟨dir⟩
  if ← missing path then return none
  let advice := ", or give another output prefix"
  let kind := (← path.symlinkMetadata).type
  if kind == .symlink then
    return some (s!"{dir}: the path is a symbolic link, and the command removes no file behind " ++
      s!"a link; remove the link{advice}")
  if kind != .dir then
    return some (s!"{dir}: the path is not a directory, and the command removes no file that " ++
      s!"it did not write; remove the file{advice}")
  let entries ← path.readDir
  if entries.isEmpty then return none
  let marker := path / markerName
  let file ← (try return (← marker.symlinkMetadata).type == .file catch _ => return false : IO Bool)
  if file then
    -- One byte more than the longest marker that counts shows a file with more bytes.
    let text ← IO.FS.withFile marker .read (·.read 65)
    if (text.size ≤ 64 && isMarker text) || (text.isEmpty && entries.size == 1) then return none
  return some (s!"{dir}: the directory has content and no marker `{markerName}`, and the " ++
    s!"command removes no directory that it did not make; remove the directory{advice}. A " ++
    "directory of a `certify` before the marker needs this one time")

/-!
Makes `dir` the directory of this run: it exists, and it holds only the marker. The caller has
shown with `foreignDir` that the command can clear it. The marker stays while the other entries
go, and it is the first file of a new directory. Thus a run that stops here leaves a directory
that the next run clears. A symbolic link in the directory goes as a link: `removeDirAll` of the
pinned Lean follows no link.
-/
def claimDir (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for entry in ← dir.readDir do
    if entry.fileName != markerName then
      if (← entry.path.symlinkMetadata).type == .dir then IO.FS.removeDirAll entry.path
      else IO.FS.removeFile entry.path
  IO.FS.writeFile (dir / markerName) markerText

end Silicon.Source.Certify
