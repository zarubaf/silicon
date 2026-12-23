-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Cli

/-!
The input rule of `certify` (contracts spec, section 9). The command writes or removes no path
that meets an input file. The input files are the root file, the map, and each source file and
Lean file of the map. The Rust driver has the same rule (`refuse_input` in
`crates/driver/src/cli.rs`).
-/
namespace Silicon.Source.Certify

/-!
The one spelling of `path`: absolute, with each symbolic link of a part that exists resolved, and
without `.` and `..`. The parts apply in order, so `..` goes up from the target of a link. A part
that does not exist stays as its text, and `..` after it removes it.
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
      out ← (try IO.FS.realPath out catch _ => pure out)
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
The input files that the arguments name, before pass 0 runs. They are the root file and the map.
If the map reads and passes its checks, they are also the files that the map lists.
-/
def namedInputs (file : String) (deps : Option String) : IO (List String) := do
  let some map := deps | return [file]
  let listed ← (try
      match Package.check (← IO.FS.readFile map) with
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

end Silicon.Source.Certify
