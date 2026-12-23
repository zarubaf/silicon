-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Cli
import Silicon.Source.Certify.Term
import Silicon.Source.Certify.Build
import Silicon.Source.Certify.Replay
import Silicon.Source.Certify.Text
import Silicon.Source.Certify.Paths

/-!
The checker `silicon-check certify` (contracts spec, sections 3 and 8). It elaborates the design
and makes the actual module. It builds the Lean modules of the map and the actual module itself
in its private directory `OUT.lean/`. It replays each built module in the kernel. Then it checks
the contract and the proof applications in the kernel, the import rule, and the axiom audit.
Last, it writes the certificate `OUT.cert`. It runs no code of a user module in its own
process: the user metaprograms run only in the build by `lean` (contracts spec, section 2).
-/
namespace Silicon.Source.Certify

open Names

/-! The `C001` text (contracts spec, section 8.6). -/
def noContractText (m : String) : String :=
  s!"the module `{m}` has no contract; add a `conforms` attachment to `{m}`, or certify " ++
    "another module"

/-! The `C003` text "Lean build". -/
def leanBuildText (u : String) : String :=
  s!"the Lean module `{u}` does not build; fix the first Lean error below"

/-! The `C003` text "Built file changed". -/
def builtChangedText (u : String) : String :=
  s!"the built file of the Lean module `{u}` changed after its build; remove the code that " ++
    "writes it"

/-! The `C003` text "Reserved Lean name". -/
def reservedText (u c : String) : String :=
  s!"the Lean module `{u}` declares `{c}`, a name of the compiler or of the toolchain; rename " ++
    "the declaration"

/-! The `C003` text "Name in two modules". -/
def twoModulesText (u v c : String) : String :=
  s!"the Lean modules `{u}` and `{v}` both declare `{c}`; rename one of the two declarations"

/-! The `C003` text "Kernel replay". -/
def replayText (u c : String) : String :=
  s!"the kernel replay of the Lean module `{u}` with its own imports fails at `{c}`; fix the " ++
    "declaration, the import, or the header"

/-! The `C004` text "Actual module". -/
def actualText (u : String) : String :=
  s!"the actual module `{u}` does not have the values of the validated design; check that no " ++
    "metaprogram writes its file, else report a defect of the compiler"

/-! The `C005` text "Contract outside its package". -/
def contractOutsideText (c p : String) : String :=
  s!"`{c}` is not a declaration of the Lean modules of the package `{p}`; declare the " ++
    "contract there, or fix the path"

/-! The `C005` text "Contract application". -/
def contractApplicationText (c m : String) : String :=
  s!"the contract `{c}` is not a `Spec` of the schema of `{m}`; fix the contract or its " ++
    "arguments, see the Lean error below"

/-! The `C006` text "Proof outside its package". -/
def proofOutsideText (c p : String) : String :=
  s!"`{c}` is not a declaration of the Lean modules of the package `{p}`; declare the proof " ++
    "there, or fix the path"

/-!
The `C006` text "Proof in a skipped module". The run skips the module `u` of the package `p`,
whose text holds the name `n`, and `v` is the actual module of the run.
-/
def proofSkippedText (c p u n v : String) : String :=
  s!"`{c}` is not a declaration of a built Lean module of the package `{p}`; the run skips " ++
    s!"`{u}`, which holds the name `{n}` and depends on the actual module of another top; " ++
    s!"write a proof about `{v}`, certify the top of the skipped module, or fix the path"

/-!
Whether `text` holds `word` as a whole word. A word is a longest run of ASCII letters, digits,
`_`, and `'` (section 8.6). The checker builds no skipped module, so it reads only the source text.
-/
def holdsWord (text word : String) : Bool :=
  let part (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''
  let w := word.toList.reverse
  let (last, found) := text.toList.foldl (fun (cur, found) c =>
    if part c then (c :: cur, found) else ([], found || (cur == w && !w.isEmpty))) ([], false)
  found || (last == w && !w.isEmpty)

/-! The `C006` text "Proof application". -/
def proofApplicationText (c : String) : String :=
  s!"the proof `{c}` does not have the type `Cycle` of the contract and the actual machine; " ++
    "fix the proof, see the Lean error below"

/-! The `C007` text "Import rule". -/
def importRuleText (u v : String) : String :=
  s!"the contract module `{u}` imports `{v}`, which is the actual module, a proof, or the " ++
    "core; remove this import"

/-! The `C008` text "Axiom audit". -/
def axiomText (c x : String) : String :=
  s!"the proof `{c}` uses the axiom `{x}`, which the base policy does not allow; remove the " ++
    "axiom, `sorry`, or `native_decide`"

/-! The axioms of the base policy (contracts spec, section 10). -/
def basePolicy : List Lean.Name := [``propext, ``Quot.sound, ``Classical.choice]

/-! The roots of the names of the compiler: a built module declares none (section 8.2). -/
def reservedRoots : List Lean.Name := [`Silicon, `SiliconCertificate, `SiliconActual]

/-! The modules whose names the toolchain and the library `Silicon` declare (section 8.2). -/
def installRoots : Array Lean.Name := #[`Init, `Std, `Lean, `Lake, `Silicon]

/-!
The modules that the import closure of a contract module must not hold (section 8.4): a module of
the core, of the source, or `Silicon.Contract.Actual`.
-/
def coreModule (n : Lean.Name) : Bool :=
  [`Silicon.Core, `Silicon.Source, `Silicon.Contract.Actual].any (·.isPrefixOf n)

/-!
A failure of a run: an error with its detail lines, or an outcome of the front end on its
workspace. A position of an error of the checker is in the root file.
-/
inductive Stop where
  | checker (e : Error) (detail : List String)
  | outcome (w : Cli.Files) (o : Cli.Outcome)

abbrev M := ExceptT Stop IO

/-! Stops the run with the code `c` at `p`, the message `msg`, and the detail lines. -/
def stop (c : ErrorCode) (p : Pos) (msg : String) (detail : List String := []) : M α :=
  throw (.checker ⟨c, p, msg⟩ detail)

/-! The state of a run after its build and its replay. -/
structure Built where
  install : Install
  /-- The built modules in build order, with their headers. -/
  order : Array Header
  /-- The skipped modules in map order, with their headers (section 8.1). -/
  skipped : Array Header
  /-- The data of each built module. -/
  data : Std.HashMap Lean.Name Lean.ModuleData
  /-- The import headers of the modules of the install, from the environment of its names. -/
  installHeaders : Std.HashMap Lean.Name (Array Lean.Name)

/-! The headers of the built modules by name. -/
def Built.importsOf (b : Built) (n : Lean.Name) : Array Lean.Name :=
  match b.order.find? (·.unit.name == n) with
  | some h => h.imports
  | none => (b.installHeaders.get? n).getD #[]

/-! The import closure of the modules `ns` (each module included), in no order. -/
def Built.closure (b : Built) (ns : List Lean.Name) : Lean.NameSet := Id.run do
  let mut seen : Lean.NameSet := {}
  let mut todo := ns.toArray
  -- Each step takes one entry off the list. A module adds its imports once, when the walk first
  -- sees it, so the entries are at most the roots and one for each import of each module.
  let edges := b.order.foldl (· + ·.imports.size) 0 +
    b.installHeaders.fold (fun k _ is => k + is.size) 0
  for _ in [0:edges + ns.length + 1] do
    let some n := todo.back? | break
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      todo := todo ++ b.importsOf n
  return seen

/-!
The replayed environment of the import closure of the built modules `ns` (section 8.2). The
modules of the install come from the install. Each built module of the closure comes from the
kernel replay.
The kernel checks each declaration of the module `check`. The other built modules passed their
own replay before, so their declarations enter without a second check. The result is the
environment, or the declaration that fails.
-/
def Built.env (b : Built) (ns : List Lean.Name) (check : Option Lean.Name := none) :
    IO (Except ReplayFail (Lean.Environment × Lean.Kernel.Environment)) := do
  let closure := b.closure ns
  let built := b.order.filter (closure.contains ·.unit.name)
  let roots := built.foldl (fun (acc : Array Lean.Name) h =>
    acc ++ h.imports.filter fun i => !b.data.contains i && !acc.contains i) #[]
  let base ← Lean.importModules (roots.map fun n => { module := n }) {}
  let mods := built.filterMap (b.data.get? ·.unit.name)
  match ← replay base.toKernelEnv mods (check.bind fun c => built.findIdx? (·.unit.name == c)) with
  | .ok env => return .ok (base, env)
  | .error e => return .error e

/-! Adds a definition with the kernel. The result is the environment or the kernel message. -/
def define (env : Lean.Kernel.Environment) (n : Lean.Name) (ty value : Lean.Expr) :
    IO (Except String Lean.Kernel.Environment) := do
  let d : Lean.DefinitionVal :=
    { name := n, levelParams := [], type := ty, value, hints := .abbrev, safety := .safe,
      all := [n] }
  match env.addDecl {} (.defnDecl d) with
  | .ok env => return .ok env
  | .error e => return .error (← kernelText e)

/-! Adds the theorem `n : lhs = rhs` of the universe `u` with the proof `Eq.refl`. -/
def reflTheorem (env : Lean.Kernel.Environment) (n : Lean.Name) (u : Lean.Level)
    (ty lhs rhs : Lean.Expr) : IO (Except String Lean.Kernel.Environment) := do
  let t : Lean.TheoremVal :=
    { name := n, levelParams := [], type := Lean.mkApp3 (.const ``Eq [u]) ty lhs rhs,
      value := Lean.mkApp2 (.const ``Eq.refl [u]) ty lhs, all := [n] }
  match env.addDecl {} (.thmDecl t) with
  | .ok env => return .ok env
  | .error e => return .error (← kernelText e)

/-! The name of a module or a constant in the form of `Name.toString`, for a message. -/
def nameOf (n : Lean.Name) : String := n.toString

/-! The source set of a run: the Lean modules of the map and the actual module. -/
def sourceSet (i : Cli.Inputs) (actual : Lean.Name) (text : String) : Array LeanFile := Id.run do
  let mut out : Array LeanFile := #[]
  let mut k := 0
  for e in i.map.leans do
    for m in e.modules do
      out := out.push ⟨moduleName m.name, ((i.leans[k]?).map (·.2)).getD "", some e.index⟩
      k := k + 1
  return out.push ⟨actual, text, none⟩

/-!
Steps 3 and 4 of `certify` (sections 8.1 and 8.2). They are the build in `dir`, the load of each
built file, the name checks, and the kernel replay of each built module. A failure is `C003` at
`pos`.
-/
def buildAll (dir : System.FilePath) (files : Array LeanFile) (actual : Lean.Name) (pos : Pos) :
    M (Built × Std.HashMap Lean.Name Lean.Kernel.Environment) := do
  let install ← findInstall
  Lean.searchPathRef.set [install.toolchain, install.library]
  for u in files do
    let path := modulePath dir u.name "lean"
    if let some p := path.parent then IO.FS.createDirAll p
    IO.FS.writeFile path u.text
  let hs ← (files.mapM (header dir) : IO (Array Header))
  let skip := skipped hs actual
  let order ← match buildOrder (hs.filter (!skip.contains ·.unit.name)) with
    | .ok o => pure o
    | .error n => stop .C003 pos (leanBuildText (nameOf n)) ["the module is on an import cycle"]
  let mut shas : Std.HashMap Lean.Name String := {}
  for h in order do
    if h.isModule then
      stop .C003 pos (leanBuildText (nameOf h.unit.name))
        ["the checker builds no file with the header `module`"]
    match ← build install dir h.unit with
    | .ok sha => shas := shas.insert h.unit.name sha
    | .error e => stop .C003 pos (leanBuildText (nameOf h.unit.name)) [e]
  let mut data : Std.HashMap Lean.Name Lean.ModuleData := {}
  for h in order do
    match ← load dir h.unit.name ((shas.get? h.unit.name).getD "") with
    | some d => data := data.insert h.unit.name d
    | none => stop .C003 pos (builtChangedText (nameOf h.unit.name))
  -- The names of the toolchain and the library, and the headers of their modules.
  let names ← Lean.importModules (installRoots.map fun n => { module := n }) {}
  let installHeaders := (names.header.moduleNames.zip names.header.moduleData).foldl
    (fun t (n, d) => t.insert n (d.imports.map (·.module))) {}
  let installModules : Lean.NameSet := names.header.moduleNames.foldl (·.insert ·) {}
  let mut owner : Std.HashMap Lean.Name Lean.Name := {}
  for h in order do
    let u := h.unit.name
    let d := (data.get? u).getD default
    -- A module of the install is each module with an `.olean` file there, also outside the
    -- closure of the roots, for example `LakeMain`.
    let inInstall ← (modulePath install.toolchain u "olean").pathExists <||>
      (modulePath install.library u "olean").pathExists
    if installModules.contains u || inInstall then
      stop .C003 pos (reservedText (nameOf u) (nameOf u))
    let declared := d.constants.map (·.name)
    if declared != d.constNames then
      let i := ((List.range (max declared.size d.constNames.size)).find? fun k =>
        declared[k]? != d.constNames[k]?).getD 0
      let c := (declared[i]? <|> d.constNames[i]?).getD .anonymous
      stop .C003 pos (replayText (nameOf u) (nameOf c))
        ["the names of the `.olean` file differ from its declarations"]
    -- Each module of the install that a built module imports is in the closure of the roots, so
    -- the name check below sees each name of the install in the environment of each replay.
    if let some i := h.imports.find? fun i => !data.contains i && !installModules.contains i then
      stop .C003 pos (leanBuildText (nameOf u))
        [s!"the module imports `{nameOf i}`, a module of the toolchain outside `Init`, `Std`, " ++
          "`Lean`, and `Lake`"]
    for c in declared ++ d.extraConstNames do
      if u != actual && reservedRoots.contains c.getRoot then
        stop .C003 pos (reservedText (nameOf u) (nameOf c))
      if let some v := owner.get? c then
        stop .C003 pos (twoModulesText (nameOf v) (nameOf u) (nameOf c))
      if names.contains c then
        stop .C003 pos (reservedText (nameOf u) (nameOf c))
      owner := owner.insert c u
  let b : Built := {
    install, order, data, installHeaders, skipped := hs.filter (skip.contains ·.unit.name) }
  let mut envs : Std.HashMap Lean.Name Lean.Kernel.Environment := {}
  for h in order do
    let u := h.unit.name
    let d := (data.get? u).getD default
    let got := d.imports.map (·.module)
    if got != h.imports then
      let i := ((List.range (max got.size h.imports.size)).find? fun k =>
        got[k]? != h.imports[k]?).getD 0
      let c := (h.imports[i]? <|> got[i]?).getD .anonymous
      stop .C003 pos (replayText (nameOf u) (nameOf c))
        ["the `.olean` header differs from the source header"]
    match ← b.env [u] u with
    | .ok (_, env) => envs := envs.insert u env
    | .error f => stop .C003 pos (replayText (nameOf u) (nameOf f.name)) [f.detail]
  return (b, envs)

/-! The run of `silicon-check certify F.si --top T OUT` (section 3). The result is the text. -/
def run (o : Cli.Opts) (file top out : String) : M Unit := do
  let cert : System.FilePath := out ++ ".cert"
  -- Step 1: pass 0 and the elaboration.
  let inputs : Cli.Inputs ← match o.deps with
    | some map => match ← Cli.loadInputs file map with
      | .ok i => pure i
      | .error e => throw (.outcome { root := "" } (.error e))
    | none =>
      pure { map := default, mapBytes := .empty, root := ← IO.FS.readFile file, files := #[],
             leans := #[] }
  let w := inputs.workspace
  let c ← match Cli.elabChecked o w top Names.sha16 with
    | .ok c => pure c
    | .error out => throw (.outcome w out)
  let defect := Stop.outcome w (.defect "the top is not a done instantiation")
  let some inst := c.elaborated.insts[c.elaborated.top]? | throw defect
  -- Step 2: the attachment and the actual module.
  let some a := inst.attach | stop .C001 inst.pos (noContractText inst.id.module)
  let text ← match Actual.text c.elaborated c.design with
    | some (.ok s) => pure s
    | some (.error e) => throw (.checker e [])
    | none => throw defect
  let some schema := Schema.leanSchema c.elaborated | throw defect
  let some schemaText := Schema.text c.elaborated | throw defect
  let emitted := encode inst.iface.name
  let actual := Lean.Name.mkStr `SiliconActual emitted
  -- Steps 3 and 4: the build, the load, the names, and the replay.
  let dir : System.FilePath := out ++ ".lean"
  -- The elaboration takes time, so the rule of `execute` runs again directly before the delete.
  if let some msg ← foreignDir dir.toString then throw (.outcome w (.usage msg))
  let failed ← (try
      claimDir dir
      pure none
    catch e => pure (some (toString e)) : IO (Option String))
  if let some why := failed then
    throw (.outcome w (.usage (s!"{dir}: the command cannot clear the directory: {why}; change " ++
      "the permission of that path, or remove the directory by hand")))
  let files := sourceSet inputs actual text
  let (b, envs) ← buildAll dir files actual a.pos
  -- Step 4: the values of the actual module (C004).
  let some env := envs.get? actual | throw defect
  let at_ (s : String) : Lean.Expr := .const (Lean.Name.mkStr actual s) []
  let designE := designExpr (Core.canonicalize c.design).erasePos
  let schemaTy := contractConst "Schema"
  let machine := Lean.mkApp3 (.const `Silicon.Contract.Actual.machine []) (at_ "design")
    (at_ "schema") (at_ "checked")
  for (n, u, ty, lhs, rhs) in [
      (`SiliconCertificate.schema_eq, Lean.Level.one, schemaTy, at_ "schema", schemaExpr schema),
      (`SiliconCertificate.design_eq, Lean.Level.one, .const `Silicon.Core.Design [],
        at_ "design", designE),
      (`SiliconCertificate.machine_eq, .succ Lean.Level.one,
        .app (contractConst "Machine") (at_ "schema"), at_ "machine", machine)] do
    if let .error msg ← reflTheorem env n u ty lhs rhs then
      stop .C004 a.pos (actualText (nameOf actual)) [msg]
  -- Step 5: the contract and the proof applications.
  let ids := w.ids
  let packageName (k : Nat) := ((ids[k]?).map (·.name)).getD ""
  let declaring (n : Lean.Name) (k : Nat) : Option Lean.Name :=
    (b.order.find? fun h => h.unit.package == some k &&
      ((b.data.get? h.unit.name).map (·.constants.any (·.name == n))).getD false).map (·.unit.name)
  let cName := moduleName a.contract.name
  let pName := moduleName a.proof.name
  let some cMod := declaring cName a.contract.package
    | stop .C005 a.contract.pos
        (contractOutsideText a.contract.name (packageName a.contract.package))
  let pMod? := declaring pName a.proof.package
  let (base, env) ← match ← b.env ([actual, cMod] ++ pMod?.toList) with
    | .ok r => pure r
    | .error f => throw (.outcome w (.defect s!"the replay of a checked module fails: {f.detail}"))
  let specN := `SiliconCertificate.spec
  let certN := `SiliconCertificate.cert
  let cApp ← match applicationExpr env cName a.contract.args with
    | .ok e => pure e
    | .error why =>
      stop .C005 a.contract.pos (contractApplicationText a.contract.name inst.id.module) [why]
  let env ← match ← define env specN (.app (contractConst "Spec") (at_ "schema")) cApp with
    | .ok env => pure env
    | .error why =>
      stop .C005 a.contract.pos (contractApplicationText a.contract.name inst.id.module) [why]
  -- The checker builds no skipped module. It names one only if the text of the module holds the
  -- last part of the proof name. Else the path is wrong, and the text says only that.
  let some pMod := pMod?
    | let last := ((a.proof.name.splitOn ".").getLast?).getD ""
      match b.skipped.find? fun h =>
          h.unit.package == some a.proof.package && holdsWord h.unit.text last with
      | some h =>
        stop .C006 a.proof.pos (proofSkippedText a.proof.name (packageName a.proof.package)
          (nameOf h.unit.name) last (nameOf actual))
      | none =>
        stop .C006 a.proof.pos (proofOutsideText a.proof.name (packageName a.proof.package))
  let pApp ← match applicationExpr env pName a.proof.args with
    | .ok e => pure e
    | .error why => stop .C006 a.proof.pos (proofApplicationText a.proof.name) [why]
  let cycle := Lean.mkApp3 (contractConst "Cycle") (at_ "schema") (.const specN [])
    (at_ "machine")
  let env ← match ← define env certN cycle pApp with
    | .ok env => pure env
    | .error why => stop .C006 a.proof.pos (proofApplicationText a.proof.name) [why]
  -- Step 6: the import rule and the axiom audit.
  let closure := b.closure [cMod]
  let bad := (closure.toList.filter fun n => n == actual || n == pMod || coreModule n).mergeSort
    fun x y => key x ≤ key y
  if let some v := bad.head? then
    stop .C007 a.contract.pos (importRuleText (nameOf cMod) (nameOf v))
  let axioms := axiomsOf env [specN, certN]
  if let some x := axioms.find? (!basePolicy.contains ·) then
    stop .C008 a.proof.pos (axiomText a.proof.name (nameOf x))
  -- Step 7: the certificate.
  let library ← (base.header.moduleNames.filter (·.getRoot == `Silicon)).toList.mapM fun n =>
    return (key n, digest (← IO.FS.readBinFile (modulePath b.install.library n "olean")))
  let serialize (p : Elab.Applied) := p.args.map (Value.serialize ids)
  let claim : Claim := {
    top := emitted
    contract := Elab.applicationText "contract" ids a.contract.package a.contract.name
      (serialize a.contract)
    proof := Elab.applicationText "proof" ids a.proof.package a.proof.name (serialize a.proof)
    machine := nameOf (Lean.Name.mkStr actual "machine")
    axioms := axioms.toList.map nameOf
    toolchain := Lean.versionString }
  let paths := inputs.map.entries.map (·.path)
  let digests : Digests := {
    checker := digest (← IO.FS.readBinFile (← IO.appPath))
    library := digest (libraryText library).toUTF8
    map := digest inputs.mapBytes
    sil := digest (Cli.canonicalText c.design).toUTF8
    schema := digest schemaText.toUTF8
    actual := digest text.toUTF8
    root := digest inputs.root.toUTF8
    files := (paths.zip (inputs.files.map (digest ·.1))).toList
    leans := (inputs.map.leanModules.map (·.name)).toList.zip
      (inputs.leans.map (digest ·.1)).toList }
  -- A rename puts the whole certificate in place at once.
  let tmp : System.FilePath := out ++ ".cert.tmp"
  IO.FS.writeFile tmp (certificateText claim digests)
  IO.FS.rename tmp cert

/-! The lines of the detail text `s` up to its last line that is not empty (section 8.6). -/
def detailLines (s : String) : List String :=
  ((s.splitOn "\n").reverse.dropWhile (·.isEmpty)).reverse

/-!
Prints a failure: the error line, then its detail lines. The output has no empty last line.
The result is the exit code.
-/
def printStop : Stop → IO (Except String UInt32)
  | .checker e detail => do
    let out ← IO.getStdout
    out.putStrLn (Cli.errorLine (fun _ => none) e)
    for d in detail do
      for l in detailLines d do out.putStrLn l
    return .ok 1
  | .outcome w o => Cli.emit w o

/-!
`silicon-check certify F.si --top T OUT [--deps MAP]` (section 3). It prints `ok` on success.
The result is the exit code, or the message of a usage error.
-/
def execute (rest : List String) : IO (Except String UInt32) := do
  let some o := Cli.opts rest {} | return .error Cli.usage
  if let [file, out] := o.args then
    -- The refusal comes before the first delete and the first write, so it touches no file.
    let touched := [out ++ ".cert", out ++ ".cert.tmp", out ++ ".lean"]
    if let some msg ← refusal touched (← namedInputs file o.deps) then return .error msg
    -- Once the arguments parse, a failed run leaves no earlier certificate (section 9). Each
    -- check comes before the first delete, so a refusal touches no file.
    let cert : System.FilePath := out ++ ".cert"
    let tmp : System.FilePath := out ++ ".cert.tmp"
    if let some msg ← foreign cert.toString then return .error msg
    let link ← (try return (← tmp.symlinkMetadata).type == .symlink catch _ => pure false : IO Bool)
    if link then return .error s!"`{tmp}` is a symbolic link; remove it"
    if let some msg ← foreign tmp.toString (stopped := true) then return .error msg
    if let some msg ← foreignDir (out ++ ".lean") then return .error msg
    if ← cert.pathExists then IO.FS.removeFile cert
    if ← tmp.pathExists then IO.FS.removeFile tmp
  match o.args, o.top, o.names, o.lean with
  | [file, out], some t, none, false =>
    if out.contains ':' then
      return .error s!"the output path `{out}` holds `:`, which a Lean search path cannot hold"
    match ← (run o file t out).run with
    | .ok () =>
      (← IO.getStdout).putStrLn "ok"
      return .ok 0
    | .error s => printStop s
  | _, _, _, _ => return .error Cli.usage

end Silicon.Source.Certify
