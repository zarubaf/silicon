-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Parse
import Silicon.Source.Check
import Silicon.Source.Vectors
import Silicon.Source.Actual
import Silicon.Core.Main

/-! The `silicon-check` commands of the front end. The output follows the core IR spec. -/
namespace Silicon.Source.Cli

/-!
The text before a position in the file `file` (section 6.2): the path in the map of a dependency
file, then `:`. A position of the root file and an `S023` of the map print without a file.
-/
def filePrefix (path? : Nat → Option String) (file : Nat) : String :=
  match path? file with
  | some f => s!"{f}:"
  | none => ""

/-! The line of the error `e` (section 6.2). `path?` gives the path of a dependency file. -/
def errorLine (path? : Nat → Option String) (e : Error) : String :=
  s!"error[{e.code}]: {filePrefix path? e.pos.file}{e.pos.line}:{e.pos.col}: {e.msg}"

def usage : String :=
  "usage: silicon-check {parse FILE|eval FILE EXPR|cost FILE --top T|elab FILE --top T|" ++
  "observe FILE --top T|names FILE --top T|contract FILE --top T|" ++
  "schema FILE --top T [--lean]|run FILE --top T|" ++
  "validate FILE --top T OUT [--names NAMES]|certify FILE --top T OUT} [--fuel N] [--depth N] " ++
  "[--syntax-depth N] " ++
  "[--deps MAP]"

/-!
The source files of a command: the workspace with the text of each file. A command without a
dependency map has the root file only.
-/
abbrev Files := Package.Workspace String

/-! The positional arguments and the flags of a command. -/
structure Opts where
  args : List String := []
  syntaxDepth : Nat := Lex.defaultSyntaxDepth
  budget : Eval.Budget := {}
  top : Option String := none
  deps : Option String := none
  names : Option String := none
  lean : Bool := false

/-!
The arguments and the flags, in any order. `--syntax-depth N` takes a number from 1 to
`Lex.maxSyntaxDepth`. `--fuel N` and `--depth N` take a number. Another flag gives `none`. After
`--`, each argument is a positional argument, also one that starts with `--`.
-/
def opts : List String → Opts → Option Opts
  | [], o => some { o with args := o.args.reverse }
  | "--syntax-depth" :: n :: rest, o => do
    let d ← n.toNat?
    if 0 < d && d ≤ Lex.maxSyntaxDepth then opts rest { o with syntaxDepth := d } else none
  | "--fuel" :: n :: rest, o => do opts rest { o with budget.fuel := ← n.toNat? }
  | "--depth" :: n :: rest, o => do opts rest { o with budget.depth := ← n.toNat? }
  | "--top" :: t :: rest, o => opts rest { o with top := some t }
  | "--" :: rest, o => some { o with args := o.args.reverse ++ rest }
  | "--deps" :: m :: rest, o => opts rest { o with deps := some m }
  | "--names" :: m :: rest, o => opts rest { o with names := some m }
  | "--lean" :: rest, o => opts rest { o with lean := true }
  | a :: rest, o => if a.startsWith "--" then none else opts rest { o with args := a :: o.args }

/-!
The result of a command: its output, the first error, a rejection of `validate`, a usage error,
or a defect of the reference elaborator. A rejection is a core error or a mismatch line.
-/
inductive Outcome where
  | ok (text : String)
  | error (e : Error)
  | reject (line : String)
  | usage (msg : String)
  | defect (msg : String)

/-!
The parsed items of each file of the workspace `w` and the checked items of all files
(`Resolve.resolve`). Each of the passes 1 to 4 runs over all files in index order before the next
pass (section 6.2). Pass 4 reports its first error by position. A position compares its file
first. Thus one check of all items gives the first error of the first file with an error.
-/
def load (depth : Nat) (w : Package.Workspace String) :
    Except Error (Package.Workspace (List Item) × Array Resolve.Item) := do
  let parsed ← w.mapM fun file s => Parse.parseSource depth s file
  return (parsed, ← Check.check (← Resolve.resolve parsed))

/-! `eval`: the value of `expr` in the file scope of `source`, and the used fuel. -/
def evalText (o : Opts) (source : Files) (expr : String) :
    Except Error (Value × Nat) := do
  let (items, checked) ← load o.syntaxDepth source
  let e ← Resolve.resolveExpr items (← Parse.parseExpr o.syntaxDepth expr source.commandFile)
  Check.checkExpr checked e
  Eval.evalExpr o.budget checked e source.ids source.table

/-! A literal argument of a top selection: a number, a negative number, a Boolean, or a string. -/
def literal : Source.Expr → Option Resolve.Expr
  | .num p v => some (.num p v)
  | .bool p v => some (.bool p v)
  | .str p v => some (.str p v)
  | .unary p .neg (.num q v) => some (.unary p .neg (.num q v))
  | _ => none

/-!
The top selection `t` (section 8). It parses as one expression: a module name, or a call of a
module name with literal arguments. A name alone has no argument, so `M` selects as `M()`. The
parser drops white space and parentheses around an expression, so `(M)` and `M ()` select `M` too.
The result is the position of the selection, the module item, its parameters, and the arguments.
The module is an item of a file of the root, and the items of the root come first in `checked`.
Else a usage error, whose text names a root directory as such: its members have names (F83).
-/
def topSelection (depth : Nat) (items : Package.Workspace (List Item))
    (checked : Array Resolve.Item) (t : String) :
    Except String (Pos × Nat × List Resolve.Param × List Resolve.Expr) := do
  let bad := s!"the top selection `{t}` is not a module name with literal arguments"
  let (p, m, xs) ← match Parse.parseExpr depth t items.commandFile with
    | .ok (.call p (.name _ m) xs) => pure (p, m, xs)
    | .ok (.name p m) => pure (p, m, [])
    | _ => throw bad
  let some xs := xs.mapM literal | throw bad
  -- `pub` has no effect in the root, so the top can be a module with the mark.
  let isTop (it : Item) : Bool := match (Resolve.unpub it).1 with
    | .module _ n .. => n.name == m
    | _ => false
  let root := if items.root.any (·.name.isSome) then "the root directory" else "the file"
  match items.rootFiles.flatten.findIdx? isTop with
  | some i =>
    match checked[i]? with
    | some (.module _ _ ps _ _ _ _) => return (p, i, ps, xs)
    | _ => throw s!"`{m}` is not a module of {root}"
  | none => throw s!"`{m}` is not a module of {root}"

/-!
The elaboration of the top selection `t` and its lowering with `Source.Flatten`. The result
is the design, the lowered design, and the used fuel, or the outcome of the first failure. The
records of the elaboration come with both outcomes. Only the elaboration makes records
(section 8). The core check of pass 6 is not part of it, because it charges no fuel.
-/
def observeRun (o : Opts) (source : Files) (t : String) (digest : String → String) :
    Array Eval.Record × Except Outcome (Elab.Design × Flatten.Lowered × Nat) :=
  match load o.syntaxDepth source with
  | .error e => (#[], .error (.error e))
  | .ok (items, checked) =>
    match topSelection o.syntaxDepth items checked t with
    | .error msg => (#[], .error (.usage msg))
    | .ok (p, i, ps, xs) =>
      if ps.length != xs.length then
        let msg := s!"the top takes {ps.length} argument(s), but it has {xs.length}"
        (#[], .error (.error ⟨.S007, p, msg⟩))
      else
        let r := Elab.observe o.budget checked digest source.ids source.table p i xs
        (r.1, match r.2 with
          | .error e => .error (.error e)
          | .ok (d, used) =>
            match Flatten.flatten (o.budget.fuel - used) p d with
            | .ok (l, lowered) => .ok (d, l, used + lowered)
            | .error (.source e) => .error (.error e)
            | .error (.defect msg) => .error (.defect msg))

/-! The elaboration of the top selection `t` and its lowering, without the records. -/
def elabRun (o : Opts) (source : Files) (t : String) (digest : String → String) :
    Except Outcome (Elab.Design × Flatten.Lowered × Nat) :=
  (observeRun o source t digest).2

/-!
`cost`: the fuel that the elaboration of the top selection uses, with the lowering, and the
units of each instantiation. It does not run the core check, so an `S020` design has a cost.
-/
def costText (o : Opts) (source : Files) (t : String) (digest : String → String := Names.sha16) :
    Outcome :=
  match elabRun o source t digest with
  | .ok (d, l, used) =>
    let insts := d.insts.zipWith (fun i u => { i with units := u }) l.units
    .ok (Elab.costLines { d with insts } used)
  | .error out => out

/-! An elaborated design that passed the check of pass 6, with its typed design. -/
structure Checked where
  elaborated : Elab.Design
  design : Core.Design
  typed : Core.Typed.Design
  accepted : Core.check design = .ok typed

/-! The check of pass 6 on the lowered design of an elaboration, or the outcome of its failure. -/
def checkLowered : Except Outcome (Elab.Design × Flatten.Lowered × Nat) → Except Outcome Checked
  | .ok (d, l, _) =>
    match Flatten.checkDesign l.design with
    | .ok ⟨typed, h⟩ => .ok ⟨d, l.design, typed, h⟩
    | .error (.source e) => .error (.error e)
    | .error (.defect msg) => .error (.defect msg)
  | .error out => .error out

/-! The elaboration of the top selection `t`, its lowering, and the check of pass 6. -/
def elabChecked (o : Opts) (source : Files) (t : String) (digest : String → String) :
    Except Outcome Checked :=
  checkLowered (elabRun o source t digest)

/-!
`observe` (section 8): the record lines, then the outcome after them. It runs the stages of
`elab`: the elaboration, the lowering, and the check of pass 6. Only the elaboration makes
records, so a rejection at any stage keeps the records before its error. A success has no
other output.
-/
def observeText (o : Opts) (source : Files) (t : String) (digest : String → String := Names.sha16) :
    String × Outcome :=
  let (rs, r) := observeRun o source t digest
  let text := rs.foldl (fun s line => s ++ line ++ "\n") ""
  match checkLowered r with
  | .ok _ => (text, .ok "")
  | .error out => (text, out)

/-! The canonical text of a design. -/
def canonicalText (d : Core.Design) : String := Core.print (Core.canonicalize d)

/-! `elab`: the canonical text of the lowered design. -/
def elabText (o : Opts) (source : Files) (t : String) (digest : String → String := Names.sha16) :
    Outcome :=
  match elabChecked o source t digest with
  | .ok c => .ok (canonicalText c.design)
  | .error out => out

/-!
The first line that differs between the reference lines and the output lines, from the line
number `n`. A missing line shows as `<end>`. `what` names the compared text after the line
number: empty for the design, ` of the name map` for the name map (section 8).
-/
def mismatch (rs os : List String) (n : Nat) (what : String := "") : String :=
  let (k, r, o) := first rs os n
  s!"mismatch at line {k}{what}: expected {r}, found {o}"
where
  quote (line : String) : String := s!"`{line}`"
  first : List String → List String → Nat → Nat × String × String
    | r :: rs, o :: os, n => if r == o then first rs os (n + 1) else (n, quote r, quote o)
    | r :: _, [], n => (n, quote r, "<end>")
    | [], o :: _, n => (n, "<end>", quote o)
    | [], [], n => (n, "<end>", "<end>")

/-! The name map of a checked elaboration (section 7.1) on the source files `source`. -/
def nameMapText (source : Files) (c : Checked) : String :=
  Elab.nameMap source.ids source.path? c.elaborated

/-!
`contract` (section 8, slice 6a): the stages of `elab`, then the line of the attachment of the top,
or no output for a top without an attachment.
-/
def contractText (o : Opts) (source : Files) (t : String) : Outcome :=
  match elabChecked o source t Names.sha16 with
  | .ok c =>
    let top := c.elaborated.insts[c.elaborated.top]?
    let line := (top.bind (·.attach)).map (·.line ++ "\n")
    .ok (line.getD "")
  | .error out => out

/-!
`schema` (section 8, slice 6a): the stages of `elab`, then the binding schema of the top
(contracts spec, section 4). With `--lean`, the text of the actual module (contracts spec, section
5.1), or `C002` for a design that reaches an extern.
-/
def schemaText (o : Opts) (source : Files) (t : String) : Outcome :=
  match elabChecked o source t Names.sha16 with
  | .ok c =>
    let missing := Outcome.defect "the top is not a done instantiation"
    if o.lean then
      match Actual.text c.elaborated c.design with
      | some (.ok s) => .ok s
      | some (.error e) => .error e
      | none => missing
    else match Schema.text c.elaborated with
      | some s => .ok s
      | none => missing
  | .error out => out

/-!
`names` (section 8): the name map of the top selection `t`. It runs the stages of `elab`, so it
accepts a design when `elab` accepts it.
-/
def namesText (o : Opts) (source : Files) (t : String) (digest : String → String := Names.sha16) :
    Outcome :=
  match elabChecked o source t digest with
  | .ok c => .ok (nameMapText source c)
  | .error out => out

/-!
`validate` (section 8) elaborates the source with the reference elaborator. It parses and checks
the compiler output `out` with the core checker. Then it compares the canonical texts. With the
name map `names?` of the compiler, it then compares the name maps byte for byte.
-/
def validateText (o : Opts) (source : Files) (t out : String) (names? : Option String := none)
    (digest : String → String := Names.sha16) : Outcome :=
  match elabChecked o source t digest with
  | .error r => r
  | .ok c =>
    match Core.parse out with
    | .error e => .reject (Core.errorLine e)
    | .ok raw =>
      match Core.check raw with
      | .error e => .reject (Core.errorLine e)
      | .ok _ =>
        let ref := canonicalText c.design
        let got := canonicalText raw
        if ref != got then .reject (mismatch (ref.splitOn "\n") (got.splitOn "\n") 1)
        else match names? with
          | none => .ok "ok\n"
          | some names =>
            let map := nameMapText source c
            if map == names then .ok "ok\n"
            else .reject (mismatch (map.splitOn "\n") (names.splitOn "\n") 1 " of the name map")

/-!
The setup of `run`: the port schema of the top and the checked design. A schema that does not
fit the lowered design is a defect.
-/
def runSetup (o : Opts) (source : Files) (t : String) (digest : String → String := Names.sha16) :
    Except Outcome (Vectors.Schema × Core.Semantics.CertifiedDesign) := do
  let c ← elabChecked o source t digest
  let some s := Vectors.schema c.elaborated | throw (.defect "the top is not a done instantiation")
  unless Vectors.fits s c.design do throw (.defect "the port schema does not fit the top")
  return (s, Core.Semantics.CertifiedDesign.ofCheck c.design c.typed c.accepted)

/-!
The outcome of `eval`. The result charges the length in bytes of its serialization against the
fuel that remains. When the fuel cannot pay it, the result is `S015` at `1:1` of the command line
(section 8). The
result is the last charge, so the fuel `used` plus the length suffices. Only the charge is
normative, so the reference makes the text first.
-/
def evalOutcome (o : Opts) (source : Files) (expr : String) :
    Outcome :=
  match evalText o source expr with
  | .ok (v, used) =>
    let text := v.serialize source.ids
    let left := o.budget.fuel - used
    if left < text.utf8ByteSize then
      let units := text.utf8ByteSize
      .error ⟨.S015, ⟨source.commandFile, 1, 1⟩, s!"the fuel cannot pay {units} unit(s) of the " ++
        s!"result; {left} " ++
        s!"remain; raise --fuel to at least {used + units}"⟩
    else .ok (text ++ "\n")
  | .error e => .error e

/-!
The parse result of `parse`: pass 1 over all files, then the AST dump of the root. A root
directory with more than one member dumps each member in member order. A line `(file "<name>")`
with the name of the member comes before each dump. It has the form of the file field of a
record (section 8.2, F83).
-/
def parseOutcome (o : Opts) (source : Files) : Outcome :=
  match source.mapM fun file s => Parse.parseSource o.syntaxDepth s file with
  | .ok items =>
    match items.root.toList with
    | [m] => .ok (Print.dump m.file)
    | ms => .ok (String.join (ms.map fun m =>
      Print.node "file" [Print.quote (m.name.getD "")] ++ "\n" ++ Print.dump m.file))
  | .error e => .error e

/-!
The exit code of an outcome (section 8). A result gives 0, and a design error gives 1. A usage
error gives 2, and a defect of the reference elaborator gives 3.
-/
def exitCode : Outcome → UInt32
  | .ok _ => 0
  | .error _ | .reject _ => 1
  | .usage _ => 2
  | .defect _ => 3

/-!
Prints an outcome of a command on the workspace `w`. `w` gives the path in the map of a dependency
file, and the prefix of each package that a message names (`Package.Workspace.expand`). A message
prints as the file of its position reads it, and a defect has no position. The result is the exit
code, or the message of a usage error.
-/
def emit (w : Files) (out : Outcome) : IO (Except String UInt32) := do
  match out with
  | .ok text => (← IO.getStdout).putStr text
  | .error e =>
    (← IO.getStdout).putStrLn (errorLine w.path? { e with msg := w.expand e.pos.file e.msg })
  | .reject line => (← IO.getStdout).putStrLn line
  | .usage msg => return .error msg
  | .defect msg =>
    (← IO.getStderr).putStrLn
      s!"defect of the reference elaborator: {w.expand w.commandFile msg}"
  return .ok (exitCode out)

/-! The host path of the path `f` of the map at the host path `map`, relative to its directory. -/
def underMap (map f : String) : String :=
  match (map : System.FilePath).parent with
  | some d => (d / f).toString
  | none => f

/-! A usage error of the discovery (section 11.6): the path and the broken rule. -/
def discoveryError (path : System.FilePath) (why : String) : IO α :=
  throw (IO.userError s!"{path}: {why}")

/-! The texts of the usage errors of the discovery. Rust `discover` gives the same texts. -/
def memberNameText (n : String) : String :=
  s!"`{n}` is not a member name: use lowercase letters, digits, `_`, and `.si`, and no keyword, " ++
    "`std`, or `lib` (rule 3)"
def notFileText : String :=
  "a member is not a regular file (rule 4); make it a file, or rename it without `.si`"
def linkText : String :=
  "a package directory holds a link (rule 6); remove the link, or copy its target into the " ++
    "directory"
def nestedText : String :=
  "a subdirectory of a package directory holds a `.si` file (rule 7); move the file out of the " ++
    "package directory, or start its name with `_`"
def noMemberText : String := "the directory has no member (rule 8); add a `.si` file to it"
def nameUtf8Text : String := "the name is not valid UTF-8 (rule 10); rename the entry"
def textUtf8Text : String := "a member is not valid UTF-8 (rule 10); save the file as UTF-8"

/-!
The entries of the directory `dir`, sorted by their names in code. The path of an entry has one
`/` after the directory, also when `dir` ends with `/`.
-/
def entries (dir : System.FilePath) : IO (Array IO.FS.DirEntry) := do
  let s := dir.toString
  let t := String.ofList (s.toList.reverse.dropWhile (· == '/')).reverse
  let d : System.FilePath := if t.isEmpty then dir else ⟨t⟩
  return (← d.readDir).qsort (·.fileName < ·.fileName)

/-!
The type of the entry `e`, without following a link. Lean reads a name that is not UTF-8 with
U+FFFD. The path of such an entry then names no file, and the read fails. That is rule 10.
-/
def entryType (e : IO.FS.DirEntry) : IO IO.FS.FileType := do
  try return (← e.path.symlinkMetadata).type
  catch err =>
    if e.fileName.contains '\uFFFD' then discoveryError e.path nameUtf8Text else throw err

/-!
Rule 7 of the discovery (section 11.6): the subdirectory `dir` and each subdirectory under it hold
no `.si` entry and no link. Entries whose names start with `.` or `_` do not count (rule 1). The
walk takes the entries in the order of their names and enters a subdirectory when it meets it.
-/
partial def checkSubdirectory (dir : System.FilePath) : IO Unit := do
  for e in ← entries dir do
    if e.fileName.startsWith "." || e.fileName.startsWith "_" then continue
    if Package.isMember e.fileName then discoveryError e.path nestedText
    match ← entryType e with
    | .symlink => discoveryError e.path linkText
    | .dir => checkSubdirectory e.path
    | _ => pure ()

/-!
The members of the directory `dir` in member order, each with its name, bytes, and text (section
11.6, F83). The entries sort by their names in code, so the order of the listing of the file
system has no effect. Each broken rule is a usage error.
-/
def discover (dir : System.FilePath) : IO (Array (String × ByteArray × String)) := do
  let mut members : Array (String × System.FilePath) := #[]
  for e in ← entries dir do
    let n := e.fileName
    if n.startsWith "." || n.startsWith "_" then continue
    if Package.isMember n && !Package.memberForm n then discoveryError e.path (memberNameText n)
    match ← entryType e with
    | .symlink => discoveryError e.path linkText
    | .file => if Package.isMember n then members := members.push (n, e.path)
    | .dir =>
      if Package.isMember n then discoveryError e.path notFileText
      checkSubdirectory e.path
    | _ => if Package.isMember n then discoveryError e.path notFileText
  if members.isEmpty then discoveryError dir noMemberText
  members.mapM fun (n, p) => do
    let b ← IO.FS.readBinFile p
    let some t := String.fromUTF8? b | discoveryError p textUtf8Text
    return (n, b, t)

/-!
A directory of a command (section 11.6, F83). The result is the listing to hash and the members
in member order, each with its name and its text.
-/
def readDirectory (dir : System.FilePath) : IO (ByteArray × Array (Package.Member String)) := do
  let ms ← discover dir
  return (Package.listing (ms.map fun (n, b, _) => (n, b)), ms.map fun (n, _, t) => ⟨some n, t⟩)

/-!
The inputs that pass 0 reads: the map, its bytes, and the root with the text of its files. Also
the bytes of each package file, or the listing of each package directory, with the text of its
files. Then the bytes and the text of each Lean file of the map. A member of a directory has its
name (`Package.Member`).
-/
structure Inputs where
  map : Package.Map
  mapBytes : ByteArray
  root : Array (Package.Member String)
  rootBytes : ByteArray
  files : Array (ByteArray × Array (Package.Member String))
  leans : Array (ByteArray × String)

/-! The workspace of the inputs of pass 0. -/
def Inputs.workspace (i : Inputs) : Files := Package.workspace i.map i.root (i.files.map (·.2))

/-!
The root of a command: a file, or a root directory (section 9.7, F83). The type of the path in
the file system decides, and a link to a directory names a directory.
-/
def readRoot (file : String) : IO (ByteArray × Array (Package.Member String)) := do
  if ← System.FilePath.isDir file then readDirectory file
  else
    let t ← IO.FS.readFile file
    return (t.toUTF8, #[{ file := t }])

/-!
Pass 0 (section 6.2) on the map at the host path `map` and the root `file`. An IO error is a
usage error with exit code 2. Examples are a missing file, a file that is not valid UTF-8, and a
broken rule of the discovery. The map file comes first, then the checks of the map
(`Package.check`) and the root. Then come the packages in index order, the Lean files in file
order (slice 6a), and the digests.
-/
def loadInputs (file map : String) : IO (Except Error Inputs) := do
  let mapText ← IO.FS.readFile map
  match Package.check mapText with
  | .error e => return .error e
  | .ok m =>
    let (rootBytes, root) ← readRoot file
    let read (f : String) : IO (ByteArray × String) := do
      let b ← IO.FS.readBinFile (underMap map f)
      let some t := String.fromUTF8? b
        | throw (IO.userError s!"the file `{f}` of the map is not valid UTF-8")
      return (b, t)
    let files ← m.entries.mapM fun e => do
      if e.path.endsWith "/" then readDirectory (underMap map e.path)
      else
        let (b, t) ← read e.path
        return (b, #[{ file := t }])
    let leans ← m.leanModules.mapM (read ·.path)
    return (Package.checkDigests m (files.map (·.1)) (leans.map (·.1))).map fun _ =>
      { map := m, mapBytes := mapText.toUTF8, root, rootBytes, files, leans }

/-!
The inputs of the root file `file`: the root alone without a map, or pass 0 on the map at the host
path `deps`. Each command and `certify` read their inputs here.
-/
def readInputs (file : String) (deps : Option String) : IO (Except Error Inputs) := do
  match deps with
  | none =>
    let (rootBytes, root) ← readRoot file
    return .ok { map := default, mapBytes := .empty, root, rootBytes, files := #[], leans := #[] }
  | some map => loadInputs file map

/-!
Runs `k` on the source files of the root file `file`: the root only, or the workspace of the map
of `--deps`. An `S023` of pass 0 prints without a file.
-/
def withFiles (o : Opts) (file : String) (k : Files → IO (Except String UInt32)) :
    IO (Except String UInt32) := do
  match ← readInputs file o.deps with
  | .ok i => k i.workspace
  | .error e => emit (("" : String) : Files) (.error e)

/-! Runs the front-end command `cmd`. The result is the exit code, or a usage error. -/
def execute (cmd : String) (rest : List String) : IO (Except String UInt32) := do
  let some o := opts rest {} | return .error usage
  if o.names.isSome && cmd != "validate" then return .error usage
  if o.lean && cmd != "schema" then return .error usage
  match cmd, o.args, o.top with
  | "parse", [file], none => withFiles o file fun w => emit w (parseOutcome o w)
  | "eval", [file, expr], none => withFiles o file fun w => emit w (evalOutcome o w expr)
  | "cost", [file], some t => withFiles o file fun w => emit w (costText o w t)
  | "elab", [file], some t => withFiles o file fun w => emit w (elabText o w t)
  | "observe", [file], some t => withFiles o file fun w => do
    -- A record holds serializations (section 8.2), so it has no mark to expand.
    let (text, out) := observeText o w t
    (← IO.getStdout).putStr text
    emit w out
  | "names", [file], some t => withFiles o file fun w => emit w (namesText o w t)
  | "contract", [file], some t => withFiles o file fun w => emit w (contractText o w t)
  | "schema", [file], some t => withFiles o file fun w => emit w (schemaText o w t)
  | "validate", [file, out], some t => withFiles o file fun w => do
    let out ← IO.FS.readFile out
    let names? ← o.names.mapM IO.FS.readFile
    emit w (validateText o w t out names?)
  | "run", [file], some t => withFiles o file fun w => do
    match runSetup o w t with
    | .ok (s, d) =>
      let parse := fun m line => Vectors.parseLine s m.ports line
      return .ok (← Core.Cli.runWith parse (Vectors.printLine s) d (filePrefix w.path?))
    | .error out => emit w out
  | _, _, _ => return .error usage

end Silicon.Source.Cli
