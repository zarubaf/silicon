-- SPDX-License-Identifier: Apache-2.0
import Lean
import Silicon.Source.Certify

/-!
Persistent line-delimited JSON-RPC verification worker (`silicon-check serve`). It accepts
`handshake`, `verify`, and `shutdown` requests over stdin/stdout, checks submitted Lean modules
in memory without writing temporary files, replays every newly declared constant against a fresh
`Lean.Kernel.Environment` built strictly from the module's imports via `Certify.replay`, requires
non-vacuous targets/theorems, rejects `import Lean`, `import Lake`, and `Lean.Elab`, and rejects
any declaration whose axiom closure leaves `Certify.basePolicy` (`propext`, `Quot.sound`,
`Classical.choice`).

Trust boundary: elaboration runs user metaprograms in an un-sandboxed Lean process and therefore
carries the same #543 trust boundary as `silicon-check certify`.

This module imports no `Proof` module.
-/
namespace Silicon.Source.Serve

/-- Protocol version reported during `handshake`. -/
def protocolVersion : Nat := 1

private def respond (stdout : IO.FS.Stream) (j : Lean.Json) : IO Unit := do
  stdout.putStrLn j.compress
  stdout.flush

private def errorJson (msg : String) : Lean.Json :=
  Lean.Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def unprovedJson (msg : String) (line col : Nat) : Lean.Json :=
  Lean.Json.mkObj [
    ("ok", .bool true),
    ("proved", .bool false),
    ("error", .str msg),
    ("line", Lean.toJson line),
    ("col", Lean.toJson col)
  ]

private def firstMessageError (messages : Lean.MessageLog) : IO (String × Nat × Nat) := do
  match messages.toList.filter (fun m => m.severity == .error) with
  | m :: _ =>
    let text ← m.toString
    return (text.trimAscii.toString, m.pos.line, m.pos.column)
  | [] =>
    return ("verification failed with unknown error", 0, 0)

private def disallowedImport (n : Lean.Name) : Bool :=
  [`Lean, `Lake].contains n.getRoot || (`Lean.Elab).isPrefixOf n

private def isBvDecideName (n : Lean.Name) : Bool :=
  let rec go : List String → Bool
    | "_native" :: "bv_decide" :: ax :: _ => ax.startsWith "ax"
    | _ :: rest => go rest
    | [] => false
  go (n.components.map fun c => c.toString (escape := false))

private def isBvDecideAxiom (env : Lean.Kernel.Environment) (n : Lean.Name) : Bool :=
  if !isBvDecideName n then false
  else match env.find? n with
    | some (.axiomInfo v) =>
      if !v.levelParams.isEmpty then false
      else match v.type.getAppFn, v.type.getAppArgs with
        | .const ``Eq _, #[ty, lhs, rhs] =>
          ty.isConstOf ``Bool &&
            rhs.isConstOf ``Bool.true &&
            lhs.isAppOfArity `Std.Tactic.BVDecide.Reflect.verifyBVExpr 2
        | _, _ => false
    | _ => false

private def allowedServeAxiom (env : Lean.Kernel.Environment) (n : Lean.Name) : Bool :=
  Certify.basePolicy.contains n || isBvDecideAxiom env n

private def verifyAxioms (env : Lean.Kernel.Environment) (roots : List Lean.Name) :
    Array Lean.Name × Option Lean.Name :=
  let axioms := Certify.axiomsOf env roots
  (axioms, axioms.find? (!allowedServeAxiom env ·))

private def isTargetDecl : Option Lean.ConstantInfo → Bool
  | some (.thmInfo _) | some (.defnInfo _) => true
  | _ => false

private def parseTargets (j : Lean.Json) : Except String (Option (List Lean.Name)) :=
  match j.getObjVal? "targets" with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.arr xs) => do
    let mut out : List Lean.Name := []
    for x in xs do
      match x with
      | .str s =>
        if s.isEmpty then
          throw "field 'targets' must not contain empty names"
        out := out ++ [Certify.moduleName s]
      | _ => throw "field 'targets' must be an array of strings"
    return some out
  | .ok _ => .error "field 'targets' must be an array of strings"

/--
Verifies a Lean module source string in memory against the current `Lean.searchPathRef`.
No temporary files are written to disk, every newly declared constant is replayed through
`Certify.replay` against the import-only kernel environment, and diagnostics are returned as
structured JSON rather than printed to stdout.
-/
def verifySource (modStr source : String) (targets? : Option (List Lean.Name) := none) :
    IO Lean.Json := do
  try
    let modName := Certify.moduleName modStr
    let fileName := s!"{modStr}.lean"
    let parsedHeader ← Lean.parseImports' source fileName
    if let some bad := (parsedHeader.imports.map (·.module)).find? disallowedImport then
      return unprovedJson s!"disallowed import `{bad.toString}` in verified module `{modStr}`" 0 0
    let opts : Lean.Options := {}
    let inputCtx := Lean.Parser.mkInputContext source fileName
    let (header, parserState, messages) ← Lean.Parser.parseHeader inputCtx
    if messages.hasErrors then
      let (msg, line, col) ← firstMessageError messages
      return unprovedJson msg line col
    unsafe Lean.enableInitializersExecution
    let (baseEnv, messages) ← Lean.Elab.processHeader header opts messages inputCtx
    if messages.hasErrors then
      let (msg, line, col) ← firstMessageError messages
      return unprovedJson msg line col
    let env := baseEnv.setMainModule modName
    let cmdState := Lean.Elab.Command.mkState env messages opts
    let finalState ← Lean.Elab.IO.processCommands inputCtx parserState cmdState
    if finalState.commandState.messages.hasErrors then
      let (msg, line, col) ← firstMessageError finalState.commandState.messages
      return unprovedJson msg line col
    let outEnv := finalState.commandState.env
    let decls : Array Lean.ConstantInfo :=
      outEnv.constants.foldStage2 (fun acc _ c => acc.push c) #[]
    let modData : Lean.ModuleData := { (default : Lean.ModuleData) with constants := decls }
    let replayedEnv ← match ← Certify.replay baseEnv.toKernelEnv #[modData] (some 0) with
      | .ok kenv => pure kenv
      | .error f =>
        let msg := s!"kernel replay failed at `{f.name.toString}`: {f.detail}"
        return unprovedJson msg 0 0
    let mut auditRoots := (decls.map (·.name)).toList
    match targets? with
    | some targets =>
      if targets.isEmpty then
        return unprovedJson "vacuous verification: 'targets' array is empty" 0 0
      for t in targets do
        unless isTargetDecl (replayedEnv.find? t) do
          let msg := s!"target `{t.toString}` not found as a theorem or definition"
          return unprovedJson msg 0 0
      auditRoots := auditRoots ++ targets
    | none =>
      let hasThm := decls.any fun c => match c with | .thmInfo _ => true | _ => false
      unless hasThm do
        return unprovedJson "vacuous verification: module declares no theorem" 0 0
    let (axioms, bad?) := verifyAxioms replayedEnv auditRoots
    match bad? with
    | some bad =>
      let msg := s!"disallowed axiom `{bad.toString}` in verified module `{modStr}`"
      return Lean.Json.mkObj [
        ("ok", .bool true),
        ("proved", .bool false),
        ("error", .str msg),
        ("line", Lean.toJson (0 : Nat)),
        ("col", Lean.toJson (0 : Nat)),
        ("axioms", .arr (axioms.map fun a => .str (Certify.key a)))
      ]
    | none =>
      return Lean.Json.mkObj [
        ("ok", .bool true),
        ("proved", .bool true),
        ("axioms", .arr (axioms.map fun a => .str (Certify.key a)))
      ]
  catch e =>
    return unprovedJson e.toString 0 0

private def withId (id? : Option Lean.Json) (j : Lean.Json) : Lean.Json :=
  match id?, j with
  | some id, .obj kvs => .obj (kvs.insert "id" id)
  | _, other => other

private def handleRequest (stdout : IO.FS.Stream) (j : Lean.Json) : IO Bool := do
  let id? := (j.getObjVal? "id").toOption
  let op ← match j.getObjValAs? String "op" with
    | .ok op => pure op
    | .error _ =>
      respond stdout (withId id? (errorJson "missing or invalid field 'op'"))
      return true
  match op with
  | "handshake" =>
    respond stdout (withId id? (Lean.Json.mkObj [
      ("ok", .bool true),
      ("protocol", Lean.toJson protocolVersion),
      ("lean", .str Lean.versionString),
      ("capabilities", .arr #[.str "bv_decide", .str "compositional", .str "kernel_replay"])
    ]))
    return true
  | "verify" =>
    match j.getObjValAs? String "module", j.getObjValAs? String "source", parseTargets j with
    | .ok modStr, .ok source, .ok targets? =>
      respond stdout (withId id? (← verifySource modStr source targets?))
    | .error _, _, _ =>
      respond stdout (withId id? (errorJson "missing or invalid field 'module'"))
    | _, .error _, _ =>
      respond stdout (withId id? (errorJson "missing or invalid field 'source'"))
    | _, _, .error err =>
      respond stdout (withId id? (errorJson err))
    return true
  | "shutdown" =>
    respond stdout (withId id? (Lean.Json.mkObj [("ok", .bool true), ("shutdown", .bool true)]))
    return false
  | other =>
    respond stdout (withId id? (errorJson s!"unknown op '{other}'"))
    return true

/-- Entry point for `silicon-check serve`. Rejects extra CLI arguments. -/
def execute (args : List String) : IO (Except String UInt32) := do
  unless args.isEmpty do
    return .error "usage: silicon-check serve"
  let install ← Certify.findInstall
  Lean.searchPathRef.set [install.toolchain, install.library]
  unsafe Lean.enableInitializersExecution
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let raw ← stdin.getLine
    if raw.isEmpty then return .ok 0
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    match Lean.Json.parse line with
    | .error err =>
      respond stdout (errorJson s!"malformed JSON: {err}")
    | .ok j =>
      let keepGoing ← handleRequest stdout j
      if !keepGoing then return .ok 0
  return .ok 0

end Silicon.Source.Serve
