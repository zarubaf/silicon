-- SPDX-License-Identifier: Apache-2.0
import Lean
import Silicon.Source.Certify.Build
import Silicon.Source.Certify.Replay

/-!
Persistent line-delimited JSON-RPC verification worker (`silicon-check serve`). It accepts
`handshake`, `verify`, and `shutdown` requests over stdin/stdout, checks submitted Lean modules
in memory without writing temporary files, and rejects any declaration whose axiom closure leaves
the base policy (`propext`, `Quot.sound`, `Classical.choice`).

This module imports no `Proof` module.
-/
namespace Silicon.Source.Serve

/-- Protocol version reported during `handshake`. -/
def protocolVersion : Nat := 1

/-- Axioms allowed in verified modules (`sorryAx`, user axioms, and `native_decide` fail). -/
private def basePolicy : List Lean.Name := [``propext, ``Quot.sound, ``Classical.choice]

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

/--
Verifies a Lean module source string in memory against the current `Lean.searchPathRef`.
No temporary files are written to disk, and diagnostics are returned as structured JSON rather
than printed to stdout.
-/
def verifySource (modStr source : String) : IO Lean.Json := do
  try
    let modName := Certify.moduleName modStr
    let fileName := s!"{modStr}.lean"
    let opts : Lean.Options := {}
    let inputCtx := Lean.Parser.mkInputContext source fileName
    let (header, parserState, messages) ← Lean.Parser.parseHeader inputCtx
    let (env, messages) ← Lean.Elab.processHeader header opts messages inputCtx
    if messages.hasErrors then
      let (msg, line, col) ← firstMessageError messages
      return unprovedJson msg line col
    let env := env.setMainModule modName
    let cmdState := Lean.Elab.Command.mkState env messages opts
    let finalState ← Lean.Elab.IO.processCommands inputCtx parserState cmdState
    if finalState.commandState.messages.hasErrors then
      let (msg, line, col) ← firstMessageError finalState.commandState.messages
      return unprovedJson msg line col
    let outEnv := finalState.commandState.env
    let roots := outEnv.constants.foldStage2 (fun acc n _ => n :: acc) []
    let axioms := Certify.axiomsOf outEnv.toKernelEnv roots
    match axioms.find? (!basePolicy.contains ·) with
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

private def handleRequest (stdout : IO.FS.Stream) (j : Lean.Json) : IO Bool := do
  let op ← match j.getObjValAs? String "op" with
    | .ok op => pure op
    | .error _ =>
      respond stdout (errorJson "missing or invalid field 'op'")
      return true
  match op with
  | "handshake" =>
    respond stdout (Lean.Json.mkObj [
      ("ok", .bool true),
      ("protocol", Lean.toJson protocolVersion),
      ("lean", .str Lean.versionString),
      ("capabilities", .arr #[.str "bv_decide", .str "compositional", .str "kernel_replay"])
    ])
    return true
  | "verify" =>
    match j.getObjValAs? String "module", j.getObjValAs? String "source" with
    | .ok modStr, .ok source =>
      respond stdout (← verifySource modStr source)
    | .error _, _ =>
      respond stdout (errorJson "missing or invalid field 'module'")
    | _, .error _ =>
      respond stdout (errorJson "missing or invalid field 'source'")
    return true
  | "shutdown" =>
    respond stdout (Lean.Json.mkObj [("ok", .bool true), ("shutdown", .bool true)])
    return false
  | other =>
    respond stdout (errorJson s!"unknown op '{other}'")
    return true

/-- Entry point for `silicon-check serve`. -/
def execute (_args : List String) : IO UInt32 := do
  let install ← Certify.findInstall
  Lean.searchPathRef.set [install.toolchain, install.library]
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let raw ← stdin.getLine
    if raw.isEmpty then return 0
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    match Lean.Json.parse line with
    | .error err =>
      respond stdout (errorJson s!"malformed JSON: {err}")
    | .ok j =>
      let keepGoing ← handleRequest stdout j
      if !keepGoing then return 0
  return 0

end Silicon.Source.Serve
