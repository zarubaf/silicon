-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Semantics.Interface

/-! Vectors keep port order. Only spaces and tabs separate input tokens. -/
namespace Silicon.Core

private def vectorSpace (c : Char) : Bool := c == ' ' || c == '\t'

private def parsePairs : List Port → List String → Except String (List (String × Nat))
  | [], [] => .ok []
  | [], _ => .error "extra input tokens"
  | p :: ps, tokens => do
    if p.dir != .input then return ← parsePairs ps tokens
    match p.ty with
    | .clock => parsePairs ps tokens
    | .bits width =>
      let name :: value :: rest := tokens | .error "missing input"
      if name != p.name then throw s!"expected input {p.name}"
      if value.isEmpty || !value.toList.all Char.isDigit then
        throw "expected a decimal natural number"
      let some n := value.toNat? | .error "expected a decimal natural number"
      if n >= 2 ^ width then throw s!"input {name} exceeds its width"
      return (name, n) :: (← parsePairs ps rest)

/-! The names of the event field are clock inputs with an edge. They come in port order, and
each name comes at most once. Each other name is a fault (core spec section 6.4.3). -/
private def parseEdges : List Port → List String → Except String (List String)
  | _, [] => .ok []
  | [], name :: _ => .error s!"unexpected event name {name}"
  | p :: ps, name :: rest => do
    if p.dir == .input && p.name == name then
      if let .clock := p.ty then return name :: (← parseEdges ps rest)
    parseEdges ps (name :: rest)

private def stripPrefix (start text : List Char) : Option (List Char) :=
  if start.isPrefixOf text then some (text.drop start.length) else none

private def splitTokens (chars : List Char) : List String :=
  ((String.ofList (chars.map fun c => if c == '\t' then ' ' else c)).splitOn " ").filter
    (fun s => !s.isEmpty)

/-!
The tokens of the field `in=(...)` and of the optional event field `ev=(...)` of an input line.
One or more spaces or tabs separate the two fields.
-/
def lineTokens (line : String) : Except String (List String × Option (List String)) := do
  let chars := line.toList
  if chars.any (fun c => c == '\r' || c == '\n') then throw "invalid input line ending"
  let text := ((chars.dropWhile vectorSpace).reverse.dropWhile vectorSpace).reverse
  let some body := stripPrefix "in=(".toList text | throw "expected in=(...)"
  let (inputs, rest) := body.span (· != ')')
  let ')' :: rest := rest | throw "expected in=(...)"
  if rest.isEmpty then return (splitTokens inputs, none)
  let field := rest.dropWhile vectorSpace
  if field.length == rest.length then throw "expected a space before ev=(...)"
  let some edges := stripPrefix "ev=(".toList field | throw "expected ev=(...)"
  if edges.getLast? != some ')' then throw "expected ev=(...)"
  return (splitTokens inputs, some (splitTokens edges.dropLast))

/-! The name and value tokens of an input line `in=(...)` without an event field. -/
def inputTokens (line : String) : Except String (List String) := do
  match ← lineTokens line with
  | (tokens, none) => return tokens
  | (_, some _) => throw "unexpected event field"

/-!
The input values and the event of an input line. Without the event field, the step has the
full event, so each input line from before the event field keeps its meaning.
-/
def parseInputLine (ports : List Port) (line : String) :
    Except String (List (String × Nat) × Semantics.Event) := do
  let (inputs, edges) ← lineTokens line
  let values ← parsePairs ports inputs
  match edges with
  | none => return (values, Semantics.Event.full)
  | some names =>
    let names ← parseEdges ports names
    return (values, fun clock => names.contains clock)

/-! An output line from the names and the printed values of the outputs. -/
def outputLine (values : List (String × String)) : String :=
  "out=(" ++ String.intercalate " " (values.map fun (n, v) => s!"{n} {v}") ++ ")\n"

def printOutputLine (values : List (String × Nat)) : String :=
  outputLine (values.map fun (n, v) => (n, toString v))

def errorLine (e : Error) : String :=
  s!"error[{e.code}]: {e.pos.line}:{e.pos.col}: {e.msg}"

end Silicon.Core
