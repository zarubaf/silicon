-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Syntax
import Silicon.Source.Syntax
import Std.Data.HashMap

/-!
The tag check of section 7.5 of the front-end spec (slice 6b). `Flatten` calls `check` on the
lowered core module of each instantiation with two or more domains, right after its lowering, and
it charges `nodeCount` before it.

A tag is a set of domains of the owner, as indices of its domain table. The empty set is the
neutral tag. These rules define it:

- An input leaf has its declared domain, and the reset input `d$0rst` has the domain `d`. A
  register has the domain of its clock. A constant, an output of a child, and each other name are
  neutral. Until phase 15 of section 14.6, an output of a child without a domain is neutral.
  Until phase 14, no module with two or more domains has a child with a domain.
- A `let` and an own output have the tag of their expression: the union of the tags of the names
  that it reads. A `read` reads its address only.

The tags are the least fixed point of these unions (`solve`). Each round recomputes each `let` and
each output from the tags of the round before, in the order of the body. A round that changes no
tag ends the iteration. Each other round adds a domain to a tag. Thus the fuel of the number of
these nodes times the number of domains, plus one round, is enough (section 9.6). The fuel bounds
the definition, and it is not a charge of the cost model.

The walk (`check`) reads the statements in canonical order (core IR spec, section 3.3). In each
statement, it walks each expression in post-order. A node with two or more operands mixes when
the tags of its operands hold two different domains, and no operand holds two. After the
expressions of a statement, each target gets its check. A value with exactly one domain is
"Crossing" when that domain is not the domain of the target. The first error ends the check.

The walk skips the statements that a memory block of section 7.6 makes. At the `mem` statement of
a memory, it walks the request values of `Memory.requests` instead, each a target in the domain of
the memory. A temporary of a request value is an ordinary `let`.
-/
namespace Silicon.Source.Tags

/-! A tag: the indices of its domains, in increasing order, each once. -/
abbrev Tag := List Nat

/-! The union of two tags. -/
def join : Tag → Tag → Tag
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: join xs (y :: ys)
    else if y < x then y :: join (x :: xs) ys
    else x :: join xs ys

/-! A request value of a memory: the position of its call, and its lowered value. -/
structure Request where
  pos : Pos
  value : Core.Expr

/-!
A memory of the lowered module: its core name, the names of its block, and its request values.
The names are those of the response registers and of the request `let` values. The request values
come in the order of section 7.5.
-/
structure Memory where
  name : String
  block : List String
  requests : List Request

/-!
The tables of the check beside the core module, by core name. `ports` holds the declared domain of
each port leaf with a domain and of each reset input. `clocks` holds the domain of each clock
input, and `wires` the declared domain of each wire leaf with a domain.
-/
structure Info where
  domains : List String
  ports : List (String × Nat) := []
  clocks : List (String × Nat) := []
  wires : List (String × Nat) := []
  mems : List Memory := []

/-! The failure of a check: a source error, or a defect of the reference elaborator. -/
inductive Fault where
  | source (e : Error)
  | defect (msg : String)

/-! The `S024` text "Mixed domains" of section 6.2, for the operation `z`. -/
def mixedText (z a b : String) : String :=
  s!"{z} mixes the domain `{a}` and the domain `{b}`; compute it in one domain, or cross " ++
    "through an extern input with a `crossing` entry"

/-! The operation `{z}` of "Mixed domains" at a node. -/
def operation : String := "this operation"

/-! The `S024` text "Crossing" of section 6.2, for the target `t`. -/
def crossingText (t a b : String) : String :=
  s!"{t} is in the domain `{a}`, but its value is in the domain `{b}`; compute the value in " ++
    s!"`{a}`, or cross through an extern input with a `crossing` entry"

/-! The number of core nodes of an expression. -/
def exprNodes : Core.Expr → Nat
  | .ref .. | .port .. | .const .. => 1
  | .un _ _ a | .extract _ a .. | .replicate _ a _ | .read _ _ a => 1 + exprNodes a
  | .bin _ _ a b | .icmp _ _ a b => 1 + exprNodes a + exprNodes b
  | .mux _ s a b => 1 + exprNodes s + exprNodes a + exprNodes b

/-! The number of core nodes of a statement, with its reset and its connections. -/
def stmtNodes : Core.Stmt → Nat
  | .let_ _ _ _ e | .next _ _ e | .assign _ _ e => 1 + exprNodes e
  | .reg _ _ _ _ none | .mem .. => 1
  | .reg _ _ _ _ (some r) => 2 + exprNodes r.signal + exprNodes r.value
  | .write _ _ _ a d e => 1 + exprNodes a + exprNodes d + exprNodes e
  | .inst _ _ _ cs => cs.foldl (fun n c => n + 1 + exprNodes c.2) 1

/-!
The charge of the module of section 7.5: one unit for each core node. The core nodes are the
module, each port, each statement, each reset, each connection, and each expression node.
-/
def nodeCount (m : Core.Module) : Nat :=
  m.body.foldl (fun n s => n + stmtNodes s) (1 + m.ports.length)

/-! The tags of the base names and of the graph nodes. -/
structure Env where
  base : Std.HashMap String Nat
  graph : Std.HashMap String Tag

/-! The tag of a name: a base name has its domain, and a graph node its tag. -/
def Env.look (env : Env) (n : String) : Tag :=
  match env.base[n]? with
  | some d => [d]
  | none => env.graph.getD n []

/-! The tag of an expression: the union of the tags of the names that it reads. -/
def Env.tagOf (env : Env) : Core.Expr → Tag
  | .ref _ n => env.look n
  | .port .. | .const .. => []
  | .un _ _ a | .extract _ a .. | .replicate _ a _ | .read _ _ a => env.tagOf a
  | .bin _ _ a b | .icmp _ _ a b => join (env.tagOf a) (env.tagOf b)
  | .mux _ s a b => join (env.tagOf s) (join (env.tagOf a) (env.tagOf b))

/-! The graph nodes of a body: each `let` and each own output, with its expression. -/
def graphNodes (body : List Core.Stmt) : List (String × Core.Expr) :=
  body.filterMap fun
    | .let_ _ n _ e | .assign _ n e => some (n, e)
    | _ => none

/-! The least fixed point of the unions, with `fuel` rounds at most (see the module doc). -/
def solve (base : Std.HashMap String Nat) (ns : List (String × Core.Expr)) :
    Nat → Std.HashMap String Tag → Std.HashMap String Tag
  | 0, g => g
  | fuel + 1, g =>
    let env : Env := ⟨base, g⟩
    let (g', changed) := ns.foldl (fun (acc : Std.HashMap String Tag × Bool) (n, e) =>
      let t := join (acc.1.getD n []) (env.tagOf e)
      if t == acc.1.getD n [] then acc else (acc.1.insert n t, true)) (g, false)
    if changed then solve base ns fuel g' else g'

/-! The name of a domain for a message. -/
def domainName (ds : List String) (d : Nat) : String := ds.getD d ""

/-! The source position of a core node. -/
def srcPos (p : Core.Pos) : Pos := ⟨p.file, p.line, p.col⟩

/-!
The mix check of a node at `p` with the operand tags `ts`. The result is the tag of the node. `{a}`
is the domain of the first operand with a domain, and `{b}` the domain of the first later operand
with another domain.
-/
def mix (ds : List String) (p : Core.Pos) (ts : List Tag) : Except Fault Tag := do
  let t := ts.foldl join []
  if ts.any (·.length ≥ 2) then return t
  match ts.filterMap (·.head?) with
  | a :: rest =>
    match rest.find? (· != a) with
    | some b =>
      throw (.source ⟨.S024, srcPos p, mixedText operation (domainName ds a)
        (domainName ds b)⟩)
    | none => return t
  | [] => return t

/-! The walk of an expression in post-order. The result is its tag. -/
def walk (env : Env) (ds : List String) : Core.Expr → Except Fault Tag
  | .ref _ n => pure (env.look n)
  | .port .. | .const .. => pure []
  | .un _ _ a | .extract _ a .. | .replicate _ a _ | .read _ _ a => walk env ds a
  | .bin p _ a b | .icmp p _ a b => do
    let ta ← walk env ds a
    let tb ← walk env ds b
    mix ds p [ta, tb]
  | .mux p s a b => do
    let ts ← walk env ds s
    let ta ← walk env ds a
    let tb ← walk env ds b
    mix ds p [ts, ta, tb]

/-!
The target check: the value of the tag `t` goes to the target `what` of the domain `d`, at the
position `p`.
-/
def target (ds : List String) (p : Pos) (what : String) (d : Nat) (t : Tag) :
    Except Fault Unit :=
  match t with
  | [b] =>
    if b == d then pure ()
    else throw (.source ⟨.S024, p, crossingText what (domainName ds d) (domainName ds b)⟩)
  | _ => pure ()

/-! The walk of an expression, then the check of its target, if it has one. -/
def walkTo (env : Env) (ds : List String) (e : Core.Expr) (p : Pos) (what : String)
    (d : Option Nat) : Except Fault Unit := do
  let t ← walk env ds e
  match d with
  | some d => target ds p what d t
  | none => pure ()

/-! The kind rank of a statement in canonical order (core IR spec, section 3.3). -/
def rank : Core.Stmt → Nat
  | .reg .. => 0 | .mem .. => 1 | .inst .. => 2 | .let_ .. => 3 | .next .. => 4
  | .write .. => 5 | .assign .. => 6

/-! The sort key of a statement in canonical order: its kind, its name, and its port. -/
def key : Core.Stmt → Nat × String × Nat
  | s@(.let_ _ n ..) | s@(.reg _ n ..) | s@(.next _ n _) | s@(.mem _ n ..) | s@(.inst _ n ..)
  | s@(.assign _ n _) => (rank s, n, 0)
  | s@(.write _ m k ..) => (rank s, m, k)

/-! The strict order of two statements in canonical order. -/
def before (a b : Core.Stmt) : Bool :=
  let (r, n, k) := key a
  let (r', n', k') := key b
  r < r' || (r == r' && (n < n' || (n == n' && k < k')))

/-! The ports of the child item `m` of `items`, in port order. -/
def childPorts (items : List Core.Item) (m : String) : List Core.Port :=
  match items.find? (·.name == m) with
  | some it => it.ports
  | none => []

/-!
The tag check of the lowered module `m` with the domain table and the tables of `info`. `items`
are the items lowered before it, with each child of `m`.
-/
def check (info : Info) (items : List Core.Item) (m : Core.Module) : Except Fault Unit := do
  let ds := info.domains
  let clocks : Std.HashMap String Nat := Std.HashMap.ofList info.clocks
  -- The base names: the port leaves, the reset inputs, and the registers.
  let mut base : Std.HashMap String Nat := Std.HashMap.ofList info.ports
  for s in m.body do
    if let .reg _ n _ clk _ := s then
      match clocks[clk]? with
      | some d => base := base.insert n d
      | none => throw (.defect s!"the register `{n}` has no clock of a domain")
  let ns := graphNodes m.body
  let env : Env := ⟨base, solve base ns (ns.length * ds.length + 1) {}⟩
  let wires : Std.HashMap String Nat := Std.HashMap.ofList info.wires
  let ports : Std.HashMap String Nat := Std.HashMap.ofList info.ports
  let block : Std.HashMap String Unit :=
    info.mems.foldl (fun t mm => mm.block.foldl (fun t n => t.insert n ()) t) {}
  for s in m.body.mergeSort before do
    match s with
    | .reg .. | .write .. => pure ()
    | .mem _ n _ _ clk =>
      let some d := clocks[clk]? | throw (.defect s!"the memory `{n}` has no clock of a domain")
      let some mm := info.mems.find? (·.name == n)
        | throw (.defect s!"the memory `{n}` has no requests")
      for r in mm.requests do
        walkTo env ds r.value r.pos s!"the memory `{n}`" (some d)
    | .inst _ _ cm cs =>
      let ps := childPorts items cm
      if ps.any (·.ty == .clock) then
        throw (.defect "a child with a domain in a module with two or more domains")
      let idx (c : String × Core.Expr) : Nat := (ps.findIdx? (·.name == c.1)).getD ps.length
      for c in cs.mergeSort (fun a b => idx a ≤ idx b) do
        discard <| walk env ds c.2
    | .let_ p n _ e =>
      unless block.contains n do
        walkTo env ds e (srcPos p) s!"the wire `{n}`" wires[n]?
    | .next p n e =>
      unless block.contains n do
        walkTo env ds e (srcPos p) s!"the register `{n}`" base[n]?
    | .assign p n e => walkTo env ds e (srcPos p) s!"the output `{n}`" ports[n]?

end Silicon.Source.Tags
