-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Syntax
import Silicon.Core.Deps
import Silicon.Source.Syntax
import Std.Data.HashMap
import Std.Data.HashSet

/-!
The tag check of section 7.5 of the front-end spec (slice 6b). `Flatten` calls `check` on the
lowered core module of each instantiation with two or more domains, right after its lowering, and
it charges `nodeCount` before it.

A tag is a set of domains of the owner, as indices of its domain table. The empty set is the
neutral tag. These rules define it:

- An input leaf has its declared domain, and the reset input `d$0rst` has the domain `d`. A
  register has the domain of its clock. An output `u.q` of a child with a domain has the parent
  domain that the map of `u` gives the declared domain of `q`. A constant and each other name are
  neutral.
- A `let` and an own output have the tag of their expression: the union of the tags of the names
  that it reads. A `read` reads its address only.
- An output `u.q` of a child without a domain has the union of the tags of some connections of
  `u`. These are the connections to the inputs in the port dependencies of `q` (core IR spec,
  section 5.3). `Child.deps` holds them, and `Flatten` computes them before the check.

The tags are the least fixed point of these unions (`solve`). A node first takes the domains of the
base names that it reads. Then a work list joins each tag that grows into each node that reads it.
Each step takes a node from the list, and only a tag that grows puts a node back. A tag grows at
most once for each domain. Thus the fuel of the number of these nodes times one more than the
number of domains, plus one step, is enough (section 9.6). The fuel exists for the termination
proof of Lean, and it is not a charge of the cost model. The work list ends on a cycle too. A work
list that is not empty when the fuel ends is a defect, so the check never accepts in silence.

The walk (`check`) reads the statements in canonical order (core IR spec, section 3.3). In each
statement, it walks each expression in post-order. A node with two or more operands mixes when
the tags of its operands hold two different domains, and no operand holds two. After the
expressions of a statement, each target gets its check. A value with exactly one domain is
"Crossing" when that domain is not the domain of the target. The first error ends the check.

The walk skips the statements that a memory block of section 7.6 makes. At the `mem` statement of
a memory, it walks the request values of `Memory.requests` instead, each a target in the domain of
the memory. A temporary of a request value is an ordinary `let`.

At an `inst`, the walk skips the clock and the reset connections, which the map makes. Each other
connection in port order gets its walk, then the check of its target. An input of a child with a
domain is a target in the parent domain of its declared domain. Its position is the `:=`
statement that binds it. An input of a child without a domain is no target. Instead, each output
leaf of such a child gets the mix check after the connections, in port order, at the `inst`. Its
operands are the tags of the connections in its dependencies, in port order.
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
A child item for the check of a parent, by core name. It holds its core ports, the declared domain
of each port leaf with a domain, and its clock and reset inputs. A declared domain is the index of
a formal of the child. `deps` holds the port dependencies of the item once they are known. An
extern has them from its lowering, and a module from the first check that needs them. `module`
holds the core module of a module item, for that computation.
-/
structure Child where
  ports : List Core.Port
  domains : Std.HashMap String Nat := {}
  control : Std.HashMap String Unit := {}
  deps : Option (List (String × List String)) := none
  module : Option Core.Module := none

/-!
An `inst` of the lowered module. It holds the core name of the instance and the parent domain of
each formal of the child, in clause order. `binds` holds the position of the `:=` statement of
each input leaf.
-/
structure Link where
  name : String
  map : Array Nat
  binds : Std.HashMap String Pos := {}

/-!
The tables of the check beside the core module, by core name. `ports` holds the declared domain of
each port leaf with a domain and of each reset input. `clocks` holds the domain of each clock
input, and `wires` the declared domain of each wire leaf with a domain. `links` holds each
`inst`.
-/
structure Info where
  domains : List String
  ports : Array (String × Nat) := #[]
  clocks : Array (String × Nat) := #[]
  wires : Array (String × Nat) := #[]
  mems : Array Memory := #[]
  links : Array Link := #[]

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

/-! The operation `{z}` of "Mixed domains" at the output `q` of the child without a domain `u`. -/
def childOutput (q u : String) : String := s!"the output `{q}` of the combinational child `{u}`"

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

/-!
The outputs of the children with a domain, by the core name of the instance. Each holds the
declared domain of each output leaf of the child, and the map of the instance.
-/
abbrev Outs := Std.HashMap String (Std.HashMap String Nat × Array Nat)

/-! The tag of the output `q` of the instance `u`: the parent domain of its declared domain. -/
def outTag (outs : Outs) (u q : String) : Tag :=
  match outs[u]? with
  | some (ds, map) =>
    match ds[q]? with
    | some k => match map[k]? with
      | some d => [d]
      | none => []
    | none => []
  | none => []

/-!
A graph node, as the core IR names it (core IR spec, section 5.3). It is a `let` or an own output
by its name, or an output `u.q` of a child.
-/
abbrev Node := Core.Deps.Node

/-! The tags of the base names, of the outputs of the children, and of the graph nodes. -/
structure Env where
  base : Std.HashMap String Nat
  outs : Outs
  graph : Std.HashMap Node Tag

/-! The tag of a name: a base name has its domain, and a graph node its tag. -/
def Env.look (env : Env) (n : String) : Tag :=
  match env.base[n]? with
  | some d => [d]
  | none => env.graph.getD (.name n) []

/-! The reads of an expression, before `acc`. A `read` reads its address only. -/
def reads (acc : List Node) : Core.Expr → List Node
  | .ref _ n => .name n :: acc
  | .port _ u q => .port u q :: acc
  | .const .. => acc
  | .un _ _ a | .extract _ a .. | .replicate _ a _ | .read _ _ a => reads acc a
  | .bin _ _ a b | .icmp _ _ a b => reads (reads acc b) a
  | .mux _ s a b => reads (reads (reads acc b) a) s

/-!
The graph nodes of a body: each `let` and each own output, with its expression. The value of a
node is the union of the tags of its expressions.
-/
def graphNodes (body : List Core.Stmt) : Array (Node × List Core.Expr) :=
  body.foldl (fun ns s => match s with
    | .let_ _ n _ e | .assign _ n e => ns.push (.name n, [e])
    | _ => ns) #[]

/-! The read of the dependencies `d` (section 7.5): one unit for each entry and each input. -/
def readUnits (d : List (String × List String)) : Nat :=
  d.foldl (fun n (_, ins) => n + 1 + ins.length) 0

/-! A node of the graph of the charge (section 7.5, "Cone of an output"). -/
inductive Key where
  | name (n : String)
  | out (w q : String)
  | conn (w i : String)
  deriving BEq, Hashable

/-! The edge of a read: a name reaches a `let` or an output, and `w.q` its output node. -/
def Key.ofRead : Node → Key
  | .name n => .name n
  | .port w q => .out w q

/-!
The graph of the charge of the module `m`: the number of edges and the targets of each node.
`deps` gives the dependencies of each child item by its name. The first equation of a key wins.
-/
def chargeGraph (m : Core.Module) (deps : String → Option (List (String × List String))) :
    Std.HashMap Key (Nat × List Key) := Id.run do
  let mut g : Std.HashMap Key (Nat × List Key) := {}
  let add (g : Std.HashMap Key (Nat × List Key)) (k : Key) (rs : List Key) :=
    if g.contains k then g else g.insert k (rs.length, rs)
  for s in m.body do
    match s with
    | .let_ _ n _ e | .assign _ n e => g := add g (.name n) ((reads [] e).map Key.ofRead)
    | .inst _ w cm cs =>
      for (i, e) in cs do
        g := add g (.conn w i) ((reads [] e).map Key.ofRead)
      for (q, ins) in (deps cm).getD [] do
        g := add g (.out w q) (ins.map (Key.conn w))
    | _ => pure ()
  return g

/-!
The units of the cone of the output `o` in the graph `g`. Each node that `o` reaches costs one unit,
`o` included, and each edge of such a node costs one unit. The fuel is the number of edges plus
one, which bounds the steps of the search.
-/
def coneUnits (g : Std.HashMap Key (Nat × List Key)) (o : String) : Nat :=
  go (g.fold (fun n _ v => n + v.1) 1) [.name o] {} 0
where
  go : Nat → List Key → Std.HashSet Key → Nat → Nat
    | 0, _, _, n => n
    | _, [], _, n => n
    | fuel + 1, k :: rest, seen, n =>
      match seen.contains k, g[k]? with
      | false, some (e, ts) => go fuel (ts ++ rest) (seen.insert k) (n + 1 + e)
      | _, _ => go fuel rest seen n

/-!
The work list of the fixed point: each step takes the node `j` and joins its tag into each node
that reads it. A node whose tag grows goes back on the list. The result is `none` when the fuel
ends before the list.
-/
def spread (readers : Array (List Nat)) : Nat → List Nat → Array Tag → Option (Array Tag)
  | _, [], ts => some ts
  | 0, _ :: _, _ => none
  | fuel + 1, j :: rest, ts =>
    let t := ts.getD j []
    let (ts, rest) := (readers.getD j []).foldl (fun (acc : Array Tag × List Nat) k =>
      let old := acc.1.getD k []
      let u := join old t
      if u == old then acc else (acc.1.modify k (fun _ => u), k :: acc.2)) (ts, rest)
    spread readers fuel rest ts

/-!
The least fixed point of the unions over the graph nodes `ns` (see the module doc). The result is
`none` when the fuel ends before the work list.
-/
def solve (base : Std.HashMap String Nat) (outs : Outs) (ns : Array (Node × List Core.Expr))
    (domains : Nat) : Option (Std.HashMap Node Tag) := Id.run do
  let index : Std.HashMap Node Nat :=
    ns.foldl (fun (acc : Std.HashMap Node Nat × Nat) (n, _) => (acc.1.insert n acc.2, acc.2 + 1))
      ({}, 0) |>.1
  let mut ts : Array Tag := #[]
  let mut readers : Array (List Nat) := Array.replicate ns.size []
  let mut list : List Nat := []
  for ((_, es), k) in ns.zipIdx do
    let mut t : Tag := []
    for r in es.foldl reads [] do
      match r with
      | .port u q =>
        if outs.contains u then t := join t (outTag outs u q)
        else if let some j := index[r]? then readers := readers.modify j (k :: ·)
      | .name n =>
        match base[n]?, index[r]? with
        | some d, _ => t := join t [d]
        | none, some j => readers := readers.modify j (k :: ·)
        | none, none => pure ()
    ts := ts.push t
    unless t.isEmpty do list := k :: list
  let some done := spread readers (ns.size * (domains + 1) + 1) list ts | return none
  return some (ns.zipIdx.foldl (fun g ((n, _), k) => g.insert n (done.getD k [])) {})

/-! The name of a domain for a message. -/
def domainName (ds : List String) (d : Nat) : String := ds.getD d ""

/-! The source position of a core node. -/
def srcPos (p : Core.Pos) : Pos := ⟨p.file, p.line, p.col⟩

/-!
The mix check of the operation `z` at `p` with the operand tags `ts`. The result is the tag of the
operation. `{a}` is the domain of the first operand with a domain, and `{b}` the domain of the first
later operand with another domain.
-/
def mix (ds : List String) (z : String) (p : Pos) (ts : List Tag) : Except Fault Tag := do
  let t := ts.foldl join []
  if ts.any (·.length ≥ 2) then return t
  match ts.filterMap (·.head?) with
  | a :: rest =>
    match rest.find? (· != a) with
    | some b =>
      throw (.source ⟨.S024, p, mixedText z (domainName ds a)
        (domainName ds b)⟩)
    | none => return t
  | [] => return t

/-! The walk of an expression in post-order. The result is its tag. -/
def walk (env : Env) (ds : List String) : Core.Expr → Except Fault Tag
  | .ref _ n => pure (env.look n)
  | .port _ u q =>
    pure (if env.outs.contains u then outTag env.outs u q else env.graph.getD (.port u q) [])
  | .const .. => pure []
  | .un _ _ a | .extract _ a .. | .replicate _ a _ | .read _ _ a => walk env ds a
  | .bin p _ a b | .icmp p _ a b => do
    let ta ← walk env ds a
    let tb ← walk env ds b
    mix ds operation (srcPos p) [ta, tb]
  | .mux p s a b => do
    let ts ← walk env ds s
    let ta ← walk env ds a
    let tb ← walk env ds b
    mix ds operation (srcPos p) [ts, ta, tb]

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

/-!
The tag check of the lowered module `m` with the domain table and the tables of `info`. `items`
holds each child item of `m`, by its item name.
-/
def check (info : Info) (items : Std.HashMap String Child) (m : Core.Module) :
    Except Fault Unit := do
  let ds := info.domains
  let table (xs : Array (String × Nat)) : Std.HashMap String Nat :=
    xs.foldl (fun t (n, d) => t.insert n d) {}
  let clocks := table info.clocks
  -- The base names: the port leaves, the reset inputs, and the registers.
  let mut base := table info.ports
  for s in m.body do
    if let .reg _ n _ clk _ := s then
      match clocks[clk]? with
      | some d => base := base.insert n d
      | none => throw (.defect s!"the register `{n}` has no clock of a domain")
  let links : Std.HashMap String Link := info.links.foldl (fun t l => t.insert l.name l) {}
  -- The outputs of each child with a domain.
  let mut outs : Outs := {}
  for s in m.body do
    if let .inst _ u cm _ := s then
      if let (some l, some c) := (links[u]?, items[cm]?) then
        unless l.map.isEmpty do outs := outs.insert u (c.domains, l.map)
  -- The outputs of each child without a domain read the connections in their dependencies.
  let mut ns := graphNodes m.body
  for s in m.body do
    if let .inst _ u cm cs := s then
      if let (false, some deps) := (outs.contains u, (items[cm]?).bind (·.deps)) then
        for (q, ins) in deps do
          ns := ns.push (.port u q, ins.filterMap fun i => List.lookup i cs)
  let some graph := solve base outs ns ds.length
    | throw (.defect "the fuel of the tag solver ended before its work list")
  let env : Env := ⟨base, outs, graph⟩
  let wires := table info.wires
  let ports := table info.ports
  let block : Std.HashMap String Unit :=
    info.mems.foldl (fun t mm => mm.block.foldl (fun t n => t.insert n ()) t) {}
  let mems : Std.HashMap String Memory := info.mems.foldl (fun t mm => t.insert mm.name mm) {}
  for s in m.body.mergeSort before do
    match s with
    | .reg .. | .write .. => pure ()
    | .mem _ n _ _ clk =>
      let some d := clocks[clk]? | throw (.defect s!"the memory `{n}` has no clock of a domain")
      let some mm := mems[n]?
        | throw (.defect s!"the memory `{n}` has no requests")
      for r in mm.requests do
        walkTo env ds r.value r.pos s!"the memory `{n}`" (some d)
    | .inst p u cm cs =>
      let ch := items.getD cm { ports := [] }
      let ps := ch.ports
      let order : Std.HashMap String Nat :=
        ps.foldl (fun (acc : Std.HashMap String Nat × Nat) p =>
          (acc.1.insert p.name acc.2, acc.2 + 1)) ({}, 0) |>.1
      let idx (c : String × Core.Expr) : Nat := order.getD c.1 ps.length
      let link := links[u]?
      -- The tag of each connection to a child without a domain, with its place in port order.
      let mut tagged : Std.HashMap String (Nat × Tag) := {}
      for c in cs.mergeSort (fun a b => idx a ≤ idx b) do
        unless ch.control.contains c.1 do
          -- The parent domain of the declared domain of the input, for a child with a domain.
          let d : Option Nat := link.bind fun l => (ch.domains[c.1]?).bind fun k => l.map[k]?
          match d, link with
          | some d, some l =>
            let some p := l.binds[c.1]?
              | throw (.defect s!"the input `{c.1}` of `{u}` has no binding")
            walkTo env ds c.2 p s!"the input `{c.1}` of `{u}`" (some d)
          | _, _ =>
            let t ← walk env ds c.2
            tagged := tagged.insert c.1 (idx c, t)
      -- Each output leaf of a child without a domain mixes the connections in its dependencies.
      if let (false, some deps) := (outs.contains u, ch.deps) then
        for (q, ins) in deps do
          let ts := (ins.filterMap tagged.get?).mergeSort (fun a b => a.1 ≤ b.1)
          discard <| mix ds (childOutput q u) (srcPos p) (ts.map (·.2))
    | .let_ p n _ e =>
      unless block.contains n do
        walkTo env ds e (srcPos p) s!"the wire `{n}`" wires[n]?
    | .next p n e =>
      unless block.contains n do
        walkTo env ds e (srcPos p) s!"the register `{n}`" base[n]?
    | .assign p n e => walkTo env ds e (srcPos p) s!"the output `{n}`" ports[n]?

end Silicon.Source.Tags
