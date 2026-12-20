-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Typed
import Silicon.Core.Kernel.Tree

/-!
The kernel forms of the rules `Combinational` and `Hierarchy`, the rules of the passes `e008` and
`e010` (#585). The pass `e008` looks up graph nodes, cache entries, and child contracts in lists,
and `designDeps` runs one round for each item. `combinationalOk` finds the contracts of the
children in a few rounds, and it searches each graph once with a search tree. The search gives
each node a rank and the mask of the inputs that it reads. The check then needs only two facts.
Each read edge lowers the rank and keeps the mask. Each data input is in its own mask. The proof
uses only these facts, so the search and its trees need no proof.
-/
namespace Silicon.Core.Kernel

open Deps (Node)

/-! No UTF-8 byte is 255, so the byte 255 separates the instance from the output. -/
def nodeKey : Node → Nat
  | .name s => 2 * key s
  | .port i o => 2 * pack (o.toByteArray.data.toList ++ 255 :: i.toByteArray.data.toList) + 1

/-! The graph of a module without the filter of `Deps.graph`. -/
def rows (t : Tree Deps) (m : Module) : List (Node × List Node) :=
  m.body.flatMap (Deps.equations t.get?)

/-! ## The search -/
inductive Cell where
  | fresh
  | active
  | done (rank mask : Nat)

abbrev Cells := Tree (List Node × Cell)

def inputBit (inputs : Tree Nat) : Node → Nat
  | .name s => match inputs.get? s with
    | some j => 2 ^ j
    | none => 0
  | .port .. => 0

/-! The highest rank and the joined mask of the nodes `ns`. -/
def visitAll (visit : Node → Cells → Option (Nat × Nat × Cells)) :
    List Node → Nat → Nat → Cells → Option (Nat × Nat × Cells)
  | [], rank, mask, cells => some (rank, mask, cells)
  | n :: ns, rank, mask, cells => match visit n cells with
    | none => none
    | some (r, k, cells) => visitAll visit ns (max rank r) (mask ||| k) cells
termination_by structural ns => ns

/-! A node without a row has the rank 0. A node on a cycle stops the search. -/
def visit (inputs : Tree Nat) : Nat → Node → Cells → Option (Nat × Nat × Cells)
  | 0, _, _ => none
  | fuel + 1, n, cells =>
    let k := nodeKey n
    match cells.find? k with
    | none => some (0, inputBit inputs n, cells)
    | some (_, .active) => none
    | some (_, .done r mask) => some (r, mask, cells)
    | some (deps, .fresh) =>
      let cells := cells.update (fun e => (e.1, .active)) k
      match visitAll (fun n c => visit inputs fuel n c) deps 0 0 cells with
      | none => none
      | some (r, mask, cells) =>
        some (r + 1, mask, cells.update (fun e => (e.1, .done (r + 1) mask)) k)
termination_by structural fuel => fuel

/-! The rank and the input mask of each node of the rows `rs`. -/
def searchRows (inputs : Tree Nat) (rs : List (Node × List Node)) :
    Option (Node → Nat × Nat) :=
  let cells := Tree.ofKeys (rs.map fun row => (nodeKey row.1, (row.2, Cell.fresh)))
  match visitAll (visit inputs (rs.length + 1)) (rs.map Prod.fst) 0 0 cells with
  | none => none
  | some (_, _, cells) => some fun n => match cells.find? (nodeKey n) with
    | some (_, .done r mask) => (r, mask)
    | some _ => (0, 0)
    | none => (0, inputBit inputs n)

/-! The rank and the input mask of each node of the module `m`. -/
def search (t : Tree Deps) (m : Module) : Option (Node → Nat × Nat) :=
  searchRows (Tree.ofList (Deps.inputs m).zipIdx) (rows t m)

/-! ## The check -/
/-! Each read edge lowers the rank. -/
def ranksOk (f : Node → Nat × Nat) (rs : List (Node × List Node)) : Bool :=
  rs.all fun row => row.2.all fun dep => Nat.blt (f dep).1 (f row.1).1

/-! Each read edge lowers the rank and keeps the mask. Each data input is in its own mask. -/
def graphOk (f : Node → Nat × Nat) (rs : List (Node × List Node)) (m : Module) : Bool :=
  ranksOk f rs &&
  (rs.all fun row => row.2.all fun dep => ((f dep).2 ||| (f row.1).2) == (f row.1).2) &&
  (Deps.inputs m).zipIdx.all fun e => (f (.name e.1)).2.testBit e.2

def moduleOk (t : Tree Deps) (m : Module) : Bool :=
  match search t m with
  | some f => graphOk f (rows t m) m
  | none => false

/-! The data inputs in the mask `k`. -/
def maskInputs (m : Module) (k : Nat) : List String :=
  (Deps.inputs m).zipIdx.filterMap fun e => if k.testBit e.2 then some e.1 else none

/-! The contract of an item, as `Typed.dependencyTable` gives it. -/
def itemDeps (t : Tree Deps) : Item → Deps
  | .extern e => Typed.externDeps e
  | .module m => match search t m with
    | some f => m.ports.filterMap fun p =>
      if p.dir == .output then some (p.name, maskInputs m (f (.name p.name)).2) else none
    | none => []

def nextTable (d : Design) (t : Tree Deps) : List (String × Deps) :=
  d.items.map fun i => (Item.name i, itemDeps t i)

/-! The rounds start with no contract. They stop when a round changes no contract. -/
def settle (d : Design) : Nat → List (String × Deps) → Option (Tree Deps)
  | 0, _ => none
  | fuel + 1, table =>
    let t := Tree.ofList table
    let next := nextTable d t
    if next = table then some t else settle d fuel next
termination_by structural fuel => fuel

def combinationalOk (d : Design) : Bool :=
  match settle d d.depsFuel [] with
  | some t => (Typed.modules d).all (moduleOk t)
  | none => false

/-! ## The rule `Hierarchy` -/
/-!
The pass `e010` looks up each module and each rank in a list, so its cost is the square of the
number of modules. The search ranks the instance graph with a search tree instead.
-/
def hierarchyOk (d : Design) : Bool :=
  let g := Typed.hierarchyGraph d
  match searchRows .leaf g with
  | some f => ranksOk f g
  | none => false

end Silicon.Core.Kernel
