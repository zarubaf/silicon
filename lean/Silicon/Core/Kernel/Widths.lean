-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Kernel.Check
import Silicon.Core.Kernel.Deps

/-!
The kernel form of the rule `Widths`, the rule of the pass `e004` (#585). The pass is slow in the
kernel for three reasons. It looks up each name in the list of the context. Thus its cost is the
product of the names and the uses of a module. It infers the type of each node of an expression
again for each node above it. It finds the module of each instance in the list of the items.
`widthsOk` infers each expression once, with the types alone, and it looks up the context and
the items in search trees.
-/
namespace Silicon.Core.Kernel

/-! The context of the module `m`, with the ports of the children from the tree `items`. -/
def contextK (items : Tree (Item × Tree Port)) (m : Module) : Typed.Ctx :=
  Typed.contextFromPorts (fun c => ((items.get? c).map fun e => Item.ports e.1).getD []) m

/-! A look-up in the tree of a context. A key can belong to another node, so it compares. -/
def findK (t : Tree (Deps.Node × Typed.Kind)) (n : Deps.Node) : Option Typed.Kind :=
  match t.find? (nodeKey n) with
  | some e => if e.1 == n then some e.2 else none
  | none => none

def contextTree (ctx : Typed.Ctx) : Tree (Deps.Node × Typed.Kind) :=
  Tree.ofKeys (ctx.map fun e => (nodeKey e.1, e))

/-!
The type of an expression, without the typed expression. `tyOf_sound` proves that each type it
gives has a typed expression (`Typed.HasExpr`).
-/
def tyOf (look : Deps.Node → Option Typed.Kind) : Expr → Option Ty
  | .ref _ n => match look (.name n) with
    | some (.value (.bits w)) => some (.bits w)
    | some .clock => some .clock
    | _ => none
  | .port _ i n => match look (.port i n) with
    | some (.value (.bits w)) => some (.bits w)
    | _ => none
  | .const _ w _ => some (.bits w)
  | .un _ _ a => do
    let .bits w ← tyOf look a | none
    return .bits w
  | .bin _ o a b => do
    let .bits wa ← tyOf look a | none
    let .bits wb ← tyOf look b | none
    if o = .concat then
      if wa + wb ≤ 65536 then return .bits (wa + wb) else none
    else if wb = wa then return .bits wa
    else none
  | .icmp _ _ a b => do
    let .bits wa ← tyOf look a | none
    let .bits wb ← tyOf look b | none
    if wb = wa then return .bits 1 else none
  | .mux _ c a b => do
    let tc ← tyOf look c
    let .bits wa ← tyOf look a | none
    let tb ← tyOf look b
    if tc = .bits 1 ∧ tb = .bits wa then return .bits wa else none
  | .extract _ a lo count => do
    let .bits w ← tyOf look a | none
    if lo + count ≤ w then return .bits count else none
  | .replicate _ a count => do
    let .bits w ← tyOf look a | none
    if w * count ≤ 65536 then return .bits (w * count) else none
  | .read _ n a => match look (.name n) with
    | some (.memory w depth) => do
      let ta ← tyOf look a
      if ta = .bits (Typed.addressWidth depth) then return .bits w else none
    | _ => none
termination_by structural e => e

/-! The statement has a typed form, as `Typed.statementWith` builds it. -/
def stmtOk (look : Deps.Node → Option Typed.Kind) (items : Tree (Item × Tree Port)) :
    Stmt → Bool
  | .let_ _ _ w e => decide (tyOf look e = some (.bits w))
  | .reg _ _ w _ r => r.all fun r =>
    decide (tyOf look r.signal = some (.bits 1)) && decide (tyOf look r.value = some (.bits w))
  | .next _ n e | .assign _ n e => match look (.name n) with
    | some (.value (.bits w)) => decide (tyOf look e = some (.bits w))
    | _ => false
  | .mem .. => true
  | .write _ n _ a v en => match look (.name n) with
    | some (.memory w depth) =>
      decide (tyOf look a = some (.bits (Typed.addressWidth depth))) &&
        decide (tyOf look v = some (.bits w)) && decide (tyOf look en = some (.bits 1))
    | _ => false
  | .inst _ _ child xs => match items.get? child with
    | some (_, ports) =>
      xs.all fun x => (ports.get? x.1).any fun p => decide (tyOf look x.2 = some p.ty)
    | none => xs.isEmpty

/-! The keys of the context are distinct, so the tree answers each look-up. -/
def widthsOk (d : Design) : Bool :=
  let items := itemTree d
  (Typed.modules d).all fun m =>
    let ctx := contextK items m
    distinct (ctx.map fun e => nodeKey e.1) &&
      let look := findK (contextTree ctx)
      m.body.all (stmtOk look items)

end Silicon.Core.Kernel
