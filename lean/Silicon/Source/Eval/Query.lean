-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Family

/-!
The walk of the steps of a query operand of `@TypeOf` and `@ports` (section 9.3). The Rust front
end holds it in `eval/reflect.rs`.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The key `i` of an index step of an operand of the query `q` (section 6.2, **`@TypeOf` order**).
It evaluates by `ev` in a structural context of the kind `query` (`S016`). Then it is static
(`S011`): a handle gives "Handle at a static position", and another hardware value gives "Value
not static".
-/
def queryKey (ev : Resolve.Expr → M (Option Out)) (q : QueryOp) (i : Resolve.Expr) :
    M Value := do
  let o ← guardedBy (.query q) do need i (← ev i)
  staticValue i.pos s!"a key of `@{q.name}`" o.value
  static i.pos o.value

/-!
The steps `sels` of an operand of the query `q` from the part `cur`, once from the root outward
(section 6.2, **`@TypeOf` order**). Each step charges 1 at its node. Then the key of an index
evaluates (`queryKey`), and the step selects the part or its type (`queryStep`). A field of an
`Instance` handle selects the child port with no read (`portFind`, `portQuery`). A field with an
index after it charges as the **Selection order** of a value: the index node, then the field node. A
field that names a family of the child takes this index as its key. The key evaluates in a
structural context of the kind `query`. It gets the checks of a selection key (`selectionKey`), and
it selects the entry of the child (`childPort`). Another field selects its port, and the index then
takes its key as a step. A bit range evaluates its bounds as keys, `hi` then `lo` (F82).
-/
def queryWalk (ev : Resolve.Expr → M (Option Out)) (q : QueryOp) : Query → List Sel → M Query
  | cur, [] => pure cur
  | .value v@(.handle (.inst id path iface ty)) _, .field fp f :: .index ip ks :: rest => do
    charge ip 1
    let [k] := ks | fail .S010 ip "an index of a value has one argument"
    charge fp 1
    if let some y ← Elab.childFamily v f then
      let w ← guardedBy (.query q) do return (← need k (← ev k)).value
      let key ← selectionKey fp k.pos f.name w
      queryWalk ev q (portQuery id path (← childPort k.pos iface ty y f.name key)) rest
    else
      let port ← portFind fp iface ty ((← read).field f.pos) f.name
      let r ← queryStep q (portQuery id path port) (.index ip k.pos (← queryKey ev q k))
      queryWalk ev q r rest
  | .value (.handle (.inst id path iface ty)) _, .field fp f :: rest => do
    charge fp 1
    let port ← portFind fp iface ty ((← read).field f.pos) f.name
    queryWalk ev q (portQuery id path port) rest
  | cur, .index p [i] :: rest => do
    charge p 1
    queryWalk ev q (← queryStep q cur (.index p i.pos (← queryKey ev q i))) rest
  | _, .index p _ :: _ => do
    charge p 1
    fail .S010 p "an index of a value has one argument"
  | cur, .range p h l :: rest => do
    charge p 1
    let hi ← queryKey ev q h
    let lo ← queryKey ev q l
    queryWalk ev q (← queryStep q cur (.range p h.pos l.pos hi lo)) rest
  | cur, .select p r i :: rest => do
    charge p 1
    queryWalk ev q (← queryStep q cur (.select p r i)) rest
  | cur, .field p f :: rest => do
    charge p 1
    queryWalk ev q (← queryStep q cur (.field p ((← read).field f.pos) f.name f.name)) rest
  | cur, .key p b k :: rest => do
    charge p 1
    queryWalk ev q (← queryField q p b k.pos cur (← queryKey ev q k)) rest
termination_by _ sels => sels.length

end Silicon.Source.Eval
