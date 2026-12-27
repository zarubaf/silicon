-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Ops

/-!
The result of an expression (`Out`) and the state that a result refers to (sections 5.4 and
9.1). This state is the holds of a result that waits, the count of the changes of a local, and
the windows of a root. It also holds the checks of a static position and of an open builtin
argument (section 9.4). The Rust front end holds them in `eval/store.rs` and `eval.rs`.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The result of an expression, and whether it is a reference to an existing value. `root` is the
local that the result refers to, if any. The result is then a name of the local, or a part of
the local that a step selects.
-/
structure Out where
  value : Val
  ref : Bool
  root : Option Nat

/-!
The result of the part `r` that a step selects from `o`. `v` is the data of `o`. The part
refers to `o`. A reference gives a part without a hardware leaf as a new static value
(section 5.4). Thus a binding of it is not a copy.
-/
def part (o : Out) (v r : Val) : Out :=
  if v matches .agg (.ref ..) && r matches .static _ then ⟨r, false, none⟩ else ⟨r, true, o.root⟩

/-! The value of `e`. Only `static_assert` and `error` give no value. -/
def need (e : Resolve.Expr) : Option Out → M Out
  | some o => pure o
  | none => fail .S010 e.pos "`static_assert` gives no value"

/-! A binding copies a reference. -/
def copy (pos : Pos) (o : Out) : M Unit := if o.ref then charge pos o.value.size else pure ()

/-!
The result `o` of an operand waits while a later operand of its node evaluates (section 5.4).
A static value in a local holds the local: `hold` counts the wait, and `release` ends it.
-/
def waits (o : Out) (f : Nat → Nat) : M Unit :=
  match o.root, o.value with
  | some id, .static _ =>
    modify fun s => { s with holds := s.holds.insert id (f (s.holds.getD id 0)) }
  | _, _ => pure ()

def hold (o : Out) : M Unit := waits o (· + 1)

def release (o : Out) : M Unit := waits o (· - 1)

/-!
A mutation at `p` of the local `id` that a waiting result holds charges the size of the local
before the change (section 5.4). Thus a later copy of the waiting results is paid. Each mutation
calls it as its last step, so it also counts the change of the local (`changes`).
-/
def held (p : Pos) (id : Nat) : M Unit := do
  let s ← get
  if s.holds.getD id 0 != 0 then
    if let some sl := s.frame[id]? then charge p sl.value.size
  modify fun s => { s with changes := s.changes.insert id (s.changes.getD id 0 + 1) }

/-! The number of mutations of the local that `o` refers to, if any (section 5.4). -/
def changesOf (o : Out) : M Nat := do
  match o.root with
  | some id => return (← get).changes.getD id 0
  | none => return 0

/-!
Opens at `p` a window of the root `id` of the current frame (section 9.1). A root that is
pending already is `S008` at `p`. The counters have no charge. `shut` closes the window.
-/
def pend (p : Pos) (x : String) (id : Nat) : M Unit := do
  let k := (← get).pending.getD id 0
  if k > 0 then fail .S008 p s!"the root `{x}` is pending in a window"
  modify fun s => { s with pending := s.pending.insert id (k + 1) }

def shut (id : Nat) : M Unit :=
  modify fun s => { s with pending := s.pending.insert id (s.pending.getD id 0 - 1) }

/-! The text "Value not static" of section 6.2 for the value `v`. -/
def notStaticText (v : Val) : String :=
  s!"a static position needs a static value, not {v.about}; compute the value from static " ++
    "values, for example from constants and `comptime` parameters"

/-!
The check of an open builtin argument at the node `p` (section 9.4). Under the record `node`, a
value with a hardware leaf is `S011` "Value not static" at `p`. Another value passes.
-/
def argHw (p : Pos) (v : Val) : M Unit := do
  if (← read).arg == some .node && v.hasHw then fail .S011 p (notStaticText v)

/-!
The node at `p` of an expression with the work `act` (section 9.4). In an open builtin argument,
the value of the node gets the check `argHw`. The root and the steps of a place that is the whole
argument read no value, so they skip the check. `act` then gets `true`, and it passes the record
`place` on to the base of its step (`onPlace`). Each other part of the node, for example a key,
has the record `node`.
-/
def argNode (p : Pos) (act : Bool → M (Option Out)) : M (Option Out) := do
  match (← read).arg with
  | some .place => withReader (fun c => { c with arg := some .node }) (act true)
  | _ => do
    let o ← act false
    if let some o := o then argHw p o.value
    return o

/-! Runs `act`, the base of a step of a place that is the whole argument when `place` holds. -/
def onPlace (place : Bool) (act : M α) : M α :=
  if place then withReader (fun c => { c with arg := some .place }) act else act

/-!
The data of the value `v` of the operand `x`, at a use of its node `p` that reads it (`data`). In
an open builtin argument, a read that gives a hardware value is `S011` at `x` (section 9.4).
-/
def operand (p : Pos) (x : Resolve.Expr) (v : Val) : M Val := do
  let w ← data p v
  argHw x.pos w
  return w

/-!
An operand `x` of a binary operator at `p` (`operand`). A select of integers stays, so the
operand rule can give it its type (`selectPair`, section 5.1).
-/
def binOperand (p : Pos) (x : Resolve.Expr) (v : Val) : M Val :=
  if v matches .pending _ (.select ..) then pure v else operand p x v

/-! The value of a static position at the node `pos`. Another value there is `S011`. -/
def static (pos : Pos) : Val → M Value
  | .static v => pure v
  | .pending q p => untyped q p
  | v => fail .S011 pos (notStaticText v)

/-!
A typed use of `v` at `t` at the static position `pos`: it settles, is static, and converts. A
select of integers there gets no type (`staticWait`, section 5.1).
-/
def staticAt (pos : Pos) (t : Ty) (v : Val) : M Value := do
  staticWait v
  conform pos t (← static pos (← settle pos t v))

/-! A static condition. -/
def test (pos : Pos) : Val → M Bool
  | .static (.bool b) => pure b
  | .static v => fail .S010 pos s!"a condition is a Bool, not {v.text}"
  | .pending q p => untyped q p
  | v => fail .S011 pos s!"a static condition needs a static Bool, not {v.text}"

/-! The local of an assignment target and its source name, if it is a `let mut` local. -/
def place : Resolve.Expr → M (Option (Nat × Slot × String))
  | .name _ x (.local id) => do
    match (← get).frame[id]? with
    | some s => return if s.mutable then some (id, s, x) else none
    | _ => return none
  | _ => return none

def int (pos : Pos) : Val → M Int
  | .static (.int n) => pure n
  | .static v => fail .S010 pos s!"a loop bound is a static Int, not {v.text}"
  | .pending q p => untyped q p
  | v => fail .S011 pos s!"a loop bound is a static Int, not {v.text}"

/-! A static integer next to a finite operand takes the type of that operand. -/
def unify (pos : Pos) (op : BinOp) (a b : Value) : M (Value × Value) := do
  if !unifies op then return (a, b)
  match a, b, a.finiteTy?, b.finiteTy? with
  | .int _, _, _, some t => return (← conform pos t a, b)
  | _, .int _, some t, _ => return (a, ← conform pos t b)
  | _, _, _, _ => return (a, b)

/-! The range of a `comptime for` from `a` to `z`: it charges the sizes of both bounds. -/
def range (pos : Pos) (a z : Int) : M Nat := do
  charge pos ((Value.int a).size + (Value.int z).size)
  return (z - a).toNat

end Silicon.Source.Eval
