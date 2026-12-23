-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Typed

/-!
The bindings of a value: the core names and the versions of section 7.3, and the binding of a
hardware aggregate by leaf. It also holds the place update with its rebind (`store`). The Rust
front end holds them in `eval/agg.rs` and `eval.rs`.

Hardware values follow v0.1 sections 1 and 3:

- A `let`, an assignment, and a hardware argument of a function bind a hardware value to a
  core name of section 7.3. The hardware result of a function gets the role `0ret` in the call
  frame, with no version. A static value and a handle alias get no core name.
- A binding of a hardware aggregate takes one version, and each hardware leaf gets one core
  `let` at the name with its leaf fields. A reference expands into its leaves there, after the
  copy paid for them. An argument, a result, and a `mut` write-back bind the same way.
- A place update binds only the hardware leaves of its new part, at the next version of the
  root. Each other leaf keeps its core name. It charges from the stored numbers before the path
  copies and before a reference on the path expands. The held root then charges, and the core
  `let` statements and the change follow (section 5.4).
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The frame of the field pair `u` and `f` inside the current frame, with its path. Two frames
with one path get one number, so their bindings share the versions.
-/
def frameOf (u : String) (sym : Nat) (f : Field) : M (Path × Frame) := do
  let c ← read
  let key := (c.frame.id, sym, f)
  let path := (Path.child c.frame.path u).push f
  let s ← get
  match s.naming.frames[key]? with
  | some id => return (path, ⟨some path, id⟩)
  | none =>
    let id := s.naming.frames.size + 1
    set { s with naming.frames := s.naming.frames.insert key id }
    return (path, ⟨some path, id⟩)

def inFrameOf (fr : Frame) (act : M α) : M α :=
  withTheReader Ctx (fun c => { c with frame := fr }) act

/-! The core name `base` of the tag `key` in the current frame, or a version of it. -/
def version (key : Tag) (base : Path) : M Path := do
  let k := (← read).frame.id
  let v := (← get).naming.versions.getD (k, key) 0
  modify fun s => { s with naming.versions := s.naming.versions.insert (k, key) (v + 1) }
  return if v == 0 then base else base.push (.version v)

/-! The core name of the local `id` with the source name `u` in the current frame. -/
def fresh (id : Nat) (u : String) : M Path := do
  let c ← read
  version (.sym (c.binder id)) (Path.child c.frame.path u)

/-! Binds the hardware value `h` to the core name `path`. The result refers to the name. -/
def bindHw (pos : Pos) (path : Path) (h : Hw) : M Val := do
  modify fun s => { s with naming.lets := s.naming.lets.push ⟨path, h, pos⟩ }
  return .hw (.mk pos h.ty (.ref path) [])

/-!
Binds the hardware aggregate `a` to the core name `path` (section 7.3). Each hardware leaf gets
one core `let`, and a reference expands into its leaves. The copy of the value paid for each
leaf before. The result refers to the names.
-/
def bindAgg (pos : Pos) (path : Path) (a : Agg) : M Agg := do
  let (r, lets) ← lift pos ((Agg.bindAt (← get).specs.parts pos path a).run #[])
  modify fun s => { s with naming.lets := s.naming.lets ++ lets }
  return r

/-!
A binding of the local `id` with the source name `u`. Only a value with a hardware leaf gets a
core name. An aggregate with a hardware leaf takes one version, and each of its hardware leaves
gets a core `let`. An aggregate without one, for example an array of handles, takes no version
(section 7.3).
-/
def named (pos : Pos) (id : Nat) (u : String) : Val → M Val
  | .hw h => do bindHw pos (← fresh id u) h
  | .agg a => do
    if a.leaves = 0 then return .agg a
    return .agg (← bindAgg pos (← fresh id u) a)
  | v => pure v

/-!
One iteration of a `comptime for` with the loop value `v`. It charges the size of `v`, then
binds `i` in the loop frame `i$v` and runs `act`.
-/
def iteration (pos : Pos) (i : Binder) (v : Int) (act : M α) : M α := do
  charge pos (Value.int v).size
  let (_, fr) ← frameOf i.name.name ((← read).binder i.id) (.int v)
  inFrameOf fr do
    bindLocal i.id ⟨some .int, false, .static (.int v), true⟩
    act

/-!
A place after its steps (section 5.2). It holds the local number, the slot, and the source name
of its root. It also holds the selected part with its type, and the number of each step.
`inList` tells if a step selects an element of a list.
-/
structure Place where
  id : Nat
  slot : Slot
  name : String
  ty : Option Ty
  part : Val
  keys : List Nat
  inList : Bool

/-!
The aggregate `a` with the part at the numbers `ks` replaced by `y` (`Agg.set`). A reference on
the path expands one level. The caller paid for the expansion.
-/
def setAt (pos : Pos) (a y : Agg) (ks : List Nat) : M Agg := do
  let specs := (← get).specs
  match Agg.set (Agg.expand specs.parts specs pos) y a ks with
  | some r => return r
  | none => fail .S010 pos "the place has no part for its value"

/-!
The selected part of the place `pl` after a change: a static part by `f`, and a list node by `g`
on its elements. The list node builds again from its elements, so only a change that charged the
size of its root calls it.
-/
def changed (pl : Place) (f : Value → Value) (g : Array Agg → Array Agg) : Option Agg :=
  match pl.part with
  | .static v => some (.static (f v))
  | .agg (.list _ e xs) => some (.mkList e (g xs))
  | _ => none

/-!
Applies a change at `p` to the selected list of the place `pl` in the live value of its root.
`f` changes a static part, and `g` changes the elements of a list node. The indices of the
place and the other operands ran after the root was read, so the change reads the live slot. In
an aggregate root, the change refreshes each container node on the path, so it first charges the
part count of each one (`Agg.pathWidth`). A list node at the end of the path refreshes by a
delta, so it has no such charge (section 5.4). `sz` and `d` give the new numbers of each node
as `Agg.change` takes them. When `d` is `none`, the change can lower a depth. Then it charges the
size of the root, and it builds each node on the path again from its parts. Then a held root
charges its size. The hardware leaves of an aggregate root keep their names, so the root takes
no new version.
-/
def changeAt (p : Pos) (pl : Place) (f : Value → Value) (g : Array Agg → Array Agg)
    (sz : Nat → Nat) (d : Option Nat) : M Unit := do
  match (← get).frame[pl.id]?, pl.part with
  | some s@{ value := .static r, .. }, _ =>
    held p pl.id
    bindLocal pl.id { s with value := .static (update f r pl.keys) }
  | some s@{ value := .agg a, .. }, .static _ | some s@{ value := .agg a, .. }, .agg (.list ..) =>
    charge p (a.pathWidth pl.keys)
    if d.isNone then charge p a.size
    held p pl.id
    let r ← match d with
      | some d => match Agg.change f g sz d a pl.keys with
        | some r => pure r
        | none => fail .S010 p "the place has no static part to change"
      | none => match changed pl f g with
        | some y => setAt p a y pl.keys
        | none => fail .S010 p "the place has no static part to change"
    bindLocal pl.id { s with value := r.val }
  | _, _ => fail .S010 p "the place has no static part to change"

/-!
The place update at `p` of the aggregate root `a` of the slot `sl` (sections 5.4 and 7.3). The
part `x` at the place replaces the old part `o`. The new root has a hardware leaf unless the
update replaces each one. Only a new root with a hardware leaf or the handle flag has the rebind
charge of the cost spec. It has two cases:

- The normal case: the place has a hardware data type, and the root type has no handle flag.
  The charge is the size of `x` plus the path charge (`Agg.pathCharge`).
- Each other case: the charge is the size of the new root from the stored sizes. This is the old
  size, minus the size of `o`, plus the size of `x`.

A new root without a hardware leaf and without the flag has no rebind charge. Instead, at the
same point, it charges the zero size of each empty part that a reference on the path makes when
it expands (`Agg.emptySize`). Before these charges, the zero size of the first reference on the
path gets the size limit (`Agg.firstRef`). Then the held root charges. When `x` has a hardware
leaf, the root takes its next version. Each hardware leaf of `x` then gets one core `let` at the
name of its place (`Ty.leafPath`). Each other leaf keeps its core name. Then the path copies.
-/
def rebind (p : Pos) (pl : Place) (sl : Slot) (a o x : Agg) : M Unit := do
  let hw := a.leaves - o.leaves + x.leaves != 0
  if let some t := Agg.firstRef a pl.keys then
    if over t.info.zeroSize then fail .S015 p zeroLimitText
  let specs := (← get).specs
  let handles := a.ty?.any (·.info.handles)
  if hw || handles then
    if pl.ty.any (·.info.data) && !handles then
      charge p (x.size + Agg.pathCharge specs (x.leaves != 0) o.leaves x.leaves false a pl.keys)
    else charge p (a.size - o.size + x.size)
  else charge p (Agg.emptySize specs a pl.keys)
  held p pl.id
  let y ← if x.leaves = 0 then pure x else do
    let root ← fresh pl.id pl.name
    match a.ty?.bind (Ty.leafPath specs · root pl.keys) with
    | some q => bindAgg p q x
    | none => fail .S010 p "the place has no part for its value"
  let r ← setAt p a y pl.keys
  bindLocal pl.id { sl with value := r.val }

/-!
Writes `y` into the place `pl` (section 5.2). A place without a step binds its root again, so a
value with a hardware leaf gets the next version of the root. A place with a step checks the new
depth of the root: the number of steps plus the depth of the value (`S015` at `p`). Then it
writes into the live value of the root, and the new part of an aggregate root binds (`rebind`).
A list holds no value with a hardware leaf: `S011` at `q`, the node of the value. A static root
that takes a value with a hardware leaf becomes a hardware aggregate, so it binds as `rebind`
gives.
-/
def store (p q : Pos) (pl : Place) (y : Val) : M Unit := do
  if pl.keys.isEmpty then
    held p pl.id
    bindLocal pl.id { pl.slot with value := ← named p pl.id pl.name y }
  else
    if pl.inList && y.hasHw then
      fail .S011 q "a list holds no value with a hardware leaf"
    let x ← item q y
    -- The root is within the nesting depth, so only the value on the path can raise it.
    match (← get).frame[pl.id]?, pl.part.agg?, x with
    | some { value := .static _, .. }, _, .static w => do
      bounded p (pl.keys.length + w.depth)
      changeAt p pl (fun _ => w) id id (some 0)
    | some sl@{ value := .static r, .. }, some o, x => do
      bounded p (pl.keys.length + x.depth)
      rebind p pl sl (.static r) o x
    | some sl@{ value := .agg a, .. }, some o, x => do
      bounded p (pl.keys.length + x.depth)
      rebind p pl sl a o x
    | _, _, _ => fail .S010 p "the place has no part for its value"

end Silicon.Source.Eval
