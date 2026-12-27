-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.HwOps

/-!
The arm walk of a hardware `if` and of a hardware `match`, and the `mux` of an `if` (section
7.4). The Rust front end holds them in `eval/arms.rs`.

Hardware values follow v0.1 sections 1 and 3:

- A hardware condition makes a mux of both arms. A static arm takes the type of the other arm.
  Arms of a container type or of an enum type join with the join charge. Then the walk of
  section 7.4 makes one `mux` for each leaf pair. Two scalar arms such as `3` and `3` are a static
  pair too. Equal sides of a static pair give the value. The first difference is `S011` at the
  `if` (F19). Static integers that differ at the root make a select of integers (F84). A walk
  with two or more `mux` nodes marks the condition once with `Op.share`. A core name and a
  constant get no mark. The mark charges the size of the condition once, and a value that holds
  it counts it as a core name (`shared`).
-/
namespace Silicon.Source.Eval

open Resolve Names

/-! The arms of a hardware `kw` (`if` or `match`) with the article of the noun. -/
def armsNoun (kw : String) : String := if kw == "if" then "an `if`" else s!"a `{kw}`"

/-!
`S010` at `pos` for the arms of a hardware `kw` with the texts `ts`, when the arm `i` breaks the
rule of one type. The text names the arm 0 and the arm `i`, or the arm 1 when `i` is 0. Thus it
names both arms of an `if`.
-/
def armsType (kw : String) (pos : Pos) (ts : List String) (i : Nat) : M α :=
  fail .S010 pos
    s!"the arms of {armsNoun kw} have one type, not {ts.getD 0 ""} and {ts.getD (max i 1) ""}"

/-!
The text of a static side in the `S011` text of the arms (section 6.2). An integer is decimal,
bounded by `intText`, a Boolean is `true` or `false`, and a finite value is its type with its
integer, for example `UInt[8](3)`. Another value is its text (`Value.text`).
-/
def sideText : Value → String
  | .int n => intText n
  | .bool b => Print.boolean b
  | .uint w x => s!"UInt[{w}]({intText x.toNat})"
  | .sint w x => s!"SInt[{w}]({intText x.toInt})"
  | v => v.text

/-!
The `S011` text of the static sides `x` and `y` that differ in the arms of a hardware `kw`
(section 6.2). Two static integers have no width yet, so their text names one. At the root of the
arms they make a select of integers instead (section 5.1), so this text is for a part.
-/
def differText (kw : String) (x y : Value) : String :=
  match x, y with
  | .int _, .int _ =>
    s!"the arms of a hardware `{kw}` differ in a static part: {sideText x} and {sideText y}; " ++
      s!"give each number a width, for example `1.u(8)`, or move the part out of the `{kw}`"
  | _, _ =>
    s!"the arms of a hardware `{kw}` differ in a static part: {sideText x} and {sideText y}; " ++
      s!"give the part one value and type in each arm, or move it out of the `{kw}`"

/-!
The static parts `x :: ys` of the arms of a hardware `kw` at `pos` (section 7.4) with the joined
type `t`. Each arm `y` of `ys` compares with `x` in arm order, and the compare charges as a
static equality, the sum of the two sizes. Identical sides pass, so a function compares by its
item. Other sides compare by the static equality of `==`, which converts a static integer to the
joined type. Arms identical to `x` give `x`. Else equal arms give the first arm of the joined
type. Different arms are `S011` at `pos`, because a static part cannot depend on the hardware
selection. Equal arms without the joined type are also `S011`, because the walk makes no value
conversion. The text names `x` and the first arm that differs from it.
-/
def armStatic (kw : String) (pos : Pos) (t : Ty) (x : Value) (ys : List Value) : M Value := do
  let differ (y : Value) : M Value := fail .S011 pos (differText kw x y)
  let mut odd : Option Value := none
  for y in ys do
    charge pos (x.size + y.size)
    if x.cmp y == .eq then continue
    if x matches .function .. then return ← differ y
    let r ← lift pos (Id.run ((same x y).run.run' 0))
    if !(← lift pos (r ())) then return ← differ y
    if odd.isNone then odd := some y
  let some y := odd | return x
  match (x :: ys).find? (·.ty?.any (·.same t)) with
  | some v => return v
  | none => differ y

/-! The part of an arm of a select of integers: a static integer or a select of integers. -/
def intArm : Val → Option Part
  | .static (.int n) => some (.value (.static (.int n)))
  | .pending _ p@(.select ..) => some p
  | _ => none

/-!
True when the arms `ps` of a hardware `if` or `match` make a select of integers (section 5.1).
Each arm is then a static integer or a select of integers. Also, an arm is a select, or two
integers differ. Static integers that are all equal keep the rule of a static pair.
-/
def intsSelect (ps : List Part) : Bool :=
  ps.all (· matches .value (.static (.int _)) | .select ..) &&
    (ps.any (· matches .select ..) || match ps with
      | .value (.static x) :: ys => ys.any fun
        | .value (.static y) => x.cmp y != .eq
        | _ => false
      | _ => false)

/-!
The compares of the arms `ps` of a select of integers at `pos` with arm 0 (section 5.4). They run
in arm order, and each charges as a static equality, the sum of the two sizes. They stop at the
first arm that is a select of integers or that differs from arm 0. Arm 0 that is a select has no
compare.
-/
def selectCompares (pos : Pos) : List Part → M Unit
  | .value (.static x) :: ys => do
    for y in ys do
      let .value (.static y) := y | return
      charge pos (x.size + y.size)
      if x.cmp y != .eq then return
  | _ => pure ()

/-!
A leaf of a hardware `if` at `pos` with the condition `c`, the joined type `t`, and the arms `a`
and `b`. A static leaf converts to `t`, also when both leaves are static. Then the `mux` node
charges 1 plus 3. The walk gives an `if` two arms.
-/
def ifLeaf (pos : Pos) (c : Hw) (t : Ty) : List Agg → M Hw
  | [a, b] => do
    let (x, y) ← match a, b with
      | .static v, .static w => do pure (← litAt pos t v, ← litAt pos t w)
      | a, b => hwPair pos a.val b.val
    if x.ty.same y.ty then hwNode pos x.ty .mux [c, x, y]
    else fail .S010 pos s!"the arms of an `if` have one type, not {x.ty.text} and {y.ty.text}"
  | as => armsType "if" pos (as.map (·.val.text)) 0

/-!
A position of the type `t` that is not an array, a tuple, or a record, with the arms `as` of a
hardware `kw` at `pos`. The rules 2 to 4 of the walk apply: `()` gives `()`, a data scalar is a
leaf (`leaf`), and each other part is static in each arm (`armStatic`).
-/
def armPart (kw : String) (pos : Pos) (leaf : Ty → List Agg → M Hw) (t : Ty) (as : List Agg) :
    M Agg :=
  match t with
  | .unit => return .static .unit
  | .bool | .uint _ | .sint _ => return .hw (← leaf t as)
  | _ =>
    match as.mapM (fun | .static v => some v | _ => none) with
    | some (x :: ys) => return .static (← armStatic kw pos t x ys)
    | _ => armsType kw pos (as.map (·.val.text)) (as.findIdx (!· matches .static _))

/-!
The walk of the arms `as` of a hardware `kw` at `pos` with the joined type `t`, by the rules of
section 7.4 in order. It charges the number of arms less 1 before it visits each position: 1 for
an `if`. A container descends into its positions in packing order, also a container that is not
hardware data. An enum is a container with the parts `tag` and `payload`, and a static enum opens
into them. With `P` 0, the walk visits only the root and the `tag`. Then it rebuilds the node in
its normal form, so an enum node with static parts is a static enum. `leaf` makes the node of a
data scalar (`ifLeaf` for an `if`). `fs` gives the named parts of a struct type and of an enum
type. The depth `d` of `t` bounds the walk.
-/
def armWalk (fs : Ty → Option (Array (String × Ty))) (kw : String) (pos : Pos)
    (leaf : Ty → List Agg → M Hw) : Nat → Ty → List Agg → M Agg
  | 0, t, _ => fail .S010 pos s!"{t.text} is deeper than its depth"
  | d + 1, t, as => do
    charge pos (as.length - 1)
    let pair (k : Nat) (f : Field) (u : Ty) : M Agg :=
      let child (a : Agg) := a.child (typesOf fs) pos k f u
      match as.mapM child with
      | some xs => armWalk fs kw pos leaf d u xs
      | none => armsType kw pos (as.map (·.val.text)) (as.findIdx (child · |>.isNone))
    match t with
    | .array e n => do
      let mut xs := #[]
      for k in [0:n] do xs := xs.push (← pair k (.elem k) e)
      return .mkArray e xs
    | .tuple ts => do
      let mut xs := #[]
      for (u, k) in ts.toList.zipIdx do xs := xs.push (← pair k (.elem k) u)
      return .mkTuple ts xs
    | .struct .. | .enum .. => do
      let some nfs := fs t | fail .S010 pos s!"{t.text} has no specialization"
      let mut xs := #[]
      for ((x, u), k) in nfs.toList.zipIdx do xs := xs.push (← pair k (.user x) u)
      return .mkRecord t xs
    | t => armPart kw pos leaf t as

/-!
The condition `c` of an `if` whose walk makes `n` `mux` nodes. With two or more nodes, the leaf
statements share `c`, so it gets one mark with the next number of the instantiation. A core
name, a child output, and a constant get no mark. The mark charges the size of `c` once at `pos`,
and a value that holds the mark counts it as a core name (`Op.size`, section 5.4).
-/
def shared (pos : Pos) (c : Hw) (n : Nat) : M Hw := do
  let .node _ _ _ op _ := c
  if n < 2 || op matches .ref _ | .out .. | .lit _ then return c
  charge pos c.size
  let k := (← get).naming.shares
  modify fun s => { s with naming := { s.naming with shares := k + 1 } }
  return Hw.mk c.pos c.ty (.share k) [c]

/-!
A hardware `if` at `pos` with the condition `c` (section 5.4). Arms of a scalar type keep the
rule of slice 1. They need a common type (`S010`), with no join charge and no walk unit. Then
the rules 2 to 4 of the walk apply to the one pair (F19). Arms of a container type join
with the join charge (`S010` without a join). An enum counts as a container type for this rule
(section 5.4). An array, a tuple, a record, or an enum root then walks. The type metadata gives
the number of `mux` nodes of the walk, its leaf count, so the mark of `c` comes before the walk.

Some arms make a select of integers after their compares (`intsSelect`, section 5.1).
`spots` holds the positions of the arms. A select next to an arm of the type `UInt[W]` or
`SInt[W]` builds at that type first (`settle`). A select next to another arm has the type `Int`
in the join, so it is `S010`.
-/
def mux (pos : Pos) (c : Hw) (a b : Val) (spots : List Pos) : M Val := do
  if let (some x, some y) := (intArm a, intArm b) then
    if intsSelect [x, y] then
      selectCompares pos [x, y]
      return .pending pos (.select pos "if" [c] [x, y] spots)
  let typed (v : Val) : Option Ty := v.ty?.filter (·.finite)
  let a ← match a, typed b with
    | .pending _ (.select ..), some t => settle pos t a
    | a, _ => pure a
  let b ← match b, typed a with
    | .pending _ (.select ..), some t => settle pos t b
    | b, _ => pure b
  let bad : M Val := fail .S010 pos s!"the arms of an `if` have one type, not {a.text} and {b.text}"
  let (some s, some t, some x, some y) := (a.ty?, b.ty?, a.agg?, b.agg?) | bad
  let arm (u : Ty) : Bool := containerTy u || u matches .enum ..
  let some j ← if arm s || arm t then walked pos (joinTy s t : Walk (Option Ty))
    else pure (scalarJoin s t) | bad
  match j with
  | .array .. | .tuple _ | .struct .. | .enum .. =>
    let c ← shared pos c j.info.leaves
    return (← armWalk (← get).specs.parts "if" pos (ifLeaf pos c) j.depth j [x, y]).val
  | j => return (← armPart "if" pos (ifLeaf pos c) j [x, y]).val

end Silicon.Source.Eval
