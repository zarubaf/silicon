-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Store

/-!
The hardware operations of the evaluator (sections 5.4 and 7.4). They are a node, a constant, the
unary, binary, and shift operators, and the equality walk of an aggregate. The Rust front end
holds them in `eval/hwops.rs`.

Hardware values follow v0.1 sections 1 and 3:

- An operator with a hardware operand makes a hardware node. A static operand becomes a
  constant node: a static integer first takes the finite type of the other operand.
- A shift count is a hardware `UInt`, or a static count that becomes an `Int` constant node.
- `==` and `!=` with a hardware aggregate operand check the function flag, then join the two
  types with the join charge (`S010` without a join). Then the walk of section 7.4 visits the
  pairs in packing order, and it charges 1 before each pair, the root pair included. A
  reference pairs part by part through its type, so it never expands. A static pair charges as a
  static equality. A leaf pair keeps the scalar rule of slice 1 with its conversion charge. After
  the walk, the chain of `and` nodes charges from `(const 1 s)` when static pairs exist, and `!=`
  adds an `xor` node last (`aggEq`).
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
Makes a hardware node. It charges 1 plus the number of its operands. The operand trees are
shared, so the work is constant per node.
-/
def hwNode (pos : Pos) (ty : Ty) (op : Op) (args : List Hw) : M Hw := do
  charge pos (1 + args.length)
  return Hw.mk pos ty op args

def node (pos : Pos) (ty : Ty) (op : Op) (args : List Hw) : M Val := do
  return .hw (← hwNode pos ty op args)

/-! A static value at a hardware use. Only a Boolean and a finite value have a hardware type. -/
def lit (pos : Pos) : Value → M Hw
  | .bool b => pure (.mk pos .bool (.lit (.bool b)) [])
  | .uint w x => pure (.mk pos (.uint w) (.lit (.uint w x)) [])
  | .sint w x => pure (.mk pos (.sint w) (.lit (.sint w x)) [])
  | v => fail .S010 pos s!"hardware needs a Bool or a finite value, not {v.text}"

/-! A static operand next to a hardware operand of the type `t`. An integer takes the type `t`. -/
def litAt (pos : Pos) (t : Ty) (v : Value) : M Hw := do
  if v matches .int _ && t.finite then lit pos (← conform pos t v) else lit pos v

/-! Two data operands as hardware. At least one of them is hardware. -/
def hwPair (pos : Pos) : Val → Val → M (Hw × Hw)
  | .hw x, .hw y => pure (x, y)
  | .hw x, .static v => do return (x, ← litAt pos x.ty v)
  | .static v, .hw y => do return (← litAt pos y.ty v, y)
  | a, b => fail .S010 pos s!"expected data operands, not {a.text} and {b.text}"

/-!
The operand rule for a select of integers at the binary operator `op` at `pos` (section 5.1). A
select next to an operand of the type `UInt[W]` or `SInt[W]` builds at that type (`settle`).
Each other select operand gets no type, so the first one in source order is `S011` (`untyped`).
A shift gives no type to its operands.
-/
def selectPair (pos : Pos) (op : BinOp) (a b : Val) : M (Val × Val) := do
  let typed (v : Val) : Option Ty :=
    if op matches .shl | .shr then none else v.ty?.filter (·.finite)
  match a, b with
  | .pending q p@(.select ..), b =>
    match typed b with
    | some t => return (← settle pos t a, b)
    | none => untyped q p
  | a, .pending q p@(.select ..) =>
    match typed a with
    | some t => return (a, ← settle pos t b)
    | none => untyped q p
  | a, b => return (a, b)

def hwUnary (pos : Pos) (op : UnOp) (a : Hw) : M Val :=
  match op, a.ty with
  | .not, .bool => node pos .bool (.un op) [a]
  | .inv, t | .neg, t =>
    if t.finite then node pos t (.un op) [a]
    else fail .S010 pos s!"`{op.text}` does not accept {t.text}"
  | _, t => fail .S010 pos s!"`{op.text}` does not accept {t.text}"

/-!
A shift with a hardware operand. A static count becomes an `Int` constant of the node, so the
lowering can use the row "Shift by a static count" of section 7.4.
-/
def hwShift (pos : Pos) (op : BinOp) (a b : Val) : M Val := do
  let count ← match b with
    | .static (.int k) =>
      if k < 0 then fail .S013 pos s!"the shift count {intText k} is negative"
      else pure (Hw.mk pos .int (.lit (.int k)) [])
    | .static (.uint _ x) => pure (Hw.mk pos .int (.lit (.int x.toNat)) [])
    | .hw c =>
      if c.ty matches .uint _ then pure c
      else fail .S010 pos s!"a shift count is UInt or a static Int, not {c.ty.text}"
    | v => fail .S010 pos s!"a shift count is UInt or a static Int, not {v.text}"
  let left ← match a with
    | .hw x => pure x
    | .static v => litAt pos .bool v
    | v => fail .S010 pos s!"`{op.text}` does not accept {v.text}"
  if left.ty.finite then node pos left.ty (.bin op) [left, count]
  else fail .S010 pos s!"`{op.text}` does not accept {left.ty.text}"

/-! The width of an operand of `##` (F86): `W` of a `UInt[W]`, and 1 of a `Bool`. -/
def Val.catWidth? : Val → Option Nat
  | .static (.uint w _) => some w
  | .static (.bool _) => some 1
  | .hw h => match h.ty with
    | .uint w => some w
    | .bool => some 1
    | _ => none
  | _ => none

/-! The `S010` texts of an operand of `##` that is no `UInt` and no `Bool` (section 6.2). -/
def catDataText (v : String) (n : Nat) : String :=
  s!"an operand of `##` needs a UInt or a Bool, not {v}; write `reinterpret(UInt[{n}], x)`"

def catStaticText (v : String) : String :=
  s!"an operand of `##` needs a UInt or a Bool, not {v}; give the value a width first, for " ++
    "example `n.u(8)`"

/-!
The check of an operand `v` of `##` at its position `q` (F86, section 5.2). The result is its
width. Hardware data with a bits type (`hasBits`) gets the fix `reinterpret`, and each other
value gets the fix of a width.
-/
def catOperand (q : Pos) (v : Val) : M Nat := do
  if let some w := v.catWidth? then return w
  if let some t := v.ty?.filter fun t => t.info.data && hasBits t then
    fail .S010 q (catDataText v.text t.info.width)
  fail .S010 q (catStaticText v.text)

/-!
The concatenation `a ## b` at `pos` with its operands at `lp` and `rp`, after both operands
evaluate (F86, section 5.2). The checks of `a` and `b` come first, then the width `A + B` (`S012`).
Two static operands give a static `UInt` (`concatOf`). Else one hardware `concat` node with `a`
as its high operand, and a static operand becomes a literal of its own width.
-/
def catOf (pos lp rp : Pos) (a b : Val) : M Val := do
  let wa ← catOperand lp a
  let wb ← catOperand rp b
  if 65536 < wa + wb then fail .S012 pos s!"the width {wa + wb} is not 1 to 65536"
  match a, b with
  | .static x, .static y => return .static (← apply pos (binary .concat x y))
  | a, b =>
    let (x, y) ← hwPair pos a b
    node pos (.uint (wa + wb)) (.bin .concat) [x, y]

/-! A binary operator with at least one hardware operand. Both operands are data. -/
def hwBinary (pos : Pos) (op : BinOp) (a b : Val) : M Val := do
  match op with
  | .shl | .shr => hwShift pos op a b
  | .add | .sub | .mul | .div | .rem =>
    fail .S010 pos s!"`{op.text}` accepts only Int and Nat; hardware has `+%`, `-%`, and `*%`"
  | _ =>
    let (x, y) ← hwPair pos a b
    let t := x.ty
    let bad : M Val := fail .S010 pos s!"`{op.text}` does not accept {t.text} and {y.ty.text}"
    if !t.same y.ty then bad
    else match op with
      | .eq | .ne => node pos .bool (.bin op) [x, y]
      | .land | .lor => if t == .bool then node pos .bool (.bin op) [x, y] else bad
      | .lt | .le | .gt | .ge => if t.finite then node pos .bool (.bin op) [x, y] else bad
      | _ => if t.finite then node pos t (.bin op) [x, y] else bad

/-!
The pairs of a hardware equality (section 7.4). `statics` tells if a static pair exists, and
`equal` tells if all static pairs are equal. `nodes` holds the `icmp eq` node of each hardware
pair in walk order.
-/
structure Pairs where
  statics : Bool := false
  equal : Bool := true
  nodes : Array Hw := #[]

/-!
The part `k` of the part `a` of an equality walk. `f` is its leaf field and `t` its type. An
element of a node or of a static container keeps its form. A part of a reference is a reference
to the part, or a hardware leaf of a scalar type. Thus the walk never expands a reference. A
static enum opens into its parts `tag` and `payload`. `ps` gives the fields of a struct type,
for the offset of a word part.
-/
def Agg.child (ps : Parts) (pos : Pos) (k : Nat) (f : Field) (t : Ty) :
    Agg → Option Agg
  | .array _ xs | .tuple _ xs | .record _ xs => xs[k]?
  | .static (.array _ xs) | .static (.tuple xs) | .static (.record _ xs) => xs[k]?.map .static
  | .static (.enum _ w x p y) => (Value.enumParts w x p y)[k]?.map .static
  | .ref b r =>
    let c := b.sub ps r k f
    if t matches .bool | .uint _ | .sint _ then some (.hw (.mk pos t c.op [])) else some (.ref c t)
  | _ => none

/-!
The leaves of the part `a` of the type `t` at `pos` after `acc`, in packing order. They are the
operands of a hardware pack (`Op.pack`, section 7.4). A static leaf is a constant. A leaf of a
reference refers to its name (`Agg.child`), so the walk never expands a reference into a node. A
part without a leaf and without a bit adds nothing, and the metadata tells it with no walk. A
part without a leaf and with `w` bits holds only reserved bits, so it adds the constant 0 of `w`
bits. A layout record (ADR 0057) gives its parts from the bit 0 up (`Span.upward`), and reserved
bits give the constant 0 of their width. `fs` gives the named parts. The depth `d` of `t` bounds
the walk. The copies of the payload values paid for each part that it visits.
-/
def Agg.packLeaves (fs : Ty → Option (Array (String × Ty))) (pos : Pos) :
    Nat → Ty → Agg → Array Hw → Option (Array Hw)
  | 0, _, _, _ => none
  | d + 1, t, a, acc =>
    let pair (acc : Array Hw) (k : Nat) (f : Field) (u : Ty) : Option (Array Hw) := do
      Agg.packLeaves fs pos d u (← a.child (typesOf fs) pos k f u) acc
    let zero (acc : Array Hw) (w : Nat) : Array Hw :=
      acc.push (.mk pos (.uint w) (.lit (.uint w 0)) [])
    if t.info.leaves = 0 then some (if t.info.width = 0 then acc else zero acc t.info.width) else
    match t, a with
    | .bool, .static v | .uint _, .static v | .sint _, .static v =>
      some (acc.push (.mk pos t (.lit v) []))
    | .bool, .hw h | .uint _, .hw h | .sint _, .hw h => some (acc.push h)
    | .struct _ _ _ _ (.layout ss), _ => do
      let us := (← fs t).toList
      let mut acc := acc
      for (k, s) in Span.upward ss do
        match k with
        | some k =>
          let some (x, u) := us[k]? | none
          acc ← pair acc k (.user x) u
        | none => acc := zero acc s.width
      return acc
    | .array e n, _ => do
      let mut acc := acc
      for k in [0:n] do acc ← pair acc k (.elem k) e
      return acc
    | .tuple ts, _ => do
      let mut acc := acc
      for (u, k) in ts.toList.zipIdx do acc ← pair acc k (.elem k) u
      return acc
    | .struct .., _ | .enum .., _ => do
      let mut acc := acc
      for ((x, u), k) in (← fs t).toList.zipIdx do acc ← pair acc k (.user x) u
      return acc
    | _, _ => none

/-!
A static pair of a hardware equality at `pos`. It charges as a static equality, the sum of the
two sizes, and its result goes into `s` (section 7.4). The two types joined before the walk, so
the charge comes before the comparison reads the values.
-/
def staticPair (pos : Pos) (x y : Value) (acc : Pairs) : M Pairs := do
  charge pos (x.size + y.size)
  let r ← lift pos (Id.run ((same x y).run.run' 0))
  let e ← lift pos (r ())
  return { acc with statics := true, equal := acc.equal && e }

/-!
A leaf pair of a hardware equality at `pos`. Two static leaves are a static pair. Another pair
keeps the scalar rule of slice 1. A static leaf converts to the type of its pair with its
conversion charge. Then the `icmp eq` node charges.
-/
def leafPair (pos : Pos) (a b : Agg) (acc : Pairs) : M Pairs := do
  match a, b with
  | .static x, .static y => staticPair pos x y acc
  | a, b =>
    let (x, y) ← hwPair pos a.val b.val
    unless x.ty.same y.ty do
      fail .S010 pos s!"`==` does not accept {x.ty.text} and {y.ty.text}"
    return { acc with nodes := acc.nodes.push (← hwNode pos .bool (.bin .eq) [x, y]) }

/-!
The walk of a hardware equality at `pos` over the parts `a` and `b` of the joined type `t`, by
the rules of section 7.4 in order. It charges 1 before it visits each pair. A container descends
into its pairs in packing order, also a container that is not hardware data. `()` adds nothing.
A part that is not hardware data is a static pair, and a data scalar is a leaf pair. `fs` gives
the named fields of a struct type. The depth `d` of `t` bounds the walk.
-/
def eqWalk (fs : Ty → Option (Array (String × Ty))) (pos : Pos) :
    Nat → Ty → Agg → Agg → Pairs → M Pairs
  | 0, t, _, _, _ => fail .S010 pos s!"{t.text} is deeper than its depth"
  | d + 1, t, a, b, acc => do
    charge pos 1
    let pair (k : Nat) (f : Field) (u : Ty) (acc : Pairs) : M Pairs :=
      match a.child (typesOf fs) pos k f u, b.child (typesOf fs) pos k f u with
      | some x, some y => eqWalk fs pos d u x y acc
      | _, _ => fail .S010 pos s!"`==` needs a common type, not {a.val.text} and {b.val.text}"
    match t with
    | .array e n => do
      let mut acc := acc
      for k in [0:n] do acc ← pair k (.elem k) e acc
      return acc
    | .tuple ts => do
      let mut acc := acc
      for (u, k) in ts.toList.zipIdx do acc ← pair k (.elem k) u acc
      return acc
    | .struct .. | .enum .. => do
      let some nfs := fs t | fail .S010 pos s!"{t.text} has no specialization"
      let mut acc := acc
      for ((x, u), k) in nfs.toList.zipIdx do acc ← pair k (.user x) u acc
      return acc
    | .unit => return acc
    | .bool | .uint _ | .sint _ => leafPair pos a b acc
    | _ =>
      match a, b with
      | .static x, .static y => staticPair pos x y acc
      | _, _ => fail .S010 pos s!"`==` needs a common type, not {a.val.text} and {b.val.text}"

/-!
`==` or `!=` at `pos` with a hardware aggregate operand (section 5.4). The function flag checked
before. The two types join with the join charge (`S010` without a join). Then the walk visits
the pairs. After the walk, the chain of `and` nodes charges in chain order from `E_0`, which is
`(const 1 s)` when static pairs exist. `!=` adds an `xor` node last. A walk without a hardware
pair gives a static `Bool`.
-/
def aggEq (pos : Pos) (op : BinOp) (a b : Val) : M Val := do
  let bad : M Val := fail .S010 pos s!"`{op.text}` needs a common type, not {a.text} and {b.text}"
  let (some s, some t, some x, some y) := (a.ty?, b.ty?, a.agg?, b.agg?) | bad
  let some j ← walked pos (joinTy s t : Walk (Option Ty)) | bad
  let r ← eqWalk (← get).specs.parts pos j.depth j x y {}
  match r.nodes.toList with
  | [] => return .static (.bool (if op == .eq then r.equal else !r.equal))
  | n :: ns =>
    let (e₀, rest) ← if r.statics then do pure (← lit pos (.bool r.equal), n :: ns)
      else pure (n, ns)
    let mut e := e₀
    for z in rest do e ← hwNode pos .bool (.bin .and) [e, z]
    if op == .eq then return .hw e
    else node pos .bool (.bin .xor) [e, ← lit pos (.bool true)]

end Silicon.Source.Eval
