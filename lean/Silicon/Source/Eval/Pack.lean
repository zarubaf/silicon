-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Arms

/-!
The conversions of a hardware value: `resize` and `reinterpret`, the pack of the leaves of a
value, and the unpack of bits. `recast` is `reinterpret` between a hardware data type and its
bits (ADR 0042). The Rust front end holds them in `eval/pack.rs`.
-/
namespace Silicon.Source.Eval

open Resolve Names

def hwConvert (pos : Pos) (f : PrimFn) (t : Ty) (x : Hw) : M Val :=
  let bad : M Val := fail .S010 pos (convertText f t x.ty)
  match f, t, x.ty with
  | .resize, .uint _, .uint _ | .resize, .sint _, .sint _ => node pos t .resize [x]
  | .reinterpret, .uint w, .uint u | .reinterpret, .uint w, .sint u
  | .reinterpret, .sint w, .uint u | .reinterpret, .sint w, .sint u =>
    if u == w then node pos t .reinterpret [x] else bad
  | _, _, _ => bad

/-!
The hardware pack at `pos` into `UInt[w]` of the leaves of the parts `ps`, each with its type,
in packing order (`Op.pack`, section 7.4). The node has no charge here: the lowering charges each
core node of a pack.
-/
def packHw (pos : Pos) (w : Nat) (ps : List (Ty × Agg)) : M Hw := do
  let fs := (← get).specs.parts
  let some ls := ps.foldlM (fun acc (t, a) => Agg.packLeaves fs pos t.depth t a acc) #[]
    | fail .S010 pos s!"a part of UInt[{w}] has no leaves"
  return .mk pos (.uint w) (.pack w) ls.toList

/-!
The hardware unpack of the bits `y` from the bit `off` into a value of the type `t` at `pos`
(section 7.4). `leaf u o` makes the leaf of the scalar type `u` at the bit `o` of `y`. A part
without a leaf is its static value, which the metadata tells with no walk. The other parts keep
the packing order of `Value.pack`, and a field of a layout record reads at its low bit `lo`
(ADR 0057). The depth `d` of `t` bounds the walk.
-/
def unpackHw (specs : Specs) (pos : Pos) (leaf : Ty → Nat → M Hw) : Nat → Ty → Nat → M Agg
  | 0, t, _ => fail .S010 pos s!"{t.text} is deeper than its depth"
  | d + 1, t, off => do
    if t.info.leaves = 0 then
      let some v := Value.unpack specs 0 (d + 1) t off
        | fail .S010 pos s!"{t.text} has no static unpack"
      return .static v
    let seq (ts : List Ty) : M (Array Agg) := do
      let mut xs := #[]
      let mut o := off
      for u in ts do
        xs := xs.push (← unpackHw specs pos leaf d u o)
        o := o + u.info.width
      return xs
    match t with
    | .bool | .uint _ | .sint _ => return .hw (← leaf t off)
    | .array e k => do
      let mut xs := #[]
      for i in [0:k] do xs := xs.push (← unpackHw specs pos leaf d e (off + i * e.info.width))
      return .mkArray e xs
    | .tuple ts => return .mkTuple ts (← seq ts.toList)
    | .struct _ _ _ _ (.layout ss) => do
      let some fs := specs.parts t | fail .S010 pos s!"{t.text} has no specialization"
      let mut xs := #[]
      for ((_, u), s) in fs.toList.zip (ss.filter (!·.reserved)) do
        xs := xs.push (← unpackHw specs pos leaf d u (off + s.lo))
      return .mkRecord t xs
    | .struct .. | .enum .. =>
      let some fs := specs.parts t | fail .S010 pos s!"{t.text} has no specialization"
      return .mkRecord t (← seq (fs.toList.map (·.2)))
    | t => fail .S010 pos s!"{t.text} is not hardware data"

/-!
`reinterpret` at `p` to the finite type `t` of the value `v` of the type `u`, after the pair
check. It is a conversion of slice 1 when `u` is finite, else a pack.
-/
def packOf (p : Pos) (t u : Ty) (v : Val) : M Val := do
  let n := u.info.width
  if let .static x := v then
    if u.finite then return .static (← apply p (reinterpret t x))
    charge p (Value.uint n 0).size
    return .static (.uint n (BitVec.ofNat n (Value.pack (Bits.new n) x).toNat))
  if u.finite then
    let .hw x := v | fail .S010 p s!"{v.text} is not data"
    return (← hwConvert p .reinterpret t x)
  let some a := v.agg? | fail .S010 p s!"{v.text} is not data"
  match ← packHw p n [(u, a)] with
  | .node _ _ _ _ [l] => return .hw (l.retype p t)
  | h => return .hw h

/-! The unpack at `p` of the value `v` to the data type `t`, after the pair check. -/
def unpackOf (p : Pos) (t : Ty) (v : Val) : M Val := do
  let specs := (← get).specs
  bounded p t.zeroDepth
  if over t.info.zeroSize then fail .S015 p zeroLimitText
  let n := t.info.width
  match v with
  | .static (.uint _ x) =>
    charge p t.info.zeroSize
    let some r := Value.unpack specs x.toNat t.depth t 0
      | fail .S010 p s!"{t.text} has no static unpack"
    return .static r
  | .hw b =>
    let b ← shared p b t.info.leaves
    unless t matches .enum .. do charge p t.info.zeroSize
    let leaf (l : Ty) (o : Nat) : M Hw :=
      pure (if l.info.width = n then b.retype p l else .mk p l (.extract o l.info.width) [b])
    return (← unpackHw specs p leaf t.depth t 0).val
  | v => fail .S010 p s!"{v.text} is not data"

/-!
`reinterpret` at `p` to the type `t` of the value `v` (section 5.6). The copies of the arguments
and the rules of a `data` context come before it. The pair check comes first, with no charge:
`S010` with the text of its row (`pairText`). A `UInt` and an `SInt` of one width convert by the
rule of slice 1. Else one side is a data type `D`, and the other side is exactly `UInt[n]`. Here
`n` is `data_bits(D)`. The bits of a value put its first leaf in the low bits (section 5.1).

- A static pack charges the size of its result, then packs the leaves (`Value.pack`).
- A hardware pack gives the node `pack n` of the leaves (`packHw`), with no charge.
- An unpack checks the depth of its result, then the size limit at its zero size. Each check
  gives `S015` at the call.
- A static unpack then charges the zero size of `D` and reads the leaves (`Value.unpack`).
- A hardware unpack of `b` with two or more leaves marks `b` (`shared`). The mark charges the
  size of `b`. Then the unpack charges the zero size of `D` for its parts, unless `D` is an enum.
  Each leaf is `(extract b o w)`.
- One leaf is the operand at the other type (`Hw.retype`), with no node.
- A hardware node has no charge here: the lowering charges each core node (section 7.4).
-/
def recast (p : Pos) (t : Ty) (v : Val) : M Val := do
  let some u := v.ty? | fail .S010 p s!"{v.text} is not data"
  if pairRow t u != 0 then fail .S010 p (pairText t u)
  if t.finite then packOf p t u v else unpackOf p t v

end Silicon.Source.Eval
