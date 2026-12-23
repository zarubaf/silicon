-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Arms

/-!
The conversions of a hardware value: `resize` and `reinterpret`, the pack of the leaves of a
value, and `reinterpret` between an enum and its bits. The Rust front end holds them in
`eval/pack.rs`.

These rules settle open points of the front-end spec:

- `reinterpret` converts between an enum and exactly `UInt[W + P]` (`recast`). A static
  conversion charges the size of its result. A hardware unpack makes two `extract` nodes of a
  shared operand, and the mark charges the size of the operand once. A hardware pack makes one
  `pack` node. With `P` 0, neither makes a node.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The `S010` text of a conversion `f` of a hardware value of the type `u` to the type `t` that
does not exist (section 6.2). `resize` between `UInt` and `SInt` and `reinterpret` between two
widths name the other conversion.
-/
def convertText (f : PrimFn) (t u : Ty) : String :=
  match f, t, u with
  | .resize, .uint _, .sint _ | .resize, .sint _, .uint _ =>
    s!"`resize` changes only the width, so it does not convert {u.text} to {t.text}; change " ++
      "the signedness with `reinterpret`, at an equal width"
  | .reinterpret, .uint _, .uint _ | .reinterpret, .uint _, .sint _
  | .reinterpret, .sint _, .uint _ | .reinterpret, .sint _, .sint _ =>
    s!"`reinterpret` gives a type of the same width, so it does not convert {u.text} to " ++
      s!"{t.text}; change the width with `resize`"
  | _, _, _ => s!"no conversion of {u.text} to {t.text} here"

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
the packing order of `Value.pack`. The depth `d` of `t` bounds the walk.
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
    | .struct .. | .enum .. =>
      let some fs := specs.parts t | fail .S010 pos s!"{t.text} has no specialization"
      return .mkRecord t (← seq (fs.toList.map (·.2)))
    | t => fail .S010 pos s!"{t.text} is not hardware data"

/-!
`reinterpret` at `p` between an enum and its bits (F26), after the copies of its arguments. The
other side has exactly the type `UInt[W + P]`, else `S010` at the call. The tag is in the low `W`
bits, and the payload in the next `P` bits.

- An unpack checks the depth of the new enum value after the type check (`S015`, section 5.5).
- A static unpack or pack charges the size of its result, as a conversion does (section 5.4).
  It splits or joins the bits with no loop over the bits.
- A hardware unpack of `b` gives an enum node with `(extract b 0 W)` and `(extract b W P)`. Both
  leaves read `b`, so `b` gets one mark of a shared operand (`shared`). The mark charges the size
  of `b` after the type check. With `P` 0, the tag is `b`.
- A hardware pack gives `(pack (W + P) tag payload)`. With `P` 0, it gives the tag leaf.
- A hardware node has no charge here: the lowering charges each core node (section 7.4).
-/
def recast (p : Pos) (t : Ty) (v : Val) : M Val := do
  let specs := (← get).specs
  match t, v.ty? with
  | .enum .., _ =>
    let some (w, pw) := specs.widths t | fail .S010 p s!"{t.text} has no entry"
    let bad : M Val :=
      fail .S010 p s!"`reinterpret` makes {t.text} only from UInt[{w + pw}], not {v.text}"
    match v with
    | .static (.uint n x) =>
      if n != w + pw then bad else
      bounded p (Value.enum t w 0 pw 0).depth
      -- The size does not read the bits, so the charge comes before the split.
      charge p (Value.enum t w 0 pw 0).size
      return .static (.enum t w (BitVec.ofNat w x.toNat) pw (BitVec.ofNat pw (x.toNat >>> w)))
    | .hw b =>
      if !b.ty.same (.uint (w + pw)) then bad else
      bounded p (Value.enum t w 0 pw 0).depth
      if pw = 0 then return .agg (.mkRecord t #[.hw b])
      else
        let b ← shared p b 2
        return .agg (.mkRecord t #[.hw (.mk p (.uint w) (.extract 0 w) [b]),
          .hw (.mk p (.uint pw) (.extract w pw) [b])])
    | _ => bad
  | t, some u@(.enum ..) =>
    let some (w, pw) := specs.widths u | fail .S010 p s!"{u.text} has no entry"
    if !t.same (.uint (w + pw)) then
      fail .S010 p s!"`reinterpret` gives the bits of {u.text} only as UInt[{w + pw}], not {t.text}"
    match v with
    | .static (.enum _ _ x _ y) =>
      let r : Value := .uint (w + pw) 0
      charge p r.size
      return .static (.uint (w + pw) (BitVec.ofNat (w + pw) (x.toNat ||| (y.toNat <<< w))))
    | v =>
      let some a := v.agg? | fail .S010 p s!"{v.text} is not data"
      let h ← packHw p (w + pw) [(u, a)]
      match pw, h with
      | 0, .node _ _ _ _ [tag] => return .hw tag
      | _, h => return .hw h
  | _, _ => fail .S010 p s!"`reinterpret` needs an enum here, not {v.text}"

end Silicon.Source.Eval
