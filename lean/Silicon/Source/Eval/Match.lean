-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Mem

/-!
The `match` expression (sections 5.4, 5.6, and 7.4). It holds the check of the scrutinee, the
patterns, and the coverage check. It also holds the selection of a static scrutinee and the
hardware arms. The Rust front end holds them in `eval/matching.rs`.

These rules settle open points of the front-end spec:

- A `match` evaluates its scrutinee in a `data` context and checks its type (`scrutTy`). Then
  each arm runs its pattern charge, its kind and fit checks, its coverage share, and its insert
  into one ordered map, in arm order. The coverage check follows, with no walk over the values
  of the type (`matchArms`). A static scrutinee then selects one arm by the map. Its binders
  get a static unpack of the payload (`bindArm`). Then only that arm evaluates. A hardware
  enum with a static tag is a hardware scrutinee.
- A hardware scrutinee marks its selector leaf, the scalar or the `tag`, when two or more arms
  are not `_`. It marks a hardware `payload` leaf when the binders of all arms have two or more
  leaves. Then each arm evaluates in source order under the guard `arm`, its binders first. A
  binder is a hardware unpack of the payload with one `extract` for each leaf. It gets a core
  name as a `let` does. The arms join as the elements of an array literal (`matchHw`). The
  selects `icmp eq` and the select `rest` of `_` get their marks by their use counts. The walk
  of the arms (`armWalk`) makes one `onehot` node for each leaf. One arm `_` gives its value.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The type check of the scrutinee `v` of a `match` at `sp` (section 5.6). The type is `Bool`,
`UInt[W]`, `SInt[W]`, `Int`, `Nat`, or an enum, else `S010` with the text of section 6.2.
-/
def scrutTy (sp : Pos) (v : Val) : M Ty := do
  if let some t := v.ty? then
    if t matches .bool | .uint _ | .sint _ | .int | .nat | .enum .. then return t
  fail .S010 sp (s!"a `match` takes `Bool`, `UInt`, `SInt`, `Int`, `Nat`, or an enum, not " ++
    s!"`{(v.ty?.map Ty.text).getD v.text}`; match on a part of the value")

/-!
The keys of the scrutinee type `t` in the order of the type (section 5.6): the smallest key and
the number `W` of the `2^W` keys. `false` is 0 and `true` is 1, `SInt[W]` starts at `-2^(W-1)`,
and an enum has its tags. `Int` and `Nat` have no finite set of keys.
-/
def Specs.keys (s : Specs) (t : Ty) : Option (Int × Nat) :=
  match t with
  | .bool => some (0, 1)
  | .uint w => some (0, w)
  | .sint w => some (-((2 ^ (w - 1) : Nat) : Int), w)
  | .enum .. => (s.widths t).map fun (w, _) => (0, w)
  | _ => none

/-!
`n` distinct keys of a type with `2^w` keys are all its keys. The test reads `w` and the bit
length of `n`, so it makes no number `2^w` (section 5.6).
-/
def allKeys (n w : Nat) : Bool := n != 0 && w ≤ n.log2

/-!
The source text of the variant `j` of the enum item `i` in the `S021` texts (section 6.2): its
path, with one `_` for each payload value.
-/
def variantText (items : Array Resolve.Item) (i j : Nat) : String :=
  match items[i]? with
  | some (.enum _ x _ vs) =>
    match vs[j]? with
    | some v =>
      let k := v.payload.length
      x.name ++ "::" ++ v.name.name ++
        if k = 0 then "" else "(" ++ ", ".intercalate (List.replicate k "_") ++ ")"
    | none => toString j
  | _ => toString j

/-! The variant of the tag `k` of the enum type `t`, from the tag map of its done entry. -/
def Specs.tagVariant (s : Specs) (t : Ty) (k : Int) : Option Nat :=
  match t with
  | .enum i .. =>
    match s.enums[i]? with
    | some (.done _ _ _ _ tags) => tags[k.toNat]?
    | _ => none
  | _ => none

/-!
The text `{v}` of the key `k` of the scrutinee type `t` (section 6.2). A `Bool` is `true` or
`false`, and the tag of a variant is the variant (`variantText`). Another key is a decimal
integer with its sign. Above 256 bits, it is its bit length (`intText`). The tag map of the enum
gives the variant of a tag.
-/
def keyText (items : Array Resolve.Item) (specs : Specs) (t : Ty) (k : Int) : String :=
  match t, specs.tagVariant t k with
  | .bool, _ => Print.boolean (k == 1)
  | .enum i .., some j => variantText items i j
  | _, _ => intText k

/-! The kind `{k}` of a pattern of the scrutinee type `t` in the `S010` text (section 6.2). -/
def kindText (t : Ty) : String :=
  match t with
  | .bool => "`true` or `false`"
  | .enum .. => s!"a variant of `{t.text}`"
  | _ => "an integer"

/-!
The text `{p}` of a pattern in the `S010` text of its kind (section 6.2). A literal is written
as `{v}`, and a variant pattern as its path with its binders and `_`.
-/
def patternText : Resolve.Pattern → String
  | .wild _ => "_"
  | .int _ neg v => intText (if neg then -(v : Int) else v)
  | .bool _ b => Print.boolean b
  | .variant _ x y _ _ bs =>
    let names := bs.map fun | some b => b.name.name | none => "_"
    x.name ++ "::" ++ y.name ++ if names.isEmpty then "" else "(" ++ ", ".intercalate names ++ ")"

/-! A pattern `q` at `qp` of another kind than the scrutinee type `t` takes: `S010`. -/
def kindFail (qp : Pos) (t : Ty) (q : Resolve.Pattern) : M α :=
  fail .S010 qp (s!"a pattern of `{t.text}` is {kindText t}, not `{patternText q}`; " ++
    s!"write {kindText t}, or `_`")

/-!
Steps 1 to 3 of the arm checks of a `match` with the scrutinee type `t` (section 5.6), for the
pattern `q`:

1. The pattern charge at the pattern (section 5.4). `_` charges 1, and a literal `1 + s`. A
   variant pattern charges `1 + s` and 1 for each binder and each `_`. `s` is the size of the
   value of a literal. For a variant, it is `tagSize`, the size of a value of the tag type of
   the scrutinee. It is 1 when the scrutinee is not an enum.
2. The kind of the pattern (`S010`). A variant pattern compares the resolved enum items. Thus
   it is no use of the enum of the pattern: no first use, no charge, and no error of it.
3. The fit of a literal (`S012`).

The result is the position of the pattern, its key in the order of the type (none for `_`),
and `s`.
-/
def patternKey (t : Ty) (tagSize : Nat) : Resolve.Pattern → M (Pos × Option Int × Nat)
  | .wild qp => do
    charge qp 1
    return (qp, none, 0)
  | q@(.int qp neg v) => do
    let k : Int := if neg then -(v : Int) else v
    let s := (Value.int k).size
    charge qp (1 + s)
    unless t matches .uint _ | .sint _ | .int | .nat do kindFail qp t q
    unless fits t k do fail .S012 qp (fitText t k)
    return (qp, some k, s)
  | q@(.bool qp b) => do
    charge qp 2
    unless t matches .bool do kindFail qp t q
    return (qp, some (if b then 1 else 0), 1)
  | q@(.variant qp _ _ e j bs) => do
    charge qp (1 + tagSize + bs.length)
    unless (match t with | .enum e' .. => e' == e | _ => false) do kindFail qp t q
    let some (.done _ _ _ vs _) := (← get).specs.enums[e]?
      | fail .S010 qp s!"{t.text} has no entry"
    let some (c, _) := vs[j]? | fail .S010 qp s!"{t.text} has no variant {j}"
    return (qp, some (c : Int), tagSize)

/-!
The ordered map of a `match` (section 5.6): each key to its first arm and the position of its
pattern. `wild` is the first arm `_` and its position. `arms` holds the key of each arm in arm
order, none for `_`, for the selects of a hardware scrutinee.
-/
structure Cover where
  keys : Std.TreeMap Int (Nat × Pos) compare := {}
  wild : Option (Nat × Pos) := none
  arms : Array (Option Int) := #[]

/-!
The arm checks of the arm `i` with the pattern `q` (section 5.6): steps 1 to 3 (`patternKey`),
then these steps:

4. The coverage share `1 + log + s` of a pattern that is not `_` (section 5.4). `log` is
   `floor(log2 n)`, with `n` the number of the arms that are not `_` in the syntax.
5. An arm after `_` is `S021`. Then a key in the map is a second match (`S021`, with the
   position of the first arm), else the key goes into the map. The insert makes up to
   `1 + log` compares: a log factor above its share (section 5.4).
-/
def coverArm (t : Ty) (log tagSize : Nat) (c : Cover) (i : Nat) (q : Resolve.Pattern) :
    M Cover := do
  let (qp, key, s) ← patternKey t tagSize q
  if key.isSome then charge qp (1 + log + s)
  if c.wild.isSome then
    fail .S021 qp ("this arm comes after `_`, so it matches no value; move `_` to the end, " ++
      "or remove this arm")
  let c := { c with arms := c.arms.push key }
  match key with
  | none => return { c with wild := some (i, qp) }
  | some k =>
    if let some (_, b) := c.keys[k]? then
      fail .S021 qp (s!"this arm matches `{keyText (← read).items (← get).specs t k}`, and the " ++
        s!"arm at {b.line}:{b.col} matches it too; remove one of the two patterns")
    return { c with keys := c.keys.insert k (i, qp) }

/-!
The coverage check of a `match` at `p` with the scrutinee type `t` after its last arm (section
5.6), with no charge. A `_` without values is `S021` at the `_`. Then a value that no arm
matches is `S021` at `p`. The count of the keys compares with `2^W` by `allKeys`, and the
smallest uncovered value comes from one pass over the ordered keys. A tag without a variant has
its own text.
-/
def coverCheck (p : Pos) (t : Ty) (c : Cover) : M Unit := do
  let specs := (← get).specs
  match c.wild, specs.keys t with
  | some (_, wp), some (_, w) =>
    if allKeys c.keys.size w then
      fail .S021 wp s!"the arms before `_` cover each value of `{t.text}`; remove the `_` arm"
  | some _, none => pure ()
  | none, none =>
    fail .S021 p (s!"a `match` on `{t.text}` has no finite set of values; " ++
      "add `_ => ...` as the last arm")
  | none, some (lo, w) =>
    unless allKeys c.keys.size w do
      let u := c.keys.foldl (fun e k _ => if k == e then e + 1 else e) lo
      if t matches .enum .. && (specs.tagVariant t u).isNone then
        fail .S021 p (s!"the tag `{intText u}` of `{t.text}` has no variant, but a port or a " ++
          "memory can hold it; add `_ => ...` as the last arm")
      fail .S021 p (s!"the `match` does not cover `{keyText (← read).items specs t u}` of " ++
        s!"`{t.text}`; add an arm for it, or add `_ => ...` as the last arm")

/-!
The arm checks of the arms `as` of a `match` at `p` with the scrutinee type `t`, in arm order
(`coverArm`), then its coverage check (`coverCheck`). They all run before an arm evaluates
(section 5.6). The result is the ordered map.
-/
def matchArms (p : Pos) (t : Ty) (as : List Resolve.Arm) : M Cover := do
  let log := (as.filter fun | .mk (.wild _) _ => false | _ => true).length.log2
  let tagSize := match (← get).specs.widths t with
    | some (w, _) => widthSize w
    | none => 1
  let mut c : Cover := {}
  let mut i := 0
  for a in as do
    let .mk q _ := a
    c ← coverArm t log tagSize c i q
    i := i + 1
  coverCheck p t c
  return c

/-! The key of a static scrutinee value in the order of its type (section 5.6). -/
def Value.key : Value → Option Int
  | .bool b => some (if b then 1 else 0)
  | .uint _ x => some x.toNat
  | .sint _ x => some x.toInt
  | .int n => some n
  | .enum _ _ x _ _ => some x.toNat
  | _ => none

/-!
The static unpack of the bits `y` from the bit `off` into a value of the type `t` (section 7.4).
It reads the leaves at the offsets of the pack (`Value.pack`), the first leaf in the low bits.
The depth `d` of `t` bounds the walk. A Lean leaf shifts the whole payload. A front end reads
each leaf in `w / 64 + 1` word steps, in the charge of the zero size (section 5.4).
-/
def Value.unpack (specs : Specs) (y : Nat) : Nat → Ty → Nat → Option Value
  | 0, _, _ => none
  | d + 1, t, off =>
    let seq (ts : List Ty) : Option (Array Value) :=
      (ts.foldlM (fun (acc : Array Value × Nat) u => do
        return (acc.1.push (← Value.unpack specs y d u acc.2), acc.2 + u.info.width))
        (#[], off)).map Prod.fst
    match t with
    | .bool => some (.bool (y.testBit off))
    | .uint w => some (.uint w (BitVec.ofNat w (y >>> off)))
    | .sint w => some (.sint w (BitVec.ofNat w (y >>> off)))
    | .unit => some .unit
    | .array e k => do
      let xs ← (List.range k).mapM fun i => Value.unpack specs y d e (off + i * e.info.width)
      return .array e xs.toArray
    | .tuple ⟨ts⟩ => do return .tuple (← seq ts)
    | .struct .. => do return .record t (← seq ((← specs.parts t).toList.map (·.2)))
    | .enum .. => do
      let (w, p) ← specs.widths t
      return .enum t w (BitVec.ofNat w (y >>> off)) p (BitVec.ofNat p (y >>> (off + w)))
    | _ => none

/-!
The binders of the pattern `q`, each with its type and the bit offset of its value. The offset
is the offset of the value in the pack of the payload tuple. `_` and the other patterns bind
nothing.
-/
def binderTys : Resolve.Pattern → M (List (Binder × Ty × Nat))
  | .variant p _ _ e j bs => do
    let some (.done _ _ _ vs _) := (← get).specs.enums[e]?
      | fail .S010 p s!"enum {e} has no entry"
    let some (_, ts) := vs[j]? | fail .S010 p s!"enum {e} has no variant {j}"
    -- Pass 4 reports each arity (`S007`), so this is a defect.
    if ts.size != bs.length then fail .S010 p s!"variant {j} has {ts.size} payload type(s) here"
    let mut off := 0
    let mut r := #[]
    for (b, u) in bs.zip ts.toList do
      if let some b := b then r := r.push (b, u, off)
      off := off + u.info.width
    return r.toList
  | _ => return []

/-!
The payload of a scrutinee for its binders: the static bits of a static payload, or the
hardware `payload` leaf of a hardware enum.
-/
inductive Payload where
  | static (bits : Nat)
  | hw (h : Hw)

/-!
The hardware unpack of the payload leaf `y` from the bit `off` into a value of the type `t` at
`pos` (section 7.4). A data scalar is one `extract` node of `y`, charged as a hardware operation
with one operand: 2. A part without a leaf is its static value, which the metadata tells with no
walk. The other parts keep the packing order of `Value.pack`. The zero size of the binder type
paid for the walk before (section 5.4). The depth `d` of `t` bounds the walk.
-/
def unpackHw (specs : Specs) (pos : Pos) (y : Hw) : Nat → Ty → Nat → M Agg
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
        xs := xs.push (← unpackHw specs pos y d u o)
        o := o + u.info.width
      return xs
    match t with
    | .bool | .uint _ | .sint _ => return .hw (← hwNode pos t (.extract off t.info.width) [y])
    | .array e k => do
      let mut xs := #[]
      for i in [0:k] do xs := xs.push (← unpackHw specs pos y d e (off + i * e.info.width))
      return .mkArray e xs
    | .tuple ts => return .mkTuple ts (← seq ts.toList)
    | .struct .. | .enum .. =>
      let some fs := specs.parts t | fail .S010 pos s!"{t.text} has no specialization"
      return .mkRecord t (← seq (fs.toList.map (·.2)))
    | t => fail .S010 pos s!"{t.text} is not hardware data"

/-!
The binders `bs` of an arm with the payload `y` (section 5.4), each with its type and offset
(`binderTys`). Each binder checks the depth of a zero of its type (section 5.5). Then it
checks the size limit at its zero size, and charges that zero size. Both checks give `S015` at
the binder. A static payload
binds the static unpack of its value. A hardware payload binds its hardware unpack (`unpackHw`),
each `extract` charged 2, and the value gets its core name as a `let` does (`named`).
-/
def bindArm (y : Payload) (bs : List (Binder × Ty × Nat)) : M Unit := do
  let specs := (← get).specs
  for (b, u, off) in bs do
    let p := b.name.pos
    bounded p u.zeroDepth
    if over u.info.zeroSize then fail .S015 p zeroLimitText
    charge p u.info.zeroSize
    match y with
    | .static bits =>
      let some x := Value.unpack specs bits u.depth u off
        | fail .S010 p s!"{u.text} has no static unpack"
      bindLocal b.id ⟨some u, false, .static x, true⟩
    | .hw h =>
      let a ← unpackHw specs p h u.depth u off
      bindLocal b.id ⟨some u, false, ← named p b.id b.name.name a.val, true⟩

/-!
The selector leaf and the payload of the hardware scrutinee `v` of the type `t` at `pos`. They
are the scalar itself, or the `tag` and `payload` leaves of an enum (section 5.4). A static tag is a
constant, so its selects compare two constants (section 5.6). A part of a reference is a leaf
that refers to its core name.
-/
def scrutParts (pos : Pos) (t : Ty) (v : Val) : M (Hw × Payload) := do
  let specs := (← get).specs
  match v with
  | .hw h => return (h, .static 0)
  | .agg a =>
    let some (w, pw) := specs.widths t | fail .S010 pos s!"{t.text} has no entry"
    let ps := typesOf specs.parts
    let tag ← match a.child ps pos 0 (.user "tag") (.uint w) with
      | some (.hw h) => pure h
      | some (.static x) => lit pos x
      | _ => fail .S010 pos s!"{t.text} has no tag leaf"
    if pw = 0 then return (tag, .static 0)
    match a.child ps pos 1 (.user "payload") (.uint pw) with
    | some (.hw h) => return (tag, .hw h)
    | some (.static (.uint _ y)) => return (tag, .static y.toNat)
    | _ => fail .S010 pos s!"{t.text} has no payload leaf"
  | v => fail .S010 pos s!"{v.text} is not a hardware scrutinee"

/-! The constant of the key `k` of a select on the leaf type `t` (section 5.6). -/
def keyLit (pos : Pos) (t : Ty) (k : Int) : Hw :=
  match t with
  | .bool => .mk pos t (.lit (.bool (k == 1))) []
  | .sint w => .mk pos t (.lit (.sint w (BitVec.ofInt w k))) []
  | .uint w => .mk pos t (.lit (.uint w (BitVec.ofInt w k))) []
  | t => .mk pos t (.lit (.int k)) []

/-!
A leaf of the type `t` of a hardware `match` at `pos` with the selects `cs` and the arms `as`
(section 5.4). A static leaf is a constant of `t`, also when each leaf is static. The node
`onehot` takes the `m` selects, then the `m` values, and charges `1 + 2m`.
-/
def onehotLeaf (pos : Pos) (cs : List Hw) (t : Ty) (as : List Agg) : M Hw := do
  let mut vs := #[]
  for (a, i) in as.zipIdx do
    match a with
    | .static v => vs := vs.push (← litAt pos t v)
    | .hw h =>
      unless h.ty.same t do armsType "match" pos (as.map (·.val.text)) i
      vs := vs.push h
    | _ => armsType "match" pos (as.map (·.val.text)) i
  hwNode pos t .onehot (cs ++ vs.toList)

/-!
Steps 3 to 6 of a hardware `match` at `pos` (section 5.4). `sel` is the selector leaf with its
mark, `keys` the key of each arm in arm order (`Cover.arms`, none for `_`), and `vs` the arm
values:

3. The arm types join as the elements of an array literal, with the join charge (`S010`
   without a join). Then each arm converts to the joined type.
4. The selects `(icmp eq sel k)` build in arm order. Each select first charges the size of a
   finite value of the type of `sel`, for its key constant (`keyLit`), before the constant
   exists. A select has `u = L + 1` uses with an arm `_`, else `L`, with `L` the leaf count of
   the joined type. At `u >= 2` it then gets a mark (`shared`).
5. The select of `_` is one node `rest` over the selects, charged `1 + n` before it exists.
   Then it gets a mark at `L >= 2`.
6. The walk over the arms (`armWalk`), with one `onehot` node for each leaf (`onehotLeaf`). A
   root of a scalar type gets no walk charge.
-/
def matchHw (pos : Pos) (sel : Hw) (keys : List (Option Int)) (vs : List Val) : M Val := do
  let xs ← vs.mapM (item pos)
  let some j ← walked pos (commonOf (xs.map Agg.ty?))
    | fail .S010 pos ("the arms of a hardware `match` have no common type; convert each arm to " ++
      "one type")
  let xs ← xs.mapM (conformAgg pos j)
  let l := j.info.leaves
  let wild := keys.any (·.isNone)
  let ss ← (keys.filterMap id).mapM fun k => do
    charge pos (widthSize sel.ty.info.width)
    shared pos (.mk pos .bool (.bin .eq) [sel, keyLit pos sel.ty k]) (l + if wild then 1 else 0)
  let r ← if wild then do shared pos (← hwNode pos .bool .rest ss) l else pure sel
  let (cs, _) := keys.foldl (fun (cs, rs) k => match k, rs with
    | some _, s :: rs => (cs.push s, rs)
    | _, rs => (cs.push r, rs)) (#[], ss)
  let leaf := onehotLeaf pos cs.toList
  match j with
  | .array .. | .tuple _ | .struct .. | .enum .. =>
    return (← armWalk (← get).specs.parts "match" pos leaf j.depth j xs).val
  | j => return (← armPart "match" pos leaf j xs).val

end Silicon.Source.Eval
