-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Pack

/-!
The typed use of a value at a type (`typedUse`, section 5.4). It also holds the handle checks of
a typed use and the variant constructor of an enum (`variantOf`). The Rust front end holds them
in `eval/typed.rs`, `eval/handle.rs`, and `eval/record.rs`.

These rules settle open points of the front-end spec:

- A static `Int` or `Nat` value takes a finite type at a typed use, if it fits (`S012`). The
  typed uses are an annotation, an assignment, an argument, a return, a constant, `T(n)`, and
  an operand of `+%`, `-%`, `*%`, `&`, `|`, `^`, or a comparison with a finite operand.
- A variant constructor `E::V(a, b)` is one node. It uses the enum, evaluates its payload values,
  charges their copies and their typed uses, then the size of its result, then packs
  (`variantOf`). A static payload packs into one bit buffer. A hardware payload is one `pack`
  node of its leaves, and a static tag stays a static part of the enum node. A node of an enum
  with only static parts is a static enum value (`Agg.mkRecord`).
- A typed-use error is at the node of the typed use: the statement, the call, or the operator.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-! `[]` outside a typed use has no type: `S010` at the `[]`. -/
def known : Val → M Unit
  | .pending q p => untyped q p
  | _ => pure ()

/-!
The error at `pos` of a typed use of `v` at the type `t` with the handle flag: `S010` with the
text of `handleUseText`. An own output has no handle type, so its text names the fix: use it as
data. Its public name has the limit of a string in a message.
-/
def handleWrong (pos : Pos) (t : Ty) (v : Val) : M α := do
  if let .handle (.res .output _ _ path) := v then
    let r := strText (sourceOf path)
    fail .S010 pos
      s!"`{r}` is an output, and an output has no handle type; use `{r}` directly as data"
  fail .S010 pos (handleUseText t v.about)

/-!
A typed use of `v` at the type `t`. It reads a handle at a type without the handle flag. A
hardware value needs the type `t`, and a hardware aggregate converts part by part (`typedAgg`).
A type with the flag reads nothing, so a handle there is `S010` (`handleWrong`). In an open
builtin argument, a read that gives a hardware value is `S011` at `pos` (`argHw`).
-/
def conformVal (pos : Pos) (t : Ty) (v : Val) : M Val := do
  let d ← dataAt pos t (← settle pos t v)
  argHw pos d
  match d with
  | .static x => return (Agg.typed t (← conform pos t x)).val
  | .hw h =>
    if h.ty.same t then return .hw h
    else fail .S010 pos (expectedText (← read).note t.text h.ty.text)
  | .agg a => return .agg (← typedAgg pos t a)
  | .handle _ => handleWrong pos t v
  | v => fail .S010 pos s!"{v.text} is not data"

/-!
The typed use of `v` at `t` at `pos` after the copy of `v` charged. A read of an aggregate
handle gives a reference, so it charges the zero size of its type before the typed use.
-/
def readUse (pos : Pos) (t : Ty) (v : Val) : M Val := do
  let d ← dataAt pos t (← settle pos t v)
  argHw pos d
  if v matches .handle _ && d matches .agg _ then charge pos d.size
  conformVal pos t d

/-!
The typed use at `pos` of `v` at the handle type `t` (section 5.4, step 3 of a typed use at a
handle type). The handle type of `v` equals `t`, else `S010`. The compare has no charge, and
nothing reads `v` (`handleWrong`).
-/
def handleUse (pos : Pos) (t : Ty) (v : Val) : M Handle := do
  match v with
  | .handle h => if h.ty?.any (·.same t) then return h
  | _ => pure ()
  handleWrong pos t v

/-!
The position of a typed use (section 5.4). Its index is the form of the result, so each position
gives the form that its caller stores.

- `binding`: a typed `let` or an assignment to a `let mut` local.
- `value`: an argument, a `return`, or the value of a `:=`.
- `field q`: a field of a constructor, with its argument at the node `q`, in a data context
  (section 9.2).
- `element x`: a `push` element at the node `x`. A list holds no hardware leaf, so the element
  is a static value, a handle, or a node of handles.
-/
inductive Site : Type → Type where
  | binding : Site Val
  | value : Site Val
  | field (q : Pos) : Site Agg
  | element (x : Pos) : Site Agg

/-!
The typed use of `v` at the type `t` at a `binding` or a `value` position, after its copy. A
handle type keeps the handle (`handleUse`). A typed use at a data type reads a handle. A read of
an aggregate gives a reference, and its binding expands the reference into its leaves. Thus a
copy also charges the size of the reference, the zero size of its type, before the typed use
(`readUse`). A container type with the handle flag reads no container (`dataAt`), and it checks
each handle position by its type (`typedAgg`).
-/
def valueUse (pos : Pos) (t : Ty) (copies : Bool) (v : Val) : M Val := do
  if handleTy? t then return .handle (← handleUse pos t v)
  else if copies then readUse pos t v else conformVal pos t v

/-!
The typed use of `v` at the type `t` at a position after its copy (section 5.4). A position of a
handle type is in the `raw` context (section 9.2), so it keeps the handle (`handleUse`), also at
an argument, a `return`, and a `field`. Then the value converts by the rule of its position. A
`push` element with a hardware leaf is `S011` before the compare of a handle type, and again
when a read gives one (section 5.4). A `push` element is a static position, so a select of
integers in it gets no type (`staticWait`, section 5.1).
-/
def siteUse (pos : Pos) (t : Ty) (copies : Bool) (v : Val) : Site α → M α
  | .binding | .value => valueUse pos t copies v
  | .field q => do
    if handleTy? t then return .handle (← handleUse pos t v)
    let d ← dataAt q t (← settle pos t v)
    argHw q d
    match d with
    | .handle _ => handleWrong pos t v
    | w => conformAgg pos t (← item q w)
  | .element x => do
    if v.hasHw then fail .S011 x "a list holds no hardware value"
    staticWait v
    if handleTy? t then return .handle (← handleUse pos t v)
    let w ← dataAt x t (← settle pos t v)
    if w.hasHw then fail .S011 x "a list holds no hardware value"
    match w with
    | .static w => return .typed t (← conform pos t w)
    | .handle _ => handleWrong pos t v
    | .agg a => typedAgg pos t a
    | w => fail .S010 x s!"{w.text} is not an element of a list"

/-!
The typed use of `v` at the type `t` at the position `site` (section 5.4). The copy charges first
when `copies`, and a handle has the size 1. A `push` element and a field of a constructor paid
their copies before. Then the value gets its typed use at its position (`siteUse`).
-/
def typedUse (pos : Pos) (t : Ty) (copies : Bool) (v : Val) (site : Site α) : M α := do
  if copies then charge pos v.size
  siteUse pos t copies v site

/-!
A record constructor of the struct type `t` with the field types `fs` at `pos`. The arguments
`vs` at the positions `ps` paid their copies. Each field is a typed use in declaration order, in
a data context (section 9.2): a register or a wire is read. A field of a handle type is `raw`, so
it keeps the handle. A literal with `[]` takes the type of its field. A field can hold a hardware
value, an aggregate, or a handle. Then the record checks its depth and charges its size.
-/
def recordOf (pos : Pos) (t : Ty) (fs : List Ty) (ps : List Pos) (vs : List Val) : M Agg := do
  let xs ← (fs.zip (ps.zip vs)).mapM fun (ft, q, v) => typedUse pos ft false v (.field q)
  made pos (.mkRecord t xs.toArray)

/-! The `S010` text "Record literal of no struct" of section 6.2 for the head text `x` (F85). -/
def noStructText (x : String) : String :=
  s!"`{x}` is not a struct type; a record literal needs a struct before `\{`"

/-! The `S007` text "Field twice in a record literal" for the field `f` with a value at `b`. -/
def fieldTwiceText (f : String) (b : Pos) : String :=
  s!"the field `{f}` has a value here and at {b.line}:{b.col}; give each field one value"

/-! The `S007` text "Field without a value" for the struct type `t` and the field `f`. -/
def noValueText (t f : String) : String :=
  s!"the record literal of `{t}` has no value for `{f}`; give it a value, or take the rest " ++
    "from a value with `..v`"

/-!
The field `k` of the base `a` of a record literal of the struct type `t` at `pos` (F85, section
5.6). The field has the name `x` and the type `ft`. It is the part that the selection `b.x` gives
(`fieldKeyBy`). A part of a reference is a reference to the part in its normal form. Thus a part
without a hardware leaf charges its zero size. A part of a node or of a static record has no
charge.
-/
def basePart (pos : Pos) (t : Ty) (k : Nat) (x : String) (ft : Ty) (a : Agg) : M Agg := do
  match a with
  | .record _ xs =>
    if let some y := xs[k]? then return ← Agg.normal pos y
  | .static (.record _ xs) =>
    if let some y := xs[k]? then return .static y
  | .ref b _ => return ← Agg.normal pos (.ref (b.sub (partsIn (← get).specs) t k (.user x)) ft)
  | _ => pure ()
  fail .S010 pos s!"{a.val.text} has no field `{x}`"

/-!
Steps 5 to 8 of a record literal of the struct type `t` with the fields `fs` at `pos` (F85,
section 5.6). `es` holds each entry in written order: the name of its field, the position of its
value, and its value. `base` holds the position and the value of the base, if any. The copies
paid before. Each entry finds its field by the symbol of its name (`fieldBy`, `S010` "No field").
A second entry of a field is `S007`. Then the value gets its typed use at the field, as an
argument of a constructor does. The base then gets its typed use at `t`, as an argument does. A
field without an entry takes the field of the base (`basePart`), and without a base it is
`S007` at `pos`. The record then takes its fields in declaration order, and it checks its depth
and charges its size (`made`).
-/
def recordLit (pos : Pos) (t : Ty) (fs : Array (String × Ty)) (es : List (Ident × Pos × Val))
    (base : Option (Pos × Val)) : M Agg := do
  let mut seen : Array (Option Pos) := .replicate fs.size none
  let mut parts : Array (Option Agg) := .replicate fs.size none
  for (f, q, v) in es do
    let (k, ft) ← fieldBy f.pos ((← read).field f.pos) f.name t t.text
    if let some b := seen[k]?.join then fail .S007 f.pos (fieldTwiceText f.name b)
    seen := seen.set! k (some f.pos)
    parts := parts.set! k (some (← typedUse pos ft false v (.field q)))
  let b ← base.mapM fun (q, v) => typedUse pos t false v (.field q)
  let mut xs := #[]
  for ((x, ft), k) in fs.zipIdx do
    match parts[k]?.join, b with
    | some a, _ => xs := xs.push a
    | none, some a => xs := xs.push (← basePart pos t k x ft a)
    | none, none => fail .S007 pos (noValueText t.text x)
  made pos (.mkRecord t xs)

/-! The `S010` text "Hole without a part" of section 6.2 (F92). -/
def holePartText : String :=
  "the register type has no part at this `_`; a hole stands for a field, an element, or the " ++
    "rest of a record of the register type"

/-! Runs `act` at the part `h` of a reset value (F92), or outside a hole position with `none`. -/
def atHole (h : Option HolePart) (act : M α) : M α :=
  withReader (fun c => { c with hole := h }) act

/-! The part of no operand: an operand outside a hole position. -/
def noPart (_ : Nat) : Option HolePart := none

/-! The part of the element `k` of an array literal or a comprehension at the part `hp` (F92). -/
def elemPart (hp : Option HolePart) (k : Nat) : Option HolePart :=
  hp.map fun h => ⟨h.ty.bind fun | .array e _ => some e | _ => none, .elem k :: h.path⟩

/-! The part of the element `k` of a tuple literal at the part `hp` (F92). -/
def tuplePart (hp : Option HolePart) (k : Nat) : Option HolePart :=
  hp.map fun h => ⟨h.ty.bind fun | .tuple ts => ts[k]? | _ => none, .elem k :: h.path⟩

/-!
The parts of the entries `fs` and then of the base of a record literal of the struct type `t` at
the part `hp` (F92). An entry is at the part of its field, with the type of the field of that
name, if `t` has one. The base is at the part of the literal.
-/
def entryParts (hp : Option HolePart) (t : Ty) (fs : List Resolve.RecordEntry) :
    M (List (Option HolePart)) := do
  let some h := hp | return []
  let specs := (← get).specs
  let c ← read
  let fieldTy (f : Ident) : Option Ty := do
    let k ← (c.field f.pos).bind fun y => (specs.members c.syms t).bind (·[y]?)
    (← specs.parts t)[k]?.map (·.2)
  return fs.map (fun f => some ⟨fieldTy f.name, .user f.name.name :: h.path⟩) ++
    [some ⟨some t, h.path⟩]

/-!
A hole at `p` at the part `hp` of a reset value (F92). It is the zero `T()` of the type of its
part, and it records the path of the part. A part that the register type does not have is
`S010` "Hole without a part". Only a hole position has a part (`Resolve.resetExpr`).
-/
def hole (p : Pos) : Option HolePart → M Out
  | some ⟨some t, q⟩ => do
    let v ← zero p t
    modify fun s => { s with holes := s.holes.push q }
    return ⟨.static v, false, none⟩
  | _ => fail .S010 p holePartText

/-!
The holes of the base of a record literal at the path `path` of a reset value (F92). `start`
is the first hole of the base in `St.holes`. The base gives only the fields without an entry in
`fs`, so only its holes of such a field stay. A hole of the whole base stands for each field of
`ts` without an entry.
-/
def baseHoles (path : List Names.Field) (ts : Array (String × Ty))
    (fs : List Resolve.RecordEntry)
    (start : Nat) : M Unit := do
  let hs := (← get).holes
  let named : Std.HashSet String := .ofList (fs.map (·.name.name))
  let mut kept := hs.extract 0 start
  for q in hs.extract start hs.size do
    match (q.take (q.length - path.length)).getLast? with
    | none =>
      for (x, _) in ts do
        if !named.contains x then kept := kept.push (.user x :: path)
    | some (.user x) => if !named.contains x then kept := kept.push q
    | some _ => kept := kept.push q
  modify fun s => { s with holes := kept }

/-!
The assignment at `pos` of the result `o` to a local without a type that holds `held` (section
5.4). The local has the type of its value. A handle with a handle type thus gives the typed use
at that type (`typedUse`). Another value keeps its form after the copy (`sameForm`). A local
that holds an own output takes only an own output of the same data type. Its text names the
fix: use the output directly. The public name of the output has the limit of a string in a
message.
-/
def heldUse (pos : Pos) (held : Val) (o : Out) : M Val := do
  if let .handle h := held then
    if let some t := h.ty? then return ← typedUse pos t o.ref o.value .binding
  copy pos o
  if sameForm held o.value then return o.value
  if let .handle (.res .output _ t path) := held then
    let r := strText (sourceOf path)
    fail .S010 pos (s!"the local holds the output `{r}`, so it takes only an output of " ++
      s!"`{t.text}`, not {o.value.about}; use the output `{r}` directly")
  fail .S010 pos (expectedText (← read).note held.text o.value.text)

/-!
The variant `j` of the enum type `t` at `p` with the payload values `vs` (section 5.4). The node,
the use of the enum, and the payload values come before. Then these steps run:

1. The copies of the payload values charge, by the rule of builtins.
2. Each payload value gets its typed use at its payload type, in order (`S010`, `S012`). A
   register or a wire is read, and the read of an aggregate charges its zero size.
3. The depth check of the result (`S015`, section 5.5). Then the recursive size of the result
   charges, before the static or the hardware pack. A hardware result reads its size from the
   node of its leaves. The copies paid for the walk that collects the leaves, and the
   pack node has no charge, so no work is unpaid.
4. The pack makes the result. The tag is the static tag value of the variant. When each payload
   value is static, the payload packs into one bit buffer (`Value.pack`), and the result is a
   static enum value. Else the payload is a hardware pack of the leaves of the payload values
   (`packHw`), and the lowering charges its core nodes (section 7.4).
-/
def variantOf (p : Pos) (t : Ty) (j : Nat) (vs : List Val) : M Val := do
  let .enum i .. := t | fail .S010 p s!"{t.text} is not an enum"
  let some (.done _ w pw variants _) := (← get).specs.enums[i]?
    | fail .S010 p s!"{t.text} has no entry"
  let some (c, ts) := variants[j]? | fail .S010 p s!"{t.text} has no variant {j}"
  if ts.size != vs.length then
    -- Pass 4 reports each arity (`S007`), so this is a defect.
    fail .S010 p s!"{t.text} has {ts.size} payload type(s) here, but {vs.length} value(s)"
  charge p (vs.map Val.size).sum
  let xs ← (ts.toList.zip vs).mapM fun (u, v) => readUse p u v
  let tag : BitVec w := BitVec.ofNat w c
  bounded p (Value.enum t w tag pw 0).depth
  match xs.mapM fun | .static y => some y | _ => none with
  | some ys =>
    -- The size does not read the payload bits, so the charge comes before the pack.
    charge p (Value.enum t w tag pw 0).size
    let bits := Value.packAll (Bits.new pw) ys
    return .static (.enum t w tag pw (BitVec.ofNat pw bits.toNat))
  | none =>
    let some ps := (ts.toList.zip xs).mapM fun (u, x) => x.agg?.map (u, ·)
      | fail .S010 p s!"a payload value of {t.text} is not data"
    let h ← packHw p pw ps
    let r := Agg.mkRecord t #[.static (.uint w tag), .hw h]
    charge p r.size
    return r.val

end Silicon.Source.Eval
