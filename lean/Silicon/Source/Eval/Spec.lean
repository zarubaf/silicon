-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Call

/-!
The uses of an item (sections 5.3, 5.4, and 5.6). They are the typed use of the arguments of an
instance, `Instance[M, args]`, and a struct specialization. They also include `ReadResponse[T]`
and the first use of an enum. The Rust front end holds them in `eval/types.rs`.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The typed use at `p` of the arguments `args` at the item parameters `ps`, in order. `ty`
evaluates the type of a parameter, so the type of a later parameter can name an earlier one. Each
argument settles, is static, and conforms to its parameter type. Then its recursive size charges,
before the next parameter type evaluates, and the converted value binds the parameter name. It
gives each parameter type with its converted value. The caller sets the item scope and the
frame, and it checks the counts. `s` names the static position for the text of a handle type
(`staticHandle`).
-/
def bindParams (ty : Resolve.TypeExpr → M Ty) (p : Pos) (s : String) (ps : List Resolve.Param)
    (args : List Val) : M (List (Ty × Value)) :=
  (ps.zip args).mapM fun (q, v) => do
    let t ← ty q.ty
    staticHandle p s t
    let w ← staticAt p t v
    charge p w.size
    bindLocal q.name.id ⟨some t, false, .static w, true⟩
    return (t, w)

/-!
The arguments `xs` of an instantiation of the item `i` at `p`, from left to right, after their
typed use (section 5.3). `ev` evaluates an expression and `ty` a type expression. Each argument
is static (`S011`) when it evaluates, and a value with the handle flag has the texts of
`staticValue`. Then the typed use nests one level, in the scope of the
module with a new frame (`bindParams`). Each parameter type evaluates there, with each earlier
parameter bound to its converted argument. The argument converts to it, and a literal with `[]`
takes this type. Then the recursive size of the converted argument charges. The caller pays this
work. The result is each parameter type with its converted argument.
-/
def arguments (ev : Resolve.Expr → M (Option Out)) (ty : Resolve.TypeExpr → M Ty) (p : Pos)
    (i : Nat) (xs : List Resolve.Expr) : M (List (Ty × Value)) := do
  let os ← xs.mapM fun x => do
    let o ← need x (← ev x)
    let v ← match o.value with
      | v@(.pending ..) => pure v
      | v => do
        staticValue p "a module argument" v
        pure (.static (← static p v))
    hold o
    return (v, o)
  for (_, o) in os do release o
  let some (.module _ _ ps _ _ _ _) := (← read).items[i]?
    | fail .S010 p "an instance needs a module"
  nested p <| inFrame none <|
      withReader (fun c => { c with item := i, frame := ⟨none, 0⟩ }) do
    bindParams ty p "a module argument" ps (os.map (·.1))

/-!
The use `Instance[M, args]` at `p` of the module item `i` with the arguments `xs` after `M`
(section 5.4). Pass 4 checks the number of arguments, so another number is a defect. The
arguments get the typed uses of an `instance` statement (`arguments`), one level deeper. The
type then checks its depth and charges its size. It makes no instantiation and elaborates no
module.
-/
def instanceTy (ev : Resolve.Expr → M (Option Out)) (ty : Resolve.TypeExpr → M Ty) (p : Pos)
    (i : Nat) (xs : List Resolve.Expr) : M Ty := do
  let some (.module _ x ps _ _ _ _) := (← read).items[i]?
    | fail .S010 p "`Instance` needs a module"
  if ps.length != xs.length then
    fail .S007 p (familyArity "Instance" "Instance[M, args]" (1 + ps.length) (1 + xs.length))
  let tvs ← arguments ev ty p i xs
  let t := Ty.inst i (Package.mark ((← read).package x.pos.file) x.name) (tvs.map (·.2)).toArray
  bounded p t.depth
  charge p t.size
  return t

/-!
The type of the field `f` of the struct type `st` before it exists. `ty` evaluates a type
expression. A field type `Domain` is `S010` at the field type, right after it evaluates
(`notInside`).
-/
def fieldTy (ty : Resolve.TypeExpr → M Ty) (st : Ty) (f : Resolve.StructField) :
    M (String × Ty) := do
  let u ← ty f.ty
  notInside f.ty.pos st [u]
  return (f.name.name, u)

/-! The texts of the checks of a layout record (ADR 0057, section 6.2). -/
def layoutWordText (s t : String) : String :=
  s!"the word type of `{s}` is `{t}`; a layout record has a word type `UInt[W]`"

def layoutDataText (t : String) (k : Nat) : String :=
  s!"a field of a layout record needs a hardware data type, not `{t}`; give the field a type " ++
    s!"of `{k}` bits"

def layoutWidthText (f : String) (n : Nat) (hi lo : Int) (k : Nat) : String :=
  s!"the field `{f}` has `{n}` bits, and its range [{intText hi}:{intText lo}] has `{k}` bits; " ++
    s!"give the field a type of `{k}` bits"

def layoutOutText (hi lo : Int) (f : String) (w : Nat) : String :=
  s!"the range [{intText hi}:{intText lo}] of `{f}` is outside the word `UInt[{w}]`"

def layoutOrderText (f : String) (h e : Int) (g : String) : String :=
  s!"the range of `{f}` starts at the bit {intText h}, not at the bit {intText e} below `{g}`; " ++
    "write the fields from the high bit down"

def layoutGapText (i : Nat) (s : String) : String :=
  s!"the bit {i} of `{s}` has no field; name it in a field, or write `_[{i}]` for a reserved bit"

/-!
Step 2 of the checks of a layout (`layoutOf`) for the bit range `r` of the part `x`, in a word of
`w` bits. The bounds evaluate and are static integers. The range is in order and in the word
(`S013`). It starts at the bit `next`, right below the part `prev` (`S021`). The one bit `[i]`
evaluates `i` once, as both bounds. The result is the two bounds.
-/
def layoutRange (ev : Resolve.Expr → M Val) (w : Nat) (next : Int) (prev x : String)
    (r : Resolve.Range) : M (Int × Int) := do
  let hp := r.hi.pos
  let h ← static hp (← ev r.hi)
  let (lp, lo) ← match r.lo with
    | some e => do pure (e.pos, ← static e.pos (← ev e))
    | none => pure (hp, h)
  let hv ← indexOf hp h
  let lv ← indexOf lp lo
  if hv < lv - 1 then fail .S013 hp (reversedText hv lv)
  if hv = lv - 1 then fail .S013 hp (emptyRangeText hv lv)
  unless hv < (w : Int) do fail .S013 hp (layoutOutText hv lv x w)
  unless 0 ≤ lv do fail .S013 lp (layoutOutText hv lv x w)
  unless hv = next do fail .S021 hp (layoutOrderText x hv next prev)
  return (hv, lv)

/-!
Step 2 of the checks of a layout for the field `f` with the range `[hv:lv]` of `k` bits. Its type
evaluates (`fieldTy`). It is hardware data (`S010`), and it has `k` bits (`S012`), each at the
type.
-/
def layoutField (ty : Resolve.TypeExpr → M Ty) (st : Ty) (f : Resolve.StructField)
    (hv lv : Int) (k : Nat) : M Ty := do
  let (_, u) ← fieldTy ty st f
  unless u.info.data do fail .S010 f.ty.pos (layoutDataText u.text k)
  unless u.info.width = k do
    fail .S012 f.ty.pos (layoutWidthText f.name.name u.info.width hv lv k)
  return u

/-!
The checks of the layout `l` of the struct `s`, in the first use of a specialization (ADR 0057,
section 5.6). `ty` evaluates a type expression, and `ev` a bound. `st` is the struct type before
it exists, for `notInside`. Each check is at the node that fails it, and a check charges nothing:

1. The word type evaluates, and it is `UInt[W]` (`S010` at the word type).
2. Each part in declaration order: the checks of its range (`layoutRange`), then the checks of
   the type of a field (`layoutField`).
3. The last part ends at the bit 0 (`S021` at the word type).

The result is the field types in declaration order, the width `W`, and the spans of the parts.
-/
def layoutOf (ty : Resolve.TypeExpr → M Ty) (ev : Resolve.Expr → M Val) (st : Ty) (s : String)
    (l : Resolve.Layout) : M (List (String × Ty) × Option (Nat × List Span)) := do
  let w ← match ← ty l.word with
    | .uint w => pure w
    | t => fail .S010 l.word.pos (layoutWordText s t.text)
  let mut next : Int := (w : Int) - 1
  let mut prev := s!"UInt[{w}]"
  let mut out : Array (String × Ty) := #[]
  let mut spans : Array Span := #[]
  for q in l.parts do
    let (r, f) := match q with
      | .field r f => (r, some f)
      | .reserved _ r => (r, none)
    let x := (f.map (·.name.name)).getD "_"
    let (hv, lv) ← layoutRange ev w next prev x r
    let k := (hv - lv + 1).toNat
    out ← match f with
      | some f => do pure (out.push (x, ← layoutField ty st f hv lv k))
      | none => pure out
    spans := spans.push ⟨lv.toNat, k, f.isNone⟩
    next := lv - 1
    prev := x
  if 0 ≤ next then fail .S021 l.word.pos (layoutGapText next.toNat s)
  return (out.toList, some (w, spans.toList))

/-!
The use at `p` of the struct item `i` with the name `x` and the values `args` of its arguments
(`spec`). The item has the parameters `ps`, the fields `fs`, the layout `l`, and the prelude flag
`pre`.
`ty` evaluates a type expression, and `ev` a bound of a layout. It gives the type and its fields
(`specialize`). The first use of a plain record evaluates each field type (`fieldTy`). The first
use of a layout record runs the checks of its layout (`layoutOf`). The text names the struct
type `st` before it exists.
-/
def specOf (ty : Resolve.TypeExpr → M Ty) (ev : Resolve.Expr → M Val) (p : Pos) (i : Nat)
    (x : Ident) (ps : List Resolve.Param) (fs : List Resolve.StructField)
    (l : Option Resolve.Layout) (pre : Bool) (args : List Val) :
    M (Ty × Array (String × Ty)) := do
  if ps.length != args.length then
    fail .S007 p (Check.structTypeArity x.name ps.length args.length)
  if (← read).binding.contains i then
    fail .S019 p s!"the parameter types of `{x.name}` depend on `{x.name}`"
  let work := nested p <| inFrame none <|
      withReader (fun c => { c with item := i, frame := ⟨none, 0⟩ }) do
    let keys ← withReader (fun c => { c with binding := i :: c.binding }) <|
      bindParams ty p "a comptime parameter" ps args
    let o : Origin := if pre then .prelude else .user
    let item := (← read).itemText x.pos.file x.name
    let st := Ty.struct 0 item (keys.map (·.2)).toArray Meta.static o
    specialize p item i o (keys.map (·.2)) <| match l with
      | none => do return (← fs.mapM (fieldTy ty st), none)
      | some l => layoutOf ty ev st x.name l
  if pre then atUse p work else work

/-!
The use at `p` of the prelude struct `ReadResponse` at the word type `t`: `ReadResponse[T]`. It
is the first prelude struct item (`Resolve.responseIndex`), and it charges as a struct use.
-/
def responseTy (ty : Resolve.TypeExpr → M Ty) (p : Pos) (t : Ty) : M Ty := do
  let i := Resolve.responseIndex (← read).items.size
  let some (.struct _ x ps fs _ true) := (← read).items[i]?
    | fail .S010 p "the prelude struct `ReadResponse` is missing"
  return (← specOf ty (fun _ => pure (.static .unit)) p i x ps fs none true
    [.static (.type t)]).1

/-!
The first use at `p` of the enum item `i` (sections 5.4 and 5.6). The item has the name `x`, the
`enum` keyword at `ep`, the tag type `tag`, and the variants `vs`. `ty` evaluates a type expression,
and `ev` a tag value. A later use reads the done entry and charges nothing more. A use in progress
is `S019`. The first use nests one level deeper, in the scope of the enum. It charges the size of
the enum type, then runs the checks of section 5.6 in their order:

1. The tag type is `UInt[W]` (`S010`).
2. For each variant: its tag value gets its typed use at `UInt[W]` (`S010`, `S012`). Then the
   tag goes into the tag map with no charge, and a tag of an earlier variant is `S021` at the tag
   value. Then each payload type is hardware data (`S010`). Then the metadata sums of the tuple
   of the payload types charge, after their size-limit check.
3. The payload width `P`, the largest width of these tuples, is at most 65536 (`S012` at the
   `enum` keyword). Then the metadata sums of the enum charge (`Meta.enum`).

The caller runs this in a structural context, so the tag values have its guard (section 9.4).
-/
def enumOf (ty : Resolve.TypeExpr → M Ty) (ev : Resolve.Expr → M Val) (p : Pos) (i : Nat)
    (ep : Pos) (x : String) (tag : Resolve.TypeExpr) (vs : List Resolve.Variant) : M Ty := do
  match (← get).specs.enums[i]? with
  | some (.done t ..) => return t
  | some .inProgress => fail .S019 p s!"the enum `{x}` depends on itself"
  | none => nested p <| inFrame none <|
      withReader (fun c => { c with item := i, frame := ⟨none, 0⟩ }) do
    charge p (Ty.enum i x Meta.static).size
    setEnum i .inProgress
    let w ← match ← ty tag with
      | .uint w => pure w
      | t => fail .S010 tag.pos s!"the tag type of an enum is UInt[W], not {t.text}"
    let mut width := 0
    let mut out : Array (Nat × Array Ty) := #[]
    let mut tags : Std.TreeMap Nat Nat compare := {}
    for v in vs do
      let q := v.tag.pos
      let n ← match ← conform q (.uint w) (← static q (← ev v.tag)) with
        | .uint _ b => pure b.toNat
        | u => fail .S010 q s!"expected UInt[{w}], but the value is {u.text}"
      if let some j := tags[n]? then
        let b := vs[j]!.name.pos
        fail .S021 q (s!"the variant `{v.name.name}` has the tag `{intText n}` of the variant " ++
          s!"at {b.line}:{b.col}; give each variant its own tag value")
      tags := tags.insert n out.size
      let ts ← v.payload.mapM fun e => do
        let t ← ty e
        unless t.info.data do fail .S010 e.pos s!"a payload type is hardware data, not {t.text}"
        return t
      let ms := ts.map Ty.info
      if over (sumBits ms) then fail .S015 p metaLimitText
      sums p ms (Meta.tuple ms)
      width := max width (Meta.tuple ms).width
      out := out.push (n, ts.toArray)
    if 65536 < width then
      fail .S012 ep s!"the payload of `{x}` has {width} bits, above 65536; use smaller payloads"
    let m := Meta.enum w width
    sums p (Meta.enumParts w width) m
    let t := Ty.enum i ((← read).itemText ep.file x) m
    setEnum i (.done t w width out tags)
    return t

end Silicon.Source.Eval
