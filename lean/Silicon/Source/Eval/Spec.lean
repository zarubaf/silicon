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
The use at `p` of the struct item `i` with the name `x`, the parameters `ps`, the fields `fs`,
and the prelude flag `pre`, with the values `args` of its arguments (`spec`). `ty` evaluates a
type expression. It gives the type and its fields (`specialize`). A field type `Domain` is
`S010` at the field type, right after it evaluates (`notInside`). The text names the struct type
`st` before it exists.
-/
def specOf (ty : Resolve.TypeExpr → M Ty) (p : Pos) (i : Nat) (x : Ident)
    (ps : List Resolve.Param) (fs : List Resolve.StructField) (pre : Bool) (args : List Val) :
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
    let item := Package.mark ((← read).package x.pos.file) x.name
    let st := Ty.struct 0 item (keys.map (·.2)).toArray Meta.static o
    specialize p item i o (keys.map (·.2)) <| fs.mapM fun f => do
      let u ← ty f.ty
      notInside f.ty.pos st [u]
      return (f.name.name, u)
  if pre then atUse p work else work

/-!
The use at `p` of the prelude struct `ReadResponse` at the word type `t`: `ReadResponse[T]`. It
is the first prelude struct item (`Resolve.responseIndex`), and it charges as a struct use.
-/
def responseTy (ty : Resolve.TypeExpr → M Ty) (p : Pos) (t : Ty) : M Ty := do
  let i := Resolve.responseIndex (← read).items.size
  let some (.struct _ x ps fs true) := (← read).items[i]?
    | fail .S010 p "the prelude struct `ReadResponse` is missing"
  return (← specOf ty p i x ps fs true [.static (.type t)]).1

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
    let t := Ty.enum i (Package.mark ((← read).package ep.file) x) m
    setEnum i (.done t w width out tags)
    return t

end Silicon.Source.Eval
