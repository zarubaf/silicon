-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Family

/-!
The part that a `:=` target selects (sections 5.2 and 9.4): the keys first, then one walk from
the root. The Rust front end holds it in `eval/target.rs`.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The target that the port `q` of the child number `id` with the path `path` gives, in a `:=`
target that starts at `s` (section 5.2). An input gives its handle. An output is `S017` "Child
output as a `:=` target".
-/
def targetPort (s : Pos) (id : Nat) (path : Path) (q : Port) : M Val := do
  if q.input then return .handle (.input id path q)
  fail .S017 s (Elab.outputText q.text)

/-!
An `@field` step at `q` of a `:=` target that starts at `s` (sections 5.2 and 6.2). The step is
on the part `v`, with the base `b` and the static key `k` at `kp`. The node charged 1, and the
key evaluated, in `targetKeys`. The base is an `Instance` handle or a container of a type with
the handle flag (`targetStep`). The key gets its kind checks (`fieldKeyOf`), and the step selects
as an index (`pickKey`), a field (`fieldKeyBy`), or a child port (`keyPort`, `targetPort`). The
errors of the key are at `kp`.
-/
def fieldTarget (s q : Pos) (v : Val) (b : Resolve.Expr) (kp : Pos) (k : Value) : M Val := do
  let some base := v.fieldBase? | fail .S010 b.pos (fieldBaseText v.about)
  match ← fieldKeyOf kp base (fun _ => v.about) k with
  | .index j => return (← pickKey q kp v j).2
  | .field y name => return (← fieldKeyBy q kp y name (strText name) v).2.1
  | .port id path iface ty y name key => targetPort s id path (← keyPort kp iface ty b y name key)

/-!
A step of a `:=` target after its key evaluated (`targetKeys`). It is an index at `pos` with the
static key `k` at `kp`, a selector `.i` with its literal at `q`, or a field `.f` at `pos`. An
`@field` step at `pos` holds its base `b` and its static key `k` at `kp`. A bit range at `pos`
holds its static bounds (F82).
-/
inductive TargetStep where
  | index (pos kp : Pos) (k : Value)
  | select (pos q : Pos) (i : Nat)
  | field (pos : Pos) (f : Ident)
  | key (pos : Pos) (b : Resolve.Expr) (kp : Pos) (k : Value)
  | range (pos : Pos)

/-!
A `UInt` as the base of a target step. It is a `UInt` value, or a handle of a `UInt` register,
wire, own output, or child input. A bit range or a bit index of it is no target (F82).
-/
def Val.uintBase : Val → Bool
  | .handle (.res _ _ t _) => (t matches .uint _)
  | .handle (.input _ _ q) => (q.ty matches .uint _)
  | v => v.uintWidth?.isSome

/-!
The part that a `:=` target selects so far: a value, or a part of a resource (section 5.2,
case 3). A part keeps its resource, the path of the part, and the type of the part.
-/
inductive Aim where
  | val (v : Val)
  | part (t : Elab.Target)

/-!
The target of the whole resource behind the handle `v`: a register, a wire, an own output, or a
child input. Another value has none.
-/
def Val.resource? : Val → Option Elab.Target
  | .handle (.res r k t path) => some (.own r k t path { ty := t })
  | .handle (.input k path q) => some (.child k path q { ty := q.ty })
  | _ => none

/-!
An own input or an entry of an own input family (section 5.2, case 4). Its value is the read of
the name of an input port of the body. Another value names no such port.
-/
def ownInput (v : Val) : M Bool := do
  let path? := match v with
    | .agg (.ref (.name p) _) => some p
    | .hw (.node _ _ _ (.ref p) []) => some p
    | _ => none
  match path? with
  | some p => return (← get).inst.work.body.ports.any fun d => d.input && d.path == p
  | none => return false

/-!
The step `step` of a `:=` target that starts at `s`, on the part `p` of a resource (section 5.2,
case 3). A field and a selector charge 1, and an index step charged with its index. Then the step
selects in the type of the part, with the checks and the texts of a read of the part
(`tyStepKey`). An `@field` step gives its key the checks of `@field` on the part first
(`fieldKeyOf`). The part adds the number of the selected part and its leaf field. A bit range
fails check 2.
-/
def partStep (s : Pos) (p : Elab.Piece) (step : TargetStep) : M Elab.Piece := do
  let t := p.ty
  let into (f : Nat → Names.Field) (r : Nat × Ty) : Elab.Piece :=
    { keys := r.1 :: p.keys, fields := f r.1 :: p.fields, ty := r.2 }
  let elem := into .elem
  let named (x : String) := into fun _ => .user x
  match step with
  | .index q kp k => return elem (← tyStepKey t (.index q kp k))
  | .range q =>
    rangeKind q (partText t) (some t) (t matches .array .. | .tuple _) false
  | .select q r i =>
    charge q 1
    return elem (← tyStepKey t (.select q r i))
  | .field q f =>
    charge q 1
    return named f.name (← tyStepKey t (.field q ((← read).field f.pos) f.name f.name))
  | .key q b kp k =>
    let some base := Ty.fieldBase? t | fail .S010 b.pos (fieldBaseText (Ty.about t))
    match ← fieldKeyOf kp base (fun _ => Ty.about t) k with
    | .index j => return elem (← tyStepKey t (.index q kp j))
    | .field y name => return named name (← tyStepKey t (.field kp y name (strText name)))
    | .port .. => fail .S017 s Elab.partText

/-! A container of a type with the handle flag. -/
def Val.handles : Val → Bool
  | .agg a => a.ty?.any (·.info.handles)
  | _ => false

/-!
The step `step` of a `:=` target that starts at `s`, on an `Instance` handle or a container of
handles `v` (section 5.2, case 2). A field of an `Instance` handle selects the child port with no
charge (`targetPort`). On a container of a type with the handle flag, a field and a selector
charge 1, and an index step charged with its index. Then the step selects the part with its
checks (`S010` and `S013`). An `@field` step selects in `fieldTarget`. A bit range of a container
fails check 2. Another step on an `Instance` handle is `S017` "Part as a `:=` target" at `s`.
-/
def handleStep (s : Pos) (v : Val) (step : TargetStep) : M Val := do
  let container : M Unit := do unless v.handles do fail .S017 s Elab.partText
  match v, step with
  | v, .key q b kp k => fieldTarget s q v b kp k
  | .handle (.inst k path iface ty), .field q f =>
    match (← read).field f.pos >>= fun y => iface.ports[((y, none) : PortId)]? with
    | some port => targetPort s k path port
    | none => fail .S010 q (Elab.noPortText ty.text f.name)
  | v, .index q kp k => do
    container
    return (← pickKey q kp v k).2
  | v, .range q => do
    container
    rangeKind q v.text v.ty? v.container false
  | v, .select q r i => do
    container
    charge q 1
    return (← selectKey q r i v).2
  | v, .field q f => do
    container
    charge q 1
    return (← fieldKey q f v).2.1

/-!
The step `step` of a `:=` target that starts at `s`, on the base `a` (sections 5.2 and 9.4).
The cases of **Base of a target step** decide in their order:

1. A bit range or a bit index of a `UInt` is `S017` "Bit range as a target" at `s` (F82).
2. An `Instance` handle and a container of handles select in `handleStep`.
3. A register, a wire, or an own output, or a part of one, selects a part (`partStep`). A
   child input is no base of a part yet (#841), so it falls to case 5.
4. An own input, an entry of an own input family, and a memory are `S017` "`:=` target kind"
   at `s`, with the base of the step.
5. Each other base is `S017` "Part as a `:=` target" at `s`.
-/
def targetStep (s : Pos) (a : Aim) (step : TargetStep) : M Aim := do
  let uint := match a with
    | .part t => (t.piece.ty matches .uint _)
    | .val v => v.uintBase
  if (step matches .index .. | .range _) && uint then fail .S017 s bitTargetText
  let v ← match a with
    | .part t => return .part (t.withPiece (← partStep s t.piece step))
    | .val v => pure v
  if let some t@(.own ..) := v.resource? then
    return .part (t.withPiece (← partStep s t.piece step))
  unless v.handles || v matches .handle (.inst ..) do
    if v matches .handle (.mem ..) || (← ownInput v) then fail .S017 s (Elab.kindText v.about)
    fail .S017 s Elab.partText
  return .val (← handleStep s v step)

/-!
The entry of the family `f` of the child behind the `Instance` handle `v`, with the static key
`k` at `kp`, in a `:=` target that starts at `s` (section 5.2). The key gets the type and range
checks of a family selection (`familyKey`). A key that the child did not declare is `S013`
"Child family key" (`childPort`). Then `targetPort` gives the target of the entry.
-/
def childTarget (s : Pos) (v : Val) (f : Ident) (kp : Pos) (k : Value) : M Val := do
  let key ← Elab.familyKey kp k
  let .handle (.inst id path iface ty) := v | fail .S017 s Elab.partText
  let y := ((← read).field f.pos).getD 0
  targetPort s id path (← childPort kp iface ty y f.name key)

/-!
One step of the walk of a `:=` target that starts at `s`, on the base `v` (section 5.2). `fam`
holds a family of the child behind `v` that the step before named. A field that names a family
of a child keeps it for the next step, so the walk does not start again from the root. That step
is an index, and its key selects the entry (`childTarget`). Else it is `S010` "Family as a
value" at `s`. Each other step selects in `targetStep`.
-/
def walkStep (s : Pos) (a : Aim) (fam : Option Ident) (step : TargetStep) :
    M (Aim × Option Ident) := do
  match fam, step, a with
  | some f, .index _ kp k, .val v => return (.val (← childTarget s v f kp k), none)
  | some f, _, _ => fail .S010 s (Elab.familyValueText f.name)
  | none, .field _ f, .val v =>
    if (← Elab.childFamily v f).isSome then return (a, some f)
    else return (← targetStep s a step, none)
  | none, _, _ => return (← targetStep s a step, none)

/-!
The walk of the steps `steps` of a `:=` target that starts at `s`, from the base `v` outward,
with a pending family `fam` of a child (`walkStep`). A family without its key at the end is
`S010` "Family as a value" at `s`.
-/
def targetWalk (s : Pos) (a : Aim) (fam : Option Ident) : List TargetStep → M Aim
  | [] => match fam with
    | some f => fail .S010 s (Elab.familyValueText f.name)
    | none => pure a
  | step :: rest => do
    let (w, fam) ← walkStep s a fam step
    targetWalk s w fam rest

/-!
The index of each step of `sels` of a `:=` target, in source order (section 5.2). An index step
charges 1, then its index evaluates by `ev` in a structural context (section 9.4) and is static
(`S011`). The key of an `@field` step is an index of the target too. So is each bound of a bit
range, `hi` then `lo` (F82). A handle key gives the text
"Handle at a static position" of `S011`. The walk runs the kind checks of the key in
`fieldTarget`, after all keys evaluate (section 6.2). Another step has no index here.
-/
def targetKeys (ev : Resolve.Expr → M (Option Out)) (sels : List Sel) :
    M (List TargetStep) := do
  let mut keys : Array TargetStep := #[]
  for sel in sels do
    match sel with
    | .index q [i] =>
      charge q 1
      let o ← guardedBy .index do need i (← ev i)
      keys := keys.push (.index q i.pos (← static i.pos o.value))
    | .index q _ =>
      charge q 1
      fail .S010 q "an index of a value has one argument"
    | .range q h l =>
      charge q 1
      let o ← guardedBy .index do need h (← ev h)
      let _ ← static h.pos o.value
      let o ← guardedBy .index do need l (← ev l)
      let _ ← static l.pos o.value
      keys := keys.push (.range q)
    | .key q b i =>
      charge q 1
      let o ← guardedBy .index do need i (← ev i)
      staticValue i.pos "a key of `@field`" o.value
      keys := keys.push (.key q b i.pos (← static i.pos o.value))
    | .select q r i => keys := keys.push (.select q r i)
    | .field q f => keys := keys.push (.field q f)
  return keys.toList

/-! The value of the root `root` of a `:=` target. A local gives its value with no charge. -/
def targetRoot (ev : Resolve.Expr → M (Option Out)) (root : Resolve.Expr) : M Val := do
  match root with
  | .name _ _ (.local id) => do
    match (← get).frame[id]? with
    | some sl => pure sl.value
    | none => pure (← need root (← ev root)).value
  | _ => pure (← need root (← ev root)).value

/-!
The part that the `:=` target with the start `s` selects, when its root is the own family `x`
with the binder `id` at `rp` (section 5.2). The first index takes the key checks of a family
selection, not check 1. Then the other indices evaluate (`targetKeys`), and the key selects the
entry, as a local root gives its value. A family root without a first index is `S010` "Family
as a value" at the root, after the indices.
-/
def familyTarget (ev : Resolve.Expr → M (Option Out)) (s rp : Pos) (x : String) (id : Nat) :
    List Sel → M Aim
  | .index q [i] :: rest => do
    charge q 1
    let v ← guardedBy .key do return (← need i (← ev i)).value
    let k ← selectionKey rp i.pos x v
    let keys ← targetKeys ev rest
    targetWalk s (.val (← entryVal i.pos x id k)) none keys
  | sels => do
    let _ ← targetKeys ev sels
    fail .S010 rp (Elab.familyValueText x)

/-!
The part that the `:=` target `e` selects. A root that is not a local evaluates first. Then
the indices evaluate (`targetKeys`), and a local root gives its value after them. One walk then
runs the steps from the root outward (`targetWalk`). Another root has no slot, and its value
names it in the text of `S017`. The target is an identity, so it opens no window and charges
no held root.
-/
def targetPart (ev : Resolve.Expr → M (Option Out)) (e : Resolve.Expr) : M Aim := do
  let (root, sels) := (chain e).getD (e, [])
  if let .name rp x (.family id _) := root then return ← familyTarget ev e.pos rp x id sels
  let early ← match root with
    | .name _ _ (.local _) => pure none
    | _ => do pure (some (← targetRoot ev root))
  let keys ← targetKeys ev sels
  let v ← match early with
    | some v => pure v
    | none => targetRoot ev root
  targetWalk e.pos (.val v) none keys

/-!
The target of a `:=` binding: a register, a wire, an own output, or a child input, or a part of
one. A handle alias and the steps of `targetPart` can select it. Each other part is `S017` at
the start of the target. `S018` counts the leaves of the part by its resource.
-/
def target (ev : Resolve.Expr → M (Option Out)) (e : Resolve.Expr) : M Elab.Target := do
  match ← targetPart ev e with
  | .part t => return t
  | .val v =>
    match v.resource? with
    | some t => return t
    | none => fail .S017 e.pos (Elab.kindText v.about)

end Silicon.Source.Eval
