-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Match

/-!
The selections of a port (section 5.6). They are a port and an entry of a child, and an entry of
an own family. They also include the `@field` step of an expression and of a query. The Rust front
end holds them in `eval/inst/family.rs`.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The port `q` at `p` of the child number `id` with the path `path`: an input gives its handle, and
an output refers to it. An output entry has the field `<k>f` (section 7.2).
-/
def portPart (p : Pos) (id : Nat) (path : Path) (q : Port) : M Out := do
  if q.input then return ⟨.handle (.input id path q), true, none⟩
  -- A child output refers, unless it has no hardware leaf and is a new static value.
  let r ← readRef p (.out path q.name (q.key.toList.map .family)) q.ty
  return ⟨r, !(r matches .static _), none⟩

/-!
The family `{x}` of the text "Family as a value" for the name `name` of a family of a child. A
field `u.f` gives the name. A key of `@field` gives its base `b` as the source writes it, then `.`
and the name (section 6.2). Each part has the limit of a string in a message (section 5.5). Thus
the fix names the full selection `u.req[k]`.
-/
def familyName (b : Option Resolve.Expr) (name : String) : String :=
  match b with
  | none => name
  | some b => s!"{strText (b.source.print Print.postfixLevel)}.{strText name}"

/-!
The scalar port with the symbol `y` and the name `name` at `p` of a child with the interface
`iface` and the instance type `ty`. A family of the child without a key is `S010` "Family as a
value" (section 5.6), with the base `b` of an `@field` in its text (`familyName`). No symbol is
no port: `S010` "No public port".
-/
def portFind (p : Pos) (iface : Iface) (ty : Ty) (y : Option Nat) (name : String)
    (b : Option Resolve.Expr := none) : M Port := do
  match y >>= fun y => iface.ports[((y, none) : PortId)]? with
  | some q => pure q
  | none =>
    if y.any iface.families.contains then fail .S010 p (Elab.familyValueText (familyName b name))
    fail .S010 p (Elab.noPortText ty.text name)

/-!
The port with the symbol `y` and the name `name` at `p` of the child number `id` with the path
`path`, the interface `iface`, and the type `ty` (`portFind`, then `portPart`).
-/
def portOf (p : Pos) (id : Nat) (path : Path) (iface : Iface) (ty : Ty) (y : Option Nat)
    (name : String) : M Out := do
  portPart p id path (← portFind p iface ty y name)

/-!
The part that the field `f` at `p` selects from the base `o`. On an `Instance` handle it is the
child port (`portOf`). Another base gives its data field.
-/
def fieldPart (p : Pos) (o : Out) (f : Ident) : M Out := do
  match o.value with
  | .handle (.inst id path iface ty) =>
    portOf p id path iface ty ((← read).field f.pos) f.name
  | v => do
    -- A data field selection is a data context (section 9.2), so an input handle is S017.
    let w ← if v matches .handle (.res ..) | .handle (.input ..) then baseData p v
      else pure v
    return part o w (← field p f w)

/-!
The key `v` at `p` of a selection of the family `x` with its name at `np` (section 6.2). A
hardware key is `S010` "Family as a value" at the name. A handle is no static value (`S011`).
Then the key gets its typed use (`familyKey`).
-/
def selectionKey (np p : Pos) (x : String) (v : Val) : M Nat := do
  let hardware : Bool := match v with
    | .hw _ => true
    | .agg a => !a.ty?.any (·.info.handles)
    | _ => false
  if hardware then fail .S010 np (Elab.familyValueText x)
  Elab.familyKey p (← static p v)

/-!
The value of the entry `k` of the family `x` with the binder `id`, at the key `p`. The table of
entries holds it by the symbol of its public name. A key that the body did not declare before is
`S013` "Undeclared family key" (section 6.2).
-/
def entryVal (p : Pos) (x : String) (id k : Nat) : M Val := do
  match (← get).inst.work.entries[((← read).binder id, k)]? with
  | some (v, _) => pure v
  | none => fail .S013 p (Elab.undeclaredText x k)

/-!
The selection of the entry `k` of the family `x` with the binder `id`, at the index node `p` and
the key `kp`. An input entry reads as a port name does (`readRef`), and an output entry gives its
handle. The result refers to the port, so it charges no size, and it has no local root.
-/
def entryAt (p kp : Pos) (x : String) (id k : Nat) : M Out := do
  match ← entryVal kp x id k with
  | .agg (.ref b t) => return ⟨← readRef p b t, t.info.leaves != 0, none⟩
  | v => return ⟨v, true, none⟩

/-!
The entry `key` of the family with the symbol `y` and the name `name` of a child with the
interface `iface` and the type `ty`. A key that the child did not declare is `S013` "Child family
key" at the key `kp`.
-/
def childPort (kp : Pos) (iface : Iface) (ty : Ty) (y : Nat) (name : String) (key : Nat) :
    M Port := do
  match iface.ports[((y, some key) : PortId)]? with
  | some port => pure port
  | none => fail .S013 kp (Elab.childKeyText ty.text name key)

/-!
The entry `key` at `p` of the family with the symbol `y` and the name `name` of the child number
`id` with the path `path`, the interface `iface`, and the type `ty` (`childPort`, then
`portPart`).
-/
def childEntry (p kp : Pos) (id : Nat) (path : Path) (iface : Iface) (ty : Ty) (y : Nat)
    (name : String) (key : Nat) : M Out := do
  portPart p id path (← childPort kp iface ty y name key)

/-!
The selection `u.f[k]` at the index node `p` of the family `f` of the child behind the base `o`,
with the field node at `q` (section 6.2). The index node and the field node charged 1, and `u`
evaluated once. The result is `none` when `o` is no `Instance` handle or its interface holds no
family `f`. Else the key evaluates by `ev` in a structural context, gets the checks of a
selection key (`selectionKey`) with `S010` at `q`, and selects the entry of the child
(`childEntry`).
-/
def childSel (ev : Resolve.Expr → M (Option Out)) (p q : Pos) (o : Out) (f : Ident)
    (k : Resolve.Expr) : M (Option Out) := do
  let some y ← Elab.childFamily o.value f | return none
  let .handle (.inst id path iface ty) := o.value | return none
  let v ← guardedBy .key do return (← need k (← ev k)).value
  let key ← selectionKey q k.pos f.name v
  return some (← childEntry p k.pos id path iface ty y f.name key)

/-!
The port that the key of `@field` at `kp` with the base `b` selects (section 9.3, step 8 of the
**`@field` order**). The child has the interface `iface` and the type `ty`. The key has the
symbol `y` and the name `name`. A scalar key selects as `u.name` does (`portFind`). There a
family is "Family as a value", with the base in its text, and no port is "No public port". An
indexed key `name[k]` selects as `u.name[k]` does (`childPort`). There a family without the key
`k` is `S013` "Child family key". A child without the family `name` is "No public port", with
the public name `name[k]`.
-/
def keyPort (kp : Pos) (iface : Iface) (ty : Ty) (b : Resolve.Expr) (y : Option Nat)
    (name : String) : Option Nat → M Port
  | none => portFind kp iface ty y name (some b)
  | some k => do
    if let some y := y then
      if iface.families.contains y then return ← childPort kp iface ty y name k
    fail .S010 kp (Elab.noPortText ty.text (entryText name (some k)))

/-!
Steps 5 to 9 of `@field` at `p` in an expression, with the base `b` of the value `o` and the
static key `key` at `kp` (section 6.2, **`@field` order**). A register, a wire, and an own output
read as the base of an ordinary selection does (`baseData`), and so does a child input
(`S017`). A container of handles reads nothing, so its part keeps its handle. Another base than a
record, an enum, an array, a list, a tuple, or an `Instance` handle is "Base of `@field`" at the
base. Then the key gets its kind checks (`fieldKeyOf`). The selection is the ordinary one: a
field (`fieldKeyBy`), an index (`pick`), or a child port (`keyPort`, `portPart`). The errors of
the look-up and of the range are at the key. The part refers to its base, so it charges no size.
-/
def fieldOut (p : Pos) (b : Resolve.Expr) (kp : Pos) (o : Out) (key : Value) : M Out := do
  let v ← match o.value with
    | v@(.handle (.res ..)) | v@(.handle (.input ..)) | v@(.pending ..) => baseData p v
    | v => pure v
  let some base := v.fieldBase? | fail .S010 b.pos (fieldBaseText v.about)
  match ← fieldKeyOf kp base (fun _ => v.about) key with
  | .field y name => return part o v (← fieldKeyBy p kp y name (strText name) v).2.1
  | .index k => return part o v (← pick p kp v k)
  | .port id path iface ty y name k => portPart p id path (← keyPort kp iface ty b y name k)

/-!
Steps 5 to 9 of an `@field` step at `p` of an operand of the query `g` (section 6.2, **`@TypeOf`
order**). The step is on the part `q`, with the base `b` and the static key `key` at `kp`. It reads
no register and no wire: a part that keeps only its type selects in the type. The base kind and the
key kind check as in an expression (`fieldKeyOf`). Then the step selects as a field, an index, or a
child port of a query (`queryStep`, `keyPort`, `portQuery`).
-/
def queryField (g : QueryOp) (p : Pos) (b : Resolve.Expr) (kp : Pos) (q : Query) (key : Value) :
    M Query := do
  let (base, a) : Option FieldBase × (Unit → String) := match q with
    | .type t => (Ty.fieldBase? t, fun _ => Ty.about t)
    | .value v _ =>
      match v.typeOnly? with
      | some t => (Ty.fieldBase? t, fun _ => Ty.about t)
      | none => (v.fieldBase?, fun _ => v.about)
  let some base := base | fail .S010 b.pos (fieldBaseText (a ()))
  match ← fieldKeyOf kp base a key with
  | .field y name => queryStep g q (.field kp y name (strText name))
  | .index k => queryStep g q (.index p kp k)
  | .port id path iface ty y name k => return portQuery id path (← keyPort kp iface ty b y name k)

end Silicon.Source.Eval
