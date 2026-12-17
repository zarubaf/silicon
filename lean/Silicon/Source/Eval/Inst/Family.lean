-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Inst.Public

/-!
The declaration of a family entry, the checks of a family key, and the texts of the port families
(section 5.6). The Rust front end holds them in `eval/inst/family.rs`.
-/
namespace Silicon.Source.Elab

open Resolve Names Eval

/-! The `S010` text "Family as a value" of section 6.2, for the family `x`. -/
def familyValueText (x : String) : String :=
  s!"`{x}` is a port family, not a value; select one port with `{x}[k]`"

/-! The `S010` text "Family key type" of section 6.2, for the key `a`. -/
def keyTypeText (a : String) : String :=
  s!"a family key is a static `Nat`, not {a}; compute the key from static integers, for " ++
    "example a loop value"

/-! The `S013` text "Undeclared family key" of section 6.2, for the key `k` of the family `x`. -/
def undeclaredText (x : String) (k : Nat) : String :=
  s!"the port family `{x}` has no key {k} here; declare `{x}[{k}]` before this use"

/-!
The `S013` text "Child family key" of section 6.2, for the key `k` of the family `x` of a child
of the instance type `m`.
-/
def childKeyText (m x : String) (k : Nat) : String :=
  let x := strText x
  s!"the child `{m}` has no entry `{x}[{k}]`; select a key that `{m}` declares"

/-!
The `S010` text "No public port" of section 6.2, for the key `k` of a child of the instance type
`m`. The key has the limit of a string in a message (section 5.5).
-/
def noPortText (m k : String) : String :=
  let k := strText k
  s!"`{m}` has no public port `{k}`; select a port that `{m}` declares"

/-!
The `S010` text "Port in a place" of section 6.2, for the port with the public name `k` of the
child of the type `m`. The name has the limit of a string. The fix follows the direction: an
input takes a `:=` target, and the child drives an output, so the fix reads it as a value.
-/
def portPlaceText (m k : String) (input : Bool) : String :=
  let k := strText k
  let fix :=
    if input then s!"bind the input with a `:=` target, for example `u.{k} := e`"
    else s!"the child drives the output, so read it as a value, for example `x = u.{k}`"
  s!"a place cannot select the port `{k}` of `{m}`; {fix}"

/-!
The typed use of the static family key `v` at `Nat`, at the key `p` (section 5.6). A key below 0
or of 2^32 or more is `S012` "Family key range", and a key of another type is `S010` "Family key
type". A static `UInt` is such a type. The key fits 32 bits, so each later compare and name of it
takes constant work.
-/
def familyKey (p : Pos) : Value → Eval.M Nat
  | .int i =>
    if 0 ≤ i && i < 2 ^ 32 then pure i.toNat
    else fail .S012 p (keyRangeText i)
  | v => fail .S010 p (keyTypeText (Val.static v).about)

/-!
The `S019` text "Family key twice" of section 6.2, for the key `k` of the family `x` with the
earlier declaration at `b`.
-/
def keyTwiceText (x : String) (k : Nat) (b : Pos) : String :=
  let x := strText x
  s!"the port `{x}[{k}]` is declared here and at {atText b}; declare each key of `{x}` once"

/-!
The entry `k` of the family `x` with the symbol `y`, of the type `t`, declared at `p` (section
6.2, steps 7 and 8 of the entry order). The table of public names of the owner holds the name.
A scalar port there is "Scalar port and port family". A family of the other direction is
"Public family with two directions". A key that the family has already is "Family key twice". A
new
family enters the table. The entry is one whole port with the core name `<x>$<k>f`. It goes into
the table of entries (`Work.entries`) by its public identity, not into a frame slot. The field
`<k>f` keeps its name apart from each other name (section 7.2), so it takes no version. An
output with an `as` key has its `binder` for its `S018` text. The result is the value of the
entry.
-/
def entry (p : Pos) (input : Bool) (x : String) (y k : Nat) (t : Ty) (binder : Option String) :
    Eval.M Val := do
  match ← publicOf y with
  | some (.scalar, b, _) => fail .S019 p (scalarFamilyText x b)
  | some (.family i, b, _) => if i != input then fail .S019 p (directionsText x b)
  | none => publish y (.family input) p
  if let some (_, q) := (← get).inst.work.entries[(y, k)]? then
    fail .S019 p (keyTwiceText x k q)
  modifyBody fun d => { d with ports := d.ports.push ⟨x, y, some k, input, t, p⟩ }
  let path : Path := ⟨x, [.family k]⟩
  -- An input entry refers to its name as a scalar input does (`port`).
  let v ← if !input then resource .output path t p x (some k) binder
    else if t.info.leaves = 0 then pure (.agg (.ref (.name path) t))
    else normalize p (.ref (.name path) t)
  modify fun s => { s with inst.work.entries := s.inst.work.entries.insert (y, k) (v, p) }
  return v

/-!
The symbol of the family of the child that the field `f` of the base `v` names, when `v` is an
`Instance` handle (section 5.6). The interface of the child holds its families.
-/
def childFamily (v : Val) (f : Ident) : Eval.M (Option Nat) := do
  let .handle (.inst _ _ iface _) := v | return none
  match (← read).field f.pos with
  | some y => return if iface.families.contains y then some y else none
  | none => return none

end Silicon.Source.Elab
