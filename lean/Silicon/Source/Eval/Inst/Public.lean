-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Inst.Bind

/-!
The table of the public names of the owner, a scalar port, and the key of a port (section 5.6).
The Rust front end holds them in `eval/inst/public.rs`.
-/
namespace Silicon.Source.Elab

open Resolve Names Eval

/-!
Inserts the public name with the symbol `y` and the form `f` into the table of public names of
the owner (section 5.6). The table keeps its position `p` and the current call frame.
-/
def publish (y : Nat) (f : Public) (p : Pos) : Eval.M Unit := do
  let n := (← read).call
  modify fun s => { s with inst.work.publics := s.inst.work.publics.insert y (f, p, n) }

/-!
The public name with the symbol `y` in the table of public names of the owner (section 5.6). It
has its form, its first position, and the call frame of that declaration. The table holds each
family of the module body from the start, at its first indexed declaration, in the frame 0.
These families are in the static `Syms.families`. Thus the look-up reads `publics` and then
them, with no copy for each instantiation. Each is one map operation.
-/
def publicOf (y : Nat) : Eval.M (Option (Public × Pos × Nat)) := do
  let w := (← get).inst.work
  if let some e := w.publics[y]? then return some e
  let fams := (← read).syms.families[w.owner]?
  return (fams.bind (·[y]?)).map fun (i, p) => (.family i, p, 0)

/-!
Reserves the core name with the symbol `y` in the root frame, as the bindings of the name count
it. The result is `true` when a declaration took the name before.
-/
def reserve (y : Nat) : Eval.M Bool := do
  let s ← get
  let key := (0, Tag.sym y)
  let v := s.naming.versions.getD key 0
  set { s with naming.versions := s.naming.versions.insert key (v + 1) }
  return v != 0

/-! The position `b` of an earlier declaration in a message. -/
def atText (b : Pos) : String := s!"{b.line}:{b.col}"

/-! The `S019` text "Public name twice" of section 6.2, for the public name `x`. -/
def publicTwiceText (x : String) (b : Pos) : String :=
  s!"the port name `{strText x}` is declared here and at {atText b}; give one of them another " ++
    "key with `as`, for example from a parameter"

/-!
The `S019` text "Public name twice in a helper" of section 6.2, for the public name `x` and the
function `h`.
-/
def publicAgainText (h x : String) : String :=
  s!"`{h}` declares the port `{strText x}` again in a second call; give each call its own port " ++
    "name, for example from a parameter in the `as` key"

/-! The `S019` text "Scalar port and port family" of section 6.2, for the public name `x`. -/
def scalarFamilyText (x : String) (b : Pos) : String :=
  s!"`{strText x}` names a scalar port and a port family, here and at {atText b}; give one of " ++
    "them another key with `as`"

/-! The `S019` text "Public family with two directions" of section 6.2, for the family `x`. -/
def directionsText (x : String) (b : Pos) : String :=
  s!"the port family `{strText x}` has an input entry and an output entry, here and at " ++
    s!"{atText b}; give the entries of one direction another key with `as`"

/-! The `S019` text "Port name taken" of section 6.2, for the public name `x`. -/
def takenText (x : String) : String :=
  s!"the port name `{strText x}` is already the core name of a hardware `let`, a resource, or " ++
    "an instance of this module; rename that declaration or the port"

/-!
The `S024` text "Declaration without a domain" of section 6.2. The module `m` has `n` domains, and
the declaration of the kind `k` with the name `x` has no annotation.
-/
def noDomainText (m : String) (n : Nat) (k x : String) : String :=
  s!"the module `{m}` has {n} domains and no default, so the {k} `{x}` needs a domain; add " ++
    "`in d` with a domain `d` of the `domains` clause"

/-! The `S024` text "Not a domain" of section 6.2, for the place `s` and the value `a`. -/
def notDomainText (s a : String) : String :=
  s!"{s} takes a domain, not {a}; name a domain of the `domains` clause, or a local that holds one"

/-!
The declared domain of a declaration without an annotation (section 5.6). With one domain, it is
the index 0. With no domain, it is none. With two or more domains, a port, a register, and a
memory need an annotation, so they are `S024` at `p`. A wire is none.
-/
def defaultDomain (p : Pos) (need : Bool) (k x : String) : Eval.M (Option Nat) := do
  let w := (← get).inst.work
  let n := w.body.domains.length
  if n == 1 then return some 0
  if need && n ≥ 2 then fail .S024 p (noDomainText ((← read).itemName w.owner) n k x)
  return none

/-! The kind of a port in a message: `input` or `output`. -/
def portKind (input : Bool) : String := if input then "input" else "output"

/-!
The `S024` text "Missing domain map entry" of section 6.2: the formal `f` of the child module `c`
gets no domain of the parent.
-/
def missingMapText (f c : String) : String :=
  s!"the domain `{f}` of `{c}` gets no domain of this module; add `{f} = d` to `with \{ ... }`, " ++
    "with a domain `d` of this module"

/-!
The first formal of `ds` of a child without a domain of the parent, for an `instance` without a
`with` clause (section 5.6). `parent` is the domain table of the parent. Only a child with one
formal in a parent with one domain gets its domain: the default domain of the parent.
-/
def unmapped (parent : List String) : List Binder → Option Binder
  | [] => none
  | [d] => if parent.length == 1 then none else some d
  | d :: _ => some d

/-! The `S024` text "Unknown domain of the child" of section 6.2: `c` has no formal `f`. -/
def unknownChildDomainText (c f : String) : String :=
  s!"the module `{c}` has no domain `{f}`; map only the domains of the `domains` clause of `{c}`"

/-! The `S024` text "Domain mapped twice" of section 6.2, for the formal `f` of the child `c`. -/
def mappedTwiceText (f c : String) : String :=
  s!"the map gives the domain `{f}` of `{c}` twice; give each domain of `{c}` one entry"

/-!
The checks of the formal `f` of an entry of a domain map of the child `c` (section 6.2, domain map
order). `f` is a formal of the child (`formals`), else "Unknown domain of the child". Then it is
new in the map (`got`), else "Domain mapped twice". Both are at `f`.
-/
def mapFormal (c : String) (formals : Std.HashMap String Unit) (got : Std.HashMap String Nat)
    (f : Ident) : Eval.M Unit := do
  unless formals.contains f.name do fail .S024 f.pos (unknownChildDomainText c f.name)
  if got.contains f.name then fail .S024 f.pos (mappedTwiceText f.name c)

/-!
The parent domain of each formal of `ds`, in clause order, from the entries `got` of a written
map of the child `c` at `p`. The first formal without an entry is "Missing domain map entry".
-/
def mapComplete (p : Pos) (c : String) (ds : List Binder) (got : Std.HashMap String Nat) :
    Eval.M (List Nat) :=
  ds.mapM fun d => match got[d.name.name]? with
    | some j => pure j
    | none => fail .S024 p (missingMapText d.name.name c)

/-! The place `{s}` of "Not a domain" for the name of an annotation. -/
def inPlace : String := "`in`"

/-! The index of the domain value `v` of the annotation at `p`, else `S024` "Not a domain". -/
def annotated (p : Pos) : Val → Eval.M Nat
  | .handle (.domain j _) => pure j
  | v => fail .S024 p (notDomainText inPlace v.about)

/-! The place `{s}` of "Not a domain" for the right side of the map entry of the formal `f`. -/
def mapPlace (f : String) : String := s!"the map entry of `{f}`"

/-!
The index of the domain value `v` of the right side at `p` of the map entry of the formal `f`,
else `S024` "Not a domain".
-/
def mapped (f : String) (p : Pos) : Val → Eval.M Nat
  | .handle (.domain j _) => pure j
  | v => fail .S024 p (notDomainText (mapPlace f) v.about)

/-!
The value of the port `x` at `p` with the core path `path` and the type `t` (section 5.6). An
output is a resource that needs one binding, with the key `key` of a family entry and its `binder`
for its `S018` text. An input refers to its name: a scalar is hardware, and an aggregate a lazy
reference. An empty input stays a reference too, so only a read of it pays its zero
(`Eval.name`).
-/
def portValue (p : Pos) (input : Bool) (x : String) (path : Path) (t : Ty) (key : Option Nat)
    (binder : Option String) : Eval.M Val :=
  if !input then resource .output path t p x key binder
  else if t.info.leaves = 0 then pure (.agg (.ref (.name path) t))
  else normalize p (.ref (.name path) t)

/-!
The port at `p` with the public name `x` of the symbol `y` (section 6.2, steps 9 to 11 of the port
order). After step 10, `dom` gives its declared domain (section 5.6, annotation order). The table of
public names of the owner holds no other port of the name. A scalar port there is "Public name
twice". When one statement of a function runs again in another call, it is "Public name twice in a
helper" (`again`). A family there is "Scalar port and port family". Then the name takes its core
name in the root frame. An earlier binding of the module body with the name gives "Port name taken".
The port has no call frame (section 7.3). An output with an `as` key has its `binder` for its `S018`
text.
-/
def port (p : Pos) (input : Bool) (x : String) (y : Nat) (t : Ty) (binder : Option String)
    (dom : Eval.M (Option Nat)) : Eval.M Val := do
  match ← publicOf y with
  | some (.scalar, b, n) =>
    match ← again p (b, n) with
    | some h => fail .S019 p (publicAgainText ((← read).itemName h) x)
    | none => fail .S019 p (publicTwiceText x b)
  | some (.family _, b, _) => fail .S019 p (scalarFamilyText x b)
  | none => publish y .scalar p
  if ← reserve y then fail .S019 p (takenText x)
  let j ← dom
  modifyBody fun d => { d with ports := d.ports.push ⟨x, y, none, input, t, p, j⟩ }
  portValue p input x ⟨x, []⟩ t none binder

/-! The `S010` text "Port key type" of section 6.2, for the key `a`. -/
def portKeyText (a : String) : String :=
  s!"an `as` key is a static `String` or `PortKey`, not {a}; write the public name as a " ++
    "string, for example `as \"req_0\"`"

/-! The `S022` text "Scalar key index" of section 6.2, for the index `k`. -/
def scalarIndexText (k : Int) : String :=
  s!"a scalar `PortKey` has the index 0, but it has {intText k}; set `indexed` to `true`, or " ++
    "the index to 0"

/-! The `S012` text "Family key range" of section 6.2, for the key `i`. -/
def keyRangeText (i : Int) : String :=
  s!"a family key is 0 to 4294967295, not {intText i}; use a key in this range"

/-!
The public name and the family key of the static key `v` of a port, if `v` has the kind of a
port key (section 6.2). A `String` is a scalar name. A record of the prelude struct `PortKey` is
a scalar name with the index 0, or an entry with an index below 2^32. Its fields are read by
their position. A user struct named `PortKey` is another type, so it has no such kind. The index
check reads the bit length, so it takes constant work, and the index renders only in an error.
-/
def portKey? : Value → Option (Except Fault (String × Option Nat))
  | .str x => some (.ok (x, none))
  | .record (.struct _ "PortKey" _ _ .prelude) #[.str x, .bool false, .int k] =>
    some (if k == 0 then .ok (x, none) else .error (.S022, scalarIndexText k))
  | .record (.struct _ "PortKey" _ _ .prelude) #[.str x, .bool true, .int k] =>
    some (if k < 2 ^ 32 then .ok (x, some k.toNat) else .error (.S012, keyRangeText k))
  | _ => none

/-!
The public name and the family key of the static `as` key (section 6.2, steps 6 and 7 of the
port order), by `portKey?`. Another value is `S010` "Port key type".
-/
def portKey (v : Value) : Except Fault (String × Option Nat) :=
  (portKey? v).getD (.error (.S010, portKeyText (Val.static v).about))

end Silicon.Source.Elab
