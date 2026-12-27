-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Inst.Family

/-!
This module holds the parts of the instantiations and of the checks for each instantiation
that need no evaluation. Sections 5.3, 6.1, and 6.2 of the front-end spec define them.
`Eval.hwStmt` runs a module statement and `Eval.instantiate` an instantiation, in the mutual
block of `Eval`, because an expression evaluates in a module statement. `Elab.elaborate` runs the
top selection and each instantiation that it reaches, in the evaluation order that section 5.2
gives. Each instantiation gives a hardware description: its ports, registers, wires, named
bindings, child instances, and `:=` bindings.
`Source.Flatten` lowers the descriptions to core IR.
`Eval.Inst.Bind` holds the bindings, `Eval.Inst.Public` the public names, and
`Eval.Inst.Family` the port families. `Eval.hwCheck` holds the two checks of a hardware
statement, as `eval/inst/stmt.rs` does in the Rust front end.

The table of instantiations is normative. An `instance` statement works in these steps:

1. It evaluates the arguments from left to right. Each argument is static (`S011`).
2. The typed use of the arguments nests one level (`S015`), in the scope of the module with a
   new frame (`Eval.arguments`). Each parameter type evaluates in order, with each earlier
   parameter bound to its converted argument. An error in it is at its own node. A literal with `[]`
   takes this type. The argument converts to it: `S010` or `S012` at the statement. Then the
   recursive size of the converted argument charges, before the next parameter type, also for a
   done instantiation.
3. A clocked child in a combinational module is `S017` at the statement.
4. The serialization charges the square of the size of each integer, and its length in bytes.
   An instantiation in progress is `S019` at the statement. A done one gives its interface.
5. A new one nests one level deeper (`S015`). Its emitted name charges its length in bytes,
   and it must be new (`S019`). Then it goes in progress, runs its body, checks its bindings,
   and is done.

A new instantiation sets the emitted name of its records and starts with no call frames. A done
instantiation does not run its body again, so its records come out once (decision F15).

The `InstantiationId` holds the converted arguments. Thus `C(1)` and `C(UInt[8](1))` give one
instantiation when the parameter of `C` has the type `UInt[8]`. The parameters of a new
instantiation bind to the converted arguments with their types. The types do not evaluate again,
and the child charges nothing for them.

These rules settle the open points of slice 1:

- `Eval.stmt` charges each statement. A module statement then runs in `Eval.hwStmt`. A `let`,
  an assignment, and an expression statement run as in a function body.
- A port has a public name: its binder, or the name of its `as` key (section 5.6). The table of
  public names of the owner holds each one (`publicOf`). A second port with one public name is
  thus `S019`. A scalar port then takes its public name as its core name in the root frame. A
  port after a binding of the module body with that name is thus `S019` too.
- A port, a register, and a wire have a hardware data type (`S010`), also an aggregate type and
  an empty type. Each still needs its binding (`S018`). An empty one lowers to no core node.
- An empty input charges nothing at its declaration. Each read of it charges the zero size of
  its type, then gives its zero (section 5.4).
- A module parameter can be a type, a record, or a function. Such an argument gives the digest
  form of the emitted name (section 7.1). A function serializes as its item, so a struct
  argument and the key of a struct specialization hold the item too. The typed use at the
  parameter needs the exact function type (`S010` at the statement).
- A function type is not hardware data, also inside an aggregate and in `[fn () -> Bool; 0]`.
  A port, a register, and a wire of such a type are thus `S010` at the statement (`dataType`).
- A function value never reaches the lowering. It is always static. A register value and a `:=`
  value conform to the hardware data type of their resource first. A function there is thus
  `S010`.
- A register in a combinational module is `S017` at the statement, before its type. Its text
  and the texts of a memory and a clocked child there name the fix (section 6.2).
- A `mem` statement checks in the order of section 6.2, each error at the statement: a
  combinational module (`S017`), the word type (`memWord`), then the depth (`memDepth`). It
  makes no `[T; N]` type. Its name binds a memory handle, which is never data (`S010`). The
  memory goes into the names of the instantiation (`Naming.mems`), where `Eval.portCall` records
  its requests. A memory without a `read_port` or a `write_port` call is `S018` at its
  statement. A second call of one kind is `S018` at that call.
- A `:=` target is a register, a wire, an own output, or a child input, also through a handle alias.
  From ADR 0052 on, a part of one of the first three is a target too. As in a place, its indices
  evaluate first, then one walk from the root selects (section 5.2). The static type of each base
  decides. A field of an `Instance` handle selects a child input with no charge. A step on a
  container of a type with the handle flag selects. A step on an own resource or on a part of one
  selects too. Each other step is `S017` at the start of the target. So is a selected part of
  another kind. The target is an identity, so it has no window.
- The value of `:=` is a typed use. It copies a reference, as a `let` with a type does. A read
  of an aggregate handle charges the handle, then the zero size of its type (`typedUse`).
- A `:=` binding holds its value as an aggregate part. A static scalar becomes a hardware
  constant. An aggregate or an empty value stays one part, so the lowering makes its leaf
  statements and charges each one before it makes it.
- `S018` errors wait for the end of the body. The first binding of a resource that overlaps an
  earlier one gives one. A resource without a binding of each leaf gives one at its declaration. A
  child input without a binding gives one at the `instance` statement. The error with the lowest
  position wins. On a tie, the first recorded one wins (section 6.2).
- `S016` comes from the guards of `Eval` (section 9.4). The word type and the depth of a `mem`
  statement are structural contexts. A helper declares and binds in the instantiation of its
  caller (section 9.5), so its handles stay in that owner.
- The owner guard of section 9.5 has no check in slice 1. Module arguments are static
  (`S011`), and ports carry data, so a handle cannot reach another owner.
- The units of an instantiation are its charges from the start of its body to the end of its
  binding check. The units of its new children are not part of them. The charges of an
  `instance` statement, with the typed use of its arguments, belong to the parent. The
  arguments of the top selection and their typed use belong to no instantiation.

Each table grows only with charged work: a new instantiation charges its body, and each
declaration, binding, and child charges its statement.
-/
namespace Silicon.Source.Elab

open Resolve Names Eval

/-!
A port, a register, and a wire have a hardware data type (section 5.1). The metadata gives it,
so a type with a function type at any depth is `S010` with no walk. The type can be empty. A
handle type names its data type (`notHandle`).
-/
def dataType (p : Pos) (t : Ty) : Eval.M Ty := do
  notHandle p t
  if t.info.data then pure t
  else fail .S010 p (s!"a port, a register, and a wire need a hardware data type, not " ++
    s!"`{t.text}`; use a fixed-width type, for example `UInt[8]`")

/-!
The port at `p` with the binder `b`, the type `t`, and the static `as` key `v` at `kp` (section
6.2, steps 6 to 11 of the port order). The key gives the public name and the key of an entry
(`portKey`). The name charges its size, 1 plus its characters (section 5.4). This charge comes
before the scan of the name rule and the look-up of the symbol. A name that is not an identifier
is `S022` "Name rule", and a keyword is `S022` "Keyword name" (`nameRule`). Then the port
exists by its public name, as a scalar port (`port`) or a family entry (`entry`). The binder
refers to it. The port keeps the name with no copy. `dom` gives the declared domain of the
public name (section 5.6, annotation order).
-/
def keyed (p : Pos) (input : Bool) (b : Binder) (t : Ty) (kp : Pos) (v : Value)
    (dom : String → Option Nat → Eval.M (Option Nat)) : Eval.M Unit := do
  let (x, key) ← lift kp (portKey v)
  charge kp (1 + x.length)
  nameRule kp x "port"
  let y ← symbolOf x
  let binder := some b.name.name
  let w ← match key with
    | none => port p input x y t binder (dom x none)
    | some k => entry p input x y k t binder (dom x (some k))
  bindLocal b.id ⟨some t, false, w, true⟩

/-!
The interface of a done instantiation with the port families `fams` of its module and the table
of public names `pub` of its body (section 5.6). It holds the entries that the body declared at
run time, and each family of `fams` or of `pub`. Its schema sorts the ports once, in the order of
the port layout (`layoutOrder`).
-/
def iface (name : Name) (b : Body) (fams : Std.HashMap Nat (Bool × Pos))
    (pub : Std.HashMap Nat (Public × Pos × Nat)) : Iface :=
  let ps := b.ports.zipIdx.map fun (q, j) =>
    (q, (⟨q.name, q.sym, q.key, q.input, q.ty, q.pos, j, q.domain⟩ : Port))
  let (ins, outs) := layoutOrder ps (·.1)
  ⟨name, ps.foldl (fun m (_, q) => m.insert q.id q) {}, ((ins ++ outs).map (·.2)).toArray,
   (b.ports.filter (·.input)).size, b.domains,
   pub.fold (init := fams) (fun m y (f, p, _) => match f with
     | .family i => m.insert y (i, p)
     | .scalar => m), none⟩

/-! The `S010` text "Extern port type" and the `S022` text "Keyword port of an extern". -/
def externTypeText (x t : String) : String :=
  s!"the port `{x}` of an extern module has the type `{t}`; give it the type `Bool`, " ++
    "`UInt[N]`, or `SInt[N]` in this slice"

def keywordPortText (x : String) : String :=
  s!"the port `{x}` of an extern module is a core keyword, so its core name changes; choose a " ++
    "port name that is not a core keyword"

/-!
The checks of a port `x` of an extern body with the type `t` at `tp` (section 5.6). In statement
order, they are a scalar type (`S010`), then a name that is no core keyword (`S022`).
-/
def externPort (tp : Pos) (x : Ident) (t : Ty) : Eval.M Unit := do
  unless t matches .bool | .uint _ | .sint _ do fail .S010 tp (externTypeText x.name t.text)
  if Core.keywords.contains x.name then fail .S022 x.pos (keywordPortText x.name)

/-! The `S023` texts of an extern entry in pass 5 (section 6.2). -/
def depsPortText (k u m : String) : String :=
  s!"the extern `\"{k}\"` lists `{u}` in its dependencies, but `{m}` has no such port; fix the " ++
    "map entry, or declare the port"

def inputAsOutputText (k u m : String) : String :=
  s!"the extern `\"{k}\"` lists the input `{u}` of `{m}` as an output in its dependencies; list " ++
    "each output once, with its inputs after it"

def outputAsInputText (k u m : String) : String :=
  s!"the extern `\"{k}\"` lists the output `{u}` of `{m}` as an input in its dependencies; list " ++
    "only inputs in the inner list of an output"

def outputTwiceText (k u : String) : String :=
  s!"the extern `\"{k}\"` lists the output `{u}` twice in its dependencies; give each output " ++
    "one list"

def inputTwiceText (k u : String) : String :=
  s!"the extern `\"{k}\"` lists the input `{u}` twice for one output; list each input once"

def noClockText (m d k : String) : String :=
  s!"the extern module `{m}` has the domain `{d}`, but the entry of `\"{k}\"` has no clock " ++
    "port; add `(clock NAME)` to the entry"

def clockNoDomainText (m k : String) : String :=
  s!"the extern module `{m}` has no domain, but the entry of `\"{k}\"` names a clock or a reset " ++
    "port; empty `(clock)` and `(reset)`, or give the extern a domain"

/-! The `S023` text "Extern domains" of section 6.2, for the `n` domains of the extern `m`. -/
def externDomainsText (m : String) (n : Nat) (k : String) : String :=
  s!"the extern module `{m}` has {n} domains, but the entry of `\"{k}\"` does not give them " ++
    "in the order of its clause; give one `(domain NAME ...)` field for each of two or more " ++
    "domains, else `(clock ...)` and `(reset ...)`"

/-! The `S023` texts of a `crossing` field (slice 6b, section 6.2). -/
def crossingDomainsText (u k d e m : String) : String :=
  s!"the crossing of `{u}` in `\"{k}\"` goes from `{d}` to `{e}`, but `{m}` has no two such " ++
    s!"different domains; name two different domains of the clause of `{m}`"

def crossingInputText (k u m e : String) : String :=
  s!"the crossing of `\"{k}\"` names `{u}`, but `{m}` has no input `{u}` in the domain `{e}`; " ++
    s!"name an input that `{m}` declares with `in {e}`"

def crossingTwiceText (k u : String) : String :=
  s!"the entry of `\"{k}\"` has two crossings of the input `{u}`; keep one crossing for each " ++
    "input"

/-! The `S024` texts of the paths of an extern (slice 6b, section 6.2). -/
def crossingPathText (m u q k : String) : String :=
  s!"the extern module `{m}` lists the crossing input `{u}` in the dependencies of the output " ++
    s!"`{q}`; a crossing input feeds only state, so remove `{u}` from the dependencies of `{q}` " ++
    s!"in `\"{k}\"`"

def pathAcrossText (m u d q e k : String) : String :=
  s!"the extern module `{m}` lists the input `{u}` of the domain `{d}` in the dependencies of " ++
    s!"the output `{q}` of the domain `{e}`; remove the input from the dependencies of `{q}` in " ++
    s!"`\"{k}\"`, or give both ports one domain"

/-! The `S019` texts of an extern (section 6.2). -/
def externalTakenText (n k x : String) (b : Pos) : String :=
  s!"the external name `{n}` of `\"{k}\"` is also the emitted name of `{x}` at {atText b}; give " ++
    "the extern another name in the map, or rename the module"

def moduleOfExternText (n x k : String) (b : Pos) : String :=
  s!"the emitted name `{n}` of `{x}` is also the external name of `\"{k}\"` at {atText b}; " ++
    "rename the module, or give the extern another name in the map"

def portTakenText (r n k m : String) : String :=
  s!"the {r} name `{n}` in the entry of `\"{k}\"` is also a port of `{m}`; rename the port, or " ++
    "change the name in the map"

def twoIfacesText (k : String) (b : Pos) : String :=
  s!"the extern `\"{k}\"` has other ports here than at {atText b}; declare one interface for " ++
    "each key"

/-! The ports of the extern body `b` by their public names, `true` for an input. -/
def externDirs (b : Body) : Std.TreeMap String Bool compare :=
  b.ports.foldl (fun t q => t.insert q.name q.input) {}

/-!
The `deps` field of the extern entry `x` of the extern module `m` with the ports `dirs`, in the
order of the entry (section 5.6, step 3). Each output name comes before its inner list. Each
name charges 1 at the `instance` statement `pos`.
-/
def externDeps (pos : Pos) (m : String) (x : Package.Extern)
    (dirs : Std.TreeMap String Bool compare) : Eval.M Unit := do
  let mut outs : Std.TreeMap String Unit compare := {}
  for d in x.deps do
    charge pos 1
    match dirs.get? d.output with
    | none => fail .S023 pos (depsPortText x.key d.output m)
    | some true => fail .S023 pos (inputAsOutputText x.key d.output m)
    | some false => pure ()
    if outs.contains d.output then fail .S023 pos (outputTwiceText x.key d.output)
    outs := outs.insert d.output ()
    let mut ins : Std.TreeMap String Unit compare := {}
    for (u, _) in d.inputs do
      charge pos 1
      match dirs.get? u with
      | none => fail .S023 pos (depsPortText x.key u m)
      | some false => fail .S023 pos (outputAsInputText x.key u m)
      | some true => pure ()
      if ins.contains u then fail .S023 pos (inputTwiceText x.key u)
      ins := ins.insert u ()

/-!
The `crossing` fields of the extern entry `x` of the extern module `m` with the domains `ds` and
the body `b`, in entry order (slice 6b, section 5.6). Each field charges 1 at the `instance`
statement `pos`, then checks "Crossing domains", "Crossing input", and "Crossing input twice". The
result holds the crossing inputs.
-/
def externCrossings (pos : Pos) (m : String) (ds : List String) (x : Package.Extern) (b : Body) :
    Eval.M (Std.TreeMap String Unit compare) := do
  let mut crossed : Std.TreeMap String Unit compare := {}
  for c in x.crossings do
    charge pos 1
    unless ds.contains c.src && ds.contains c.dst && c.src != c.dst do
      fail .S023 pos (crossingDomainsText c.input x.key c.src c.dst m)
    let ok := b.ports.any fun q =>
      q.name == c.input && q.input && (q.domain.bind (ds[·]?)) == some c.dst
    unless ok do fail .S023 pos (crossingInputText x.key c.input m c.dst)
    if crossed.contains c.input then fail .S023 pos (crossingTwiceText x.key c.input)
    crossed := crossed.insert c.input ()
  return crossed

/-!
The paths of the extern module `m` with the domains `ds`, the entry `x`, the body `b`, and the
crossing inputs `crossed` (slice 6b, section 5.6). Each output in the order of the declarations
visits each input in that order, and each pair charges 1 at the `instance` statement `pos`. A
crossing input in the dependencies of the output is "Crossing input in a path". Another input
there is "Extern path across domains" when its domain is not that of the output.
-/
def externPaths (pos : Pos) (m : String) (ds : List String) (x : Package.Extern) (b : Body)
    (crossed : Std.TreeMap String Unit compare) : Eval.M Unit := do
  let byOut : Std.TreeMap String Package.Dep compare :=
    x.deps.foldl (fun t d => if t.contains d.output then t else t.insert d.output d) {}
  let ins := b.ports.filter (·.input)
  let name (k : Option Nat) : String := (k.bind (ds[·]?)).getD ""
  for o in b.ports do
    unless o.input do
      let listed := (byOut.get? o.name).map fun d =>
        d.inputs.foldl (fun t (u, _) => t.insert u ()) (∅ : Std.TreeMap String Unit compare)
      for u in ins do
        charge pos 1
        if listed.all (·.contains u.name) then
          if crossed.contains u.name then fail .S024 pos (crossingPathText m u.name o.name x.key)
          unless u.domain == o.domain do
            fail .S024 pos (pathAcrossText m u.name (name u.domain) o.name (name o.domain) x.key)

/-!
Steps 2 to 4 of the checks of an extern run at the `instance` statement `pos` (section 5.6). They
check the domains `ds` of the clause first. Two or more domains need one `domain` field for each,
in clause order. One domain or none needs the form of slice 5b. Then they check the clock of
each domain and "Extern clock without domain", then the `deps` field. Slice 6b adds the `crossing`
fields and the paths of an extern with two or more domains. Then they check each clock name and
each reset name in entry order against the ports of the body `b`. A port name taken is at the port
declaration.
-/
def externChecks (pos : Pos) (m : String) (ds : List String) (x : Package.Extern) (b : Body) :
    Eval.M Unit := do
  let form := if ds.length ≥ 2 then x.domains.toList.map (·.name) == ds else x.domains.isEmpty
  unless form do fail .S023 pos (externDomainsText m ds.length x.key)
  if ds.length ≥ 2 then
    for d in x.domains do
      if d.clock.isNone then fail .S023 pos (noClockText m d.name x.key)
  else
    match ds.head?, x.clock with
    | some d, none => fail .S023 pos (noClockText m d x.key)
    | none, some _ => fail .S023 pos (clockNoDomainText m x.key)
    | none, none => if x.reset.isSome then fail .S023 pos (clockNoDomainText m x.key)
    | some _, some _ => pure ()
  externDeps pos m x (externDirs b)
  let crossed ← externCrossings pos m ds x b
  if ds.length ≥ 2 then externPaths pos m ds x b crossed
  for (c, r) in x.fields do
    for (k, n) in [("clock", c), ("reset", r)] do
      if let some (n, _) := n then
        if let some q := b.ports.find? (·.name == n) then
          fail .S019 q.pos (portTakenText k n x.key m)

/-!
The interface of an extern for "Two interfaces of one key" (section 6.2). It holds the number of
names of the `domains` clause `ds`. It also holds each port in layout order with its domain.
-/
def externSig (ds : List String) (c : Iface) :
    Nat × Array (String × Bool × String × Option Nat) :=
  (ds.length, c.schema.map fun q => (q.name, q.input, q.ty.text, q.domain))

/-!
A static value of F55 (slice 6a, section 5.6). A `Bool`, an integer, a `String`, a `UInt[W]`, an
`SInt[W]`, and `()` pass. An array, a record, or a tuple of two or more elements passes when its
elements pass. Thus an empty array passes with each element type. A tuple of one element fails,
because no Lean type takes it (contracts spec, section 6.2).
-/
mutual
  def contractArg : Value → Bool
    | .int _ | .bool _ | .str _ | .uint .. | .sint .. | .unit => true
    | .tuple ⟨[_]⟩ => false
    | .array _ ⟨xs⟩ | .tuple ⟨xs⟩ | .record _ ⟨xs⟩ => contractArgs xs
    | _ => false

  def contractArgs : List Value → Bool
    | [] => true
    | x :: xs => contractArg x && contractArgs xs
end

/-! The `S010` text "Contract argument type" for the value `a` (section 6.2). -/
def contractArgText (a : String) : String :=
  "an argument of a contract or a proof is a `Bool`, an integer, a `UInt[W]`, an `SInt[W]`, a " ++
    "`String`, `()`, or an array, a record, or a tuple of two or more of them, " ++
    s!"not {a}; pass such a static value"

/-!
The part `(contract TOKEN "N.C" ARGS)` of the line of the command `contract` (section 8), with the
serialized arguments `args`. The package `k` has the file `k + 1`.
-/
def applicationText (kind : String) (ids : Array Package.Id) (k : Nat) (name : String)
    (args : List String) : String :=
  Print.node kind [(Package.Token.package (k + 1)).render ids, Print.quote name, Print.list args]

/-!
The serialization of the `InstantiationId` `id` at the statement `pos`. It charges the walk that
measures it, then its length in bytes, before it makes the text (section 5.4).
-/
def serialize (pos : Pos) (id : InstantiationId) : Eval.M String := do
  charge pos (id.args.map Value.measureCharge).sum
  let ids := (← read).ids
  let parts := id.args.map (Value.serialize ids)
  let token := id.package.render ids
  charge pos (InstantiationId.renderSize token id.module parts)
  return InstantiationId.render token id.module parts

end Silicon.Source.Elab

namespace Silicon.Source.Eval

/-!
The kind of a declaration or a `:=` statement in the text "Hardware in a `comptime fn`"
(section 6.2). A port is `input` or `output` (slice 4).
-/
def stmtKind : Resolve.Stmt → String
  | .input .. => "input"
  | .output .. => "output"
  | .reg .. => "register"
  | .wire .. => "wire"
  | .mem .. => "memory"
  | .inst .. => "instance"
  | _ => "`:=`"

/-!
The text "Hardware in a `comptime fn`" of `S011` (section 6.2): the `comptime fn` `g` of the
mode reaches the statement of the kind `k` in the function `h`.
-/
def staticHardware (g k h : String) : String :=
  s!"the `comptime fn` `{g}` makes no hardware, but its call reaches this {k} in `{h}`; " ++
    s!"call `{h}` from a `fn` or a module body"

/-!
The text "Hardware in `eval`" of `S011` (section 6.2): the expression of the `eval` command
reaches the statement of the kind `k` in the function `h`.
-/
def evalHardware (k h : String) : String :=
  s!"the `eval` command makes no hardware, but its expression reaches this {k} in `{h}`; " ++
    s!"evaluate an expression that makes no hardware, or elaborate a module that calls `{h}`"

/-!
The keyword of a declaration or a `:=` statement in the text "Hardware in an extern module"
(section 6.2).
-/
def stmtKeyword : Resolve.Stmt → String
  | .input .. => "input"
  | .output .. => "output"
  | .reg .. => "reg"
  | .wire .. => "wire"
  | .mem .. => "mem"
  | .inst .. => "instance"
  | _ => "`:=`"

/-!
The text "Hardware in an extern module" of `S011` (section 6.2). The body of the extern module
`m` reaches the statement of the keyword `s` in the helper `h`.
-/
def externHardwareText (m s h : String) : String :=
  s!"the extern module `{m}` makes no hardware, but its body reaches this {s} in `{h}`; " ++
    "declare only ports and static values in an extern module"

/-!
The two checks of the hardware statement `s` at `p` (section 6.2, **Order of a hardware
statement**). They have no charge. The effect rule (`S016`) comes first, then the static mode
(`S011`). A statement reaches a guard only through a call, and the call records its item. Thus
the current item stands in only for a guard without a call.
-/
def hwCheck (p : Pos) (s : Resolve.Stmt) : M Unit := do
  let c ← read
  if let some g := c.guard then
    fail .S016 p (g.effect (c.itemName (g.callee.getD c.item)))
  match c.mode with
  | some (.static m) =>
    fail .S011 p (staticHardware (c.itemName m) (stmtKind s) (c.itemName c.item))
  | some .eval => fail .S011 p (evalHardware (stmtKind s) (c.itemName c.item))
  | some (.ext m) =>
    if c.item != m then
      fail .S011 p (externHardwareText (c.itemName m) (stmtKeyword s) (c.itemName c.item))
  | none => pure ()

end Silicon.Source.Eval
