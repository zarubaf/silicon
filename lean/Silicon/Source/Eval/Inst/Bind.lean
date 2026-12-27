-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Container

/-!
The bindings of an instantiation (section 6.2). They are the resources that need one binding, the
targets of `:=`, and the binding rule at the end of a body. The Rust front end holds them in
`eval/inst/bind.rs`.
-/
namespace Silicon.Source.Elab

open Resolve Names Eval

def modifyBody (f : Body → Body) : Eval.M Unit :=
  modify fun s => { s with inst.work.body := f s.inst.work.body }

/-!
A resource that needs one binding, with the key of a family entry. An output with an `as` key
has its `binder` for its `S018` text. The result is its handle.
-/
def resource (k : Kind) (path : Path) (t : Ty) (p : Pos) (x : String) (key : Option Nat := none)
    (binder : Option String := none) : Eval.M Val := do
  let id := (← get).inst.work.needs.size
  let n : Need := { name := x, key, kind := k, binder, pos := p, ty := t }
  modify fun s => { s with inst.work.needs := s.inst.work.needs.push n }
  return .handle (.res k id t path)

/-!
The helper of a second binding or port call at `p` whose first one is at `b` in the call frame
`f`. When both are at `p`, one `:=` or call runs again. When the first one also ran in another
call, the text names the function (section 6.2). A repeat in one call, for example in a
`comptime for` of the function, keeps the plain text.
-/
def again (p : Pos) (b : Pos × Nat) : Eval.M (Option Nat) := do
  let c ← read
  if b.1 == p && b.2 != c.call then return c.helper else return none

/-!
A part of a resource that a `:=` target selects: the numbers of its path from the resource, and
its type. The whole resource has the empty path.
-/
structure Piece where
  keys : List Nat := []
  ty : Ty

/-!
The target of a `:=` binding: a part of an own resource of the type `ty`, or of the input `port`
of the child `inst`.
-/
inductive Target where
  | own (kind : Kind) (id : Nat) (ty : Ty) (path : Path) (part : Piece)
  | child (inst : Nat) (path : Path) (port : Port) (part : Piece)

def Target.piece : Target → Piece
  | .own _ _ _ _ p | .child _ _ _ p => p

/-! The `S017` text "Part as a `:=` target" of section 6.2. -/
def partText : String :=
  "a `:=` target is a whole resource, not a part of a value; bind the whole resource, for " ++
    "example `r := P(a, b);`"

/-! The `S017` text "`:=` target kind" of section 6.2, with the selected value `a`. -/
def kindText (a : String) : String :=
  s!"a `:=` target is a wire, a register, an own output, or a child input, not {a}; select one " ++
    "of these, or assign a local with `=`"

/-!
The `S017` text "Child output as a `:=` target" of section 6.2, for the output `f`. An entry is
`f` with its key, for example `req[3]`.
-/
def outputText (f : String) : String :=
  let f := strText f
  s!"`{f}` is an output of the child, not a target; the child drives its outputs, so bind an " ++
    "input of the child"

/-! Records the `S018` data `x` at `p`. The first by position wins (section 6.2). -/
def breach (p : Pos) (x : Breach) : Eval.M Unit :=
  modify fun s => { s with inst.work.dup := firstBreach s.inst.work.dup p x }

/-!
The `S018` data of a second binding at `p` of `r`, with the first binding at `b` in the call
frame of `b.2` and its declaration at `d`.
-/
def second (p : Pos) (r : Res) (b : Pos × Nat) (d : Pos) : Eval.M Breach := do
  match ← again p b with
  | some h => return .secondIn r h
  | none => return .second r b.1 d

/-!
The first free part below the part at the numbers `here` of the type `t` (section 6.2). `bound`
holds the numbers of the bound parts that have a leaf. A free part has a leaf, no bound leaf,
and a bound leaf in its enclosing part. The parts are in the declaration order of the fields and
the elements. `none` means that the bound parts cover each leaf. The bound `d` is the depth of
`t`. The walk has no charge: it runs at the end of a body (cost spec, **Part binding**).
-/
def freePart (specs : Specs) (bound : List (List Nat)) : Nat → List Nat → Ty → Option (List Nat)
  | 0, _, _ => none
  | d + 1, here, t =>
    if t.info.leaves = 0 || bound.any (·.isPrefixOf here) then none
    else if !bound.any (here.isPrefixOf ·) then some here
    else match t with
      | .array e n => Id.run do
        for k in [0:n] do
          if let some r := freePart specs bound d (here ++ [k]) e then return some r
        return none
      | .tuple ts => ts.toList.zipIdx.findSome? fun (u, k) => freePart specs bound d (here ++ [k]) u
      | t => ((specs.parts t).getD #[]).toList.zipIdx.findSome? fun ((_, u), k) =>
        freePart specs bound d (here ++ [k]) u

/-!
The free part of a resource of the type `t` with the bindings `parts` (`freePart`). A resource
without a binding, and one without a bound leaf, gives the empty path.
-/
def uncovered (specs : Specs) (t : Ty) (parts : Array Bound) : Option (List Nat) :=
  if parts.isEmpty then some []
  else freePart specs ((parts.filter (0 < ·.leaves)).toList.map (·.keys)) t.depth [] t

/-! The first binding of `parts` in evaluation order whose part overlaps the part `keys`. -/
def overlapOf (keys : List Nat) (parts : Array Bound) : Option Bound :=
  parts.find? fun b => b.keys.isPrefixOf keys || keys.isPrefixOf b.keys

/-!
Records the binding of `t` to `h` at `p`. A binding whose part overlaps an earlier binding of its
resource is an `S018`, the second binding of the part. Only the first such binding of a resource
records it, so a third binding of one resource records nothing.
-/
def bindTarget (p : Pos) (t : Target) (h : Agg) : Eval.M Unit := do
  let w := (← get).inst.work
  let keys := t.piece.keys.reverse
  let b : Bound := ⟨keys, (p, (← read).call), t.piece.ty.info.leaves⟩
  match t with
  | .own r k t path _ =>
    if let some n := w.needs[k]? then
      let mut c := n.clash
      if !c then
        if let some e := overlapOf keys n.parts then
          breach p (← second p (.own n.name n.key (n.kind == .output) "") e.site n.pos)
          c := true
      modify fun s => { s with inst.work.needs := s.inst.work.needs.modify k fun r =>
        { r with parts := r.parts.push b, clash := c } }
    modifyBody fun d => { d with binds := d.binds.push ⟨.own r t path, h, p⟩ }
  | .child k path q _ =>
    let (parts, c) := w.inputs.getD (k, q.id) (#[], false)
    let mut c := c
    if !c then
      if let some e := overlapOf keys parts then
        let (u, d) := ((w.body.children[k]?).map fun c => (c.name, c.pos)).getD ("", p)
        breach p (← second p (.input u q.name q.key "") e.site d)
        c := true
    modify fun s =>
      { s with inst.work.inputs := s.inst.work.inputs.insert (k, q.id) (parts.push b, c) }
    modifyBody fun d => { d with binds := d.binds.push ⟨.child k path q.core q.ty, h, p⟩ }

/-!
The binding rule at the end of a body. A missing binding of an own resource is at its
declaration, and one of a child input is at the `instance` statement. A resource without a
binding of each leaf has a free part (`uncovered`). At the end of the body, the covered inputs of
each child select the first child with a free input. Thus the search reads only the interface of
that child. The name is that of its free input with the first source position. The records
compete by position, and the text of the winner renders once (section 6.2).
-/
def bindings : Eval.M Unit := do
  let w := (← get).inst.work
  let specs := (← get).specs
  let mems := (← get).naming.mems
  let mut err := w.dup
  for r in w.needs do
    if (uncovered specs r.ty r.parts).isSome then
      err := firstBreach err r.pos (.unbound (.own r.name r.key (r.kind == .output) "") r.binder)
  for m in mems do
    if m.read.isNone then err := firstBreach err m.pos (.noPort m.name false)
    else if m.write.isNone then err := firstBreach err m.pos (.noPort m.name true)
  -- The free part of the input `q` of the child number `k`, if any.
  let free (k : Nat) (q : Port) : Option (List Nat) :=
    uncovered specs q.ty ((w.inputs[(k, q.id)]?.map (·.1)).getD #[])
  let covered : Array Nat := w.inputs.fold (init := Array.replicate w.body.children.size 0)
    fun acc (k, id) (ps, _) =>
      match (w.body.children[k]?).bind (·.iface.ports[id]?) with
      | some q => if (uncovered specs q.ty ps).isNone then acc.modify k (· + 1) else acc
      | none => acc
  let mut first : Option (ChildDecl × Nat) := none
  for (c, k) in w.body.children.zipIdx do
    if covered.getD k 0 < c.iface.inputs then
      if first.all fun (d, _) => before c.pos d.pos then first := some (c, k)
  if let some (c, k) := first then
    -- Entries of one declaration have one position, so the declaration order decides.
    let earlier (q f : Port) := before q.pos f.pos || (q.pos == f.pos && q.order < f.order)
    let found := c.iface.ports.fold (init := none) fun f _ q =>
      if q.input && (free k q).isSome && f.all (earlier q ·) then some q else f
    err := firstBreach err c.pos <| match found with
      | some q => .input c.name q.name q.key
      | none => .input c.name "" none
  if let some (p, x) := err then fail .S018 p (x.text (← read).itemName)

end Silicon.Source.Elab
