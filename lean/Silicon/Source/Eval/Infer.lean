-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Call

/-!
The short form of a call (ADR 0043, section 5.6 of the front-end spec). `Eval.call` charges the
call (step 1), and `itemCall` selects the form by the number of arguments and evaluates the
arguments (steps 2 and 3). Then `short` runs the steps 4 to 6, and `Eval.invoke` runs step 7.

- The walk (`Deduce.ty` and `Deduce.expr`) matches the type of each source with the part of
  its argument (`Piece`). It is a pure function, and it counts its visits. `short` then charges
  1 for each visit at the call, before it uses the result. The walk has no other effect and no
  error. Thus this order gives the charges and the `S015` of a charge before each visit.
- The visits bound the work of the walk. Each visit is one deducible position of the signature,
  and it reads only the type metadata of its part. The part of a static tuple reads the types of
  its elements (`Value.ty`). The value exists, so its size paid for that work.
- A note replaces the text `expected {e}, but the value is {t}` of a typed use (section 6.2).
  A text of a handle type starts with `expected` and a backtick, so it keeps its form.
- `noted` gives the note to each error of its action at the call. Only an `S010` at the call
  changes, so an `S015` stays an `S015`, and the fuel of the action does not change.
-/
namespace Silicon.Source.Eval

open Resolve

/-!
The `S010` text "Typed use at an inferred parameter" of section 6.2.
`e` is the expected type, `t` the value, `P` the inferred parameter, and `v` its value.
`q` is the source of `v`, and `decl` is the call form with the names of all parameters.
-/
def inferredText (e P v q decl t : String) : String :=
  s!"expected {e} (`{P}` = {v} from `{q}`), but the value is {t}; give a value of {e}, or give " ++
    s!"each static argument, as in `{decl}`"

/-!
A note names an inferred parameter in a text of step 7 (section 6.2).
It holds the parameter `param`, the text of its value, and the name of its source.
It also holds the call form `decl` with the names of all parameters.
-/
structure Note where
  param : String
  value : String
  source : String
  decl : String

/-!
Gives the note `nt` to the text `m` of a typed use.
Only the plain text of a typed use changes (section 6.2).
That text starts with its expected type, and the first `sep` ends that type.
-/
def Note.text (nt : Note) (m : String) : String :=
  let sep := ", but the value is "
  if m.startsWith "expected " && !m.startsWith "expected `" then
    match m.splitOn sep with
    | e :: t :: ts =>
      inferredText (e.drop "expected ".length).toString nt.param nt.value nt.source nt.decl
        (sep.intercalate (t :: ts))
    | _ => m
  else m

/-!
Runs the action `x`, and gives the text `g m` to an `S010` error at `p` with the text `m`.
Each other error and each result stay as they are.
-/
def retext (p : Pos) (g : String → String) (x : M α) : M α := fun c s =>
  match x c s with
  | .ok r => .ok r
  | .error st =>
    let e := st.err
    .error { st with err := { e with msg := if e.code == .S010 && e.pos == p then g e.msg
                                              else e.msg } }

/-! Runs the action `x` of a typed use at the call `p`. A note `nt` changes its texts. -/
def noted (p : Pos) : Option Note → M α → M α
  | none, x => x
  | some nt, x => retext p nt.text x

/-!
A part of the walk (section 5.6, **Parts**). `ty t fixed` is a type part. Its mark `fixed`
holds for the part of a `mut` actual, for a key part that is a type, and for each part of them.
`num n` is a number part, and `key v` is a key part that is not a type. `waitArray k` is `[]`,
or an array literal with `k` elements that waits for its type. `waitTuple` is a tuple literal
that waits, and `waitNone` is a waiting part with no element.
-/
inductive Piece where
  | ty (t : Ty) (fixed : Bool)
  | num (n : Nat)
  | key (v : Value)
  | waitArray (len : Nat)
  | waitTuple (elems : List Piece)
  | waitNone

/-! The key part of the static argument `v` of a specialization. -/
def Piece.ofKey : Value → Piece
  | .type t => .ty t true
  | v => .key v

/-! The part of a literal that waits for its type. Each element of a tuple literal gives one. -/
mutual
  def Piece.ofPart : Part → Piece
    | .value a => match a.ty? with
      | some t => .ty t false
      | none => .waitNone
    | .empty _ => .waitArray 0
    | .array _ es => .waitArray es.length
    | .tuple _ es => .waitTuple (Piece.ofParts es)

  def Piece.ofParts : List Part → List Piece
    | [] => []
    | x :: xs => Piece.ofPart x :: Piece.ofParts xs
end

/-!
The part of the argument of a source (section 5.6, **Part of an argument**). A `mut` actual
gives the type of its place, with the mark `fixed`. A register, a wire, and an own output give
their data type. A literal that waits gives its waiting part. Each other value gives its type.
-/
def Piece.ofActual : Actual → Piece
  | .place pl => match pl.ty <|> pl.part.ty? with
    | some t => .ty t true
    | none => .waitNone
  | .value (.handle (.res _ _ t _)) => .ty t false
  | .value (.pending _ q) => Piece.ofPart q
  | .value v => match v.ty? with
    | some t => .ty t false
    | none => .waitNone

/-!
True when no typed use can change the part (section 5.6, **Fixed part**). A type part without
the mark `fixed` needs neither the integer flag nor the handle flag.
-/
def Piece.fixed : Piece → Bool
  | .ty t f => f || !(t.ints || t.info.handles)
  | .num _ | .key _ => true
  | _ => false

/-!
The value that a fixed part binds (section 5.6, **Value of a part**). A key part of an integer
type binds as the static integer of its number. A part that is not fixed never binds.
-/
def Piece.value : Piece → Value
  | .ty t _ => .type t
  | .num n => .int n
  | .key (.uint _ x) => .int x.toNat
  | .key (.sint _ x) => .int x.toInt
  | .key v => v
  | _ => .unit

/-! The parts of `[T; N]` that the part `a` gives, if the form matches. -/
def Piece.array? : Piece → Option (Piece × Piece)
  | .ty (.array e n) f => some (.ty e f, .num n)
  | .waitArray k => some (.waitNone, .num k)
  | _ => none

/-! The width part of `UInt[W]`, or of `SInt[W]` when `signed`, if the form matches. -/
def Piece.width? (signed : Bool) : Piece → Option Piece
  | .ty (.uint w) _ => if signed then none else some (.num w)
  | .ty (.sint w) _ => if signed then some (.num w) else none
  | _ => none

/-! The parts of a tuple type expression with `k` elements, if the form matches. -/
def Piece.tuple? (k : Nat) : Piece → Option (List Piece)
  | .ty (.tuple ⟨ts⟩) f => if ts.length == k then some (ts.map (.ty · f)) else none
  | .waitTuple es => if es.length == k then some es else none
  | _ => none

/-!
The key parts of a struct specialization `P[...]` of the struct item `i`, if the part is a
record type of a specialization of `i`.
-/
def Piece.struct? (specs : Specs) (i : Nat) : Piece → Option (List Piece)
  | .ty (.struct k _ ⟨xs⟩ _ _) _ =>
    match specs.entries[k]? with
    | some ⟨.item j _, _⟩ => if j == i then some (xs.map Piece.ofKey) else none
    | _ => none
  | _ => none

/-!
The context of the walk. It holds the table of specializations and the struct items. It also
holds the parameter of each inferable local, the entry of each parameter in `Resolve.inferable`,
and the current source.
-/
structure Deduce where
  specs : Specs
  struct : Nat → Bool
  param : Nat → Option Nat
  first : Array (Option (Nat × Pos))
  source : Nat

/-!
The state of the walk, by parameter index. `vals` holds the value of each inferable parameter,
with the index of its source. `seen` holds the part at its first deducible occurrence in its
first source, if the walk visits it. `visits` counts the visits.
-/
structure Found where
  vals : Array (Option (Value × Nat))
  seen : Array (Option Piece)
  visits : Nat

/-! One more visit. -/
def Found.visit (d : Found) : Found := { d with visits := d.visits + 1 }

/-!
Rule 1 of the walk: the bare name of the local `id` at `np` with the part `a`. An inferable
parameter records the part at its first occurrence. When it has no value, a fixed part `a`
gives it the value of `a` from the current source. Another local ends the visit.
-/
def Deduce.name (w : Deduce) (id : Nat) (np : Pos) (a : Piece) (d : Found) : Found :=
  match w.param id with
  | none => d
  | some k =>
    let d := if w.first[k]? == some (some (w.source, np)) then
      { d with seen := d.seen.set! k (some a) } else d
    if d.vals[k]?.join.isNone && a.fixed then
      { d with vals := d.vals.set! k (some (a.value, w.source)) }
    else d

/-!
The visit of a deducible position with a part (section 5.6, **The walk**). Each visit counts
first. Then a bare name runs rule 1. A form that matches the part visits its parts in order
(rule 2). Each other position ends the visit (rule 3).
-/
mutual
  def Deduce.ty (w : Deduce) (d : Found) : Resolve.TypeExpr → Piece → Found
    | .name np _ (.local id), a => w.name id np a d.visit
    | .array _ t n, a =>
      match a.array? with
      | some (x, y) => w.expr (w.ty d.visit t x) n y
      | none => d.visit
    | .index _ (.name _ _ (.type .uint)) [x], a =>
      match a.width? false with
      | some y => w.expr d.visit x y
      | none => d.visit
    | .index _ (.name _ _ (.type .sint)) [x], a =>
      match a.width? true with
      | some y => w.expr d.visit x y
      | none => d.visit
    | .index _ (.name _ _ (.item i)) xs, a =>
      match (if w.struct i then a.struct? w.specs i else none) with
      | some ps => if ps.length == xs.length then w.exprs d.visit xs ps else d.visit
      | none => d.visit
    | .tuple _ ts, a =>
      match a.tuple? ts.length with
      | some ps => w.tys d.visit ts ps
      | none => d.visit
    | _, _ => d.visit

  def Deduce.tys (w : Deduce) (d : Found) : List Resolve.TypeExpr → List Piece → Found
    | t :: ts, a :: as => w.tys (w.ty d t a) ts as
    | _, _ => d

  def Deduce.expr (w : Deduce) (d : Found) : Resolve.Expr → Piece → Found
    | .name np _ (.local id), a => w.name id np a d.visit
    | .arrayType _ t n, a =>
      match a.array? with
      | some (x, y) => w.expr (w.ty d.visit t x) n y
      | none => d.visit
    | .index _ (.name _ _ (.type .uint)) [x], a =>
      match a.width? false with
      | some y => w.expr d.visit x y
      | none => d.visit
    | .index _ (.name _ _ (.type .sint)) [x], a =>
      match a.width? true with
      | some y => w.expr d.visit x y
      | none => d.visit
    | .index _ (.name _ _ (.item i)) xs, a =>
      match (if w.struct i then a.struct? w.specs i else none) with
      | some ps => if ps.length == xs.length then w.exprs d.visit xs ps else d.visit
      | none => d.visit
    | _, _ => d.visit

  def Deduce.exprs (w : Deduce) (d : Found) : List Resolve.Expr → List Piece → Found
    | x :: xs, a :: as => w.exprs (w.expr d x a) xs as
    | _, _ => d
end

/-!
The four `S007` texts of step 6 (section 6.2) for the callee `f` that leaves out `P`. `q` is
the first source of `P`, `a` its argument, and `pt` its type expression. `decl` is the call
form. The last argument is the part at `P`, or `none` when the walk did not reach `P`. That part
is not fixed: a waiting part, or a type with the integer flag or the handle flag.
-/
def leftOutText (f P q decl a pt : String) : Option Piece → String
  | none =>
    s!"`{f}` leaves out `{P}`, but `{q}` gets {a}, which does not have the form `{pt}`; " ++
      s!"pass a value of the form `{pt}` as `{q}`"
  | some (.ty t _) =>
    if t.ints then
      s!"`{f}` leaves out `{P}`, but `{q}` has a static integer there, with no type; " ++
        s!"give each static argument, as in `{decl}`"
    else
      s!"`{f}` leaves out `{P}`, but `{q}` has the type {t.text}, which fixes no `{P}`; " ++
        s!"give each static argument, as in `{decl}`"
  | some _ =>
    s!"`{f}` leaves out `{P}`, but `{q}` holds `[]` with no element type; " ++
      s!"give each static argument, as in `{decl}`"

/-! The text of the argument `a` in a message (`Val.about`). -/
def Actual.about : Actual → String
  | .value v => v.about
  | .place pl => pl.part.about

/-!
The note of the parameter `q` at the index `j` of a short call (section 6.2, "Typed use at an
inferred parameter"). `inf` holds the inferred parameters in parameter order: the index, the
parameter, its value, and the index of its source. The note names the first one that the type of
`q` names and whose source is another parameter, else the first one that it names.
-/
def noteOf (decl : String) (ps : List Resolve.Param)
    (inf : List (Nat × Resolve.Param × Value × Nat)) (j : Nat) (q : Resolve.Param) :
    Option Note :=
  let named := inf.filter fun (_, r, _, _) => q.ty.namesLocal ((∅ : Ids).insert r.name.id ())
  let pick := (named.find? fun (_, _, _, s) => s != j) <|> named.head?
  pick.map fun (_, r, v, s) =>
    ⟨r.name.name.name, v.literal, ((ps[s]?).map (·.name.name.name)).getD "", decl⟩

/-!
The steps 4 to 6 of the short call at `p` of the callee `g` with the parameters `ps` (section
5.6, **Order of a call**). Its arguments evaluated before. `fs` is the entry of each parameter
in `Resolve.inferable`. `acts` holds the actuals of the other parameters, in their order. The
walk takes each source in parameter order and charges its visits at `p`. The first inferable
parameter without a value is `S007` at `p`. The result holds the actual of each parameter, with
each inferred value as a static value. It also holds the note of each typed use of step 7.
-/
def short (p : Pos) (g : String) (ps : List Resolve.Param) (fs : List (Option (Nat × Pos)))
    (acts : List Actual) : M (List Actual × List (Option Note)) := do
  let ctx ← read
  let specs := (← get).specs
  -- The actual of each parameter that is not inferable, by its index.
  let kept := (List.range ps.length).filter fun j => (fs[j]?).join.isNone
  let byIndex : Std.HashMap Nat Actual := (kept.zip acts).foldl (fun m (j, a) => m.insert j a) {}
  let first := fs.toArray
  let param (id : Nat) : Option Nat :=
    (ps.findIdx? (·.name.id == id)).filter fun k => (fs[k]?).join.isSome
  let start : Found := ⟨Array.replicate ps.length none, Array.replicate ps.length none, 0⟩
  let found := ps.zipIdx.foldl (fun d (q, j) =>
    match q.mode, byIndex[j]? with
    | .comptime, _ | _, none => d
    | _, some a =>
      let w : Deduce := ⟨specs, fun i => ctx.items[i]? matches some (.struct ..), param, first, j⟩
      w.ty d q.ty (Piece.ofActual a)) start
  for _ in [0:found.visits] do charge p 1
  let decl := s!"{g}({", ".intercalate (ps.map (·.name.name.name))})"
  for (q, k) in ps.zipIdx do
    if let some (some (j, _)) := fs[k]? then
      if found.vals[k]?.join.isNone then
        let blank := ""
        let src := ps[j]?
        let a := (byIndex[j]?.map Actual.about).getD blank
        let pt := (src.map (·.ty.source.print)).getD blank
        let qn := (src.map (·.name.name.name)).getD blank
        let part := found.seen[k]?.join
        fail .S007 p (leftOutText g q.name.name.name qn decl a pt part)
  let inf := ps.zipIdx.filterMap fun (q, k) =>
    found.vals[k]?.join.map fun (v, s) => (k, q, v, s)
  let full := ps.zipIdx.map fun (_, k) =>
    match found.vals[k]?.join with
    | some (v, _) => Actual.value (.static v)
    | none => (byIndex[k]?).getD (.value (.static .unit))
  return (full, ps.zipIdx.map fun (q, j) => noteOf decl ps inf j q)

/-!
The call at `p` of the function item `g` with the parameters `ps` (section 5.6, **Order of a
call**). It has `count` arguments, and the first binds at the parameter `b`. The number of arguments
selects the form before the arguments evaluate. `actualsOf` evaluates the arguments as the
actuals of the given `mut` marks, `argsOf` evaluates them as values, and `run` binds the
actuals and runs the call (`Eval.invoke`). The full form runs as a call without an inferable
parameter. The short form runs `short` after its arguments, and `run` gets each actual. Another
number evaluates the arguments, then is `S007`. The receiver binds to a parameter that is not
inferable. Its place in the short form counts the earlier parameters that are not inferable.
-/
def itemCall (p : Pos) (g : String) (ps : List Resolve.Param) (count b : Nat)
    (actualsOf : List Bool → M (List Actual)) (argsOf : M Unit)
    (run : List Actual → List (Option Note) → M α) : M α := do
  let items := (← read).items
  let fs := inferable (fun j => items[j]? matches some (.struct ..)) ps
  if ps.length == count then
    let acts ← actualsOf ((unbound b ps).map (·.mode == .mut))
    run (bound b acts) (ps.map fun _ => none)
  else
    let names := (ps.zip fs).filterMap fun (q, e) => e.map fun _ => q.name.name.name
    if names.isEmpty then
      argsOf
      fail .S007 p s!"`{g}` takes {ps.length} argument(s), but it has {count}"
    let kept := (ps.zip fs).filterMap fun (q, e) => if e.isNone then some q else none
    if kept.length != count then
      argsOf
      fail .S007 p (Check.shortArityText g ps.length count names)
    let b' := ((ps.take b).zip fs).countP (·.2.isNone)
    let acts ← actualsOf ((unbound b' kept).map (·.mode == .mut))
    let (full, notes) ← short p g ps fs (bound b' acts)
    run full notes

end Silicon.Source.Eval
