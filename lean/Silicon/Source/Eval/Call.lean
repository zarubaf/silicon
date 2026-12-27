-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Observe

/-!
The calls: the callee, the actuals, the copy and the write-back of a `mut` actual, and the calls
of the prelude functions with `read(h)`. The Rust front end holds them in `eval/call.rs` and
`eval/data.rs`.

These rules settle open points of the front-end spec:

- `str(n)` charges the copy of `n`, the square of the size of `n`, and then the size of its
  result.
- `list(T)` charges the copy of `T`, checks the depth of the empty list, and charges 1 for
  it. `list(Domain)` is `S010` before the depth check (`notInside`).
- The write-backs of a call run after its result, in the order of the parameters. Each checks
  the mutation rule (`S016`). A static value then checks the new depth of the root from the
  value and the number of steps of the place (`S015`). Each then charges the size of the final
  value of the formal. Then it writes the value into the live root, by the steps that the place
  got before the call. A hardware value thus gives the caller root its next version.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The callee of a call after its one evaluation. The name of a function item or of a prelude
function selects it without a value. Each other callee evaluates to a value.
-/
inductive Callee where
  | item (name : String) (i : Nat) (pos : Pos) (comptime : Bool) (u : Ident)
      (params : List Resolve.Param) (ret : Resolve.TypeExpr) (body : List Resolve.Stmt)
  | prim (name : String) (h : PrimFn)
  | value (o : Out)


/-! An actual of a function item: a value, or the place of a `mut` actual. -/
inductive Actual where
  | value (v : Val)
  | place (pl : Place)

/-!
The arguments `xs` in the order of the parameters. A receiver call evaluates its receiver first
and binds it at the parameter `b`. A plain call has `b = 0`, so it keeps its order.
-/
def bound (b : Nat) : List α → List α
  | x :: xs => xs.take b ++ x :: xs.drop b
  | [] => []

/-! The parameters `ps` in the evaluation order of their arguments: the inverse of `bound b`. -/
def unbound (b : Nat) (ps : List α) : List α :=
  match ps.drop b with
  | q :: rest => q :: (ps.take b ++ rest)
  | [] => ps

/-!
The final value of each `mut` formal with the place of its actual, in the order of the
parameters. It reads the frame of the callee before the call ends.
-/
def finals (ps : List Resolve.Param) (acts : List Actual) : M (List (Place × Val)) := do
  let s ← get
  return (ps.zip acts).filterMap fun
    | (q, .place pl) => (s.frame[q.name.id]?).map fun (sl : Slot) => (pl, sl.value)
    | (_, .value _) => none

/-!
The write-backs of the call at `p` in the order of the parameters (section 9.1). Each checks the
mutation rule (`S016`), then the depth of the root, then charges the copy of the value, then
writes into the live root.
-/
def writeBack (p : Pos) (outs : List (Place × Val)) : M Unit := do
  for (pl, v) in outs do
    mutation p pl.name
    -- Another value has the type of the place, so it keeps the depth of the root. A list in a
    -- value of a type with the handle flag can grow, so its depth comes from the value.
    match v with
    | .static w => bounded p (pl.keys.length + w.depth)
    | .agg a => if a.ty?.any (·.info.handles) then bounded p (pl.keys.length + a.depth)
    | _ => pure ()
    charge p v.size
    store p p pl v

/-!
Binds the actual `a` to the formal `q` of the type `t` in the frame of the callee (section 9.1).
A value charges its copy, then its typed use. It is static in a `comptime fn` and at a `comptime`
parameter. A place charges the copy of its part, and its type is exactly `t`, else `S010` at the
call `p`. It is static in a `comptime fn`. Its formal is a mutable local. At a static position,
a value with the handle flag is `S011` (`staticValue`), and then so is a type with the flag
(`staticHandle`). A `mut` actual gets no typed use. At a formal of a type with the handle flag,
another type is `S010` with the text of `handleUseText` (section 5.6). A formal of
another type keeps the `mut` text, also for a place of a handle type.
-/
def copyIn (p : Pos) (c : Bool) (q : Resolve.Param) (t : Ty) : Actual → M Unit
  | .value v => do
    let x ← if c || q.mode == .comptime then do
        charge p v.size
        let sp := if c then "an argument of a comptime fn" else "a comptime parameter"
        staticValue p sp v
        staticHandle p sp t
        pure (.static (← staticAt p t v))
      else typedUse p t true v .value
    bindLocal q.name.id ⟨some t, false, ← named p q.name.id q.name.name.name x, true⟩
  | .place pl => do
    charge p pl.part.size
    if c then
      staticValue p "an argument of a comptime fn" pl.part
      staticHandle p "an argument of a comptime fn" t
    let pt := pl.ty <|> pl.part.ty?
    unless pt.any (·.same t) do
      if t.info.handles then handleWrong p t pl.part
      let u := match pt with | some u => u.text | none => pl.part.text
      fail .S010 p s!"a `mut` actual has the type {u}, but its formal has {t.text}"
    let x ← if c then pure (Val.static (← static p pl.part)) else pure pl.part
    bindLocal q.name.id ⟨some t, true, ← named p q.name.id q.name.name.name x, true⟩

/-!
The result of the body of the function `u` in the call frame `path`. A result with a hardware
leaf gets the role `0ret` there, in the place of a name, and each hardware leaf follows it. Only
the hardware leaves bind, so a result without one binds nothing. A result never takes a version
(section 7.3). A body without `return` at its end is `S010` at the call `p`.
-/
def result (p : Pos) (path : Path) (u : String) : Option Val → M Val
  | some (.hw h) => bindHw p (path.push (.role .ret)) h
  | some (.agg a) => do
    if a.leaves = 0 then return .agg a
    return .agg (← bindAgg p (path.push (.role .ret)) a)
  | some v => pure v
  | none => fail .S010 p s!"`{u}` ends without `return`"

/-!
`read` at `p` with the values `vs` of its arguments, after its node and its name (section 5.4).
`g` is the name of the callee. The argument evaluated in the `raw` context, so its copy charges
first, and a handle has the size 1. A child input is `S017`. An own output, a memory, an
instance, a domain, and a value that is not a handle are `S010`, each with its fix (section 6.2).
Then the register or the wire reads by the rule of references (`readRef`). A depth check comes
first. The read gives a hardware name, a lazy reference with no charge, or a new static value
that charged its zero size. The result refers to the resource, so a binding of it is a copy,
and the binding pays for the leaves before they expand. A new static value is no copy, so its
zero size charges once.
-/
def readOf (p : Pos) (g : String) (vs : List Val) : M (Option Out) := do
  charge p (vs.map Val.size).sum
  let [v] := vs
    | fail .S007 p (s!"`{g}` takes 1 argument(s), but it has {vs.length}" ++
        Check.readFix (.fn .read))
  match v with
  | .handle (.res .reg _ t path) | .handle (.res .wire _ t path) =>
    let r ← readRef p (.name path) t
    return some ⟨r, !(r matches .static _), none⟩
  | .handle (.input _ path q) =>
    fail .S017 p (inputText path q)
  | v => fail .S010 p s!"`{g}` takes a register or a wire, not {v.about}; {readHint v}"

/-! The `S011` text "Reset in the static mode" of section 6.2: `z` makes no hardware. -/
def resetStaticText (z : String) : String :=
  s!"{z} makes no hardware, so it cannot call `reset`; call `reset` in a `fn` or a module body"

/-!
The `S024` text "Reset without a default domain" of section 6.2, for an owner with `n` domains.
-/
def resetDefaultText (n : Nat) : String :=
  s!"`reset()` reads the reset of the default domain, but this module has {n} domains; write " ++
    "`reset(d)` with a domain `d`"

/-! The place `{s}` of "Not a domain" for the argument of `reset` (section 6.2). -/
def resetPlace : String := "`reset`"

/-!
The static mode `{z}` of "Reset in the static mode" in the context `c` (section 6.2). It names
the outermost `comptime fn` of the call chain, the extern module, or the `eval` command. Without
the mode, it is none.
-/
def resetMode (c : Ctx) : Option String :=
  match c.mode with
  | some (.static m) => some s!"the `comptime fn` `{c.itemName m}`"
  | some (.ext m) => some s!"the extern module `{c.itemName m}`"
  | some .eval => some "the eval command"
  | none => none

/-!
`reset` at `p` with the values `vs` of its arguments, after its node and its name (section 5.6).
The argument at `q` evaluated in the `raw` context. Its copy charges 1, and a value that is not a
domain is `S024` "Not a domain" at `q`. In the static mode, the call is `S011`, also without an
argument. Without an argument, the domain is the default domain of the owner, else `S024`. The
result is a hardware `Bool` that refers to the reset input `d$0rst` of the domain `d`. It makes no
node, and the lowering refers to the input.
-/
def resetOf (p : Pos) (q : Option Pos) (vs : List Val) : M (Option Out) := do
  let given ← match q, vs with
    | some q, [v] => do
      charge p 1
      match v with
      | .handle (.domain _ x) => pure (some x)
      | v => fail .S024 q (Elab.notDomainText resetPlace v.about)
    | _, [] => pure none
    | _, _ => fail .S007 p (Check.resetArityText vs.length)
  if let some z := resetMode (← read) then fail .S011 p (resetStaticText z)
  let d ← match given with
    | some x => pure x
    | none =>
      match (← get).inst.work.body.domains with
      | [d] => pure d
      | ds => fail .S024 p (resetDefaultText ds.length)
  return some ⟨.hw (.mk p .bool (.ref ⟨d, [.role .rst]⟩) []), true, none⟩

/-! The name of the width builtin `h` (section 5.6, F84): `u` or `s`. -/
def widthName (h : PrimFn) : String := if h == .s then "s" else "u"

/-!
The `S010` text "Width of a value that is no integer" of section 6.2. The builtin is `g`, and
`a` is the value of its receiver in the form of `Val.about`.
-/
def widthText (g a : String) : String :=
  s!"`{g}` gives a width only to a static integer, not to {a}; change the width of a finite " ++
    "value with `resize`"

/-!
The call at `p` of the width builtin `h`, which is `u` or `s`. It follows the order of section
5.6, and the copies of its receiver `x` and its width `w` charged before. First the width is a
static value (`S011`) and a `Nat` (`S010` or `S012`). Then it is 1 to 65536 (`S012`). Then the
receiver is a static integer. A literal that waits for its type gives its own error there, and
each other value is `S010`. Last the conversion charges and checks the fit (`S012`), as the
conversions `UInt[W](x)` and `SInt[W](x)` do. Each other error is at the call `p`. The result is
a static finite value, with no core node.
-/
def widthOf (p : Pos) (h : PrimFn) (x w : Val) : M (Option Out) := do
  let k ← conform p .nat (← static p w)
  let t ← lift p (family (if h == .s then .sint else .uint) [k])
  let n ← match x with
    | .static (.int n) => pure n
    | .pending q pt => untyped q pt
    | v => fail .S010 p (widthText (widthName h) v.about)
  return some ⟨.static (← conform p t (.int n)), false, none⟩

/-!
A call at `p` of the prelude function `h` other than `push` and `pop`, with the values `vs` of
its arguments in the order of the parameters. `g` is the name of the callee. `len` only refers
to its argument, and `data_bits` reads the metadata of its type. `read` reads a handle
(`readOf`). The others copy each argument.
`reinterpret` converts by `recast`, and `u` and `s` give a width (`widthOf`).
-/
def primCall (p : Pos) (g : String) (h : PrimFn) (vs : List Val) : M (Option Out) := do
  match h with
  | .len => return some ⟨.static (← lenOf p vs), false, none⟩
  | .dataBits => dataBitsOf p g vs
  | .read => readOf p g vs
  | h =>
    charge p (vs.map Val.size).sum
    match h, vs with
    | .resize, [t, v] | .reinterpret, [t, v] =>
      let t ← match ← static p t with
        | .type t => pure t
        | t => fail .S010 p s!"`{g}` needs a type, not {t.text}"
      let d ← data p v
      if h == .reinterpret then return some ⟨← recast p t d, false, none⟩
      match d with
      | .static v => return some ⟨.static (← apply p (resize t v)), false, none⟩
      | .hw x => return some ⟨← hwConvert p h t x, false, none⟩
      | v => fail .S010 p s!"{v.text} is not data"
    | .staticAssert, [c, m] =>
      match ← static p c, ← static p m with
      | .bool c, .str m =>
        if c then return none else fail .S014 p s!"static assertion failed: {strText m}"
      | c, m => fail .S010 p s!"`{g}` does not accept {[c.text, m.text]}"
    | .error, [m] =>
      match ← static p m with
      | .str m => fail .S014 p s!"error: {strText m}"
      | m => fail .S010 p s!"`{g}` does not accept {m.text}"
    | .list, [t] =>
      match ← static p t with
      | .type t =>
        notInside p (.list t) [t]
        let v := Value.list t #[]
        bounded p v.depth
        charge p 1
        -- An element type with the handle flag gives an empty list node (section 5.1).
        return some ⟨(Agg.typed (.list t) v).val, false, none⟩
      | t => fail .S010 p s!"`{g}` needs a type, not {t.text}"
    | .str, [v] =>
      match ← data p v with
      | .static n@(.int k) =>
        charge p (n.size * n.size)
        let s := Value.str (toString k)
        charge p s.size
        return some ⟨.static s, false, none⟩
      | v => fail .S010 p s!"`{g}` needs an Int, not {v.text}"
    | .diagnostic, [m, v] => diagnose p g m v
    | .u, [x, w] | .s, [x, w] => widthOf p h x w
    | _, vs => fail .S010 p s!"`{g}` does not accept {vs.map Val.text}"

end Silicon.Source.Eval
