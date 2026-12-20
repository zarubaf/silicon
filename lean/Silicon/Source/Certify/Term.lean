-- SPDX-License-Identifier: Apache-2.0
import Lean
import Silicon.Source.Schema

/-!
The `Expr` values of the checker (contracts spec, sections 6.2 and 8.2). The checker never
elaborates Lean text in the environment of the user. It builds each term from constants and
literals. These terms are the arguments of an application (the table of section 6.2), the Lean
schema, and the canonical design. The kernel then checks each term.

This module names the constants of the library `Silicon.Contract` by their names only, so the
checker does not import the library.
-/
namespace Silicon.Source.Certify

/-! A natural number literal. -/
def natE (n : Nat) : Lean.Expr := Lean.mkRawNatLit n

/-! The kernel `whnf` of `e` in `env`. -/
def whnf (env : Lean.Kernel.Environment) (e : Lean.Expr) : Except String Lean.Expr :=
  match Lean.Kernel.whnf (Lean.Environment.ofKernelEnv env) {} e with
  | .ok r => .ok r
  | .error _ => .error "the kernel cannot reduce a type of a binder"

/-! The type ends in `Prop` after its binders. -/
def endsInProp : Lean.Expr → Bool
  | .forallE _ _ b _ => endsInProp b
  | .sort l => l.normalize == Lean.Level.zero
  | _ => false

/-! The type `t` (after `whnf`) is an inductive proposition: the checker gives no proof. -/
def isPropType (env : Lean.Kernel.Environment) (t : Lean.Expr) : Bool :=
  match t.getAppFn with
  | .const n us => match env.find? n with
    | some (.inductInfo v) => endsInProp (v.type.instantiateLevelParams v.levelParams us)
    | _ => false
  | _ => false

/-! A width or a length: the `whnf` of `e` must be a natural number literal. -/
def natLit (env : Lean.Kernel.Environment) (e : Lean.Expr) : Except String Nat := do
  match ← whnf env e with
  | .lit (.natVal n) => return n
  | _ => throw "a width or a length does not reduce to a natural number literal"

/-! The name of the kind of a static value, for the reason of a failed row. -/
def kindText : Value → String
  | .int _ => "an integer"
  | .bool _ => "a `Bool`"
  | .str _ => "a `String`"
  | .uint w _ => s!"a `UInt[{w}]`"
  | .sint w _ => s!"an `SInt[{w}]`"
  | .unit => "`()`"
  | .array .. => "an array"
  | .tuple _ => "a tuple"
  | .record .. => "a record"
  | _ => "another value"

/-! The reason of a value that does not fit the row of its binder type. -/
def rowText (v : Value) (t : Lean.Expr) : String :=
  s!"{kindText v} does not fit the Lean type `{t}`"

/-! The list `[x, ...]` of the elements `xs` of the type `ty` at the universe levels `us`. -/
def listE (us : List Lean.Level) (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun x acc => Lean.mkApp3 (.const ``List.cons us) ty x acc)
    (.app (.const ``List.nil us) ty)

mutual
  /--
  The `Expr` of the static value `v` at the binder type `ty` (contracts spec, section 6.2). The
  head constant of the `whnf` of the type selects the first row that matches. The value must have
  the kind of that row.
  -/
  partial def valueExpr (env : Lean.Kernel.Environment) (ty : Lean.Expr) (v : Value) :
      Except String Lean.Expr := do
    let t ← whnf env ty
    let .const head us := t.getAppFn | throw (rowText v t)
    let as := t.getAppArgs
    if head == ``Bool then
      match v with
      | .bool b => return .const (if b then ``Bool.true else ``Bool.false) []
      | _ => throw (rowText v t)
    else if head == ``Nat then
      match v with
      | .int i => if 0 ≤ i then return natE i.toNat else throw (rowText v t)
      | _ => throw (rowText v t)
    else if head == ``Int then
      match v with
      | .int i =>
        if 0 ≤ i then return .app (.const ``Int.ofNat []) (natE i.toNat)
        else return .app (.const ``Int.negSucc []) (natE (-(i + 1)).toNat)
      | _ => throw (rowText v t)
    else if head == ``BitVec then
      let w ← natLit env (as.getD 0 (natE 0))
      match v with
      | .uint n b | .sint n b =>
        if n == w then return Lean.mkApp2 (.const ``BitVec.ofNat []) (natE w) (natE b.toNat)
        else throw (rowText v t)
      | _ => throw (rowText v t)
    else if head == ``String then
      match v with
      | .str s => return .lit (.strVal s)
      | _ => throw (rowText v t)
    else if head == ``PUnit then
      match v with
      | .unit => return .const ``PUnit.unit us
      | _ => throw (rowText v t)
    else if head == ``Vector then
      let elem := as.getD 0 (natE 0)
      let n ← natLit env (as.getD 1 (natE 0))
      match v with
      | .array _ xs =>
        unless xs.size == n do throw (rowText v t)
        let es ← xs.toList.mapM (valueExpr env elem)
        let arr := Lean.mkApp2 (.const ``Array.mk us) elem (listE us elem es)
        let size := Lean.mkApp2 (.const ``Eq.refl [Lean.Level.one]) (.const ``Nat []) (natE n)
        return Lean.mkApp4 (.const ``Vector.mk us) elem (natE n) arr size
      | _ => throw (rowText v t)
    else if head == ``Prod then
      match v with
      | .tuple xs =>
        unless 2 ≤ xs.size do throw (rowText v t)
        let a ← valueExpr env (as.getD 0 (natE 0)) (xs.getD 0 .unit)
        let rest := if xs.size == 2 then xs.getD 1 .unit else .tuple (xs.extract 1 xs.size)
        let b ← valueExpr env (as.getD 1 (natE 0)) rest
        return Lean.mkApp4 (.const ``Prod.mk us) (as.getD 0 (natE 0)) (as.getD 1 (natE 0)) a b
      | _ => throw (rowText v t)
    else structExpr env t head us as v

  /--
  The row "Another structure": an inductive type with one constructor, no index, and no
  recursion, and not a proposition. The fields take the values of the record in order.
  -/
  partial def structExpr (env : Lean.Kernel.Environment) (t : Lean.Expr) (head : Lean.Name)
      (us : List Lean.Level) (as : Array Lean.Expr) (v : Value) : Except String Lean.Expr := do
    let some (.inductInfo iv) := env.find? head | throw (rowText v t)
    let [ctor] := iv.ctors | throw (rowText v t)
    if iv.numIndices != 0 || iv.isRec then throw (rowText v t)
    if isPropType env t then throw s!"the Lean type `{t}` is a proposition"
    let some (.ctorInfo cv) := env.find? ctor | throw (rowText v t)
    let .record _ fs := v | throw (rowText v t)
    let params := as.extract 0 iv.numParams
    let mut ty := cv.type.instantiateLevelParams cv.levelParams us
    let mut e := Lean.mkAppN (.const ctor us) params
    for p in params do
      match ← whnf env ty with
      | .forallE _ _ b _ => ty := b.instantiate1 p
      | _ => throw (rowText v t)
    for f in fs do
      match ← whnf env ty with
      | .forallE _ d b bi =>
        unless bi == .default do throw s!"a field of `{head}` is not explicit"
        if isPropType env (← whnf env d) then
          throw s!"a field of `{head}` is a proposition"
        let x ← valueExpr env d f
        e := .app e x
        ty := b.instantiate1 x
      | _ => throw s!"the record has more values than `{head}` has fields"
    if let .forallE .. ← whnf env ty then
      throw s!"the record has fewer values than `{head}` has fields"
    return e
end

/-!
The application of the constant `name` to the static values `args` (contracts spec, section 6.2).
The constant has no universe parameter. Each of its first binders, one for each argument, is
explicit, and its type has no head `optParam` or `autoParam`. The checker reduces the type with
the kernel `whnf` before each binder, with the earlier arguments in place.
-/
def applicationExpr (env : Lean.Kernel.Environment) (name : Lean.Name) (args : List Value) :
    Except String Lean.Expr := do
  let some ci := env.find? name | throw s!"`{name}` is not a declaration"
  unless ci.levelParams.isEmpty do throw s!"`{name}` has a universe parameter"
  let mut ty := ci.type
  let mut e : Lean.Expr := .const name []
  for v in args do
    match ← whnf env ty with
    | .forallE _ d b bi =>
      unless bi == .default do throw s!"a binder of `{name}` is not explicit"
      if d.isAppOf ``optParam || d.isAppOf ``autoParam then
        throw s!"a binder of `{name}` has a default value or a tactic"
      let x ← valueExpr env d v
      e := .app e x
      ty := b.instantiate1 x
    | _ => throw s!"`{name}` takes fewer arguments than the attachment gives"
  return e

/-! A constant of the library `Silicon.Contract`, with the dotted name `s` in the library. -/
def contractConst (s : String) : Lean.Expr :=
  .const ((s.splitOn ".").foldl Lean.Name.mkStr `Silicon.Contract) []

/-! The `Expr` of a schema type of the Lean schema, a term of `Silicon.Contract.Ty`. -/
partial def tyExpr : Schema.LeanTy → Lean.Expr
  | .bool => contractConst "Ty.bool"
  | .uint w => .app (contractConst "Ty.uint") (natE w)
  | .sint w => .app (contractConst "Ty.sint") (natE w)
  | .array e n => Lean.mkApp2 (contractConst "Ty.array") (tyExpr e) (natE n)
  | .tuple ts =>
    .app (contractConst "Ty.tuple") (listE [Lean.Level.zero] (contractConst "Ty") (ts.map tyExpr))
  | .enum w p => Lean.mkApp2 (contractConst "Ty.enum") (natE w) (natE p)

/-! The `Expr` of a port of the Lean schema, a term of `Silicon.Contract.Port`. -/
def portExpr (p : Schema.LeanPort) : Lean.Expr :=
  let place := match p.domain with
    | some i => .app (contractConst "Place.domain") (natE i)
    | none => contractConst "Place.comb"
  Lean.mkApp2 (contractConst "Port.mk") (tyExpr p.ty) place

/-! The `Expr` of the Lean schema, a term of `Silicon.Contract.Schema` (section 8.2). -/
def schemaExpr (s : Schema.LeanSchema) : Lean.Expr :=
  let ports (ps : List Schema.LeanPort) :=
    listE [Lean.Level.zero] (contractConst "Port") (ps.map portExpr)
  Lean.mkApp4 (contractConst "Schema.mk") (natE s.domains) (natE s.events) (ports s.inputs)
    (ports s.outputs)

deriving instance Lean.ToExpr for Silicon.Core.Pos
deriving instance Lean.ToExpr for Silicon.Core.Ty
deriving instance Lean.ToExpr for Silicon.Core.UnOp
deriving instance Lean.ToExpr for Silicon.Core.BinOp
deriving instance Lean.ToExpr for Silicon.Core.Pred
deriving instance Lean.ToExpr for Silicon.Core.Expr
deriving instance Lean.ToExpr for Silicon.Core.ResetKind
deriving instance Lean.ToExpr for Silicon.Core.Reset
deriving instance Lean.ToExpr for Silicon.Core.Stmt
deriving instance Lean.ToExpr for Silicon.Core.PortDir
deriving instance Lean.ToExpr for Silicon.Core.Port
deriving instance Lean.ToExpr for Silicon.Core.Dep
deriving instance Lean.ToExpr for Silicon.Core.Module
deriving instance Lean.ToExpr for Silicon.Core.Extern
deriving instance Lean.ToExpr for Silicon.Core.Item
deriving instance Lean.ToExpr for Silicon.Core.Design

/-! The `Expr` of a core design, a term of `Silicon.Core.Design` (section 8.2). -/
def designExpr (d : Core.Design) : Lean.Expr := Lean.toExpr d

end Silicon.Source.Certify
