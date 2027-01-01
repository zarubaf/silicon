-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Target
import Silicon.Source.Eval.Query
import Silicon.Source.Eval.Place
import Silicon.Source.Eval.Scan
import Silicon.Source.Eval.Infer

/-!
The evaluator of slice 1 with the budgets and the cost model of section 5.4 of the front-end
spec. It reads the resolved AST after the pre-check. It evaluates expressions, the bodies of
`comptime fn` and `fn` items, and top-level constants. A value is static, hardware, or a handle
(section 5.1). `Eval.stmt`, `hwStmt`, and `instantiate` run the module statements and the
instantiations.
`Source.Eval.Container` gives the rules of the static containers of slice 2, and
`Source.Eval.Types` the rules of the types as values. Each other module under `Source.Eval`
gives the rules of the code that it holds.

The operators follow v0.1 section 3. These rules of the walk settle open points of slice 1:

- A `Nat` is an `int` value. Only an annotation checks that it is not negative. A `let`
  without an annotation gets the type `Int` for an integer.
- The result of an operand waits while the later operands of its node evaluate. The left
  operand of a binary operator other than `&&` and `||` waits, and so does the first arm of a
  hardware `if`. Each argument of a call, of an instance, of a type family, and of a struct use
  waits. Each element of a literal, the base of an index, and the lower bound of a `comptime
  for` wait too. A waiting result that refers to a static value in a local holds the local
  (`hold`). A mutation of a held local charges the size of the local before the change
  (`held`). The charge is the last step before the change, and it comes once for each mutation.
  The mutations are an assignment, `push`, `pop`, and a write-back. An index whose own index
  changed the local of its base reads an old part. It charges the size of its result after the
  range check, and the result is a new value (`changesOf`).
- A hardware arm and a structural context each start a guard at the current nesting depth
  (section 9.4). `structural` starts these contexts: a type expression, a type index,
  `[T; N]`, `fn (...) -> R`, the first use of a constant, a struct use, and a `mem` depth. A
  `push`, a `pop`, or a write-back on a binding of the depth of the guard changes a binding
  from before it: `S016`. A call nests deeper with a new frame, so a function that the guard
  calls can change its own bindings.
- An element of a list, also through an assignment to `xs[i]` or to a part of it, holds no
  hardware leaf (`S011`). A module argument and the element of `push` hold none either.
- A literal, a record constructor, and an assignment to a part can make a hardware aggregate.
  An assignment that gives a static root a hardware leaf binds the root as a rebind does.
- A receiver call `x.m(a)` is the call of `m` with `x` at the first parameter without a written
  `comptime` mark (section 5.6). Its name `m` charges 1, as the callee name of a call does. `x`
  evaluates first, then the arguments. The copies then charge in the order of the parameters.
- A record literal (F85) evaluates its head as the callee of a constructor, then its entry
  values in written order. Their copies charge, then each entry finds its field and gets its
  typed use in written order (`record`).
- An array comprehension (F90) evaluates its bounds and runs its passes as a `comptime for`
  does. The value of each pass is an element of an array literal, and the values join as the
  elements of that literal (`compr`).
- A `mut` actual resolves its place by the steps of an assignment target, in the evaluation
  order of the arguments. Its copy charges with the other copies, in the order of the
  parameters. The place has exactly the type of the formal, else `S010` at the call. In a
  `comptime fn`, its value is static (`S011`). The formal is a mutable local of the callee.
- `S008` at run time (section 9.1). Each frame has a counter of the open windows of each root,
  with no charge. The place of an assignment, of a `mut` actual, of `push`, and of `pop` opens
  a window of its root after the root resolves, before its steps. A root that is pending
  already is `S008` at the `mut` actual or the assignment. The window of an assignment closes
  after its right side, and the window of a `mut` actual after the last argument of its call.
  Pass 4 rejects each conflict that the syntax shows, so only a call through a function value
  gives this error.
- A function name that is not a callee gives a function value (section 5.1). A generic
  function or a builtin is `S010` at the name, after the charge of its node. The signature then
  evaluates in the scope of the function, and the function type checks its depth and charges its
  size at the name (`fnTy`).
- A constructor call of a function type is `S010` at the call, before its arguments, because
  a constructor needs a hardware data type.
- An enum (slice 3) is a nominal type in the table of enums. Its first use runs the checks of
  section 5.6 in their order, one level deeper, in a structural context (`enumOf`). `T()` of an
  enum is the static enum value with the tag 0 and the payload 0. `==` and `!=` on a type that
  holds an enum are `S010` by the enum flag, after the function flag. A field or a selector of an
  enum is `S010` (`noEnumField`), and so is a call of an enum type with arguments, before they
  evaluate. Each of these texts is normative (section 6.2).
- Another callee than the name of a function item or of a prelude function evaluates once,
  before the arguments. Its result waits while they evaluate. A type gives a constructor
  call. A function value checks the number of its arguments first (`S007` at the call). Then
  the marks of its type select the `mut` actuals, and it runs as a call of its item, found by
  its index. Its callee charges as an expression, and no function name charges. A `comptime fn`
  thus runs in the static mode, and a hardware argument is `S011`. Another value is `S010`.
- A port, a resource, an instance, or a `:=` in a helper runs as in a module body. Two checks
  with no charge come first (section 6.2). Under a guard, it is `S016`, and the text names the
  function of the outermost call under the guard. In the mode of a `comptime fn` or of the
  `eval` command, it is `S011`. A port of a helper belongs to the owner of the caller. Its
  public name has no call frame (section 5.6).
- A static position needs a static value, else `S011` at the node that uses the value. The
  index arguments, the conditions, and the loop bounds are static positions. The arguments at
  a `comptime` parameter, of `static_assert`, of `error`, and of a constructor `T(x)` are too.
  So is the type of `resize` and `reinterpret`.

Hardware values follow v0.1 sections 1 and 3:

- A use that reads a value reads a register, a wire, or an own output by its name. An input of
  a child is never read (`S017`). A memory, an instance, and a domain are not data (`S010`).
- A static `&&` or `||` that does not decide gives its right operand, also a hardware one.
- `Source.Resolve` gives each call node its call site `k`: its number in the pre-order of the
  body of the enclosing item. The call frame is `<fn>$<k>c`. A call outside a body has only
  static values, so it never names hardware.

The cost model. Elaboration charges these units, in evaluation order. A charge is known before
its operation runs. When the fuel cannot pay it, the result is `S015` at the node of the charge.

1. One unit before each expression node, each type node, and each statement. A block is a
   statement: the body of a function, each branch of `comptime if`, each loop iteration, and
   a block statement `{ ... }`. Each block charges its one unit once.
2. A literal makes a value: it charges the size of its value.
3. A unary operator charges the size of its operand. A binary operator charges the sum of the
   sizes of its operands. `*`, `/`, `%`, and `*%` charge their product. A left shift charges
   the size of its result. A right shift reads its operand in full, so it charges the size of
   its operand. `&&`, `||`, and a conditional select a value, so they charge no size.
4. A conversion charges the size of its operand plus the size of its result: `resize`,
   `reinterpret`, and a typed use that makes a finite value from an `Int`.
5. `UInt[w]` and `SInt[w]` charge the size of the type that they make. The other type
   constructors, the joins, and the struct specializations charge by `Source.Eval.Types`.
   `data_bits(T)` charges its node and the size of the width that it copies. The metadata of
   `T` holds the width, so the size of `T` does not count.
6. A copy charges the size of the copied value: each argument, each return, and a binding of a
   reference. The arguments of a function, a prelude function other than `len`, and a
   constructor `T(x)` are copies. `len` only refers to its argument, so it copies nothing.
   Each copy charges after all arguments of the call run. A binding is a `let`, an
   assignment, or a constant. A reference is a name, or a conditional that selects a
   reference. The copy comes before the typed use. The copy of a handle that reads an aggregate
   also charges the size of the read reference: the zero size of its type.
7. The target of an assignment is a place, not an expression, so its root name charges
   nothing. Each step of the place, an index or a selector `.N`, charges 1 before it applies,
   so the charge pays for the walk over the path. The index expressions evaluate and charge.
8. A `comptime for` charges the sum of the sizes of its two bounds for the range. Each
   iteration charges the size of its loop value before it binds it.
9. A hardware operation makes one node and charges 1 plus the number of its operands. Its
   operand trees are shared, not copied. A hardware `&&`, `||`, and `if` are hardware
   operations. A read of a handle and a lift of a static operand only refer, so they charge
   nothing.

The size limit of section 5.4 comes before the charge of each operation that can make a large
value (`over`). An integer operator checks a bound on the bit length of its result (`intBound`,
`shlBits`, `capped`). `+` on strings and a string literal check the byte length, and `push` the
length of the list. `[T; N]` checks its metadata products, and a tuple type and a struct
specialization check a bound of their metadata sums (`Eval.Types`). A value that a type makes
checks the zero size of the type. These values are `T()`, an empty part of a reference, and the
expansion of a place update. A `diagnostic` checks the size of its value. Above the limit, the
result is `S015` at the node of the charge.

The nesting depth counts the active calls, the constants in progress, the struct uses, the enums
in progress, and the top selection. A struct use counts while it binds its parameters and while
its specialization is in progress. A call and a struct use check it after their arguments, and a
constant before it starts. Above the limit, the result is `S015` at the call or at the use of the
constant, the struct, or the enum.

`Eval` is total by the fuel alone. Each recursive function takes a bound, and the first call
gets the fuel as the bound. Each entry function charges one unit before it calls deeper with a
lower bound. Thus the fuel is never above the bound. At the bound 0 the fuel is 0, and the
charge of the entry fails as it does with more bound.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The value of a `:=` binding of the type `t` at `p`, after its typed use. A static scalar becomes
a hardware constant. A static value of another type is empty or has only static leaves, so it
stays static. A hardware value and a hardware aggregate stay as they are.
-/
def sinkValue (p : Pos) (t : Ty) : Val → M Agg
  | .static v =>
    match t with
    | .bool | .uint _ | .sint _ => do return .hw (← lit p v)
    | _ => pure (.static v)
  | .hw h => pure (.hw h)
  | .agg a => pure a
  | v => fail .S010 p s!"{v.text} is not data"

/-!
An element of a literal at `pos` (`element`). In an open builtin argument, an element that reads
an own output to a hardware value is `S011` at `pos` (section 9.4).
-/
def argElement (pos : Pos) (v : Val) : M (Part × Option Pos) := do
  let e ← element pos v
  if let (.value a, _) := e then argHw pos a.val
  return e

/-!
The evaluator. `eval`, `typeExpr`, `stmt`, and `block` are the entry functions. Each charges
one unit, then calls deeper with the bound `n`. The helpers `name`, `spec`, `index`,
`indexBase`, `familySel`, `queryPart`, `params`, `placeAt`, `args`, `ctor`, `actuals`, `invoke`,
`call`, `hwStmt`, `entryDecl`, and `instantiate` get the bound `n` of their caller after its
charge.
They call entry functions, `spec`, which a name of a struct item uses, and the helpers that
`call` and `hwStmt` use.
-/
-- The code generator needs more than the default heartbeats for the cases of this block.
set_option maxHeartbeats 400000 in
mutual
  def eval (b : Nat) (e : Resolve.Expr) : M (Option Out) :=
    match b with
    | 0 => exhausted e.pos
    | n + 1 => do
      charge e.pos 1
      -- The part of a hole position is for this node only (F92).
      let hp := (← read).hole
      withReader (fun c => { c with hole := none }) do
      argNode e.pos fun place => do
      match e with
        | .num p v => let x : Value := .int v; charge p x.size; return some ⟨.static x, false, none⟩
        | .bool p v =>
          let x : Value := .bool v; charge p x.size; return some ⟨.static x, false, none⟩
        | .str p v =>
          if over v.utf8ByteSize then fail .S015 p strLimitText
          let x : Value := .str v; charge p x.size; return some ⟨.static x, false, none⟩
        | .name p x r => return some (← name n p x r)
        | .unary p op a => do
          match ← operand p a (← need a (← eval n a)).value with
          | .static a => return some ⟨.static (← apply p (unary op a)), false, none⟩
          | .hw a => return some ⟨← hwUnary p op a, false, none⟩
          | v => fail .S010 p s!"`{op.text}` does not accept {v.text}"
        | .binary p .land l r | .binary p .lor l r => do
          let op : BinOp := if e matches .binary _ .lor .. then .lor else .land
          match ← operand p l (← need l (← eval n l)).value with
          | .static a => do
            let a ← test p (.static a)
            if a == (op == .lor) then return some ⟨.static (.bool a), false, none⟩
            match ← operand p r (← need r (← eval n r)).value with
            | .hw h =>
              if h.ty == .bool then return some ⟨.hw h, false, none⟩
              else fail .S010 p s!"a condition is a Bool, not {h.ty.text}"
            | v => return some ⟨.static (.bool (← test p v)), false, none⟩
          | a => do
            let b ← operand p r (← need r (← eval n r)).value
            return some ⟨← hwBinary p op a b, false, none⟩
        | .binary p .concat l r => do
          let o ← need l (← eval n l)
          let a ← operand p l o.value
          hold o
          let b ← operand p r (← need r (← eval n r)).value
          release o
          return some ⟨← catOf p l.pos r.pos a b, false, none⟩
        | .binary p op l r => do
          let o ← need l (← eval n l)
          let a ← binOperand p l o.value
          hold o
          let b ← binOperand p r (← need r (← eval n r)).value
          release o
          let (a, b) ← selectPair p op a b
          comparable p op a b
          match a, b with
          | .static a, .static b =>
            if composite a || composite b then
              return some ⟨.static (← containerOp p op a b), false, none⟩
            let (a, b) ← unify p op a b
            return some ⟨.static (← apply p (binary op a b)), false, none⟩
          | a, b =>
            if (op == .eq || op == .ne) && (a matches .agg _ || b matches .agg _) then
              return some ⟨← aggEq p op a b, false, none⟩
            return some ⟨← hwBinary p op a b, false, none⟩
        | .cond p c y no => do
          match ← operand p c (← need c (← eval n c)).value with
          | .hw h =>
            unless h.ty == .bool do fail .S010 p s!"a condition is a Bool, not {h.ty.text}"
            let (a, b) ← withReader (·.guarded .arm) do
              let o ← need y (← eval n y)
              let a ← armData p o.value
              hold o
              let b ← armData p (← need no (← eval n no)).value
              release o
              return (a, b)
            return some ⟨← mux p h a b [y.pos, no.pos], false, none⟩
          | v => if ← test p v then eval n y else eval n no
        | .call p f xs k => call n p f xs 0 k
        | .method p r m f b xs k => do
          let some b := b
            | fail .S007 p s!"`{m.ident.name}` has no parameter without `comptime` for the receiver"
          call n p (.name m.ident.pos m.ident.name f) (r :: xs) b k
        | .index p b xs => do
          if let .name bp _ (.type k) := b then
            charge bp 1
            return some ⟨.static (.type (← structural (index n p k xs))), false, none⟩
          if let .name bp _ (.item i) := b then
            if let some (.struct ..) := (← read).items[i]? then
              charge bp 1
              return some ⟨.static (.type (← spec n p i xs).1), false, none⟩
          let [x] := xs | fail .S010 p "an index of a value has one argument"
          if let .name bp y (.family id _) := b then return some (← familySel n p bp y id x)
          let (o, done) ← indexBase n place p b x
          if done then return some o
          let v ← baseData p o.value
          if v matches .static (.type _) then fail .S007 p "a complete type takes no index"
          let k ← changesOf o
          hold o
          let i ← static x.pos (← need x (← eval n x)).value
          release o
          -- A bit index of a `UInt` makes a new value (F82, section 5.1).
          if let some w := v.uintWidth? then
            return some ⟨← selectBits p v (← bitIndex x.pos w i) 1 true, false, none⟩
          if let .static (.str s) := v then
            return some ⟨.static (← strAt p x.pos s i), false, none⟩
          let r := part o v (← pick p x.pos v i)
          -- An index that changed the root reads an old part: it pays the copy, and the result is
          -- a new value (section 5.4).
          if (← changesOf o) == k then return some r
          charge p r.value.size
          return some ⟨r.value, false, none⟩
        | .field p b f => return some (← fieldPart p (← need b (← onPlace place (eval n b))) f)
        | .range p b h l =>
          return some (← rangeOf (eval n) (do need b (← onPlace place (eval n b))) p b h l)
        | .record p h fs b => return some (← record n p h fs b hp)
        | .compr p i lo hi b => return some ⟨← compr n p i lo hi b hp, false, none⟩
        | .hole p => return some (← hole p hp)
        | .unit p => do charge p Value.unit.size; return some ⟨.static .unit, false, none⟩
        | .tuple p xs => do
          let es ← operands n xs (tuplePart hp) fun x o => argElement x.pos o.value
          match waiting es with
          | some q => return some ⟨.pending q (.tuple p (es.map (·.1))), false, none⟩
          | none => return some ⟨(← tupleOf p (values es)).val, false, none⟩
        | .array p xs => do
          let es ← operands n xs (fun k => elemPart hp k) fun x o => argElement x.pos o.value
          return some ⟨← arrayJoin p es, false, none⟩
        | .select p b q i => do
          let o ← need b (← onPlace place (eval n b))
          let v ← baseData p o.value
          return some (part o v (← select p q i v))
        | .arrayType p t k => structural do
          let e ← typeExpr n t
          let t ← arrayTy p k.pos e (← static k.pos (← need k (← eval n k)).value)
          return some ⟨.static (.type t), false, none⟩
        | .fnType p ps r => structural do
          let qs ← params n ps
          return some ⟨.static (.type (← fnTy p qs (← typeExpr n r))), false, none⟩
        | .variant p _ _ i j xs _ => do
          let t ← enumUse n p i
          let vs ← operands n xs noPart fun _ o => pure o.value
          return some ⟨← variantOf p t j vs, false, none⟩
        | .builtin (.typeOf p x) =>
          return some ⟨.static (.type (← queryTy p (← queryPart n .typeOf x))), false, none⟩
        | .builtin (.typeInfo p x) => do
          -- Steps 2 to 4 of the `@typeInfo` order (section 6.2): the argument under the guard
          -- `arg` and its record, its kind, then the use of `TypeInfo`.
          let r : ArgRec := if (chain x).isSome then .place else .node
          let o ← guardedBy (.arg .typeInfo) <|
            withReader (fun c => { c with arg := some r }) do need x (← eval n x)
          let t ← typeInfoArg x.pos o.value
          let (ti, fs) ← spec n p (Resolve.typeInfoIndex (← read).items.size) []
          return some ⟨.static (← typeInfo p ti fs t), false, none⟩
        | .builtin (.atStruct p x) => do
          -- Steps 2 to 4 of the `@Struct` order (section 6.2): the argument under the guard
          -- `arg` and its record, the copy, then the kind. A `[]` takes its typed use at
          -- `[FieldInfo; 0]`, a use of `FieldInfo` whose errors are at the `@`.
          let r : ArgRec := if (chain x).isSome then .place else .node
          let o ← guardedBy (.arg .struct) <|
            withReader (fun c => { c with arg := some r }) do need x (← eval n x)
          charge p o.value.size
          let xs ← match o.value with
            | v@(.pending _ (.empty _)) => atUse p do
              let (fi, _) ← spec n p (Resolve.fieldInfoIndex (← read).items.size) []
              let _ ← conformVal p (.array fi 0) v
              pure []
            | v => structArg x.pos v
          return some ⟨.static (.type (← generated p xs)), false, none⟩
        | .builtin (.atField p b k) => do
          let o ← need b (← onPlace place (eval n b))
          let c ← changesOf o
          hold o
          let key ← need k (← eval n k)
          release o
          staticValue k.pos "a key of `@field`" key.value
          let r ← fieldOut p b k.pos o (← static k.pos key.value)
          -- A key that changed the root reads an old part: it pays the copy, and the result is a
          -- new value, as for an index (section 5.4).
          if (← changesOf o) == c then return some r
          charge p r.value.size
          return some ⟨r.value, false, none⟩
        | .builtin (.ports p x) => do
          -- Steps 2 to 4 of the `@ports` order (section 6.2): the operand walk, the kind, then
          -- the use of `PortInfo`, which completes `PortKey`.
          let c ← portsArg x.pos (← queryPart n .ports x)
          let (pi, fs) ← spec n p (Resolve.portInfoIndex (← read).items.size) []
          return some ⟨.static (← portsOf p pi fs c), false, none⟩
        | .«match» p x as => do
          let v ← operand x.pos x (← need x (← eval n x)).value
          let t ← scrutTy x.pos v
          let c ← matchArms p t as
          match v with
          | .static s =>
            -- The coverage check passed, so the map or `_` selects an arm of `as`.
            let some j := ((Value.key s).bind (c.keys[·]?)).map (·.1) <|> c.wild.map (·.1)
              | fail .S021 p "the `match` has no arm for its value"
            let some (.mk qs y) := as[j]? | fail .S021 p s!"the `match` has no arm {j}"
            if let .enum _ _ _ _ bits := s then bindArm (.static bits.toNat) (← armBinders qs)
            eval n y
          | v => do
            -- Steps 1 and 2 of a hardware `match` (section 5.4): the marks, then the arms.
            let (sel, y) ← scrutParts x.pos t v
            let keys := c.arms.toList
            let sel ← shared p sel (keys.map List.length).sum
            let bss ← as.mapM fun (.mk qs _) => armBinders qs
            let y ← match y with
              | .hw h => do
                let l := (bss.map fun bs => (bs.map (·.2.1.info.leaves)).sum).sum
                pure (.hw (← shared p h l))
              | y => pure y
            let os ← (as.zip bss).mapM fun (.mk _ e, bs) =>
              withReader (·.guarded .arm) do
                bindArm y bs
                let o ← need e (← eval n e)
                let o := { o with value := ← armData p o.value }
                hold o
                return o
            for o in os do release o
            -- One arm `_` gives its value with no node.
            if let [o] := os then return some o
            let spots := as.map fun (.mk _ e) => e.pos
            return some ⟨← matchHw p sel keys (os.map (·.value)) spots, false, none⟩
  termination_by (b, 3)

  def typeExpr (b : Nat) (t : Resolve.TypeExpr) : M Ty :=
    match b with
    | 0 => exhausted t.pos
    | n + 1 => do
      charge t.pos 1
      structural <| match t with
      | .name p x r => do typeOf p x (← name n p x r).value
      | .index p (.name bp _ (.type k)) xs => do
        charge bp 1
        index n p k xs
      | .index p (.name bp _ (.item i)) xs => do
        charge bp 1
        return (← spec n p i xs).1
      | .index p .. => fail .S007 p "a complete type takes no more index"
      | .unit p => do charge p Ty.unit.size; return .unit
      | .tuple p ts => do tupleTy p (← ts.mapM (typeExpr n))
      | .array p t k => do
        let e ← typeExpr n t
        arrayTy p k.pos e (← static k.pos (← need k (← eval n k)).value)
      | .fn p ps r => do
        let qs ← params n ps
        fnTy p qs (← typeExpr n r)
      | .builtin f => do
        -- Steps 2 and 3 of the type position order (section 6.2): the builtin as an expression
        -- under the record of a builtin argument, then the kind of its value.
        let e := Resolve.Expr.builtin f
        let r : ArgRec := if (chain e).isSome then .place else .node
        let o ← withReader (fun c => { c with arg := some r }) do need e (← eval n e)
        builtinTy f.pos f.builtin o.value
      | .call p _ e => do
        -- Steps 2 and 3 of the type position order of a call (section 6.2): the call as an
        -- expression under the record of a builtin argument, then the kind of its value.
        let o ← withReader (fun c => { c with arg := some .node }) do need e (← eval n e)
        callTy p o.value
  termination_by (b, 3)

  /-- The parameter types of a function type in their order, each with its `mut` mark. -/
  def params (n : Nat) (ps : List Resolve.FnParam) : M (List TyParam) :=
    ps.mapM fun | .mk m q => do return TyParam.mk m (← typeExpr n q)
  termination_by (n + 1, 0)

  /--
  A use of the prelude type family `k` at `p`, in a type or an expression. The base charged its
  node. The arguments evaluate from left to right. `UInt`, `SInt`, and `List` take static
  arguments. A handle type family checks its arguments after they evaluate (`handleTy`), and
  `Instance` takes its module and the typed uses of its arguments (`instanceTy`). `List[Domain]`
  is `S010` before its depth check (`notInside`).
  -/
  def index (n : Nat) (p : Pos) (k : PrimType) (xs : List Resolve.Expr) : M Ty := do
    match k, xs with
    | .instance, .name _ _ (.item i) :: as =>
      instanceTy (fun e => eval n e) (fun t => typeExpr n t) p i as
    | .instance, _ =>
      fail .S007 p (familyArity "Instance" "Instance[M, args]" 1 xs.length)
    | .reg, _ | .wire, _ | .input, _ | .mem, _ =>
      handleTy p k (← operands n xs noPart fun _ o => pure o.value)
    | _, _ =>
      let args ← operands n xs noPart fun _ o => static p o.value
      let t ← lift p (family k args)
      if let .list e := t then
        notInside p t [e]
        bounded p t.depth
      charge p (Value.type t).size
      return t
  termination_by (n + 1, 0)

  /--
  A use of the struct item `i` at `p` with the arguments `xs`, in the table of specializations.
  Each argument is static. Each use binds the parameters in the scope of the struct, one level
  deeper. A literal with `[]` takes the type of its parameter there, as a module argument does.
  The typed uses give the key of the table. The first use evaluates the field types there. The
  key exists only after the parameter types, so a use of the struct while its parameter types
  evaluate is a cycle (`S019`). The prelude struct has no source position, so each error of its
  work reports at `p` (`atUse`). The use gives the type and its fields.
  -/
  def spec (n : Nat) (p : Pos) (i : Nat) (xs : List Resolve.Expr) :
      M (Ty × Array (String × Ty)) := structural do
    let some (.struct _ x ps fs l pre) := (← read).items[i]?
      | fail .S007 p "a complete type takes no index"
    let args ← operands n xs noPart fun _ o => do
      match o.value with
      | v@(.pending ..) => pure v
      | v => do
        staticValue p "a comptime parameter" v
        return .static (← static p v)
    specOf (fun t => typeExpr n t) (fun e => do return (← need e (← eval n e)).value) p i x ps fs
      l pre args
  termination_by (n + 1, 0)

  /--
  The base `b` of the index `x` at `p`. A field base charges its node, then its own base
  evaluates once. `place` passes the record of a place that is a whole builtin argument on to
  the base (`onPlace`). A family of a child selects its entry with the key `x` (`childSel`), and the
  flag of the result is then true: the selection is done. Else `fieldPart` selects from the base,
  as `eval` of the field does.
  -/
  def indexBase (n : Nat) (place : Bool) (p : Pos) (b x : Resolve.Expr) : M (Out × Bool) :=
    match b with
    | .field q c f => do
      charge q 1
      let o ← need c (← onPlace place (eval n c))
      match ← childSel (eval n) p q o f x with
      | some r => return (r, true)
      | none => do
        let r ← fieldPart q o f
        -- The field node has its value here, before the key (section 9.4).
        unless place do argHw q r.value
        return (r, false)
    | b => do return (← need b (← onPlace place (eval n b)), false)
  termination_by (n + 1, 0)

  /--
  The selection `x[k]` of the own family with the binder `id` at the index node `p` (section
  5.6). The index node charged 1, and the name node at `np` charges 1. The key evaluates in a
  structural context, gets the checks of a selection key (`selectionKey`), and selects the entry
  (`entryAt`).
  -/
  def familySel (n : Nat) (p np : Pos) (x : String) (id : Nat) (k : Resolve.Expr) : M Out := do
    charge np 1
    let v ← guardedBy .key do return (← need k (← eval n k)).value
    entryAt p k.pos x id (← selectionKey np k.pos x v)
  termination_by (n + 1, 0)

  /--
  The part of the place `x` of the query `q` (sections 5.4, 6.2, and 9.3). The node charged 1.
  The root resolves with no charge. A local gives its slot and its declared type, if it has one.
  Its steps then run once from the root outward (`queryWalk`). A family root with an index runs
  the selection order. The index node and the name node charge 1 each. Then the key evaluates in
  a structural context of the kind `query` (`selectionKey`, `entryVal`). A bare family is `S010`
  "Family as a value". A `const` item gives its value and its annotation as the declared type
  (`constItem`). A root that names no binding evaluates the whole operand as an ordinary
  expression, in the `raw` context and in a structural context of the kind `query`. Its value has
  no declared type.
  -/
  def queryPart (n : Nat) (q : QueryOp) (x : Resolve.Expr) : M Query := do
    let whole : M Query := do
      let o ← guardedBy (.query q) do need x (← eval n x)
      pure (.value o.value none)
    match chain x with
    | some (.name rp y r@(.local id), sels) => do
      let cur ← match (← get).frame[id]? with
        | some sl => pure (Query.value sl.value (if sl.declared then sl.ty else none))
        | none => do pure (Query.value (← name n rp y r).value none)
      queryWalk (eval n) q cur sels
    | some (.name rp y (.family id _), .index ip ks :: sels) => do
      charge ip 1
      let [k] := ks | fail .S010 ip "an index of a value has one argument"
      charge rp 1
      let v ← guardedBy (.query q) do return (← need k (← eval n k)).value
      let e ← entryVal k.pos y id (← selectionKey rp k.pos y v)
      queryWalk (eval n) q (.value e none) sels
    | some (.name rp y (.family ..), _) => fail .S010 rp (Elab.familyValueText y)
    | some (.name rp y (.item i), sels) => do
      let some (.const cp _ ty v) := (← read).items[i]? | whole
      let (c, t) ← constItem n rp cp y i ty v
      queryWalk (eval n) q (.value (.static c) (some t)) sels
    | _ => whole
  termination_by (n + 1, 2)

  /--
  A use of the enum item `i` at `p`, in the table of enums (`enumOf`). Its tag type, its tag
  values, and its payload types are structural contexts (section 9.4).
  -/
  def enumUse (n : Nat) (p : Pos) (i : Nat) : M Ty := structural do
    let some (.enum ep x tag vs) := (← read).items[i]?
      | fail .S010 p "the enum item is missing"
    enumOf (fun t => typeExpr n t) (fun e => do return (← need e (← eval n e)).value) p i ep
      x.name tag vs
  termination_by (n + 1, 0)

  /--
  The use at `p` of the `const` item `i` with the name `x`, declared at `cp` with the annotation
  `ty` and the value `v` (section 5.6). The first use evaluates it in the table of constants
  (`constant`). The result is the value and the type of the annotation.
  -/
  def constItem (n : Nat) (p cp : Pos) (x : String) (i : Nat) (ty : Resolve.TypeExpr)
      (v : Resolve.Expr) : M (Value × Ty) :=
    constant p x i do
      let t ← typeExpr n ty
      let o ← need v (← eval n v)
      copy cp o
      staticValue cp "a const" o.value
      staticHandle cp "a const" t
      return (← staticAt cp t o.value, t)
  termination_by (n + 1, 0)

  /--
  A name. A constant and a `type` item evaluate at their first use, in the table of constants.
  A struct item is a use of its specialization without arguments, and an enum item a use of the
  enum (`enumUse`). A function item gives a function value. Its signature evaluates in the
  scope of the function, with no locals. It adds no call frame, but it takes a nesting level. A
  signature can name its own function in a call, and the nesting depth ends that cycle. Each
  depth check of the signature reports `S015` at the name. The name makes the value, so a
  binding of it is no copy.
  -/
  def name (n : Nat) (p : Pos) (x : String) : Ref → M Out
    | .local id => do
      match (← get).frame[id]? with
      | some ⟨_, _, .agg (.ref b t), _⟩ =>
        -- An input port refers to its name. The read checks its depth (`readRef`). An empty
        -- one pays its zero, a new static value, so it is no use of the binding.
        let v ← readRef p b t
        return if t.info.leaves = 0 then ⟨v, false, none⟩ else ⟨v, true, some id⟩
      | some s => return ⟨s.value, true, some id⟩
      | _ => fail .S011 p s!"`{x}` is not a static value"
    | .type k => do return ⟨.static (.type (← prim p x k)), true, none⟩
    | .fn _ => fail .S010 p s!"`{x}` is a builtin; a builtin is not a value"
    | .family .. => fail .S010 p (Elab.familyValueText x)
    | .item i => do
      match (← read).items[i]? with
      | some (.const cp _ ty v) => do
        return ⟨.static (← constItem n p cp x i ty v).1, true, none⟩
      | some (.alias _ _ ty) => do
        let (c, _) ← constant p x i do return (.type (← typeExpr n ty), .type)
        return ⟨.static c, true, none⟩
      | some (.struct ..) => do return ⟨.static (.type (← spec n p i []).1), true, none⟩
      | some (.enum ..) => do return ⟨.static (.type (← enumUse n p i)), true, none⟩
      | some (.fn _ _ u ps ret _) => do
        if generic ps ret then fail .S010 p s!"`{x}` is generic; a generic function is not a value"
        let (qs, r) ← nested p <| inFrame none <|
            withReader (fun c => { c with item := i, frame := ⟨none, 0⟩, site := some p }) do
          let qs ← params n (ps.map fun q => .mk (q.mode == .mut) q.ty)
          return (qs, ← typeExpr n ret)
        let _ ← fnTy p qs r
        let f := (← read).itemText u.pos.file u.name
        return ⟨.static (.function i f qs.toArray r), false, none⟩
      | _ => fail .S010 p s!"`{x}` is not a value"
  termination_by (n + 1, 1)

  /--
  The place `target` at `p` (section 5.2). Its root is a `let mut` local, else it is `code` at
  `p`. The place then opens a window of its root (`pend`), and the caller closes it (`shut`).
  Each step runs by `placeStep` and charges 1 before it applies. Then the index of an index step
  evaluates and checks against the live value of the root.
  -/
  def placeAt (n : Nat) (p : Pos) (code : ErrorCode) (target : Resolve.Expr) : M Place := do
    let some (root, sels) := chain target
      | fail code p "the root of a place is a `let mut` local"
    let some (id, slot, x) := ← place root
      | fail code p "the root of a place is a `let mut` local"
    pend p x id
    let (cur, ty, keys, inList) ← placeWalk (eval n) slot.value slot.ty #[] false sels
    return ⟨id, slot, x, ty, cur, keys, inList⟩
  termination_by (n + 1, 0)

  /-- The values of the arguments `xs` in the order of the parameters, by `bound b`. -/
  def args (n b : Nat) (xs : List Resolve.Expr) : M (List Val) := do
    return bound b (← operands n xs noPart fun _ o => pure o.value)
  termination_by (n + 1, 0)

  /--
  The results of `xs` in their order, each after the check `f`. Each result waits while the
  later ones evaluate (`hold`). The operand `k` evaluates at the part `part k` of a reset value
  (F92), which is `none` outside a hole position.
  -/
  def operands (n : Nat) (xs : List Resolve.Expr) (part : Nat → Option HolePart)
      (f : Resolve.Expr → Out → M α) : M (List α) := do
    let os ← xs.zipIdx.mapM fun (x, k) => do
      let o ← need x (← atHole (part k) (eval n x))
      let a ← f x o
      hold o
      return (a, o)
    for (_, o) in os do release o
    return os.map (·.1)
  termination_by (n, 4)

  /--
  A constructor call at `p`: the callee result `o` gives a type, and `xs` are its arguments. The
  callee waits while the arguments evaluate. A function type, an enum with arguments, and a
  handle type (`notHandle`) are `S010` at the call, before the arguments evaluate.
  -/
  def ctor (n : Nat) (p : Pos) (o : Out) (b : Nat) (xs : List Resolve.Expr) :
      M (Option Out) := do
    let .static (.type t) := o.value | fail .S010 p s!"{o.value.text} is not a function"
    if t matches .fn .. then fail .S010 p s!"a constructor needs a hardware data type, not {t.text}"
    if t matches .enum .. && !xs.isEmpty then
      fail .S010 p (s!"`{t.text}` is an enum, so `{t.text}(...)` takes no arguments; construct " ++
        s!"a variant such as `{t.text}::V(...)`, or write `{t.text}()` for the zero")
    notHandle p t
    match t, xs with
    | t, [] => return some ⟨.static (← zero p t), false, none⟩
    | t@(.struct ..), xs =>
      let some fs := (← get).specs.parts t
        | fail .S010 p s!"{t.text} has no specialization"
      if fs.size != xs.length then
        fail .S007 p (Check.structArity fs.size xs.length)
      hold o
      let vs ← args n b xs
      release o
      charge p (vs.map Val.size).sum
      return some ⟨(← recordOf p t (fs.toList.map (·.2)) (xs.map (·.pos)) vs).val, false, none⟩
    | t, [x] =>
      hold o
      let a ← need x (← eval n x)
      release o
      charge p a.value.size
      -- `T(n)` is a typed use of a select of integers (section 5.1).
      if let .pending _ (.select q kw cs ps as) := a.value then
        return some ⟨(← selectUse p t q kw cs ps as).val, false, none⟩
      return some ⟨.static (← conform p t (← static p a.value)), false, none⟩
    | _, _ => fail .S007 p "a constructor takes 0 or 1 argument(s)"
  termination_by (n + 1, 1)

  /--
  A record literal at `p` with the head `h`, the entries `fs` in written order, and the base `b`
  (F85, section 5.6). The head evaluates as the callee of a constructor and needs a struct type,
  else `S010` "Record literal of no struct". It waits while the entry values and then the base
  evaluate, and each value waits while the later ones evaluate (`operands`). Then their copies
  charge, and `recordLit` runs the checks and the construction. At the part `hp` of a reset
  value, each entry value and the base evaluate at their parts (`entryParts`, F92). The base then
  keeps only its holes of the fields without an entry (`baseHoles`).
  -/
  def record (n : Nat) (p : Pos) (h : Resolve.Expr) (fs : List Resolve.RecordEntry)
      (b : Option Resolve.Expr) (hp : Option HolePart) : M Out := do
    let o ← need h (← eval n h)
    let .static (.type t@(.struct ..)) := o.value
      | fail .S010 h.pos (noStructText (strText (h.source.print Print.postfixLevel)))
    let some ts := (← get).specs.parts t | fail .S010 p s!"{t.text} has no specialization"
    let parts ← entryParts hp t fs
    -- At a hole position, an entry `f: _` without a field `f` is `S010` "No field" (F92).
    if hp.isSome then
      for f in fs do
        if f.value matches .hole _ then
          let _ ← fieldBy f.name.pos ((← read).field f.name.pos) f.name.name t t.text
    let start := (← get).holes.size
    hold o
    let vs ← operands n (fs.map (·.value) ++ b.toList) (fun k => parts[k]?.join) fun _ o =>
      return (o.value, (← get).holes.size)
    release o
    charge p (vs.map (·.1.size)).sum
    let es := (fs.zip vs).map fun (f, (v, _)) => (f.name, f.value.pos, v)
    let base := match b, vs.drop fs.length with
      | some x, [(v, _)] => some (x.pos, v)
      | _, _ => none
    let r ← recordLit p t ts es base
    if let (some hq, some _) := (hp, b) then
      baseHoles hq.path ts fs (((vs.take fs.length).getLast?.map (·.2)).getD start)
    return ⟨r.val, false, none⟩
  termination_by (n + 1, 1)

  /--
  An array comprehension at `p` with the binder `i`, the bounds `lo` and `hi`, and the body `b`
  (ADR 0055, F90). The bounds evaluate as the bounds of a `comptime for` statement, `lo` first,
  and the range charges the sum of their sizes. Each pass then charges the size of its loop value
  and binds it (`iteration`), charges 1 for its element, and evaluates the body. The value of a
  pass waits while the later passes evaluate, as an element of a literal does. Then the values
  join as the elements of an array literal (`arrayJoin`). No pass gives `[]`. At the part `hp` of
  a reset value, the body of the pass `k` is at the part of the element `k` (F92).
  -/
  def compr (n : Nat) (p : Pos) (i : Binder) (lo hi b : Resolve.Expr) (hp : Option HolePart) :
      M Val := do
    let o ← need lo (← eval n lo)
    let a ← int p o.value
    hold o
    let z ← int p (← need hi (← eval n hi)).value
    release o
    let count ← range p a z
    let mut v := a
    let mut es : Array ((Part × Option Pos) × Out) := #[]
    for k in [0:count] do
      let e ← iteration p i v do
        charge p 1
        let o ← need b (← atHole (elemPart hp k) (eval n b))
        let e ← argElement b.pos o.value
        hold o
        return (e, o)
      es := es.push e
      v := v + 1
    for (_, o) in es do release o
    arrayJoin p (es.toList.map (·.1))
  termination_by (n + 1, 1)

  /--
  The actuals of the arguments `xs` of a function item, in their evaluation order. The mark of
  an argument in `muts` makes it a `mut` actual, which resolves its place by the steps of an
  assignment target. Its window stays open until the last argument evaluates. Each other
  argument evaluates, and its result waits while the later arguments evaluate.
  -/
  def actuals (n : Nat) (xs : List Resolve.Expr) (muts : List Bool) : M (List Actual) := do
    let acts ← (xs.zip muts).mapM fun (x, m) => do
      if m then return (Actual.place (← placeAt n x.pos .S008 x), none)
      else
        let o ← need x (← eval n x)
        hold o
        return (Actual.value o.value, some o)
    for (a, o) in acts do
      if let some o := o then release o
      if let .place pl := a then shut pl.id
    return acts.map (·.1)
  termination_by (n + 1, 1)

  /--
  The run at `p` of the function item `i` with the actuals `acts`, in the order of the
  parameters `ps`. It runs in the call frame `<fn>$<k>c` of the call site `k`: the copy-in of
  each actual, then the body `body` at `ip` with the return type `ret`. The write-backs of its
  `mut` actuals then run in the frame of the caller. The typed use of each parameter gives its
  `S010` texts the note in `notes`, if there is one (`noted`). `c` is true for a `comptime fn`.
  The call sets the mode when it names no function and `c` holds, and it records `i` in a guard
  without a record (section 9.4). It sets `call` to the number of its frame (section 6.2). Each is
  O(1), and the return of the call ends each.
  -/
  def invoke (n : Nat) (p : Pos) (i k : Nat) (c : Bool) (u : Ident) (ps : List Resolve.Param)
      (ret : Resolve.TypeExpr) (ip : Pos) (body : List Resolve.Stmt) (acts : List Actual)
      (notes : List (Option Note)) : M (Option Out) := do
    let ctx ← read
    let (r, outs) ← nested p <| inFrame none do
      let (path, fr) ← frameOf u.name (ctx.syms.items.getD i 0) (.call k)
      withReader (fun x => { x with
          item := i, frame := fr, calls := (u.name, p) :: x.calls, call := fr.id,
          mode := x.mode <|> (if c then some (.static i) else none),
          guard := x.guard.map fun g => { g with callee := g.callee <|> some i } }) do
        for ((q, a), nt) in (ps.zip acts).zip notes do
          let t ← typeExpr n q.ty
          noted nt (copyIn p c q t a)
        let rt ← typeExpr n ret
        let o ← withReader (fun c => { c with ret := some rt }) (block n ip body)
        return (← result p path u.name o, ← finals ps acts)
    writeBack p outs
    return some ⟨r, false, none⟩
  termination_by (n + 1, 0)

  /--
  A call of a function item, a prelude function, a function value, or a type. The callee `f`
  evaluates once, before the arguments, and its result selects the call. The arguments `xs` are
  in their evaluation order, and the first binds at the parameter `b` (`bound`). A function item
  runs in the call frame of the call site `k` (`invoke`). A `mut` actual resolves its place in
  the evaluation order of the arguments. A function item selects its form by the number of its
  arguments (`itemCall`, ADR 0043). A function value checks the number of
  arguments before they evaluate (`S007`), and its callee waits while they evaluate. The `mut`
  marks of its type select the `mut` actuals. It then runs as a call of its function item.
  Another value that is not a type is `S010` at the call (`ctor`).
  -/
  def call (n : Nat) (p : Pos) (f : Resolve.Expr) (xs : List Resolve.Expr) (b k : Nat) :
      M (Option Out) := do
    let callee ← match f with
      | .name fp g (.item i) => do
        match (← read).items[i]? with
        | some (.fn ip c u ps ret body) => do
          charge fp 1
          pure (Callee.item g i ip c u ps ret body)
        | _ => pure (Callee.value (← need f (← eval n f)))
      | .name fp g (.fn h) => do
        charge fp 1
        pure (Callee.prim g h)
      | _ => pure (Callee.value (← need f (← eval n f)))
    match callee with
    | .item g i ip c u ps ret body =>
      itemCall p g i ps xs.length b (actuals n xs) (do let _ ← args n b xs)
        (invoke n p i k c u ps ret ip body)
    | .prim g .push =>
      let [l, x] := xs | fail .S007 p s!"`{g}` takes 2 argument(s), but it has {xs.length}"
      let pl ← placeAt n l.pos .S008 l
      let o ← need x (← eval n x)
      shut pl.id
      pushOnto p x.pos g pl o.value
    | .prim g .pop =>
      let [l] := xs | fail .S007 p s!"`{g}` takes 1 argument(s), but it has {xs.length}"
      let pl ← placeAt n l.pos .S008 l
      shut pl.id
      popFrom p g pl
    | .prim _ .reset => resetOf p (xs.head?.map (·.pos)) (← args n b xs)
    | .prim g h =>
      if h.port then portCall p g h (← args n b xs) (responseTy (fun t => typeExpr n t) p)
      else primCall p g h (← args n b xs)
    | .value o =>
      let .static (.function i g qs _) := o.value | ctor n p o b xs
      if qs.size != xs.length then
        fail .S007 p s!"`{g}` takes {qs.size} argument(s), but it has {xs.length}"
      let some (.fn ip c u ps ret body) := (← read).items[i]?
        | fail .S010 p s!"`{g}` is not a function"
      hold o
      let acts ← actuals n xs (qs.toList.map fun (.mk m _) => m)
      release o
      invoke n p i k c u ps ret ip body (bound b acts) (ps.map fun _ => none)
  termination_by (n + 1, 2)

  /-- A statement. The result is the value of a `return`. -/
  def stmt (b : Nat) (s : Resolve.Stmt) : M (Option Val) :=
    match b with
    | 0 => exhausted (s.pos)
    | n + 1 => do
      charge (s.pos) 1
      match s with
      | .local p m b ty v => do
        let t ← ty.mapM (typeExpr n)
        let o ← need v (← eval n v)
        let x ← match t with
          | some t => typedUse p t o.ref o.value .binding
          | none => do
            copy p o
            known o.value
            pure o.value
        -- A `let` with the binder `_` discards its value: no name and no binding (F91).
        if b.name.name == "_" then return none
        let x ← named p b.id b.name.name x
        bindLocal b.id ⟨t <|> x.ty?, m, x, t.isSome⟩
        return none
      | .assign p target v => do
        let pl ← placeAt n p .S010 target
        let o ← need v (← eval n v)
        shut pl.id
        let y ← match pl.ty with
          | some t => typedUse p t o.ref o.value .binding
          | none => heldUse p pl.part o
        store p v.pos pl y
        return none
      | .ret p v => do
        let some rt := (← read).ret | fail .S006 p "only a function has `return`"
        let some v := v | fail .S010 p s!"`return` needs a value of {rt.text}"
        let o ← need v (← eval n v)
        return some (← typedUse p rt true o.value .value)
      | .ctIf p c yes no => do
        if ← test p (← need c (← eval n c)).value then block n p yes
        else match no with
          | some ss => block n p ss
          | none => return none
      | .ctFor p i lo hi body => do
        let o ← need lo (← eval n lo)
        let a ← int p o.value
        hold o
        let z ← int p (← need hi (← eval n hi)).value
        release o
        let count ← range p a z
        -- The charge of the loop value `v` also pays the work of the next value `v + 1`.
        let mut v := a
        for _ in [0:count] do
          if let some r ← iteration p i v (block n p body) then return some r
          v := v + 1
        return none
      | .block _ ss => do
        for s in ss do
          if let some r ← stmt n s then return some r
        return none
      | .expr _ v => do
        if let some o ← eval n v then known o.value
        return none
      | .connect p .. | .reg p .. | .wire p .. | .mem p .. | .inst p .. | .input p ..
      | .output p .. => do
        hwCheck p s
        hwStmt n s
        return none
      | .alias _ x ty => do
        bindLocal x.id ⟨some .type, false, .static (.type (← typeExpr n ty)), true⟩
        return none
  termination_by (b, 3)

  /-- A block at `pos`. It charges as a statement. -/
  def block (b : Nat) (pos : Pos) (ss : List Resolve.Stmt) : M (Option Val) :=
    match b with
    | 0 => exhausted pos
    | n + 1 => do
      charge pos 1
      for s in ss do
        if let some r ← stmt n s then return some r
      return none
  termination_by (b, 3)

  /--
  A hardware statement: a port, a register, a wire, a memory, a `:=` binding, or an `instance`
  (`Source.Eval.Inst`). `stmt` charged it and checked the guard and the mode. A port without a
  key has its binder as its public name. A port with an `as` key evaluates its type, then its key
  in a structural context of the kind `name`, which is static (`S011`). `Elab.keyed` does the
  rest of the port order of section 6.2.
  -/
  def hwStmt (n : Nat) (s : Resolve.Stmt) : M Unit :=
    match s with
    | .input p x (.indexed k) ty dm | .output p x (.indexed k) ty dm =>
      entryDecl n p (s matches .input ..) x k ty dm
    | .input p x (.keyed k) ty dm | .output p x (.keyed k) ty dm => do
      let input := s matches .input ..
      let t ← Elab.dataType p (← typeExpr n ty)
      let v ← guardedBy .name do return (← need k (← eval n k)).value
      Elab.keyed p input x t k.pos (← static k.pos v) fun y key =>
        declDomain n p true (Elab.portKind input) (entryText y key) dm
    | .input p x .scalar ty dm | .output p x .scalar ty dm => do
      let input := s matches .input ..
      let t ← Elab.dataType p (← typeExpr n ty)
      if (← read).mode matches some (.ext _) then Elab.externPort ty.pos x.name t
      let v ← Elab.port p input x.name.name ((← read).binder x.id) t none
        (declDomain n p true (Elab.portKind input) x.name.name dm)
      bindLocal x.id ⟨some t, false, v, true⟩
    | .reg p x ty dm init => do
      if (← get).inst.work.body.domains.isEmpty then
        fail .S017 p ("a combinational module has no register; remove `domains()` from the " ++
          "module, or move the register to a clocked module")
      let t ← Elab.dataType p (← typeExpr n ty)
      let j := (← declDomain n p true "register" x.name.name dm).getD 0
      -- A register without a reset value skips the steps of the value (section 5.6). The value
      -- is at the part of the whole register, and it gives the paths of its holes (F92).
      let (v, free) ← match init with
        | none => pure (none, #[])
        | some e => do
          let outer := (← get).holes
          modify fun s => { s with holes := #[] }
          let o ← need e (← atHole (some ⟨some t, []⟩) (eval n e))
          let free := (← get).holes
          modify fun s => { s with holes := outer }
          copy p o
          pure (some (← staticAt p t o.value), free)
      let path ← fresh x.id x.name.name
      let free := free.toList.map fun q => { path with inner := q ++ path.inner }
      Elab.modifyBody fun b => { b with regs := b.regs.push ⟨path, t, v, free, p, j⟩ }
      bindLocal x.id ⟨some (.reg t), false, ← Elab.resource .reg path t p x.name.name, true⟩
    | .wire p x ty dm => do
      let t ← Elab.dataType p (← typeExpr n ty)
      let j ← declDomain n p false "wire" x.name.name dm
      let path ← fresh x.id x.name.name
      Elab.modifyBody fun b => { b with wires := b.wires.push ⟨path, t, p, j⟩ }
      bindLocal x.id ⟨some (.wire t), false, ← Elab.resource .wire path t p x.name.name, true⟩
    | .mem p x w d dm => do
      if (← get).inst.work.body.domains.isEmpty then
        fail .S017 p ("a combinational module has no memory; remove `domains()` from the " ++
          "module, or move the memory to a clocked module")
      let t ← memWord p (← typeExpr n w)
      let k ← memDepth p (← structural do return (← need d (← eval n d)).value)
      let j := (← declDomain n p true "memory" x.name.name dm).getD 0
      let path ← fresh x.id x.name.name
      let id := (← get).naming.mems.size
      let m : Mem :=
        { name := x.name.name, path := path, word := t, depth := k, pos := p, domain := j }
      modify fun s => { s with naming.mems := s.naming.mems.push m }
      bindLocal x.id ⟨none, false, .handle (.mem id path t k), true⟩
    | .connect p tgt v => do
      let t ← target (eval n) tgt
      let o ← need v (← eval n v)
      let ty := t.piece.ty
      Elab.bindTarget p t (← sinkValue p ty (← typedUse p ty o.ref o.value .value))
    | .inst p u _ i xs map => do
      let tvs ← arguments (eval n) (typeExpr n) p i xs
      let some (.module _ m _ ds _ _ _) := (← read).items[i]?
        | fail .S010 p "an instance needs a module"
      if (← get).inst.work.body.domains.isEmpty && !ds.isEmpty then
        fail .S017 p (s!"a combinational module has no clocked child `{m.name}`; remove " ++
          "`domains()` from the module, or move the instance to a clocked module")
      let js ← domainMap n p m.name ds map
      let (c, _) ← instantiate n p i tvs
      let path ← fresh u.id u.name.name
      let k := (← get).inst.work.body.children.size
      Elab.modifyBody fun b =>
        { b with children := b.children.push ⟨path, c, p, u.name.name, js⟩ }
      -- The converted arguments paid for their sizes, so the type adds no charge.
      let t := Ty.inst i (Package.mark ((← read).package m.pos.file) m.name) (tvs.map (·.2)).toArray
      bindLocal u.id ⟨none, false, .handle (.inst k path c t), true⟩
    | _ => pure ()
  termination_by (n, 6)

  /--
  The declaration of the entry `k` of the family `x` at `p` (section 6.2, entry order). The
  statement charged 1. The key evaluates in a structural context and is static (`S011`), then it
  gets its typed use (`familyKey`). The type gets the checks of a scalar port, and then the entry
  exists (`Elab.entry`), with the domain of its annotation `dm` (`declDomain`).
  -/
  def entryDecl (n : Nat) (p : Pos) (input : Bool) (x : Binder) (k : Resolve.Expr)
      (ty : Resolve.TypeExpr) (dm : Option Resolve.Expr) : M Unit := do
    let v ← guardedBy .key do return (← need k (← eval n k)).value
    let key ← Elab.familyKey k.pos (← static k.pos v)
    let t ← Elab.dataType p (← typeExpr n ty)
    let _ ← Elab.entry p input x.name.name ((← read).binder x.id) key t none
      (declDomain n p true (Elab.portKind input) (entryText x.name.name (some key)) dm)
  termination_by (n, 5)

  /--
  The domain map of an `instance` at `p` of the child `c` with the formals `ds` (section 6.2,
  domain map order). The result is the parent domain of each formal, in clause order. Without a
  `with` clause, a child with one formal takes the default domain of a parent with one domain
  (`Elab.unmapped`). A written map gives no default. Each entry in source order checks its formal
  (`Elab.mapFormal`), then its name charges as an expression node, and its value is a domain
  (`Elab.mapped`). Then each formal needs an entry (`Elab.mapComplete`).
  -/
  def domainMap (n : Nat) (p : Pos) (c : String) (ds : List Binder)
      (map : Option (List (Ident × Resolve.Expr))) : M (List Nat) := do
    match map with
    | none =>
      if let some f := Elab.unmapped (← get).inst.work.body.domains ds then
        fail .S024 p (Elab.missingMapText f.name.name c)
      return ds.map fun _ => 0
    | some es =>
      let formals : Std.HashMap String Unit := ds.foldl (fun t d => t.insert d.name.name ()) {}
      let mut got : Std.HashMap String Nat := {}
      for (f, e) in es do
        Elab.mapFormal c formals got f
        got := got.insert f.name (← Elab.mapped f.name e.pos (← need e (← eval n e)).value)
      Elab.mapComplete p c ds got
  termination_by (n, 4)

  /--
  The declared domain of a declaration at `p` of the kind `k` with the name `x` and the
  annotation `dm` (section 5.6, annotation order). The name of an annotation charges as an
  expression node, and its value is a domain (`Elab.annotated`). Without an annotation, the
  default domain applies (`Elab.defaultDomain`). A port, a register, and a memory `req` one.
  -/
  def declDomain (n : Nat) (p : Pos) (req : Bool) (k x : String) (dm : Option Resolve.Expr) :
      M (Option Nat) := do
    match dm with
    | some e => return some (← Elab.annotated e.pos (← need e (← eval n e)).value)
    | none => Elab.defaultDomain p req k x
  termination_by (n, 4)

  /--
  The instantiation of the module item `i` with the converted arguments `tvs` and their
  parameter types, for the statement at `pos`. The parameters bind to them with no charge. The
  result is its interface and its index among the done instantiations.

  An extern runs its body at each `instance`, in the mode `static` of the extern, with its
  external name as the emitted name (section 5.6). Its outputs need no binding. Then come the
  checks of its entry (`Elab.externChecks`), the charge of the external name, the ports against
  an earlier extern of the key, and the emission.
  -/
  def instantiate (n : Nat) (pos : Pos) (i : Nat) (tvs : List (Ty × Value)) :
      M (Iface × Nat) := do
    let some (.module mp m ps ds body ext attach) := (← read).items[i]?
      | fail .S010 pos "an instance needs a module"
    if let some key := ext then
      let x := key.entry
      let parent := (← get).inst.work
      let naming := (← get).naming
      modify fun t => { t with
        inst.work := { body := { domains := ds.map fun (d : Binder) => d.name.name },
                       owner := i },
        naming := {} }
      let (_, used) ← measure do
        nested pos <| inFrame none <| withTheReader Ctx (fun c =>
            { c with item := i, frame := ⟨none, 0⟩, inst := x.name, calls := [], call := 0,
                     mode := some (.ext i) }) do
          for (d, j) in ds.zipIdx do
            bindLocal d.id ⟨none, false, .handle (.domain j d.name.name), true⟩
          let _ ← block n mp body
        modify fun t => { t with naming }
      let w := (← get).inst.work
      modify fun t => { t with inst.work := { parent with spent := parent.spent + used } }
      let names := ds.map (·.name.name)
      Elab.externChecks pos m.name names x w.body
      charge pos x.name.utf8ByteSize
      let c := { Elab.iface ⟨x.name, []⟩ w.body {} w.publics with ext := some x }
      let s := (← get).inst
      match s.externs[x.key]? with
      | some (k, b, sig) =>
        unless sig == Elab.externSig names c do fail .S019 pos (Elab.twoIfacesText x.key b)
        match s.done[k]? with
        | some d => return (d.iface, k)
        | none => fail .S019 pos s!"the extern `{m.name}` is not in the table"
      | none =>
        if let some (.module y b) := s.names[x.name]? then
          fail .S019 pos (Elab.externalTakenText x.name x.key y b)
        let k := s.done.size
        let pkg := (← read).package m.pos.file
        modify fun t => { t with
          inst.names := t.inst.names.insert x.name (.extern x.key pos),
          inst.externs := t.inst.externs.insert x.key (k, pos, Elab.externSig names c),
          inst.done := t.inst.done.push
            ⟨⟨.ofPackage pkg, m.name, []⟩, c, w.body, used, mp, none⟩ }
        return (c, k)
    let id : InstantiationId := ⟨.ofPackage ((← read).package m.pos.file), m.name, tvs.map (·.2)⟩
    let key ← Elab.serialize pos id
    let s := (← get).inst
    match s.table[key]? with
    | some .inProgress =>
      fail .S019 pos (s!"the instantiation of `{m.name}` depends on itself, with the same " ++
        "arguments; change an argument at each level, and end the recursion with a `comptime if`")
    | some (.done k) =>
      match s.done[k]? with
      | some d => return (d.iface, k)
      | none => fail .S019 pos s!"the instantiation of `{m.name}` is not in the table"
    | none => nested pos do
      let ctx ← read
      let pkg := ctx.package m.pos.file
      let pre := if pkg == 0 then none else ctx.prefixes[pkg - 1]?
      let name := moduleName ctx.digest id pre key
      charge pos (byteSize name)
      let text := encode name
      match s.names[text]? with
      | some (.extern k b) => fail .S019 pos (Elab.moduleOfExternText text m.name k b)
      | some (.module ..) =>
        fail .S019 pos s!"two instantiations have the emitted name `{text}`"
      | none => pure ()
      let parent := s.work
      let naming := (← get).naming
      modify fun t => { t with
        inst.table := t.inst.table.insert key .inProgress,
        inst.names := t.inst.names.insert text (.module m.name pos),
        inst.work := { body := { domains := ds.map fun (d : Binder) => d.name.name },
                       owner := i },
        naming := {} }
      let ((made, line), used) ← measure do
        let line ← inFrame none <| withTheReader Ctx (fun c =>
            { c with item := i, frame := ⟨none, 0⟩, inst := text, calls := [], call := 0 }) do
          for (q, t, v) in ps.zip tvs do
            bindLocal q.name.id ⟨some t, false, .static v, true⟩
          for (d, j) in ds.zipIdx do
            bindLocal d.id ⟨none, false, .handle (.domain j d.name.name), true⟩
          -- The arguments of an attachment run before the first statement (section 6.2).
          let line ← attach.mapM fun a => do
            let ids := (← read).ids
            let mut parts : Array String := #[]
            let mut applied : Array Elab.Applied := #[]
            for (kind, app) in [("contract", a.contract), ("proof", a.proof)] do
              let mut xs : Array String := #[]
              let mut vs : Array Value := #[]
              for x in app.args do
                let v ← static x.pos (← structural do return (← need x (← eval n x)).value)
                unless Elab.contractArg v do
                  fail .S010 x.pos (Elab.contractArgText (Val.static v).about)
                charge x.pos v.measureCharge
                let s := Value.serialize ids v
                charge x.pos s.utf8ByteSize
                xs := xs.push s
                vs := vs.push v
              parts := parts.push (Elab.applicationText kind ids app.package app.name xs.toList)
              applied := applied.push ⟨app.pos, app.package, app.name, vs.toList⟩
            return ({ pos := a.pos, line := Print.node "attachment" parts.toList,
                      contract := applied[0]!, proof := applied[1]! } : Elab.Attached)
          let _ ← block n mp body
          return line
        Elab.bindings
        let made := (← get).naming
        modify fun t => { t with naming }
        return (made, line)
      let w := (← get).inst.work
      let body := { w.body with lets := made.lets, mems := made.mems }
      let c := Elab.iface name body (((← read).syms.families[i]?).getD {}) w.publics
      let k := (← get).inst.done.size
      modify fun t => { t with
        inst.table := t.inst.table.insert key (.done k),
        inst.done := t.inst.done.push ⟨id, c, body, used - w.spent, mp, line⟩,
        inst.work := { parent with spent := parent.spent + used } }
      return (c, k)
  termination_by (n, 4)
end

/-!
The context and the state of an elaboration with the budget `budget`, and with the scan `top`
of its top expression. The digest function is `Names.sha16`, and the context has no package.
`Elab.observe` sets its own digest function and packages, and `observeExpr` sets the packages.
-/
def start (budget : Budget) (items : Array Resolve.Item) (top : Scan) : Ctx × St :=
  let syms := symbols items ((items.map scanItem).push top) (items.map scanRest)
  (⟨items, budget.depth, 0, none, 0, syms, ⟨none, 0⟩, [], none, none, none, none, "-", [], 0,
    Names.sha16, #[], #[], #[], none, Resolve.forms items, none⟩,
   ⟨budget.fuel, Array.replicate items.size .notStarted, {}, {}, {}, {}, {}, {}, {}, #[], {}, #[]⟩)

/-!
Runs `act` with the budget. The result has the used fuel. The records come with both outcomes:
an error keeps the records before it (section 8.2).
-/
def observeRun (budget : Budget) (items : Array Resolve.Item) (act : Nat → M α)
    (top : Scan := {}) : Array Record × Except Error (α × Nat) :=
  let (ctx, st) := start budget items top
  match act budget.fuel ctx st with
  | .ok (a, s) => (s.records, .ok (a, budget.fuel - s.fuel))
  | .error e => (e.records, .error e.err)

/-! Runs `act` with the budget, without the records. -/
def run (budget : Budget) (items : Array Resolve.Item) (act : Nat → M α) (top : Scan := {}) :
    Except Error (α × Nat) :=
  (observeRun budget items act top).2

/-!
The value of a static expression in the file scope, the used fuel, and the records. The
expression has the symbols of the entry after the items. It belongs to no instantiation, so it
runs in the mode of the `eval` command (section 9.4). `ids` holds the `PackageId` of each package
in index order, so a record charges the full package token (section 7.1). `files` is the file
table of the workspace, so a record charges its file field (section 8.2).
-/
def observeExpr (budget : Budget) (items : Array Resolve.Item) (e : Resolve.Expr)
    (ids : Array Package.Id) (files : Array Package.FileInfo) :
    Array Record × Except Error (Value × Nat) :=
  observeRun budget items (top := scanTop e) fun n =>
    withReader (fun c => { c with item := items.size, mode := some .eval, ids, files }) do
      static e.pos (← need e (← eval n e)).value

/-! The value of a static expression in the file scope and the used fuel, without the records. -/
def evalExpr (budget : Budget) (items : Array Resolve.Item) (e : Resolve.Expr)
    (ids : Array Package.Id) (files : Array Package.FileInfo) : Except Error (Value × Nat) :=
  (observeExpr budget items e ids files).2

end Silicon.Source.Eval
