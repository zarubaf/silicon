-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Target
import Silicon.Source.Eval.Query
import Silicon.Source.Eval.Place
import Silicon.Source.Eval.Scan

/-!
The evaluator of slice 1 with the budgets and the cost model of section 5.4 of the front-end
spec. It reads the resolved AST after the pre-check. It evaluates expressions, the bodies of
`comptime fn` and `fn` items, and top-level constants. A value is static, hardware, or a handle
(section 5.1). `Eval.stmt`, `hwStmt`, and `instantiate` run the module statements and the
instantiations.
`Source.Eval.Container` gives the rules of the static containers of slice 2, and
`Source.Eval.Types` the rules of the types as values.

The operators follow v0.1 section 3. These rules settle the open points of slice 1:

- A static `Int` or `Nat` value takes a finite type at a typed use, if it fits (`S012`). The
  typed uses are an annotation, an assignment, an argument, a return, a constant, `T(n)`, and
  an operand of `+%`, `-%`, `*%`, `&`, `|`, `^`, or a comparison with a finite operand.
- A `Nat` is an `int` value. Only an annotation checks that it is not negative. A `let`
  without an annotation gets the type `Int` for an integer.
- A string is a static sequence of Unicode scalars. `+` joins two strings and charges the sum
  of their sizes. `==` and `!=` compare two strings, and no ordering takes them. Types compare
  the same way.
- `s[i]` and `len(s)` scan the string, so they charge its size (section 5.4). `str(n)` charges
  the copy of `n`, the square of the size of `n`, and then the size of its result.
- `List[T]` charges its size after its depth check. `list(T)` charges the copy of `T`, checks
  the depth of the empty list, and charges 1 for it.
- `push(xs, x)` and `pop(xs)` change the place `xs` directly, with no copy of the list. The
  place resolves first, by the steps of an assignment target, and then `x` evaluates. The place
  must hold a list (`S010`). `pop` of an empty list is `S013`. Then each checks the mutation
  rule (`S016`). `push` then makes the typed use of `x` at the element type, and a hardware
  element is `S011`. It checks the new depth of the root from the element and the number of
  steps of the place (`S015`). Each charges the
  size of the element before the change. `push` gives `()`, and `pop` gives the element.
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
- The write-backs of a call run after its result, in the order of the parameters. Each checks
  the mutation rule (`S016`). A static value then checks the new depth of the root from the
  value and the number of steps of the place (`S015`). Each then charges the size of the final
  value of the formal. Then it writes the value into the live root, by the steps that the place
  got before the call. A hardware value thus gives the caller root its next version.
- A function name that is not a callee gives a function value (section 5.1). A generic
  function or a builtin is `S010` at the name, after the charge of its node. The signature then
  evaluates in the scope of the function, and the function type checks its depth and charges its
  size at the name (`fnTy`).
- `==` and `!=` with an operand whose type holds a function type are `S010` at the operator.
  The check reads the function flag of the type after both operands, before each join and each
  charge.
- A constructor call of a function type is `S010` at the call, before its arguments, because
  a constructor needs a hardware data type.
- An enum (slice 3) is a nominal type in the table of enums. Its first use runs the checks of
  section 5.6 in their order, one level deeper, in a structural context (`enumOf`). `T()` of an
  enum is the static enum value with the tag 0 and the payload 0. `==` and `!=` on a type that
  holds an enum are `S010` by the enum flag, after the function flag. A field or a selector of an
  enum is `S010` (`noEnumField`), and so is a call of an enum type with arguments, before they
  evaluate. Each of these texts is normative (section 6.2).
- A variant constructor `E::V(a, b)` is one node. It uses the enum, evaluates its payload values,
  charges their copies and their typed uses, then the size of its result, then packs
  (`variantOf`). A static payload packs into one bit buffer. A hardware payload is one `pack`
  node of its leaves, and a static tag stays a static part of the enum node. A node of an enum
  with only static parts is a static enum value (`Agg.mkRecord`).
- `reinterpret` converts between an enum and exactly `UInt[W + P]` (`recast`). A static
  conversion charges the size of its result. A hardware unpack makes two `extract` nodes of a
  shared operand, and the mark charges the size of the operand once. A hardware pack makes one
  `pack` node. With `P` 0, neither makes a node.
- A `match` evaluates its scrutinee in a `data` context and checks its type (`scrutTy`). Then
  each arm runs its pattern charge, its kind and fit checks, its coverage share, and its insert
  into one ordered map, in arm order. The coverage check follows, with no walk over the values
  of the type (`matchArms`). A static scrutinee then selects one arm by the map. Its binders
  get a static unpack of the payload (`bindArm`). Then only that arm evaluates. A hardware
  enum with a static tag is a hardware scrutinee.
- A hardware scrutinee marks its selector leaf, the scalar or the `tag`, when two or more arms
  are not `_`. It marks a hardware `payload` leaf when the binders of all arms have two or more
  leaves. Then each arm evaluates in source order under the guard `arm`, its binders first. A
  binder is a hardware unpack of the payload with one `extract` for each leaf. It gets a core
  name as a `let` does. The arms join as the elements of an array literal (`matchHw`). The
  selects `icmp eq` and the select `rest` of `_` get their marks by their use counts. The walk
  of the arms (`armWalk`) makes one `onehot` node for each leaf. One arm `_` gives its value.
- Another callee than the name of a function item or of a prelude function evaluates once,
  before the arguments. Its result waits while they evaluate. A type gives a constructor
  call. A function value checks the number of its arguments first (`S007` at the call). Then
  the marks of its type select the `mut` actuals, and it runs as a call of its item, found by
  its index. Its callee charges as an expression, and no function name charges. A `comptime fn`
  thus runs in the static mode, and a hardware argument is `S011`. Another value is `S010`.
- `resize` keeps the signedness. `reinterpret` keeps the width.
- A typed-use error is at the node of the typed use: the statement, the call, or the operator.
  A function without `return` at its end is `S010` at the call.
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
- A use that reads a container of a type with the handle flag charges its recursive size first.
  Then it reads each handle leaf in packing order, with a depth check of the result for each
  register and wire leaf (`data`). A record of handles and a list of handles are `S010`. The
  base of a selection and the argument of `len` read only a handle, so `rs[0] + 1` reads only
  `rs[0]` (`baseData`). A position of a type with the handle flag reads no container (`dataAt`).
- An operator with a hardware operand makes a hardware node. A static operand becomes a
  constant node: a static integer first takes the finite type of the other operand.
- A static `&&` or `||` that does not decide gives its right operand, also a hardware one.
- A hardware condition makes a mux of both arms. A static arm takes the type of the other arm.
  Arms of a container type or of an enum type join with the join charge. Then the walk of
  section 7.4 makes one `mux` for each leaf pair. Two scalar arms such as `3` and `3` are a static
  pair too. Equal sides of a static pair give the value. The first difference is `S011` at the
  `if` (F19). A walk with two or more `mux` nodes marks the condition once with `Op.share`. A core
  name and a constant get no mark. The mark charges the size of the condition once, and a value
  that holds it counts it as a core name (`shared`).
- A shift count is a hardware `UInt`, or a static count that becomes an `Int` constant node.
- A `let`, an assignment, and a hardware argument of a function bind a hardware value to a
  core name of section 7.3. The hardware result of a function gets the role `0ret` in the call
  frame, with no version. A static value and a handle alias get no core name.
- A binding of a hardware aggregate takes one version, and each hardware leaf gets one core
  `let` at the name with its leaf fields. A reference expands into its leaves there, after the
  copy paid for them. An argument, a result, and a `mut` write-back bind the same way.
- `==` and `!=` with a hardware aggregate operand check the function flag, then join the two
  types with the join charge (`S010` without a join). Then the walk of section 7.4 visits the
  pairs in packing order, and it charges 1 before each pair, the root pair included. A
  reference pairs part by part through its type, so it never expands. A static pair charges as a
  static equality. A leaf pair keeps the scalar rule of slice 1 with its conversion charge. After
  the walk, the chain of `and` nodes charges from `(const 1 s)` when static pairs exist, and `!=`
  adds an `xor` node last (`aggEq`).
- A place update whose new root has a hardware leaf binds each hardware leaf of the root again,
  at the next version of the root. It charges the size of the new root from the stored sizes,
  before the path copies and before a reference on the path expands. The held root then
  charges, and the change and the core `let` statements follow (section 5.4).
- A memory port call `read_port(m, addr, en)` or `write_port(m, addr, data, en)` runs in the
  order of section 6.2, each error at the call (`portCall`). The copies of the arguments charge
  first, and the memory handle has the size 1. The first argument is a raw context: a memory,
  else `S010`. An enclosing guard is `S016`. Then `addr` takes `UInt[A]`, `en` takes
  `Bool`, and `data` takes the word type, each as a typed use. The memory records the first
  request of each kind. A second call runs the same steps and charges, keeps the first request,
  and records its `S018`, which waits for the end of the body. `read_port` then charges the
  struct use of `ReadResponse[T]`, checks the depth of the response, and charges its zero size.
  The response refers to the word and to `m$0rvalid`, so it has no other charge.
- `diagnostic(message, value)` runs in the order of section 6.2, each error at the call
  (`diagnose`). The copies of the arguments charge first. An enclosing guard is `S016`. The
  message takes the `data` context and is a static `String`. A value that waits for its type is
  `S010`. Then the measure charge of the value and the length of the record in bytes come
  before the record goes into `St.records`. A static part charges `Value.measureCharge`, and each
  rendered container node charges 1. A reference renders from its type metadata, and a part of
  it without a hardware leaf is its static zero with no charge. `render` is pure.
  A record names the emitted name of its instantiation (`Ctx.inst`) and its call frames
  (`Ctx.calls`). `invoke` adds a frame in one step, so the records share the frame list.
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
The evaluator. `eval`, `typeExpr`, `stmt`, and `block` are the entry functions. Each charges
one unit, then calls deeper with the bound `n`. The helpers `name`, `spec`, `index`,
`indexBase`, `familySel`, `queryPart`, `params`, `placeAt`, `args`, `ctor`, `actuals`, `invoke`,
`call`, `hwStmt`, `entryDecl`, and `instantiate` get the bound `n` of their caller after its
charge.
They call entry functions, `spec`, which a name of a struct item uses, and the helpers that
`call` and `hwStmt` use.
-/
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
  | none => pure ()

/-!
The node at `p` of an expression with the work `act` (section 9.4). In an open builtin argument,
the value of the node gets the check `argHw`. The root and the steps of a place that is the whole
argument read no value, so they skip the check. `act` then gets `true`, and it passes the record
`place` on to the base of its step (`onPlace`). Each other part of the node, for example a key,
has the record `node`.
-/
def argNode (p : Pos) (act : Bool → M (Option Out)) : M (Option Out) := do
  match (← read).arg with
  | some .place => withReader (fun c => { c with arg := some .node }) (act true)
  | _ => do
    let o ← act false
    if let some o := o then argHw p o.value
    return o

/-! Runs `act`, the base of a step of a place that is the whole argument when `place` holds. -/
def onPlace (place : Bool) (act : M α) : M α :=
  if place then withReader (fun c => { c with arg := some .place }) act else act

/-!
The data of the value `v` of the operand `x`, at a use of its node `p` that reads it (`data`). In
an open builtin argument, a read that gives a hardware value is `S011` at `x` (section 9.4).
-/
def operand (p : Pos) (x : Resolve.Expr) (v : Val) : M Val := do
  let w ← data p v
  argHw x.pos w
  return w

/-!
An element of a literal at `pos` (`element`). In an open builtin argument, an element that reads
an own output to a hardware value is `S011` at `pos` (section 9.4).
-/
def argElement (pos : Pos) (v : Val) : M (Part × Option Pos) := do
  let e ← element pos v
  if let (.value a, _) := e then argHw pos a.val
  return e

-- The code generator needs more than the default heartbeats for the cases of this block.
set_option maxHeartbeats 400000 in
mutual
  def eval (b : Nat) (e : Resolve.Expr) : M (Option Out) :=
    match b with
    | 0 => exhausted e.pos
    | n + 1 => do
      charge e.pos 1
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
        | .binary p op l r => do
          let o ← need l (← eval n l)
          let a ← operand p l o.value
          hold o
          let b ← operand p r (← need r (← eval n r)).value
          release o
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
              let a ← data p o.value
              hold o
              let b ← data p (← need no (← eval n no)).value
              release o
              return (a, b)
            return some ⟨← mux p h a b, false, none⟩
          | v => if ← test p v then eval n y else eval n no
        | .call p f xs k => call n p f xs 0 k
        | .method p r m f b xs k => do
          let some b := b
            | fail .S007 p s!"`{m.name}` has no parameter without `comptime` for the receiver"
          call n p (.name m.pos m.name f) (r :: xs) b k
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
          if let .static (.str s) := v then
            return some ⟨.static (← strAt p x.pos s i), false, none⟩
          let r := part o v (← pick p x.pos v i)
          -- An index that changed the root reads an old part: it pays the copy, and the result is
          -- a new value (section 5.4).
          if (← changesOf o) == k then return some r
          charge p r.value.size
          return some ⟨r.value, false, none⟩
        | .field p b f => return some (← fieldPart p (← need b (← onPlace place (eval n b))) f)
        | .unit p => do charge p Value.unit.size; return some ⟨.static .unit, false, none⟩
        | .tuple p xs => do
          let es ← operands n xs fun x o => argElement x.pos o.value
          match waiting es with
          | some q => return some ⟨.pending q (.tuple p (es.map (·.1))), false, none⟩
          | none => return some ⟨(← tupleOf p (values es)).val, false, none⟩
        | .array p [] => do charge p 1; return some ⟨.pending p (.empty p), false, none⟩
        | .array p xs => do
          let es ← operands n xs fun x o => argElement x.pos o.value
          match waiting es with
          | some q => return some ⟨.pending q (.array p (es.map (·.1))), false, none⟩
          | none => return some ⟨(← arrayOf p (values es)).val, false, none⟩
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
          let vs ← operands n xs fun _ o => pure o.value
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
            let some (.mk q y) := as[j]? | fail .S021 p s!"the `match` has no arm {j}"
            if let .enum _ _ _ _ bits := s then bindArm (.static bits.toNat) (← binderTys q)
            eval n y
          | v => do
            -- Steps 1 and 2 of a hardware `match` (section 5.4): the marks, then the arms.
            let (sel, y) ← scrutParts x.pos t v
            let keys := c.arms.toList
            let sel ← shared p sel (keys.filterMap id).length
            let bss ← as.mapM fun (.mk q _) => binderTys q
            let y ← match y with
              | .hw h => do
                let l := (bss.map fun bs => (bs.map (·.2.1.info.leaves)).sum).sum
                pure (.hw (← shared p h l))
              | y => pure y
            let os ← (as.zip bss).mapM fun (.mk _ e, bs) =>
              withReader (·.guarded .arm) do
                bindArm y bs
                let o ← need e (← eval n e)
                let o := { o with value := ← data p o.value }
                hold o
                return o
            for o in os do release o
            -- One arm `_` gives its value with no node.
            if let [o] := os then return some o
            return some ⟨← matchHw p sel keys (os.map (·.value)), false, none⟩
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
  termination_by (b, 3)

  /-- The parameter types of a function type in their order, each with its `mut` mark. -/
  def params (n : Nat) (ps : List Resolve.FnParam) : M (List TyParam) :=
    ps.mapM fun | .mk m q => do return TyParam.mk m (← typeExpr n q)
  termination_by (n + 1, 0)

  /--
  A use of the prelude type family `k` at `p`, in a type or an expression. The base charged its
  node. The arguments evaluate from left to right. `UInt`, `SInt`, and `List` take static
  arguments. A handle type family checks its arguments after they evaluate (`handleTy`), and
  `Instance` takes its module and the typed uses of its arguments (`instanceTy`).
  -/
  def index (n : Nat) (p : Pos) (k : PrimType) (xs : List Resolve.Expr) : M Ty := do
    match k, xs with
    | .instance, .name _ _ (.item i) :: as =>
      instanceTy (fun e => eval n e) (fun t => typeExpr n t) p i as
    | .instance, _ =>
      fail .S007 p (familyArity "Instance" "Instance[M, args]" 1 xs.length)
    | .reg, _ | .wire, _ | .input, _ | .mem, _ =>
      handleTy p k (← operands n xs fun _ o => pure o.value)
    | _, _ =>
      let args ← operands n xs fun _ o => static p o.value
      let t ← lift p (family k args)
      if t matches .list _ then bounded p t.depth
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
    let some (.struct _ x ps fs pre) := (← read).items[i]?
      | fail .S007 p "a complete type takes no index"
    let args ← operands n xs fun _ o => do
      match o.value with
      | v@(.pending ..) => pure v
      | v => do
        staticValue p "a comptime parameter" v
        return .static (← static p v)
    specOf (fun t => typeExpr n t) p i x ps fs pre args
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
      return (← conform cp t (← static cp (← settle cp t o.value)), t)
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
        return ⟨.static (.function i u.name qs.toArray r), false, none⟩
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
    return bound b (← operands n xs fun _ o => pure o.value)
  termination_by (n + 1, 0)

  /--
  The results of `xs` in their order, each after the check `f`. Each result waits while the
  later ones evaluate (`hold`).
  -/
  def operands (n : Nat) (xs : List Resolve.Expr) (f : Resolve.Expr → Out → M α) :
      M (List α) := do
    let os ← xs.mapM fun x => do
      let o ← need x (← eval n x)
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
      return some ⟨.static (← conform p t (← static p a.value)), false, none⟩
    | _, _ => fail .S007 p "a constructor takes 0 or 1 argument(s)"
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
  `mut` actuals then run in the frame of the caller. `c` is true for a `comptime fn`. The call
  sets the mode when it names no function and `c` holds, and it records `i` in a guard without
  a record (section 9.4). It sets `call` to the number of its frame (section 6.2). Each is O(1),
  and the return of the call ends each.
  -/
  def invoke (n : Nat) (p : Pos) (i k : Nat) (c : Bool) (u : Ident) (ps : List Resolve.Param)
      (ret : Resolve.TypeExpr) (ip : Pos) (body : List Resolve.Stmt) (acts : List Actual) :
      M (Option Out) := do
    let ctx ← read
    let (r, outs) ← nested p <| inFrame none do
      let (path, fr) ← frameOf u.name (ctx.syms.items.getD i 0) (.call k)
      withReader (fun x => { x with
          item := i, frame := fr, calls := (u.name, p) :: x.calls, call := fr.id,
          mode := x.mode <|> (if c then some (.static i) else none),
          guard := x.guard.map fun g => { g with callee := g.callee <|> some i } }) do
        for (q, a) in ps.zip acts do copyIn p c q (← typeExpr n q.ty) a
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
  the evaluation order of the arguments. A function value checks the number of arguments before
  they evaluate (`S007`), and its callee waits while they evaluate. The `mut` marks of its type
  select the `mut` actuals. It then runs as a call of its function item. Another value that is
  not a type is `S010` at the call (`ctor`).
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
      if ps.length != xs.length then
        let _ ← args n b xs
        fail .S007 p s!"`{g}` takes {ps.length} argument(s), but it has {xs.length}"
      let acts ← actuals n xs ((unbound b ps).map (·.mode == .mut))
      invoke n p i k c u ps ret ip body (bound b acts)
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
      invoke n p i k c u ps ret ip body (bound b acts)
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
    | .input p x (.indexed k) ty | .output p x (.indexed k) ty =>
      entryDecl n p (s matches .input ..) x k ty
    | .input p x (.keyed k) ty | .output p x (.keyed k) ty => do
      let t ← Elab.dataType p (← typeExpr n ty)
      let v ← guardedBy .name do return (← need k (← eval n k)).value
      Elab.keyed p (s matches .input ..) x t k.pos (← static k.pos v)
    | .input p x .scalar ty | .output p x .scalar ty => do
      let t ← Elab.dataType p (← typeExpr n ty)
      let v ← Elab.port p (s matches .input ..) x.name.name ((← read).binder x.id) t none
      bindLocal x.id ⟨some t, false, v, true⟩
    | .reg p x ty init => do
      if (← get).inst.work.body.domain.isNone then
        fail .S017 p ("a combinational module has no register; remove `domains()` from the " ++
          "module, or move the register to a clocked module")
      let t ← Elab.dataType p (← typeExpr n ty)
      let o ← need init (← eval n init)
      copy p o
      let v ← conform p t (← static p (← settle p t o.value))
      let path ← fresh x.id x.name.name
      Elab.modifyBody fun b => { b with regs := b.regs.push ⟨path, t, v, p⟩ }
      bindLocal x.id ⟨some (.reg t), false, ← Elab.resource .reg path t p x.name.name, true⟩
    | .wire p x ty => do
      let t ← Elab.dataType p (← typeExpr n ty)
      let path ← fresh x.id x.name.name
      Elab.modifyBody fun b => { b with wires := b.wires.push ⟨path, t, p⟩ }
      bindLocal x.id ⟨some (.wire t), false, ← Elab.resource .wire path t p x.name.name, true⟩
    | .mem p x w d => do
      if (← get).inst.work.body.domain.isNone then
        fail .S017 p ("a combinational module has no memory; remove `domains()` from the " ++
          "module, or move the memory to a clocked module")
      let t ← memWord p (← typeExpr n w)
      let k ← memDepth p (← structural do return (← need d (← eval n d)).value)
      let path ← fresh x.id x.name.name
      let id := (← get).naming.mems.size
      let m : Mem := { name := x.name.name, path := path, word := t, depth := k, pos := p }
      modify fun s => { s with naming.mems := s.naming.mems.push m }
      bindLocal x.id ⟨none, false, .handle (.mem id path t k), true⟩
    | .connect p tgt v => do
      let t ← target (eval n) tgt
      let o ← need v (← eval n v)
      let ty := match t with
        | .own _ _ ty _ => ty
        | .child _ _ q => q.ty
      Elab.bindTarget p t (← sinkValue p ty (← typedUse p ty o.ref o.value .value))
    | .inst p u _ i xs => do
      let tvs ← arguments (eval n) (typeExpr n) p i xs
      let some (.module _ m _ ds _) := (← read).items[i]?
        | fail .S010 p "an instance needs a module"
      if (← get).inst.work.body.domain.isNone && !ds.isEmpty then
        fail .S017 p (s!"a combinational module has no clocked child `{m.name}`; remove " ++
          "`domains()` from the module, or move the instance to a clocked module")
      let (c, _) ← instantiate n p i tvs
      let path ← fresh u.id u.name.name
      let k := (← get).inst.work.body.children.size
      Elab.modifyBody fun b => { b with children := b.children.push ⟨path, c, p, u.name.name⟩ }
      modify fun s => { s with inst.work.bound := s.inst.work.bound.push 0 }
      -- The converted arguments paid for their sizes, so the type adds no charge.
      let t := Ty.inst i m.name (tvs.map (·.2)).toArray
      bindLocal u.id ⟨none, false, .handle (.inst k path c t), true⟩
    | _ => pure ()
  termination_by (n, 5)

  /--
  The declaration of the entry `k` of the family `x` at `p` (section 6.2, entry order). The
  statement charged 1. The key evaluates in a structural context and is static (`S011`), then it
  gets its typed use (`familyKey`). The type gets the checks of a scalar port, and then the entry
  exists (`Elab.entry`).
  -/
  def entryDecl (n : Nat) (p : Pos) (input : Bool) (x : Binder) (k : Resolve.Expr)
      (ty : Resolve.TypeExpr) : M Unit := do
    let v ← guardedBy .key do return (← need k (← eval n k)).value
    let key ← Elab.familyKey k.pos (← static k.pos v)
    let t ← Elab.dataType p (← typeExpr n ty)
    let _ ← Elab.entry p input x.name.name ((← read).binder x.id) key t none
  termination_by (n, 4)

  /--
  The instantiation of the module item `i` with the converted arguments `tvs` and their
  parameter types, for the statement at `pos`. The parameters bind to them with no charge. The
  result is its interface and its index among the done instantiations.
  -/
  def instantiate (n : Nat) (pos : Pos) (i : Nat) (tvs : List (Ty × Value)) :
      M (Iface × Nat) := do
    let some (.module mp m ps ds body) := (← read).items[i]?
      | fail .S010 pos "an instance needs a module"
    let vs := tvs.map (·.2)
    let id : InstantiationId := ⟨m.name, vs⟩
    let key ← Elab.serialize pos m.name vs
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
      let name := moduleName (← read).digest id key
      charge pos (byteSize name)
      let text := encode name
      if s.names.contains text then
        fail .S019 pos s!"two instantiations have the emitted name `{text}`"
      let parent := s.work
      let naming := (← get).naming
      modify fun t => { t with
        inst.table := t.inst.table.insert key .inProgress,
        inst.names := t.inst.names.insert text,
        inst.work := { body := { domain := ds.head?.map fun (d : Binder) => d.name.name },
                       owner := i },
        naming := {} }
      let (made, used) ← measure do
        inFrame none <| withTheReader Ctx (fun c =>
            { c with item := i, frame := ⟨none, 0⟩, inst := text, calls := [], call := 0 }) do
          for (q, t, v) in ps.zip tvs do
            bindLocal q.name.id ⟨some t, false, .static v, true⟩
          for d in ds do
            bindLocal d.id ⟨none, false, .handle (.domain d.name.name), true⟩
          let _ ← block n mp body
        Elab.bindings
        let made := (← get).naming
        modify fun t => { t with naming }
        return made
      let w := (← get).inst.work
      let body := { w.body with lets := made.lets, mems := made.mems }
      let c := Elab.iface name body (((← read).syms.families[i]?).getD {}) w.publics
      let k := (← get).inst.done.size
      modify fun t => { t with
        inst.table := t.inst.table.insert key (.done k),
        inst.done := t.inst.done.push ⟨id, c, body, used - w.spent, mp⟩,
        inst.work := { parent with spent := parent.spent + used } }
      return (c, k)
  termination_by (n, 4)
end

/-!
The context and the state of an elaboration with the budget `budget`, and with the scan `top`
of its top expression. The digest function is `Names.sha16`, and `Elab.observe` sets its own.
-/
def start (budget : Budget) (items : Array Resolve.Item) (top : Scan) : Ctx × St :=
  let syms := symbols items ((items.map scanItem).push top) (items.map scanRest)
  (⟨items, budget.depth, 0, none, 0, syms, ⟨none, 0⟩, [], none, none, none, none, "-", [], 0,
    Names.sha16⟩,
   ⟨budget.fuel, Array.replicate items.size .notStarted, {}, {}, {}, {}, {}, {}, {}, #[], {}⟩)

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
runs in the mode of the `eval` command (section 9.4).
-/
def observeExpr (budget : Budget) (items : Array Resolve.Item) (e : Resolve.Expr) :
    Array Record × Except Error (Value × Nat) :=
  observeRun budget items (top := scanTop e) fun n =>
    withReader (fun c => { c with item := items.size, mode := some .eval }) do
      static e.pos (← need e (← eval n e)).value

/-! The value of a static expression in the file scope and the used fuel, without the records. -/
def evalExpr (budget : Budget) (items : Array Resolve.Item) (e : Resolve.Expr) :
    Except Error (Value × Nat) :=
  (observeExpr budget items e).2

end Silicon.Source.Eval
