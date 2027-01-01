-- SPDX-License-Identifier: Apache-2.0
import Std.Data.TreeMap
import Silicon.Source.Syntax
import Silicon.Source.Package

/-!
The resolver of slice 1, of the containers and the types of slice 2, and of the enums of slice 3.
It reads the AST of
`Source.Parse`. It gives the resolved AST, in which each name points to its declaration. Else it
gives the first `S002` or the first `S003`.

The scopes follow v0.1 section 2, with the change of the front-end spec: the language reserves
no name. These rules settle the open points:

- The prelude is the outermost scope. The item scope is inside it. A local scope is inside the
  item scope. Thus a declaration can shadow a prelude name, and a local can shadow an item.
- The prelude structs (section 5.6) are struct items after the user items, with the `prelude`
  flag, in the order `ReadResponse`, `FieldInfo`, `TypeInfo`, `VariantInfo`, `PortKey`, and
  `PortInfo` (`preludeStructs`). They are built already resolved, and no field type resolves in
  the item scope. Thus a user `struct Bool`, `type Type`, `struct String`, or `struct FieldInfo`
  does not change them, and the user items keep their indices. A prelude name of one refers to
  it. The walk never visits them, so they add no error.
- The item scope holds each `const`, `fn`, `module`, `struct`, `type`, and `enum` item. An item
  is visible in the full file, also before its declaration.
- The parameters of a function or a module are in its outer local scope. The domain names of a
  module and the top-level statements of its body are in the same scope. Thus a `let` with the
  name of a parameter is `S002`.
- The parameters of a struct are in a new scope. Its field types are in this scope too.
- A parameter is visible in the types of the later parameters, in the return type, in the body,
  and in the field types. It is not visible in its own type.
- A block, each branch of a `comptime if`, and a `comptime for` make a new local scope. The loop
  variable and the top-level statements of the loop body are in the same scope.
- A local is visible after its full declaration statement. Its type and its value see only the
  earlier declarations. Thus `let x = x;` reads an outer `x`. A `type` statement declares a
  local in the same way.
- A name in a nested scope can shadow a name of an outer scope. Two declarations of one name in
  one scope are `S002`.
- A module without a `domains` clause has the default domain `clock` (section 7.5). The resolver
  declares it before the parameters, because it has no token. Its position is the start of the
  module. Thus a parameter `clock` is `S002` at the parameter. `domains()` declares no domain.

A port family has module scope (F35, section 5.6). Before the statements of a module body, one
pre-order walk (`famStmts`) visits each statement at each block depth. These are a block, both
arms of a `comptime if`, and the body of a `comptime for`. A statement holds no item, so the walk
enters no nested item. The first indexed declaration of a name gives it one family binder in the
scope of the body. This binder is a local number with the reference `Ref.family`. Each indexed
declaration of the name refers to it, and it also binds the name in its own block. Thus a `let`
with that name in that block is `S002`, in each order. These are the other collisions:

- A family and a scalar port of one name, at any depth, are `S002` "Family and scalar port" at
  the later name.
- One family with an input entry and an output entry is `S002` "Family with two directions". It
  is at the name of the first entry of the second direction.
- A family and another name of the body scope is the ordinary `S002`, at the later name.
- A port with an `as` key is no port name of the walk. Its binder is a name of the body only, so
  a family with the name of its binder is the ordinary `S002`.

The walk also runs on the body of each `fn` without `comptime`. Thus a family of a helper has the
scope of the helper body, and its entries are ports of the owner (section 5.6). The module body
cannot select a family that only a helper declares. There, the name has no declaration, so it is
`S003`. In a `comptime fn`, an indexed port declares a local at its statement, and `Check`
reports it (`S006`).

The resolver does not look up the name after a `.`. The selection of a field or a port is a
later check. A selector `.N` holds a number, so it has no name. The container forms of slice 2,
`()`, tuples, arrays, and the selector, have no declaration. The walk resolves their parts.

The name `m` of a receiver call `x.m(args)` resolves in the item scope, then in the prelude.
It never resolves to a local (section 5.6 of the front-end spec). It names a function, else
`S003` at `m`. A parameter keeps its mode: none, `comptime`, or `mut`. The receiver binds to the
first parameter of `m` without a written `comptime` mark. The node holds the index of that
parameter, or none, which `Check` reports as `S007`.

Each call node and each receiver-call node gets a call site `k`. The sites of an item body count
from 0 in pre-order (section 7.3). A call node comes before its callee, its receiver, and its
arguments. The walk visits the children in source order. A call outside a body also gets a
site, but it runs on static values only, so its site never names hardware.

A position that needs a fixed kind gets a name of that kind, else `S003`:

- A type name is a prelude type, a `struct` item, a `type` item, an `enum` item, or a local.
  Only `Elab` knows whether a local holds a type.
- The module of an `instance` is a `module` item.
- The first argument `M` of the prelude `Instance[M, args]` resolves by the ordinary scoping to a
  `module` item, as the first part of a variant path does. Another first argument is `S003` at
  its start, with the text of section 6.2.
- A name in an expression is not a module. Only an `instance` and `Instance` use a module.
- A user item or a local can shadow each prelude name, also `read` and `reset`.

A function item is a name in an expression too: a callee, or a function value in another
position. Whether it is a value of the right kind, not generic and not a builtin, is the type
rule `S010` of `Elab` (section 5.1). `generic` tells from the resolved signature whether a
function is generic, with no evaluation. The types of a function type resolve as type
expressions.

The field names of a struct are not in a scope. Two fields with one name are `S002`. The variant
names of an enum are not in a scope either. Two variants with one name are `S002`.

Section 5.6 gives the rules of a variant path `X::Y`:

- The first part `X` resolves by the rule "Head of a path" (F83). Its order is an import alias of
  the file, a stem of the package, an enum of the file, and then `std`. A local or a parameter
  `X` never names it.
- When `X` is an enum item, `Y` names one of its variants, else `S003` at `Y`.
- Else the path is `S003` at its start. This holds also for a `type` alias of an enum.

The built-in package `std` has the namespace `prelude` (section 5.6, F46). A first part `std`
names it when no import alias, stem, or enum has the name `std`. `std::prelude::x` gives the
prelude declaration of `x` (`stdPath`). Each other path of `std` is `S003` "No item in the
package". Outside a path, the name `std` gets the texts of an import alias, and a declaration
of `std` shadows it there.

A path and a call of a path are one `variant` node. It holds the enum item, the index of the
variant, the payload values, and whether a call holds it. A call of a path still takes a call
site, so each call node keeps its own site.

A `match` resolves its scrutinee, then each arm in source order. The path of a variant pattern
resolves as a variant path in an expression. The binders of a pattern are locals in a new scope,
which holds only the value of their arm. Thus a binder shadows an outer name, and two binders
with one name in one pattern are `S002` at the second binder. A binder `_` declares no name.

`S002` is at the name of the second declaration or field. `S003` is at the name. The resolver
reports the first `S002` by position. Without an `S002`, it reports the first `S003` by position.

The walk is a single pass in source order. It continues after an error, so it finds the first
error of each code. Its recursion follows the blocks and the expressions. The syntax depth thus
bounds it at about 2N. A loop handles each list. A scope is a persistent tree map from a name to
its declaration, so each lookup takes logarithmic time.
-/
namespace Silicon.Source.Resolve

/-!
The prelude types of slice 1, `Unit`, `Type`, `String`, and `List` of slice 2, and the handle
type families `Reg`, `Wire`, `Input`, `Mem`, and `Instance` of slice 3.
-/
inductive PrimType where
  | bool | uint | sint | nat | int | unit | type | string | list
  | reg | wire | input | mem | «instance» | domain
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
The prelude functions of slice 1, and `len`, `data_bits`, `list`, `push`, `pop`, `str`,
`read_port`, `write_port`, and `diagnostic` of slice 2, `read` of slice 3, and `reset` of slice
6b.
-/
inductive PrimFn where
  | resize | reinterpret | staticAssert | error | len | dataBits | list | push | pop | str
  | readPort | writePort | diagnostic | read | reset | u | s
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
The declaration of a name. An `item` holds the index of the item in the workspace (`resolve`).
A `local` holds the number of the local declaration in its item. The numbers start at 0 in each
item, in the order of the declarations: the implicit `clock`, the parameters, the domain names,
and then the statements. A binder of a pattern takes its number when its arm starts. A `family`
holds the local number of its family binder, which the body takes before its statements, and
whether its first entry is an input.
-/
inductive Ref where
  | type (t : PrimType)
  | fn (f : PrimFn)
  | item (index : Nat)
  | local (id : Nat)
  | family (id : Nat) (input : Bool)
  deriving Repr, DecidableEq, BEq, Inhabited

/-! The parameter modes of a prelude function (section 5.6). -/
def fnModes : PrimFn → Array ParamMode
  | .resize | .reinterpret => #[.comptime, .none]
  | .u | .s => #[.none, .comptime]
  | .list => #[.comptime]
  | .push => #[.mut, .none]
  | .pop => #[.mut]
  | .staticAssert | .diagnostic => #[.none, .none]
  | .error | .len | .dataBits | .str | .read | .reset => #[.none]
  | .readPort => #[.none, .none, .none]
  | .writePort => #[.none, .none, .none, .none]

/-! True for a memory port function: `read_port` or `write_port`. -/
def PrimFn.port : PrimFn → Bool
  | .readPort | .writePort => true
  | _ => false

/-!
A prelude declaration: a prelude type, a prelude function, or the prelude struct with the item
`index` (`preludeStructs`).
-/
inductive PreludeDecl where
  | type (t : PrimType)
  | fn (f : PrimFn)
  | struct (index : Nat)

/-! The reference of a prelude declaration. -/
def PreludeDecl.ref : PreludeDecl → Ref
  | .type t => .type t
  | .fn f => .fn f
  | .struct i => .item i

/-!
The prelude. It holds the scalar types of section 12.1 and the functions `resize`,
`reinterpret`, `static_assert`, and `error` of slice 1. It also holds `Unit` and `len`, the
names of the containers of slice 2, and `Type` and `data_bits`, the names of the types as values.
The names of the strings and the lists are `String`, `List`, `list`, `push`, `pop`, and `str`.
The memory ports are `read_port` and `write_port`, and `diagnostic` makes a record. The handle
type families are `Reg`, `Wire`, `Input`, `Mem`, and `Instance`, and `read` reads a handle.
`Domain` is the type of a domain value, and `reset` reads the reset of a domain (slice 6b).
`u` and `s` give a static integer a width (F84).
`true` and `false` are keywords, and `T(n)` is syntax, so they need no name. The prelude structs
are items (`preludeStructs`).
-/
def prelude : List (String × PreludeDecl) :=
  [("Bool", .type .bool), ("UInt", .type .uint), ("SInt", .type .sint), ("Nat", .type .nat),
   ("Int", .type .int), ("Unit", .type .unit), ("Type", .type .type), ("resize", .fn .resize),
   ("reinterpret", .fn .reinterpret), ("static_assert", .fn .staticAssert),
   ("error", .fn .error), ("len", .fn .len), ("data_bits", .fn .dataBits),
   ("String", .type .string), ("List", .type .list), ("list", .fn .list), ("push", .fn .push),
   ("pop", .fn .pop), ("str", .fn .str), ("read_port", .fn .readPort),
   ("write_port", .fn .writePort), ("diagnostic", .fn .diagnostic), ("Reg", .type .reg),
   ("Wire", .type .wire), ("Input", .type .input), ("Mem", .type .mem),
   ("Instance", .type .instance), ("Domain", .type .domain), ("read", .fn .read),
   ("reset", .fn .reset), ("u", .fn .u), ("s", .fn .s)]

/-! The name of the built-in package `std` of the prelude, with the namespace `prelude` (F46). -/
def stdName : String := "std"

/-! The `S003` text of a first argument of `Instance` that is not a module (section 6.2). -/
def instanceText : String :=
  "the first argument of `Instance` is not a module; write the module first, for example " ++
    "`Instance[Counter, 8]`"

/-! A declared name and its local number. -/
structure Binder where
  name : Ident
  id : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
A resolved pattern. A variant pattern holds the enum item, the index of the variant, and one
binder or `_` (`none`) for each written place.
-/
inductive Pattern where
  | wild (pos : Pos)
  | int (pos : Pos) (neg : Bool) (value : Nat)
  | bool (pos : Pos) (value : Bool)
  | variant (pos : Pos) (ty v : Ident) (item index : Nat) (binders : List (Option Binder))
  deriving Repr, BEq, Inhabited

/-!
The resolved expression and type expression. They are those of `Source.Syntax` with a `Ref` at
each name, so they are mutually recursive too. The container forms keep the shape of the parsed
forms. A `call` and a `method` hold their call site. The `callee` of a `method` is its parsed
name or path. Its `fn` is a `fn` item or a prelude function: the reference of the plain call of
that name or path. Its `param` is the parameter that the receiver binds to. A type name
refers to a prelude type, a `struct` item, a `type` item, or a local. A local holds a value of
type `Type`, which `Elab` checks. A function type keeps its form, with the `mut` mark of each
parameter type. A `match` holds its scrutinee and its arms. The parser checked the operands
of a builtin, so each builtin has its own form (`BuiltinForm`). `typeOf` holds the place of
`@TypeOf`, `typeInfo` holds the argument of `@typeInfo`, `atStruct` holds the argument of
`@Struct`, `atField` holds the base and the key of `@field`, and `ports` holds the place of
`@ports`. A builtin in an expression and a builtin in a type position (`builtin`) hold the same
form. A call in a type position (`call`) holds its parsed form for a message, and the resolved
call expression of the same text (section 5.6). A `record` holds its head, its entries in
written order, and its base (F85). The name of an entry stays a name: pass 5 finds its field. A
`compr` holds the binder of an array comprehension, its bounds, and its body (F90). A `hole` is
the name `_` at a hole position of the reset value of a `reg` (ADR 0056, F92): it stands for a
part without a reset. No other form holds one (`resetExpr`).
-/
mutual
  inductive Expr where
    | num (pos : Pos) (value : Nat)
    | bool (pos : Pos) (value : Bool)
    | str (pos : Pos) (value : String)
    | name (pos : Pos) (name : String) (ref : Ref)
    | unary (pos : Pos) (op : UnOp) (arg : Expr)
    | binary (pos : Pos) (op : BinOp) (lhs rhs : Expr)
    | cond (pos : Pos) (cond yes no : Expr)
    | call (pos : Pos) (callee : Expr) (args : List Expr) (site : Nat)
    | index (pos : Pos) (base : Expr) (args : List Expr)
    | field (pos : Pos) (base : Expr) (field : Ident)
    | unit (pos : Pos)
    | tuple (pos : Pos) (elems : List Expr)
    | array (pos : Pos) (elems : List Expr)
    | select (pos : Pos) (base : Expr) (litPos : Pos) (index : Nat)
    | arrayType (pos : Pos) (elem : TypeExpr) (len : Expr)
    | method (pos : Pos) (recv : Expr) (callee : Source.Callee) (fn : Ref) (param : Option Nat)
        (args : List Expr) (site : Nat)
    | fnType (pos : Pos) (params : List FnParam) (ret : TypeExpr)
    | variant (pos : Pos) (ty variant : Ident) (item index : Nat) (args : List Expr)
        (called : Bool)
    | «match» (pos : Pos) (scrut : Expr) (arms : List Arm)
    | builtin (form : BuiltinForm)
    | range (pos : Pos) (base hi lo : Expr)
    | record (pos : Pos) (head : Expr) (fields : List RecordEntry) (base : Option Expr)
    | compr (pos : Pos) (var : Binder) (lo hi : Expr) (body : Expr)
    | hole (pos : Pos)

  inductive BuiltinForm where
    | typeOf (pos : Pos) (place : Expr)
    | typeInfo (pos : Pos) (arg : Expr)
    | atStruct (pos : Pos) (arg : Expr)
    | atField (pos : Pos) (base key : Expr)
    | ports (pos : Pos) (place : Expr)

  inductive TypeExpr where
    | name (pos : Pos) (name : String) (ref : Ref)
    | index (pos : Pos) (base : TypeExpr) (args : List Expr)
    | unit (pos : Pos)
    | tuple (pos : Pos) (elems : List TypeExpr)
    | array (pos : Pos) (elem : TypeExpr) (len : Expr)
    | fn (pos : Pos) (params : List FnParam) (ret : TypeExpr)
    | builtin (form : BuiltinForm)
    | call (pos : Pos) (source : Source.TypeExpr) (value : Expr)

  inductive FnParam where
    | mk (mutable : Bool) (ty : TypeExpr)

  inductive Arm where
    | mk (pats : List Pattern) (value : Expr)

  inductive RecordEntry where
    | mk (name : Ident) (value : Expr)
end

deriving instance Repr, BEq, Inhabited for Expr, BuiltinForm, TypeExpr, FnParam, Arm, RecordEntry

/-! The position of the `@` of a builtin form. -/
def BuiltinForm.pos : BuiltinForm → Pos
  | .typeOf p .. | .typeInfo p .. | .atStruct p .. | .atField p .. | .ports p .. => p

/-! The builtin of a builtin form. -/
def BuiltinForm.builtin : BuiltinForm → Builtin
  | .typeOf .. => .typeOf
  | .typeInfo .. => .typeInfo
  | .atStruct .. => .struct
  | .atField .. => .field
  | .ports .. => .ports

/-! The value of an entry of a record literal. -/
def RecordEntry.value : RecordEntry → Expr
  | .mk _ v => v

/-! The name of the field of an entry of a record literal. -/
def RecordEntry.name : RecordEntry → Ident
  | .mk f _ => f

/-! The position of the first token of a form. -/
def Expr.pos : Expr → Pos
  | .num p _ | .bool p _ | .str p _ | .name p .. | .unary p .. | .binary p ..
  | .cond p .. | .call p .. | .index p .. | .field p .. | .unit p | .tuple p ..
  | .array p .. | .select p .. | .arrayType p .. | .method p .. | .fnType p .. | .variant p ..
  | .«match» p .. | .range p .. | .record p .. | .compr p .. | .hole p => p
  | .builtin f => f.pos

/-! The parsed form of a resolved pattern: its binders without their local numbers. -/
def Pattern.source : Pattern → Source.Pattern
  | .wild p => .wild p
  | .int p neg v => .int p neg v
  | .bool p v => .bool p v
  | .variant p t v _ _ bs => .variant p none t v (bs.map (·.map (·.name)))

/-!
The parsed form of a resolved expression: each name without its reference, and each call without
its call site. A message prints it as the source writes it, in the form of the printer.
-/
mutual
  def Expr.source : Expr → Source.Expr
    | .num p v => .num p v
    | .bool p v => .bool p v
    | .str p v => .str p v
    | .name p x _ => .name p x
    | .unary p op a => .unary p op a.source
    | .binary p op l r => .binary p op l.source r.source
    | .cond p c y n => .cond p c.source y.source n.source
    | .call p f xs _ => .call p f.source (xs.map Expr.source)
    | .index p b xs => .index p b.source (xs.map Expr.source)
    | .field p b f => .field p b.source f
    | .unit p => .unit p
    | .tuple p xs => .tuple p (xs.map Expr.source)
    | .array p xs => .array p (xs.map Expr.source)
    | .select p b q i => .select p b.source q i
    | .arrayType p t n => .arrayType p t.source n.source
    | .method p r m _ _ xs _ => .method p r.source m (xs.map Expr.source)
    | .fnType p ps r => .fnType p (ps.map FnParam.source) r.source
    | .variant p t v _ _ xs called =>
      if called then .call p (.path p none t v) (xs.map Expr.source) else .path p none t v
    | .«match» p x as => .«match» p x.source (as.map Arm.source)
    | .builtin f => .builtin f.pos f.source
    | .range p b h l => .range p b.source h.source l.source
    | .record p h fs b =>
      let b := match b with
        | none => none
        | some b => some b.source
      .record p h.source (fs.map RecordEntry.source) b
    | .compr p i lo hi b => .compr p i.name lo.source hi.source b.source
    | .hole p => .name p "_"

  /-- The parsed operands of a builtin form. -/
  def BuiltinForm.source : BuiltinForm → Source.BuiltinArgs
    | .typeOf _ x => .typeOf x.source
    | .typeInfo _ x => .typeInfo x.source
    | .atStruct _ x => .struct x.source
    | .atField _ b k => .field b.source k.source
    | .ports _ x => .ports x.source

  def TypeExpr.source : TypeExpr → Source.TypeExpr
    | .name p x _ => .name p x
    | .index p b xs => .index p b.source (xs.map Expr.source)
    | .unit p => .unit p
    | .tuple p ts => .tuple p (ts.map TypeExpr.source)
    | .array p t n => .array p t.source n.source
    | .fn p ps r => .fn p (ps.map FnParam.source) r.source
    | .builtin f => .builtin f.pos f.source
    | .call _ t _ => t

  def FnParam.source : FnParam → Source.FnParam
    | .mk m t => .mk m t.source

  def Arm.source : Arm → Source.Arm
    | .mk qs v => .mk (qs.map Pattern.source) v.source

  def RecordEntry.source : RecordEntry → Source.RecordEntry
    | .mk f v => .mk f v.source
end

/-!
The resolved statement. Each declaration has a `Binder`. An `inst` has its module item, and each
entry of its domain map has the formal of the child and the resolved domain value (slice 6b). An
`alias` is a local of type `Type`.
-/
inductive Stmt where
  | local (pos : Pos) (mutable : Bool) (name : Binder) (ty : Option TypeExpr) (value : Expr)
  | assign (pos : Pos) (target value : Expr)
  | connect (pos : Pos) (target value : Expr)
  | reg (pos : Pos) (name : Binder) (ty : TypeExpr) (domain : Option Expr) (init : Option Expr)
  | wire (pos : Pos) (name : Binder) (ty : TypeExpr) (domain : Option Expr)
  | mem (pos : Pos) (name : Binder) (word : TypeExpr) (depth : Expr) (domain : Option Expr)
  | input (pos : Pos) (name : Binder) (form : PortForm Expr) (ty : TypeExpr)
      (domain : Option Expr)
  | output (pos : Pos) (name : Binder) (form : PortForm Expr) (ty : TypeExpr)
      (domain : Option Expr)
  | inst (pos : Pos) (name : Binder) (module : Ident) (item : Nat) (args : List Expr)
      (map : Option (List (Ident × Expr)))
  | ret (pos : Pos) (value : Option Expr)
  | ctIf (pos : Pos) (cond : Expr) (yes : List Stmt) (no : Option (List Stmt))
  | ctFor (pos : Pos) (var : Binder) (lo hi : Expr) (body : List Stmt)
  | block (pos : Pos) (body : List Stmt)
  | expr (pos : Pos) (value : Expr)
  | alias (pos : Pos) (name : Binder) (ty : TypeExpr)
  deriving Repr, BEq, Inhabited

structure Param where
  pos : Pos
  mode : ParamMode
  name : Binder
  ty : TypeExpr
  deriving Repr, BEq, Inhabited

structure StructField where
  name : Ident
  ty : TypeExpr
  deriving Repr, BEq, Inhabited

/-! A resolved bit range of a layout record: `lo` is `none` for the one bit `[i]` (ADR 0057). -/
structure Range where
  hi : Expr
  lo : Option Expr
  deriving Repr, BEq, Inhabited

/-!
A part of a layout record in declaration order: a field with its bit range, or reserved bits at
the position of their `_` (ADR 0057).
-/
inductive Part where
  | field (range : Range) (field : StructField)
  | reserved (pos : Pos) (range : Range)
  deriving Repr, BEq, Inhabited

/-!
The layout of a layout record: its word type and its parts. Its fields are the fields of the
struct, in the same order.
-/
structure Layout where
  word : TypeExpr
  parts : List Part
  deriving Repr, BEq, Inhabited

/-!
The key of an `extern module`: the string of its artifact key, the position of the string, and its
extern entry in the map. A key without an entry fails in pass 3, so the evaluator sees each entry.
-/
structure Key where
  pos : Pos
  key : String
  entry : Package.Extern := default
  deriving Repr, BEq, Inhabited

/-!
A contract or a proof of an attachment after pass 3 (slice 6a, section 5.6). It holds the start of
its path and the index of the package of its import alias. It also holds the Lean name `N.C` and
the resolved arguments.
-/
structure Application where
  pos : Pos
  package : Nat
  name : String
  args : List Expr
  deriving Repr, BEq, Inhabited

/-! A resolved attachment: the position of its `conforms`, the contract, and the proof. -/
structure Attach where
  pos : Pos
  contract : Application
  proof : Application
  deriving Repr, BEq, Inhabited

/-! A resolved variant of an enum: its name, its payload types, and its tag value. -/
structure Variant where
  name : Ident
  payload : List TypeExpr
  tag : Expr
  deriving Repr, BEq, Inhabited

/-!
The resolved item. A `Ref.item` holds the index of an item in the resolved workspace. The `domains`
of a module without a clause hold the one default domain `clock`. A struct has the `prelude`
flag when it is a prelude struct (`preludeStructs`). An enum has its tag type and its variants.
A layout record has its `layout` (ADR 0057). An `import` keeps its dependency and its import
alias. A `pub` item is the item after `pub`: the
mark matters only to a path from another package, so the context of the walk holds it (`File`).
An `extern module` is a module with its key (`ext`), because its body runs as a module body. A
module has its resolved attachment (`attach`, slice 6a).
-/
inductive Item where
  | const (pos : Pos) (name : Ident) (ty : TypeExpr) (value : Expr)
  | fn (pos : Pos) (comptime : Bool) (name : Ident) (params : List Param) (ret : TypeExpr)
      (body : List Stmt)
  | module (pos : Pos) (name : Ident) (params : List Param) (domains : List Binder)
      (body : List Stmt) (ext : Option Key) (attach : Option Attach)
  | struct (pos : Pos) (name : Ident) (params : List Param) (fields : List StructField)
      (layout : Option Layout) (prelude : Bool)
  | alias (pos : Pos) (name : Ident) (ty : TypeExpr)
  | enum (pos : Pos) (name : Ident) (tag : TypeExpr) (variants : List Variant)
  | «import» (pos : Pos) (dep name : Ident)
  deriving Repr, BEq, Inhabited

def TypeExpr.pos : TypeExpr → Pos
  | .name p .. | .index p .. | .unit p | .tuple p .. | .array p .. | .fn p .. | .call p .. => p
  | .builtin f => f.pos

def Stmt.pos : Stmt → Pos
  | .local p .. | .assign p .. | .connect p .. | .reg p .. | .wire p .. | .mem p ..
  | .input p .. | .output p .. | .inst p .. | .ret p .. | .ctIf p .. | .ctFor p .. | .block p ..
  | .expr p .. | .alias p .. => p

/-!
Whether a form names one of the locals `ps`. In a signature, a binder of a pattern is a local
that is no parameter, so the check takes the parameters as a set.
-/
abbrev Ids := Std.TreeMap Nat Unit compare

mutual
  def Expr.namesLocal (ps : Ids) : Expr → Bool
    | .name _ _ r => match r with | .local id => ps.contains id | _ => false
    | .num .. | .bool .. | .str .. | .unit _ | .hole _ => false
    | .unary _ _ a => a.namesLocal ps
    | .field _ a _ => a.namesLocal ps
    | .select _ a .. => a.namesLocal ps
    | .binary _ _ l r => l.namesLocal ps || r.namesLocal ps
    | .cond _ c y n => c.namesLocal ps || y.namesLocal ps || n.namesLocal ps
    | .call _ f xs _ => f.namesLocal ps || Expr.anyLocal ps xs
    | .index _ f xs => f.namesLocal ps || Expr.anyLocal ps xs
    | .method _ r _ _ _ xs _ => r.namesLocal ps || Expr.anyLocal ps xs
    | .tuple _ xs => Expr.anyLocal ps xs
    | .array _ xs => Expr.anyLocal ps xs
    | .arrayType _ t n => t.namesLocal ps || n.namesLocal ps
    | .fnType _ qs r => FnParam.anyLocal ps qs || r.namesLocal ps
    | .variant _ _ _ _ _ xs _ => Expr.anyLocal ps xs
    | .«match» _ x as => x.namesLocal ps || Arm.anyLocal ps as
    | .builtin f => f.namesLocal ps
    | .range _ b h l => b.namesLocal ps || h.namesLocal ps || l.namesLocal ps
    | .record _ h fs b =>
      h.namesLocal ps || RecordEntry.anyLocal ps fs || match b with
        | none => false
        | some b => b.namesLocal ps
    | .compr _ _ lo hi b => lo.namesLocal ps || hi.namesLocal ps || b.namesLocal ps

  def BuiltinForm.namesLocal (ps : Ids) : BuiltinForm → Bool
    | .typeOf _ x | .typeInfo _ x | .atStruct _ x | .ports _ x => x.namesLocal ps
    | .atField _ b k => b.namesLocal ps || k.namesLocal ps

  def Expr.anyLocal (ps : Ids) : List Expr → Bool
    | [] => false
    | x :: xs => x.namesLocal ps || Expr.anyLocal ps xs

  def Arm.anyLocal (ps : Ids) : List Arm → Bool
    | [] => false
    | .mk _ v :: as => v.namesLocal ps || Arm.anyLocal ps as

  def RecordEntry.anyLocal (ps : Ids) : List RecordEntry → Bool
    | [] => false
    | .mk _ v :: fs => v.namesLocal ps || RecordEntry.anyLocal ps fs

  def TypeExpr.namesLocal (ps : Ids) : TypeExpr → Bool
    | .name _ _ r => match r with | .local id => ps.contains id | _ => false
    | .unit _ => false
    | .index _ b xs => b.namesLocal ps || Expr.anyLocal ps xs
    | .tuple _ ts => TypeExpr.anyLocal ps ts
    | .array _ t n => t.namesLocal ps || n.namesLocal ps
    | .fn _ qs r => FnParam.anyLocal ps qs || r.namesLocal ps
    | .builtin f => f.namesLocal ps
    | .call _ _ e => e.namesLocal ps

  def TypeExpr.anyLocal (ps : Ids) : List TypeExpr → Bool
    | [] => false
    | t :: ts => t.namesLocal ps || TypeExpr.anyLocal ps ts

  def FnParam.anyLocal (ps : Ids) : List FnParam → Bool
    | [] => false
    | .mk _ t :: qs => t.namesLocal ps || FnParam.anyLocal ps qs
end

/-!
A function with the parameters `ps` and the result type `ret` is generic in two cases
(section 5.1). It has a `comptime` parameter, or a parameter type or its result type names one
of its parameters. The check reads only the resolved signature, so it needs no evaluation. A name
in the operands of a builtin in a type counts too: `fn f(x: UInt[8]) -> @TypeOf(x)` is generic.
So does a name in a call in a type: `fn f(n: Nat) -> g(n)` is generic.
-/
def generic (ps : List Param) (ret : TypeExpr) : Bool :=
  let ids : Ids := ps.foldl (fun m q => m.insert q.name.id ()) {}
  ps.any (fun q => q.mode == .comptime || q.ty.namesLocal ids) || ret.namesLocal ids

/-!
The bare names in the deducible positions of a type expression (section 5.6, **Deducible
position**), as local numbers with their positions, in pre-order. A deducible position is the
type expression itself, and each part of `[T; N]`, of `UInt[W]` and `SInt[W]`, of a tuple type,
and of a struct specialization `P[a0, ...]`. A length, a width, and a static argument are
expressions, so `Expr.deducible` gives the same forms in an expression: a name, `[T; N]`,
`UInt[W]`, `SInt[W]`, and `P[...]`. `struct i` tells if the item `i` is a struct. Each other form
has no deducible part, so `W` of `[T; 1 << W]` is not in a deducible position.
-/
mutual
  def TypeExpr.deducible (struct : Nat → Bool) : TypeExpr → List (Nat × Pos)
    | .name p _ (.local id) => [(id, p)]
    | .array _ t n => t.deducible struct ++ n.deducible struct
    | .index _ (.name _ _ (.type .uint)) [w] | .index _ (.name _ _ (.type .sint)) [w] =>
      w.deducible struct
    | .index _ (.name _ _ (.item i)) xs => if struct i then Expr.deducibleAll struct xs else []
    | .tuple _ ts => TypeExpr.deducibleAll struct ts
    | _ => []

  def TypeExpr.deducibleAll (struct : Nat → Bool) : List TypeExpr → List (Nat × Pos)
    | [] => []
    | t :: ts => t.deducible struct ++ TypeExpr.deducibleAll struct ts

  def Expr.deducible (struct : Nat → Bool) : Expr → List (Nat × Pos)
    | .name p _ (.local id) => [(id, p)]
    | .arrayType _ t n => t.deducible struct ++ n.deducible struct
    | .index _ (.name _ _ (.type .uint)) [w] | .index _ (.name _ _ (.type .sint)) [w] =>
      w.deducible struct
    | .index _ (.name _ _ (.item i)) xs => if struct i then Expr.deducibleAll struct xs else []
    | _ => []

  def Expr.deducibleAll (struct : Nat → Bool) : List Expr → List (Nat × Pos)
    | [] => []
    | x :: xs => x.deducible struct ++ Expr.deducibleAll struct xs
end

/-!
The inferable parameters of a function with the parameters `ps` (section 5.6, **Inferable
parameter**). A source is a parameter without the written `comptime` mark. A parameter `P` with
the mark is inferable when the type of a source has the bare name `P` in a deducible position.
Its entry is the index of its first source and the position of the first deducible occurrence of
`P` in the type of that source. Each other entry is `none`. `struct` tells if an item is a struct.
-/
def inferable (struct : Nat → Bool) (ps : List Param) : List (Option (Nat × Pos)) :=
  let sources := ps.zipIdx.filterMap fun (q, j) =>
    if q.mode == .comptime then none else some (j, q.ty.deducible struct)
  ps.map fun q =>
    if q.mode != .comptime then none
    else sources.findSome? fun (j, ds) => (ds.find? (·.1 == q.name.id)).map fun (_, p) => (j, p)

/-!
The short form of a function with an inferable parameter (section 5.6, **Two forms**). `entries`
holds the entry of each parameter in `inferable`. `names` holds the names of the inferable
parameters in parameter order.
-/
structure Form where
  entries : List (Option (Nat × Pos))
  names : List String

/-!
The form of a function with the parameters `ps`, or `none` when it has no inferable parameter.
The resolver gives it once for each item (`forms`), and pass 4 and pass 5 read it.
-/
def Form.of (struct : Nat → Bool) (ps : List Param) : Option Form :=
  let fs := inferable struct ps
  let names := (ps.zip fs).filterMap fun (q, e) => e.map fun _ => q.name.name.name
  if names.isEmpty then none else some ⟨fs, names⟩

/-! The number of arguments of the short form: one for each parameter that is not inferable. -/
def Form.size (f : Form) : Nat := (f.entries.filter (·.isNone)).length

/-! True if `got` arguments select the short form. -/
def Form.short (f : Form) (got : Nat) : Bool := got == f.size

/-! The indices of the parameters of the short form, in parameter order. -/
def Form.kept (f : Form) : List Nat :=
  (List.range f.entries.length).filter fun k => f.entries[k]?.join.isNone

/-! The place of the parameter `b` in the short form: the earlier parameters that it keeps. -/
def Form.at (f : Form) (b : Nat) : Nat := ((f.entries.take b).filter (·.isNone)).length

/-! The form of each item of a file, by item index. Only a function item can have one. -/
def forms (items : Array Item) : Array (Option Form) :=
  let struct (i : Nat) := items[i]? matches some (.struct ..)
  items.map fun
    | .fn _ _ _ ps _ _ => Form.of struct ps
    | _ => none

/-!
No number of arguments selects both forms (section 5.6, **Two forms**). A function with a form
has at least one inferable parameter. Thus its short form has fewer arguments.
-/
theorem Form.short_ne {struct : Nat → Bool} {ps : List Param} {f : Form}
    (h : Form.of struct ps = some f) {got : Nat} (hs : f.short got = true) :
    got ≠ ps.length := by
  have hlt : f.size < ps.length := by
    unfold Form.of at h
    dsimp only at h
    split at h
    · cases h
    · next hn =>
      cases h
      have hl : (inferable struct ps).length = ps.length := by simp [inferable]
      simp only [Form.size]
      rw [← hl, List.length_filter_lt_length_iff_exists]
      refine Classical.byContradiction fun hc => hn ?_
      simp only [List.isEmpty_iff, List.filterMap_eq_nil_iff]
      intro ⟨q, e⟩ hm
      have he : e ∈ inferable struct ps := (List.of_mem_zip hm).2
      cases e with
      | none => rfl
      | some x => exact absurd ⟨some x, he, by simp⟩ hc
  simp only [Form.short, beq_iff_eq] at hs
  omega

/-! `a` comes before `b` in position order (`Pos.compare`). -/
def before (a b : Pos) : Bool := Pos.compare a b == .lt

/-! The earlier of two errors by position. -/
def earlier (old : Option Error) (e : Error) : Option Error :=
  match old with
  | some o => if before e.pos o.pos then some e else some o
  | none => some e

/-!
The prelude struct `ReadResponse`: the item
`struct ReadResponse(comptime T: Type) { data: T, valid: Bool }`, already resolved (section
5.6). `Type` and `Bool` are the prelude types, and `T` is the local 0 of the item. It has no
source position, so each of its forms has the position `0:0`. Its errors report at its use.
-/
def response : Item :=
  let p : Pos := ⟨0, 0, 0⟩
  .struct p ⟨p, "ReadResponse"⟩ [⟨p, .comptime, ⟨⟨p, "T"⟩, 0⟩, .name p "Type" (.type .type)⟩]
    [⟨⟨p, "data"⟩, .name p "T" (.local 0)⟩, ⟨⟨p, "valid"⟩, .name p "Bool" (.type .bool)⟩] none
    true

/-!
A prelude struct of slice 4 (section 5.6) with the name `x` and the resolved fields `fs`. It has
no parameters. Each form has the position `0:0`.
-/
def preludeStruct4 (x : String) (fs : List (String × TypeExpr)) : Item :=
  let p : Pos := ⟨0, 0, 0⟩
  .struct p ⟨p, x⟩ [] (fs.map fun (f, t) => ⟨⟨p, f⟩, t⟩) none true

/-!
The prelude struct items in the order of section 5.6. They follow the user items, so `base` is
the index of the first one. `ReadResponse` comes first. `String`, `Type`, `Nat`, `Bool`, and
`List` are the prelude types. A field type refers to a prelude struct by its index from `base`,
never by a lookup in the item scope.
-/
def preludeStructs (base : Nat) : List Item :=
  let p : Pos := ⟨0, 0, 0⟩
  let prim (x : String) (t : PrimType) : TypeExpr := .name p x (.type t)
  let item (x : String) (k : Nat) : Expr := .name p x (.item (base + k))
  let list (x : Expr) : TypeExpr := .index p (prim "List" .list) [x]
  let str := prim "String" .string
  let ty := prim "Type" .type
  let nat := prim "Nat" .nat
  let bool := prim "Bool" .bool
  [response,
   preludeStruct4 "FieldInfo" [("name", str), ("ty", ty)],
   preludeStruct4 "TypeInfo"
     [("kind", str), ("fields", list (item "FieldInfo" 1)), ("element", ty), ("length", nat),
      ("width", nat), ("variants", list (item "VariantInfo" 3))],
   preludeStruct4 "VariantInfo"
     [("name", str), ("tag", nat), ("payload", list (.name p "Type" (.type .type)))],
   preludeStruct4 "PortKey" [("name", str), ("indexed", bool), ("index", nat)],
   preludeStruct4 "PortInfo"
     [("key", .name p "PortKey" (.item (base + 4))), ("ty", ty), ("is_input", bool),
      ("domain", str)]]

/-! The number of prelude struct items. -/
def preludeCount : Nat := (preludeStructs 0).length

/-! The name of an item. -/
def Item.name : Item → Ident
  | .const _ n .. | .fn _ _ n .. | .module _ n .. | .struct _ n .. | .alias _ n ..
  | .enum _ n .. | .«import» _ _ n => n

/-! The offset of the prelude struct `n` in `preludeStructs`, or none. -/
def preludeStruct (n : String) : Option Nat :=
  (preludeStructs 0).findIdx? (·.name.name == n)

/-!
The index of `ReadResponse` in a resolved file of `size` items. It is the first prelude struct,
so the read takes constant work.
-/
def responseIndex (size : Nat) : Nat := size - preludeCount

/-! The index of `FieldInfo`, the second prelude struct, in a resolved file of `size` items. -/
def fieldInfoIndex (size : Nat) : Nat := responseIndex size + 1

/-! The index of `TypeInfo`, the third prelude struct, in a resolved file of `size` items. -/
def typeInfoIndex (size : Nat) : Nat := responseIndex size + 2

/-! The index of `PortInfo`, the sixth prelude struct, in a resolved file of `size` items. -/
def portInfoIndex (size : Nat) : Nat := responseIndex size + 5

/-!
A visible declaration, the number of its scope, and the position of its name. The item scope has
the number 0.
-/
structure Binding where
  ref : Ref
  scope : Nat
  pos : Pos

/-!
What the family walk of a body knows of one port name. `family` holds its first indexed
declaration: the position of its name, the number of its family binder, and whether it is an
input. `scalar` holds the position of the name of its first scalar port.
-/
structure PortName where
  family : Option (Pos × Nat × Bool) := none
  scalar : Option Pos := none
  deriving Inhabited

/-!
The state of the walk. `env` maps each visible name to its innermost declaration. `scope` is the
number of the current scope, and `scopes` the next free scope number. `locals` is the next local
number of the current item, and `sites` its next call site. `ports` holds the port names of the
current body (`PortName`). `dup` holds the first `S002`, and `unknown` the first `S003`.
`failed` counts the `S003` errors, so a step can tell whether an earlier step failed.
-/
structure St where
  env : Std.TreeMap String Binding compare
  scope : Nat
  scopes : Nat
  locals : Nat
  sites : Nat
  ports : Std.TreeMap String PortName compare
  dup : Option Error
  unknown : Option Error
  failed : Nat

/-! An item scope: each item name of a file and the index of its item. -/
abbrev Names := Std.TreeMap String Nat compare

/-!
The context of the walk holds the parsed items of all files in index order, for the kind of an
item, without their `pub` marks. `pubs` holds the mark of each item. The context also holds the
item scope of the current file, which maps each item name to its index. A receiver call looks up
its name there, past each local. The prelude structs have the indices after the items of all
files. A path through an import needs three tables. The first is the alias table of the current
file (`aliases`). The others are the exports of each package by its number (`Space.exports`) and
the package name of each package (`packages`). `externs` holds the extern entries of the map,
and `namespaces` the Lean namespace of each package with a `lean` entry (slice 6a). A path
`stem::x` needs the file of each stem of the package (`stems`) and the item scope of each file
(`tables`). Its texts take the path of a file from the file table (`files`, F83).
-/
structure File where
  items : Array Source.Item
  names : Names
  pubs : Array Bool := #[]
  aliases : Package.Aliases := {}
  exports : Array Names := #[]
  packages : Array String := #[]
  externs : Package.Externs := {}
  namespaces : Std.TreeMap Nat String compare := {}
  stems : Names := {}
  tables : Array Names := #[]
  files : Array Package.FileInfo := #[]

abbrev M := ReaderT File (StateM St)

def recordDup (e : Error) : M Unit := modify fun s => { s with dup := earlier s.dup e }

def recordUnknown (e : Error) : M Unit :=
  modify fun s => { s with unknown := earlier s.unknown e, failed := s.failed + 1 }

/-!
Adds `n` to the current scope with `ref`. Another declaration of the same scope is `S002` at the
later of the two names. Only a family binder, which the body binds before its statements, can be
the later one. An indexed declaration binds its family again in its own block, so the same family
binder is no second declaration.
-/
def bind (n : Ident) (ref : Ref) : M Unit := do
  let s ← get
  if let some b := s.env.get? n.name then
    if b.scope == s.scope && !(ref matches .family .. && b.ref == ref) then
      let p := if before n.pos b.pos then b.pos else n.pos
      recordDup ⟨.S002, p, s!"`{n.name}` is already declared in this scope"⟩
  modify fun t => { t with env := t.env.insert n.name ⟨ref, t.scope, n.pos⟩ }

/-! The next local number. -/
def fresh : M Nat := modifyGet fun s => (s.locals, { s with locals := s.locals + 1 })

/-! Declares the local `n` with the next local number. -/
def declare (n : Ident) : M Binder := do
  let id ← fresh
  bind n (.local id)
  return ⟨n, id⟩

/-! The `S002` text of a family and a scalar port `x`, the earlier name at `b` (section 6.2). -/
def familyScalarText (x : String) (b : Pos) : String :=
  s!"`{x}` names a port family and a scalar port, here and at {b.line}:{b.col}; use one form " ++
    "for the name"

/-! The `S002` text of a family `x` with two directions, the earlier entry at `b` (section 6.2). -/
def familyDirectionsText (x : String) (b : Pos) : String :=
  s!"the port family `{x}` has an input entry and an output entry, here and at " ++
    s!"{b.line}:{b.col}; give the entries of one direction another name"

/-!
The family walk sees the port name `n`, with a key if `indexed`, as an input if `input`. The
walk runs in source order, so each `S002` is at the later name. The first indexed declaration of
`n` takes a local number and binds the family binder in the scope of the body.
-/
def seePort (n : Ident) (indexed input : Bool) : M Unit := do
  let fam (e : PortName) : M PortName := do
    let id ← fresh
    bind n (.family id input)
    return { e with family := some (n.pos, id, input) }
  let e := ((← get).ports.get? n.name).getD {}
  let e ← match indexed, e.family, e.scalar with
    | false, some (b, _), _ =>
      recordDup ⟨.S002, n.pos, familyScalarText n.name b⟩
      pure { e with scalar := e.scalar <|> some n.pos }
    | false, none, _ => pure { e with scalar := e.scalar <|> some n.pos }
    | true, _, some c =>
      recordDup ⟨.S002, n.pos, familyScalarText n.name c⟩
      if e.family.isSome then pure e else fam e
    | true, some (b, _, i), none =>
      if i != input then recordDup ⟨.S002, n.pos, familyDirectionsText n.name b⟩
      pure e
    | true, none, none => fam e
  modify fun s => { s with ports := s.ports.insert n.name e }

/-!
The family walk sees a port of the form `k`. A keyed port is no port name of the walk: its binder
is a name of the body only (section 5.6).
-/
def famPort (n : Ident) (k : PortForm α) (input : Bool) : M Unit :=
  match k with
  | .scalar => seePort n false input
  | .indexed _ => seePort n true input
  | .keyed _ => pure ()

/-!
The family walk of a body (section 5.6). It walks a module body and the body of a `fn` without
`comptime`. It visits each statement at each block depth in pre-order, before the statements
resolve.
-/
mutual
  def famStmt : Source.Stmt → M Unit
    | .input _ n k .. => famPort n k true
    | .output _ n k .. => famPort n k false
    | .ctIf _ _ y n => do
      famStmts y
      match n with
      | some n => famStmts n
      | none => pure ()
    | .ctFor _ _ _ _ b | .block _ b => famStmts b
    | _ => pure ()

  def famStmts : List Source.Stmt → M Unit
    | [] => pure ()
    | s :: ss => do famStmt s; famStmts ss
end

/-!
The binder of the port `n`. An indexed declaration of a walked body takes its family binder, and
it binds the name in its own block too (section 5.6). Another port declares a local.
-/
def port (n : Ident) (k : PortForm Expr) : M Binder := do
  if k matches .indexed _ then
    if let some ⟨some (_, id, input), _⟩ := (← get).ports.get? n.name then
      bind n (.family id input)
      return ⟨n, id⟩
  declare n

/-! Runs `act` in a new scope. The declarations of `act` are not visible after it. -/
def inScope (act : M α) : M α := do
  let s ← get
  set { s with scope := s.scopes, scopes := s.scopes + 1 }
  let r ← act
  modify fun t => { t with env := s.env, scope := s.scope }
  return r

/-! The `S003` text "`_` as a value" of section 6.2 (ADR 0056, F91). -/
def wildText : String :=
  "`_` is no name: `let _ = e;` discards `e`, and in a reset value `_` means no reset for a " ++
    "part; name a value"

/-! `S003` at `pos` for the name `n` that is neither declared nor in the prelude. -/
def missing (pos : Pos) (n : String) : M Unit :=
  recordUnknown ⟨.S003, pos, s!"`{n}` is not declared"⟩

/-!
The prelude declaration of the name `n`. A prelude struct is an item after the user items
(`preludeStructs`).
-/
def preludeDecl (n : String) : M (Option PreludeDecl) := do
  match prelude.lookup n with
  | some d => return some d
  | none => do
    let k := (← read).items.size
    return (preludeStruct n).map (.struct <| k + ·)

def inPrelude (n : String) : M (Option Ref) := return (← preludeDecl n).map (·.ref)

/-!
The declaration of the name `n` at `pos`, or `S003`. After an error, the walk continues with a
placeholder, and `resolve` discards its result.
-/
def lookup (pos : Pos) (n : String) : M (Option Ref) := do
  match (← get).env.get? n with
  | some b => return some b.ref
  | none =>
    match ← inPrelude n with
    | some r => return some r
    | none => missing pos n; return none

/-! An item that an `instance` can name: a module or an extern module. -/
def isModule (i : Nat) : M Bool :=
  return (← read).items[i]? matches some (.module ..) | some (.extern ..)

def wrongKind (pos : Pos) (n what : String) : M Unit :=
  recordUnknown ⟨.S003, pos, s!"`{n}` is not {what}"⟩

/-!
A name in a type position refers to a type: a prelude type, a `struct` item, a `type` item, an
`enum` item, or a local. Only `Elab` knows whether a local holds a type.
-/
def isType : Ref → M Bool
  | .type _ | .local _ => return true
  | .item i => do
    match (← read).items[i]? with
    | some (.struct ..) | some (.alias ..) | some (.enum ..) => return true
    | some _ => return false
    | none => return i - (← read).items.size < preludeCount
  | .fn _ | .family .. => return false

/-! The next call site of the current item body. -/
def site : M Nat := modifyGet fun s => (s.sites, { s with sites := s.sites + 1 })

/-!
The parameter of the function `f` that the receiver of a receiver call binds to. It is the first
parameter without a written `comptime` mark, also in a `comptime fn` (section 5.6).
-/
def receiver : Ref → M (Option Nat)
  | .item i => do
    match (← read).items[i]? with
    | some (.fn _ _ _ ps _ _) => return ps.findIdx? (·.mode != .comptime)
    | _ => return none
  | .fn g => return (fnModes g).findIdx? (· != .comptime)
  | _ => return none

/-! The `S003` text "Path without an enum" of section 6.2 for the path `x::y`. -/
def notEnumText (x y : String) : String :=
  s!"`{x}` is not an enum, an import, or a file of this package, so `{x}::{y}` names nothing; " ++
    "use the name of an enum, an import, or a file"

/-! The `S003` text "No item in the file" of section 6.2 for the file `f` and the name `x`. -/
def noFileItemText (f x : String) : String :=
  s!"the file `{f}` has no item `{x}`; use an item that `{f}` declares"

/-! The `S003` text "Unknown dependency" of section 6.2 for the dependency `a`. -/
def unknownDependencyText (a : String) : String :=
  s!"`{a}` is not a dependency of this package; add it to the aliases of the package in the " ++
    "dependency map"

/-! The `S003` text "No item in the package" of section 6.2 for the package `p` and the name `x`. -/
def noItemText (p x : String) : String :=
  s!"the package `{p}` has no item `{x}`; use an item that `{p}` declares"

/-!
The `S003` text "File of a package" of section 6.2 for the stem `x` of a member of the package `p`,
through the import alias `z`.
-/
def fileOfPackageText (x p z : String) : String :=
  s!"`{x}` is a file of the package `{p}`; an importer names a `pub` item without its file, " ++
    s!"as in `{z}::Name`"

/-! The `S003` text "Private item" of section 6.2 for the name `x` and the package `p`. -/
def privateText (x p : String) : String :=
  s!"`{x}` is private to the package `{p}`; mark it `pub` in `{p}`, or use a `pub` item"

/-! The `S002` text "Second import alias" for the name `z`, the earlier name at `b`. -/
def secondImportText (z : String) (b : Pos) : String :=
  s!"`{z}` is declared here and at {b.line}:{b.col}; rename the import alias or the item"

/-! The text of the parts `x` of a path before its last part, with `::` between them. -/
def pathPrefix (h : Option Ident) (x : Ident) : String :=
  match h with
  | some a => a.name ++ "::" ++ x.name
  | none => x.name

/-! The text of the path `h::x::y`, or `x::y` without `h`. -/
def pathName (h : Option Ident) (x y : Ident) : String := pathPrefix h x ++ "::" ++ y.name

/-!
The target of a path: a variant of an enum item, an item of a package, a prelude declaration of
`std::prelude`, or none after an error.
-/
inductive Target where
  | variant (item index : Nat)
  | item (index : Nat)
  | prelude (decl : PreludeDecl)
  | none

/-! True when the name `n` outside a path is the built-in package: `std` with no declaration. -/
def isStd (n : String) : M Bool := return n == stdName && !(← get).env.contains n

/-! The `S003` text "Import alias as a value" of section 6.2 for the name `z`. -/
def aliasValueText (z : String) : String :=
  s!"a value; an import alias names a package, so use it in a path `{z}::x`"

/-!
The target of a path of the built-in package `std`, with the parts after `std` (section 5.6). Only
`std::prelude::y` with a prelude name `y` has a target. Each other path is `S003` "No item in the
package" at its second part, and at `y` when only `y` is no prelude name.
-/
def stdPath (h : Option Ident) (x y : Ident) : M Target := do
  let noItem (n : Ident) : M Target := do
    recordUnknown ⟨.S003, n.pos, noItemText stdName n.name⟩
    return .none
  match h with
  | none => noItem y
  | some _ =>
    if x.name != "prelude" then return ← noItem x
    match ← preludeDecl y.name with
    | some d => return .prelude d
    | none => noItem y

/-! The stems of the members of the package `pkg` in the file table `files`, by their files. -/
def stemsOf (files : Array Package.FileInfo) (pkg : Nat) : Names :=
  files.zipIdx.foldl (init := {}) fun t (f, i) =>
    match f.stem with
    | some s => if f.pkg == pkg then t.insert s i else t
    | none => t

/-!
The item `x` of the package of the import item `i` (section 5.6). An import alias is no item of
the exports, so there is no re-export. A name that the package does not declare is `S003` "No
item in the package" at `x`. A stem of a member of the package is "File of a package" instead
(F83). An item without `pub` is `S003` "Private item" at `x`. An import of an unknown dependency
has its own `S003` at the import, so its paths add none.
-/
def pkgItem (i : Nat) (x : Ident) : M (Option Nat) := do
  let c ← read
  let some (.«import» _ d z) := c.items[i]? | return none
  let some k := c.aliases.get? d.name | return none
  let p := (c.packages[k]?).getD ""
  match (c.exports[k + 1]?).bind (·.get? x.name) with
  | none =>
    if (stemsOf c.files (k + 1)).contains x.name then
      recordUnknown ⟨.S003, x.pos, fileOfPackageText x.name p z.name⟩
    else recordUnknown ⟨.S003, x.pos, noItemText p x.name⟩
    return none
  | some j =>
    if c.pubs[j]?.getD false then return some j
    recordUnknown ⟨.S003, x.pos, privateText x.name p⟩
    return none

/-!
The item `x` of the member with the file index `f` of the own package (section 5.6, F83). Each
item of the member counts, with or without `pub`. An import alias is no item of a path. Thus a
name that the member does not declare is `S003` "No item in the file" at `x`, and so is a name
of an import alias.
-/
def memberItem (f : Nat) (x : Ident) : M (Option Nat) := do
  let c ← read
  match (c.tables[f]?).bind (·.get? x.name) with
  | some j => if !(c.items[j]? matches some (.«import» ..)) then return some j
  | none => pure ()
  let p := (Package.pathOf c.files f).getD ""
  recordUnknown ⟨.S003, x.pos, noFileItemText p x.name⟩
  return none

/-!
The variant `y` of the enum item `i` with the variants `vs`. The enum prints as `shown`. A name
that is no variant is `S003` at `y`, and the result is then the variant 0.
-/
def variantOf (i : Nat) (shown : String) (vs : List Source.Variant) (y : Ident) : M Target := do
  match vs.findIdx? (·.name.name == y.name) with
  | some j => return .variant i j
  | none =>
    recordUnknown ⟨.S003, y.pos, s!"`{shown}` has no variant `{y.name}`; use a variant " ++
      s!"that `{shown}` declares"⟩
    return .variant i 0

/-!
The target of the path `x::y`, or `h::x::y` with the first part `h`, at `pos` (section 5.6). The
first part resolves by the rule "Head of a path" (F83). Its order is an import alias of the file,
a stem of the package, an enum of the file, and then `std`. A local never names it, because a
local has no items. An import alias `a` gives the item of `a::x` (`pkgItem`), and a stem gives
the item of `stem::x` (`memberItem`). In a path of three parts that item must be an enum, with the
variant of `a::E::V`. An enum `E` gives the variant of `E::V`. The name `std` is the built-in
package (`stdPath`). Each other prefix is `S003` "Path without an enum" at `pos`. Its `{x}` is the
first part, or the first two parts when the first part resolves.
-/
def pathRef (pos : Pos) (h : Option Ident) (x y : Ident) : M Target := do
  let c ← read
  let notEnum (a b : String) : M Target := do
    recordUnknown ⟨.S003, pos, notEnumText a b⟩
    return .none
  -- The item of a path of two parts, or the enum of the variant of a path of three parts.
  let through (found : Option Nat) : M Target := do
    match found, h with
    | some j, none => return .item j
    | some j, some _ =>
      match c.items[j]? with
      | some (.enum _ _ _ vs) => variantOf j (pathPrefix h x) vs y
      | _ => notEnum (pathPrefix h x) y.name
    | none, _ => return .none
  let first := h.getD x
  let inner := if h.isSome then x else y
  let decl := (c.names.get? first.name).bind fun i => (c.items[i]?).map (i, ·)
  if let some (i, .«import» ..) := decl then return ← through (← pkgItem i inner)
  if let some f := c.stems.get? first.name then return ← through (← memberItem f inner)
  match decl, h with
  | some (i, .enum _ _ _ vs), none => variantOf i x.name vs y
  | some (_, .enum ..), some _ => notEnum (pathPrefix h x) y.name
  | _, _ =>
    if first.name == stdName then return ← stdPath h x y
    match h with
    | none => notEnum x.name y.name
    | some a => notEnum a.name x.name

/-!
The kind of the target of a receiver call that is no function (section 6.2, ADR 0046). An import
alias is a `package`, with the path of its fix when the ordinary scoping at the call finds the
alias (rows 6 and 7). `local` is a bare name that only the ordinary scoping declares.
-/
inductive NotFn where
  | struct | constant | type | module | variant
  | package (fix : Option String) | «local»

/-!
The `S003` texts "Receiver call of" a kind of section 6.2, for the name or path `x`. The kinds
are a struct, a constant, a type, a module, a variant, an import alias, a hidden import alias,
and a local.
-/
def notFnText (x : String) : NotFn → String
  | .struct => s!"`{x}` is a struct, not a function; a receiver call `a.f()` names only a " ++
    s!"function, so build a `{x}` with its constructor, or name a function after the dot"
  | .constant => s!"`{x}` is a constant, not a function; a receiver call `a.f()` names only a " ++
    s!"function, so write `{x}(a)` if `{x}` holds a function value, or name a function after " ++
    "the dot"
  | .type => s!"`{x}` is a type, not a function; a receiver call `a.f()` names only a " ++
    "function, so name a function after the dot"
  | .module => s!"`{x}` is a module, not a function; a receiver call `a.f()` names only a " ++
    "function, so name a function after the dot"
  | .variant => s!"`{x}` is a variant, not a function; a receiver call `a.f()` names only a " ++
    "function, so name a function after the dot"
  | .package (some w) => s!"`{x}` names a package, not a function; a receiver call `a.f()` " ++
    s!"names only a function, so name a function of its package by a path, as in `a.{w}::f()`"
  | .package none => s!"`{x}` names a package, not a function; a receiver call `a.f()` names " ++
    "only a function, so name a function after the dot"
  | .«local» => s!"`{x}` is a local declaration, not a function item; a receiver call `a.f()` " ++
    s!"never names a local declaration, so write `{x}(a)` if `{x}` holds a function value, or " ++
    "name a function after the dot"

/-!
The kind of the item `it` after the dot of a receiver call, or `none` for a function. A `pub`
mark keeps the kind of its item. An import alias is a package with the fix `fix`.
-/
def itemKind (fix : Option String) : Source.Item → Option NotFn
  | .fn .. => none
  | .const .. => some .constant
  | .struct .. => some .struct
  | .alias .. | .enum .. => some .type
  | .module .. | .extern .. => some .module
  | .«import» .. => some (.package fix)
  | .pub _ it => itemKind fix it

/-!
The kind of the item `i` after the dot, as `itemKind`. An index after the user items is a prelude
struct (`preludeStructs`).
-/
def kindAt (fix : Option String) (i : Nat) : M (Option NotFn) := do
  match (← read).items[i]? with
  | some it => return itemKind fix it
  | none => return some .struct

/-! The kind of a prelude declaration after the dot, or `none` for a prelude function. -/
def preludeKind : PreludeDecl → M (Option NotFn)
  | .fn _ => return none
  | .type _ => return some .type
  | .struct i => kindAt none i

/-! The reference `r` of a function, or the kind `k` of a target that is no function. -/
def asFn (r : Ref) : Option NotFn → Except NotFn Ref
  | none => .ok r
  | some k => .error k

/-!
The function of the receiver call with the callee `m` (section 5.6, ADR 0046), with its reference.
A name resolves in the item scope, then in the prelude, and never to a local. A path resolves as
the callee path of a plain call (`pathRef`), so a local never hides an import alias in it. Its
target must be a function only when the path resolves without an error. Thus the error of the path
stays the error of the call. Each target that is no function is `S003` at the name or the start
of the path, with the text of its kind (`notFnText`). Take a bare name that the item scope and
the prelude do not declare. It is "Receiver call of a local" when the ordinary scoping at the
call declares it, else it has the text of an undeclared name. The name `std` without an item is
the built-in package. A path after the dot never continues, so its fix never names a path.
-/
def method : Source.Callee → M Ref
  | .name m => do
    let notFn (k : NotFn) : M Ref := do
      recordUnknown ⟨.S003, m.pos, notFnText m.name k⟩
      return default
    let found := (← get).env.get? m.name
    let named ← match (← read).names.get? m.name with
      | some i =>
        let fix := if found.map (·.ref) == some (.item i) then some m.name else none
        pure (some (asFn (.item i) (← kindAt fix i)))
      | none => match ← preludeDecl m.name with
        | some d => pure (some (asFn d.ref (← preludeKind d)))
        | none => pure none
    match named with
    | some (.ok f) => return f
    | some (.error k) => notFn k
    | none =>
      if m.name == stdName then
        return ← notFn (.package (if found.isNone then some "std::prelude" else none))
      if found.isSome then return ← notFn .«local»
      missing m.pos m.name; return default
  | .path q h x y => do
    -- `variantOf` gives the variant 0 after its error, which a type path needs, so the count of
    -- the errors tells whether the path resolved.
    let before := (← get).failed
    let t ← pathRef q h x y
    if (← get).failed != before then return default
    let r ← match t with
      | .variant .. => pure (Except.error NotFn.variant)
      | .item j => pure (asFn (.item j) (← kindAt none j))
      | .prelude d => pure (asFn d.ref (← preludeKind d))
      -- An import of an unknown dependency has its own `S003`, so its path adds none.
      | .none => return default
    match r with
    | .ok f => return f
    | .error k =>
      recordUnknown ⟨.S003, q, notFnText (pathName h x y) k⟩
      return default

/-! The `S003` text of a path `x` in a pattern that names no variant. -/
def notVariantText (x : String) : String :=
  s!"`{x}` is not a variant; a pattern names a variant, for example `E::V`"

/--
The value of the path `h::x::y` at `p` with the target `t` that is not a variant: an item of a
package or a prelude declaration. A module is no value, as for a name. The node prints as the path.
-/
def pathItem (p : Pos) (h : Option Ident) (x y : Ident) : Target → M Expr
  | .item j => do
    if ← isModule j then
      wrongKind p (pathName h x y) "a value; a module is used only in an `instance`"
    return .name p (pathName h x y) (.item j)
  | .prelude d => return .name p (pathName h x y) d.ref
  | _ => return .name p (pathName h x y) default

/-!
The name `n` at `p` in an expression. A module and an import alias are no value. The name `_` is
no name, so it reads no declaration (F91).
-/
def nameExpr (p : Pos) (n : String) : M Expr := do
  if n == "_" then
    recordUnknown ⟨.S003, p, wildText⟩
    return .name p n default
  if ← isStd n then
    wrongKind p n (aliasValueText n)
    return .name p n default
  let r ← lookup p n
  if let some (.item i) := r then
    if ← isModule i then wrongKind p n "a value; a module is used only in an `instance`"
    if (← read).items[i]? matches some (.«import» ..) then wrongKind p n (aliasValueText n)
  return .name p n (r.getD default)

/-! The path `h::x::y` at `p` in an expression: a variant without a call, or an item. -/
def pathExpr (p : Pos) (h : Option Ident) (x y : Ident) : M Expr := do
  match ← pathRef p h x y with
  | .variant i j => return .variant p ⟨x.pos, pathPrefix h x⟩ y i j [] false
  | t => pathItem p h x y t

/-!
The call at `p` with the site `k` of the path `h::x::y` at `q`, with the resolved arguments
`args`: a constructor of a variant, or a call of an item. A constructor makes no call frame, but
its call node keeps its site. The errors of the path are before those of the arguments, and the
first error by position wins, so the arguments can resolve first.
-/
def pathCall (p q : Pos) (h : Option Ident) (x y : Ident) (k : Nat) (args : List Expr) :
    M Expr := do
  match ← pathRef q h x y with
  | .variant i j => return .variant q ⟨x.pos, pathPrefix h x⟩ y i j args true
  | t => return .call p (← pathItem q h x y t) args k

/-- A pattern: its path, then its binders in the current scope. -/
def pattern : Source.Pattern → M Pattern
  | .wild p => return .wild p
  | .int p n k => return .int p n k
  | .bool p b => return .bool p b
  | .variant p h x y bs => do
    let (i, j) ← match ← pathRef p h x y with
      | .variant i j => pure (i, j)
      | .item _ | .prelude _ =>
        recordUnknown ⟨.S003, p, notVariantText (pathName h x y)⟩
        pure (0, 0)
      | .none => pure (0, 0)
    let bs ← bs.mapM (·.mapM declare)
    return .variant p ⟨x.pos, pathPrefix h x⟩ y i j bs

mutual
  def expr : Source.Expr → M Expr
    | .num p v => return .num p v
    | .bool p v => return .bool p v
    | .str p v => return .str p v
    | .name p n => nameExpr p n
    | .unary p op a => return .unary p op (← expr a)
    | .binary p op l r => return .binary p op (← expr l) (← expr r)
    | .cond p c y n => return .cond p (← expr c) (← expr y) (← expr n)
    | .call p (.path q h x y) xs => do
      let k ← site
      pathCall p q h x y k (← xs.mapM expr)
    | .call p f xs => do
      let k ← site
      return .call p (← expr f) (← xs.mapM expr) k
    | .index p b xs => do
      let b ← expr b
      return .index p b (← indexArgs (b matches .name _ _ (.type .instance)) xs)
    | .field p b f => return .field p (← expr b) f
    | .unit p => return .unit p
    | .tuple p xs => return .tuple p (← xs.mapM expr)
    | .array p xs => return .array p (← xs.mapM expr)
    | .select p b l k => return .select p (← expr b) l k
    | .arrayType p t n => return .arrayType p (← typeExpr t) (← expr n)
    | .method p r m xs => do
      let k ← site
      let r ← expr r
      let f ← method m
      return .method p r m f (← receiver f) (← xs.mapM expr) k
    | .fnType p ps r => do
      let ps ← ps.mapM fnParam
      return .fnType p ps (← typeExpr r)
    | .path p h x y => pathExpr p h x y
    | .«match» p x as => do
      let x ← expr x
      return .«match» p x (← as.mapM arm)
    | .builtin p a => return .builtin (← builtinForm p a)
    | .range p b h l => return .range p (← expr b) (← expr h) (← expr l)
    | .record p h fs b => do
      let h ← expr h
      let fs ← fs.mapM entry
      match b with
      | none => return .record p h fs none
      | some b => return .record p h fs (some (← expr b))
    | .compr p i lo hi b => do
      -- The bounds resolve outside the scope of the binder, as in a `comptime for` (F90).
      let lo ← expr lo
      let hi ← expr hi
      inScope do
        let i ← declare i
        return .compr p i lo hi (← expr b)

  /-- An entry of a record literal: its name stays, and its value resolves. -/
  def entry : Source.RecordEntry → M RecordEntry
    | .mk f v => return .mk f (← expr v)

  /-- The form of the builtin at `p` with the operands `a`. -/
  def builtinForm (p : Pos) : Source.BuiltinArgs → M BuiltinForm
    | .typeOf x => return .typeOf p (← expr x)
    | .typeInfo x => return .typeInfo p (← expr x)
    | .struct x => return .atStruct p (← expr x)
    | .field b k => return .atField p (← expr b) (← expr k)
    | .ports x => return .ports p (← expr x)

  def typeExpr : Source.TypeExpr → M TypeExpr
    | .name p n => do
      if ← isStd n then
        wrongKind p n "a type"
        return .name p n default
      match ← lookup p n with
      | some r =>
        unless ← isType r do wrongKind p n "a type"
        return .name p n r
      | none => return .name p n default
    | .index p b xs => do
      let b ← typeExpr b
      return .index p b (← indexArgs (b matches .name _ _ (.type .instance)) xs)
    | .unit p => return .unit p
    | .tuple p ts => return .tuple p (← ts.mapM typeExpr)
    | .array p t n => return .array p (← typeExpr t) (← expr n)
    | .fn p ps r => do
      let ps ← ps.mapM fnParam
      return .fn p ps (← typeExpr r)
    | .builtin p a => return .builtin (← builtinForm p a)
    | .call p f xs => do
      -- The call expression of the same text (section 5.6), as `callee` resolves a call.
      let k ← site
      let e ← match f with
        | .path q h x y => do pathCall p q h x y k (← xs.mapM expr)
        | f => do pure (.call p (← callee f) (← xs.mapM expr) k)
      return .call p (.call p f xs) e
    | .path p h q n => do
      let x := pathName h q n
      match ← pathRef p h q n with
      | .item j =>
        unless ← isType (.item j) do wrongKind p x "a type"
        return .name p x (.item j)
      | .prelude d =>
        unless ← isType d.ref do wrongKind p x "a type"
        return .name p x d.ref
      | .variant .. => wrongKind p x "a type"; return .name p x default
      | .none => return .name p x default

  /--
  The type `t` as an expression, the callee of a call in a type position. Each type form resolves
  as the expression of the same text, so a name follows the scoping of a name in an expression. A
  tuple type is a tuple of types, `[T; N]` is an array type, and `fn (...) -> R` is a function
  type in an expression.
  -/
  def callee : Source.TypeExpr → M Expr
    | .name p n => nameExpr p n
    | .path p h x y => pathExpr p h x y
    | .index p b xs => do
      let b ← callee b
      return .index p b (← indexArgs (b matches .name _ _ (.type .instance)) xs)
    | .call p f xs => do
      let k ← site
      match f with
      | .path q h x y => pathCall p q h x y k (← xs.mapM expr)
      | f => return .call p (← callee f) (← xs.mapM expr) k
    | .unit p => return .unit p
    | .tuple p ts => return .tuple p (← ts.mapM callee)
    | .array p t n => return .arrayType p (← typeExpr t) (← expr n)
    | .fn p ps r => do
      let ps ← ps.mapM fnParam
      return .fnType p ps (← typeExpr r)
    | .builtin p a => return .builtin (← builtinForm p a)

  /--
  The arguments of an index. The first argument of the prelude `Instance` (`inst`) resolves by
  the ordinary scoping to a module item, or a path to a module item of a package. Another first
  argument is `S003` at its start. That error comes first at its position, so it replaces each
  `S003` in the argument. A path with its own `S003` keeps it.
  -/
  def indexArgs (inst : Bool) : List Source.Expr → M (List Expr)
    | x :: xs => do
      if !inst then return (← expr x) :: (← xs.mapM expr)
      let rest (m : Expr) : M (List Expr) := return m :: (← xs.mapM expr)
      if let .name p n := x then
        if let some ⟨.item i, _, _⟩ := (← get).env.get? n then
          if ← isModule i then return ← rest (.name p n (.item i))
      let old := (← get).unknown
      if let .path p h q n := x then
        match ← pathRef p h q n with
        | .item j => if ← isModule j then return ← rest (.name p (pathName h q n) (.item j))
        | .none => return ← rest (.name p (pathName h q n) default)
        | .variant .. | .prelude _ => pure ()
      let m ← match x with
        | .name p n => pure (Expr.name p n default)
        | .path p h q n => pure (Expr.name p (pathName h q n) default)
        | x => expr x
      modify fun s => { s with unknown := earlier old ⟨.S003, m.pos, instanceText⟩ }
      rest m
    | [] => return []

  /-- A parameter type of a function type. It declares no name. -/
  def fnParam : Source.FnParam → M FnParam
    | .mk m t => return .mk m (← typeExpr t)

  /-- An arm: its patterns in list order, then its value, in a new scope. -/
  def arm : Source.Arm → M Arm
    | .mk qs v => inScope do
      let qs ← qs.mapM pattern
      return .mk qs (← expr v)
end

/-!
The reset value of a `reg` (ADR 0056, F92). The name `_` at a hole position is a hole. The value
itself is a hole position. So is each part of a form at a hole position: an entry value, a base,
an element, and the body of a comprehension. Each other
form resolves as an expression does, so a `_` there is `S003` "`_` as a value". The parts resolve
in the order of `expr`.
-/
mutual
  def resetExpr : Source.Expr → M Expr
    | .name p "_" => return .hole p
    | .record p h fs b => do
      let h ← expr h
      let fs ← fs.mapM resetEntry
      match b with
      | none => return .record p h fs none
      | some b => return .record p h fs (some (← resetExpr b))
    | .array p xs => return .array p (← xs.mapM resetExpr)
    | .tuple p xs => return .tuple p (← xs.mapM resetExpr)
    | .compr p i lo hi b => do
      let lo ← expr lo
      let hi ← expr hi
      inScope do
        let i ← declare i
        return .compr p i lo hi (← resetExpr b)
    | e => expr e

  /-- An entry of a record literal at a hole position: its value is at a hole position. -/
  def resetEntry : Source.RecordEntry → M RecordEntry
    | .mk f v => return .mk f (← resetExpr v)
end

/-!
The module item of an `instance` with the module path `qs::m`. A path of more than one part is
`S003` at its first part when it names no module item of a package.
-/
def moduleRef (qs : List Ident) (m : Ident) : M Nat := do
  match qs with
  | [] =>
    if ← isStd m.name then
      wrongKind m.pos m.name "a module"
      return 0
    match ← lookup m.pos m.name with
    | some (.item i) => if ← isModule i then return i
    | some _ => pure ()
    | none => return 0
    wrongKind m.pos m.name "a module"
    return 0
  | a :: rest =>
    let (h, x) := match rest with
      | b :: _ => (some a, b)
      | [] => (none, a)
    match ← pathRef a.pos h x m with
    | .item j => if ← isModule j then return j
    | .variant .. | .prelude _ => pure ()
    | .none => return 0
    wrongKind a.pos (pathName h x m) "a module"
    return 0

/-! The text of the module path `qs::m` of an `instance`. -/
def moduleText (qs : List Ident) (m : Ident) : String :=
  String.join (qs.map (·.name ++ "::")) ++ m.name

/-!
The domain annotation `in d` of a declaration (slice 6b). The name resolves by the ordinary
scoping of an expression (section 5.6).
-/
def domainRef (d : Option Ident) : M (Option Expr) :=
  d.mapM fun x => expr (.name x.pos x.name)

/-!
The key, the type, and the domain annotation of a port, in source order. A family key comes
before the type, and an `as` key comes after the annotation.
-/
def portParts (k : PortForm Source.Expr) (ty : Source.TypeExpr) (d : Option Ident) :
    M (PortForm Expr × TypeExpr × Option Expr) :=
  match k with
  | .scalar => do
    let ty ← typeExpr ty
    return (.scalar, ty, ← domainRef d)
  | .indexed e => do
    let e ← expr e
    let ty ← typeExpr ty
    return (.indexed e, ty, ← domainRef d)
  | .keyed e => do
    let ty ← typeExpr ty
    let d ← domainRef d
    return (.keyed (← expr e), ty, d)

mutual
  def stmt : Source.Stmt → M Stmt
    | .local p m n ty v => do
      let ty ← ty.mapM typeExpr
      let v ← expr v
      -- A `let` with the binder `_` discards its value, so it binds no name (F91).
      let b ← if n.name == "_" then pure ⟨n, ← fresh⟩ else declare n
      return .local p m b ty v
    | .assign p t v => return .assign p (← expr t) (← expr v)
    | .connect p t v => return .connect p (← expr t) (← expr v)
    | .reg p n ty dm i => do
      let ty ← typeExpr ty
      let dm ← domainRef dm
      let i ← i.mapM resetExpr
      return .reg p (← declare n) ty dm i
    | .wire p n ty dm => do
      let ty ← typeExpr ty
      let dm ← domainRef dm
      return .wire p (← declare n) ty dm
    | .mem p n w d dm => do
      let w ← typeExpr w
      let d ← expr d
      let dm ← domainRef dm
      return .mem p (← declare n) w d dm
    | .input p n k ty dm => do
      let (k, ty, dm) ← portParts k ty dm
      return .input p (← port n k) k ty dm
    | .output p n k ty dm => do
      let (k, ty, dm) ← portParts k ty dm
      return .output p (← port n k) k ty dm
    | .inst p n qs m xs map => do
      let i ← moduleRef qs m
      let xs ← xs.mapM expr
      -- The domain value of an entry resolves as an expression; its formal resolves in pass 5.
      let map ← map.mapM (·.mapM fun b => do
        return (b.formal, ← expr (.name b.actual.pos b.actual.name)))
      let pos := (qs.head?.map (·.pos)).getD m.pos
      return .inst p (← declare n) ⟨pos, moduleText qs m⟩ i xs map
    | .ret p v => return .ret p (← v.mapM expr)
    | .ctIf p c y n => do
      let c ← expr c
      let y ← inScope (stmts y)
      let n ← match n with
        | some n => some <$> inScope (stmts n)
        | none => pure none
      return .ctIf p c y n
    | .ctFor p i lo hi b => do
      let lo ← expr lo
      let hi ← expr hi
      inScope do
        let i ← declare i
        return .ctFor p i lo hi (← stmts b)
    | .block p b => return .block p (← inScope (stmts b))
    | .expr p v => return .expr p (← expr v)
    | .alias p n t => do let t ← typeExpr t; return .alias p (← declare n) t

  /-- The statements of one scope, in a loop. -/
  def stmts (ss : List Source.Stmt) : M (List Stmt) := ss.mapM stmt
end

def param (p : Source.Param) : M Param := do
  let ty ← typeExpr p.ty
  return ⟨p.pos, p.mode, ← declare p.name, ty⟩

/-! A bit range of a layout record: its bounds resolve as expressions, `hi` first. -/
def bitRange (r : BitRange) : M Range := do
  let hi ← expr r.hi
  return ⟨hi, ← r.lo.mapM expr⟩

/-!
The members of a struct: its fields, and the parts of its layout when it has a word type `w`
(ADR 0057). A field name is not a local, so the fields have their own table of names. A second
field with one name is `S002` at its name. Reserved bits have no name. The word type resolves
first. Then each member resolves in declaration order: its bit range, then the type of a field.
-/
def members (w : Option Source.TypeExpr) (ms : List Source.Member) :
    M (List StructField × Option Layout) := do
  let word ← w.mapM typeExpr
  let mut seen : Std.TreeMap String Unit compare := {}
  let mut out : Array StructField := #[]
  let mut parts : Array Part := #[]
  for m in ms do
    match m with
    | .field f =>
      if seen.contains f.name.name then
        recordDup ⟨.S002, f.name.pos, s!"the field `{f.name.name}` is already declared"⟩
      seen := seen.insert f.name.name ()
      let r ← f.range.mapM bitRange
      let g : StructField := ⟨f.name, ← typeExpr f.ty⟩
      if let some r := r then parts := parts.push (.field r g)
      out := out.push g
    | .reserved p r => parts := parts.push (.reserved p (← bitRange r))
  return (out.toList, word.map fun w => ⟨w, parts.toList⟩)

/-!
The variants of an enum. A variant name is not a local, so the variants have their own table of
names. A second variant with one name is `S002` at its name.
-/
def variants (vs : List Source.Variant) : M (List Variant) := do
  let mut seen : Std.TreeMap String Unit compare := {}
  let mut out : Array Variant := #[]
  for v in vs do
    if seen.contains v.name.name then
      recordDup ⟨.S002, v.name.pos, s!"the variant `{v.name.name}` is already declared in this " ++
        "enum; rename one of the two variants"⟩
    seen := seen.insert v.name.name ()
    let ps ← v.payload.mapM typeExpr
    out := out.push ⟨v.name, ps, ← expr v.tag⟩
  return out.toList

/-!
The parameters, the domain names, and the body of an item share one new scope. A module body and
the body of a `fn` without `comptime` have port names (`ports`).
-/
def body (act : M α) : M α := do
  modify fun s => { s with locals := 0, ports := {} }
  inScope act

/-! The statements of an item body. Their call sites count from 0. -/
def bodyStmts (ss : List Source.Stmt) : M (List Stmt) := do
  modify fun s => { s with sites := 0 }
  stmts ss

/-! The `S003` text "Unknown extern key" (section 6.2). -/
def unknownExternText (k : String) : String :=
  s!"the dependency map has no extern `\"{k}\"`; add the key to the map, or use a key that the " ++
    "map lists"

/-! The `S003` texts of a contract path (section 6.2). -/
def contractPathText (qs : List Ident) (m : Ident) : String :=
  let x := String.join (qs.map (·.name ++ "::")) ++ m.name
  s!"`{x}` is not a path `a::Name` with an import alias `a`; name the contract and the proof " ++
    "through the import of their package"

def noLeanText (p : String) : String :=
  s!"the package `{p}` has no Lean modules in the dependency map; add a `lean` entry for " ++
    s!"`{p}` to the map"

/-!
The package and the Lean name of the contract or proof path `qs::m`, in the scope of the file
(section 5.6, F54). A path `a::C` with an import alias `a` gives the index of the package of `a`.
It also gives the Lean name `N.C`, with the Lean namespace `N` of the `lean` entry of the package.
Another path is `S003` "Contract path" at its start. A package without a `lean` entry is `S003`
"Contract without Lean modules" at `a`. An import of an unknown dependency has its own `S003`, so
its path adds none. The result after an error is the package 0 and the empty name.
-/
def contractRef (qs : List Ident) (m : Ident) : M (Nat × String) := do
  let c ← read
  let start := (qs.head?).getD m
  let bad : M (Nat × String) := do
    recordUnknown ⟨.S003, start.pos, contractPathText qs m⟩
    return (0, "")
  let [a] := qs | bad
  let some ⟨.item i, _, _⟩ := (← get).env.get? a.name | bad
  let some (.«import» _ d _) := c.items[i]? | bad
  let some k := c.aliases.get? d.name | return (0, "")
  match c.namespaces.get? k with
  | some ns => return (k, ns ++ "." ++ m.name)
  | none =>
    let p := (c.packages[k]?).getD ""
    recordUnknown ⟨.S003, a.pos, noLeanText p⟩
    return (0, "")

/-!
A module, or an extern with its key `ext`. An extern has no parameters. A key without an extern
entry in the map is `S003` at the string. The paths of an attachment resolve in the scope of the
file, before the parameters. Its arguments resolve in the scope of the parameters and the domain
names (section 5.6).
-/
def moduleItem (p : Pos) (n : Ident) (ps : List Source.Param) (ds : Option (List Ident))
    (b : List Source.Stmt) (ext : Option Key) (a : Option Attachment) : M Item := body do
  let ext ← ext.mapM fun x => do
    match (← read).externs.get? x.key with
    | some e => pure { x with entry := e }
    | none =>
      recordUnknown ⟨.S003, x.pos, unknownExternText x.key⟩
      pure x
  let refs ← a.mapM fun a => do
    return (← contractRef a.contractQuals a.contract, ← contractRef a.proofQuals a.proof)
  -- The implicit `clock` has no token, so it comes before the parameters.
  let clock ← if ds.isNone then some <$> declare ⟨p, "clock"⟩ else pure none
  let ps ← ps.mapM param
  let ds ← match clock with
    | some c => pure [c]
    | none => (ds.getD []).mapM declare
  let attach ← match a, refs with
    | some a, some ((ck, cn), (pk, pn)) =>
      let cs ← a.contractArgs.mapM expr
      let qs ← a.proofArgs.mapM expr
      let start (qs : List Ident) (m : Ident) : Pos := ((qs.head?).getD m).pos
      pure (some ⟨a.pos, ⟨start a.contractQuals a.contract, ck, cn, cs⟩,
        ⟨start a.proofQuals a.proof, pk, pn, qs⟩⟩)
    | _, _ => pure none
  famStmts b
  return .module p n ps ds (← bodyStmts b) ext attach

def item : Source.Item → M Item
  | .«import» p d n => do
    unless (← read).aliases.contains d.name do
      recordUnknown ⟨.S003, d.pos, unknownDependencyText d.name⟩
    return .«import» p d n
  | .pub _ i => item i
  | .const p n ty v => return .const p n (← typeExpr ty) (← expr v)
  | .fn p c n ps r b => body do
    let ps ← ps.mapM param
    let r ← typeExpr r
    unless c do famStmts b
    return .fn p c n ps r (← bodyStmts b)
  | .module p n ps ds a b => moduleItem p n ps ds b none a
  | .extern p n ds kp k b => moduleItem p n [] ds b (some { pos := kp, key := k }) none
  | .struct p n ps w ms => body do
    let ps ← ps.mapM param
    let (fs, l) ← members w ms
    return .struct p n ps fs l false
  | .alias p n t => return .alias p n (← typeExpr t)
  | .enum p n t vs => do
    let t ← typeExpr t
    return .enum p n t (← variants vs)

def itemName : Source.Item → Ident
  | .const _ n .. | .fn _ _ n .. | .module _ n .. | .extern _ n .. | .struct _ n .. | .alias _ n ..
  | .enum _ n .. | .«import» _ _ n => n
  | .pub _ i => itemName i

/-! The item after its `pub` mark, and whether it has the mark. -/
def unpub : Source.Item → Source.Item × Bool
  | .pub _ i => (i, true)
  | i => (i, false)

/-!
Binds the name `n` of the item `i` in the item scope. A second declaration of a name is `S002` at
the later name. It has the text "Second import alias" when one of the two is an import alias.
-/
def bindItem (n : Ident) (i : Nat) : M Unit := do
  let items := (← read).items
  let isImport (k : Nat) : Bool := items[k]? matches some (.«import» ..)
  if let some ⟨.item j, 0, b⟩ := (← get).env.get? n.name then
    if isImport i || isImport j then
      recordDup ⟨.S002, n.pos, secondImportText n.name b⟩
      modify fun t => { t with env := t.env.insert n.name ⟨.item i, t.scope, n.pos⟩ }
      return
  bind n (.item i)

/-! The item scope of the file `items` that starts at the index `base`. -/
def names (base : Nat) (items : List Source.Item) : Names :=
  items.zipIdx.foldl (fun m (it, i) => m.insert (itemName it).name (base + i)) {}

/-!
The workspace `w` as the walk needs it. It holds the items of all files in index order without
their `pub` marks, and the mark of each item. It also holds the index of the first item of each
file, and the item scope of each file. `exports` holds the items of each package by its number,
for a path `a::x` (section 9.7). An import alias is no item of a path, so it is not there
(section 5.6). A `pub` item wins over an item without the mark. Thus the look-up finds the `pub`
item of a name in each member of the package (F83).
-/
structure Space where
  items : Array Source.Item
  pubs : Array Bool
  bases : List Nat
  tables : Array Names
  exports : Array Names

def space (w : Package.Workspace (List Source.Item)) : Space :=
  let table := w.table
  let start : Space := ⟨#[], #[], [], #[], Array.replicate (w.packages.size + 1) {}⟩
  w.files.zipIdx.foldl (init := start) fun sp (f, file) =>
    let us := f.map unpub
    -- The table covers each file, and `exports` has an entry for each package of the table, so
    -- neither look-up falls back.
    let k := Package.packageOf table file
    let ex := (us.zipIdx.foldl (init := (sp.exports[k]?).getD {}) fun t ((it, pub), i) =>
      let x := (itemName it).name
      if it matches .«import» .. then t
      else if pub || !t.contains x then t.insert x (sp.items.size + i) else t)
    ⟨sp.items ++ (us.map (·.1)).toArray, sp.pubs ++ (us.map (·.2)).toArray,
      sp.bases ++ [sp.items.size], sp.tables.push (names sp.items.size f), sp.exports.set! k ex⟩

/-! The `S002` text "Namespace name taken" of section 6.2 for the name `x` and the file `f`. -/
def namespaceTakenText (x f : String) : String :=
  s!"`{x}` is the name of the file `{f}` of this package; rename the import alias or the enum"

/-!
`S002` "Namespace name taken" for each import alias and enum of the items `items` with the name
of a stem of the package (section 5.6, F83). It is at the name of the alias or the enum.
-/
def namespaces (items : List Source.Item) : M Unit := do
  let c ← read
  for it in items do
    let n := itemName it
    if let some f := c.stems.get? n.name then
      if (unpub it).1 matches .«import» .. | .enum .. then
        let p := (Package.pathOf c.files f).getD ""
        recordDup ⟨.S002, n.pos, namespaceTakenText n.name p⟩

/-!
Runs `act` in the item scope `names` of a file of `w`, of the package with the number `pkg`
(`Package.Workspace.table`), with the items `items`, which start at the index `base`. The
file takes the alias table and the stems of its package. The result is the first `S002` (pass 2),
the first `S003` (pass 3), and the result of `act`.
-/
def scope (w : Package.Workspace (List Source.Item)) (sp : Space) (pkg base : Nat)
    (names : Names) (items : List Source.Item) (act : M α) : Option Error × Option Error × α :=
  let walk : M α := do
    for (it, i) in items.zipIdx do
      bindItem (itemName it) (base + i)
    namespaces items
    modify fun s => { s with scopes := 1 }
    act
  let aliases := if pkg == 0 then w.aliases else ((w.packages[pkg - 1]?).map (·.aliases)).getD {}
  let files := w.table
  let ctx : File := ⟨sp.items, names, sp.pubs, aliases, sp.exports, w.packages.map (·.id.name),
    w.externs, w.namespaces, stemsOf files pkg, sp.tables, files⟩
  let (out, s) := (walk.run ctx).run ⟨{}, 0, 0, 0, 0, {}, none, none, 0⟩
  (s.dup, s.unknown, out)

/-! The `S002` text "Exported name twice" of section 6.2: `x` is `pub` also in `f` at `b`. -/
def exportedTwiceText (x f : String) (b : Pos) : String :=
  s!"`{x}` is `pub` here and in `{f}` at {b.line}:{b.col}; a package exports each name once, " ++
    "so rename one of the two items"

/-! The `S002` text "Module name twice" of section 6.2: the module `x` is also in `f` at `b`. -/
def moduleTwiceText (x f : String) (b : Pos) : String :=
  s!"the module `{x}` is declared here and in `{f}` at {b.line}:{b.col}; a package has one " ++
    "module of each name, so rename one module"

/-!
The first `S002` of the names of a package across its members (section 5.6, F83). A module name
is unique in the package, with or without `pub`. Thus a later module of a name in another file is
"Module name twice". A `pub` name is unique in a package of the map. Thus a later `pub` item of a
name in another file is "Exported name twice", unless both are modules. Two items of one file
have the `S002` of their item scope. Each error is at the name of the later item in member
order, and it names the first item of the name. The walk takes the files in index order, so each
table holds the first item of each name.
-/
def packageNames (w : Package.Workspace (List Source.Item)) : Option Error := Id.run do
  let files := w.table
  let path (f : Nat) : String := (Package.pathOf files f).getD ""
  -- The key of a name `x` of the package `k` is `k:x`, which no other pair gives.
  let mut modules : Std.TreeMap String (Nat × Pos) compare := {}
  let mut pubs : Std.TreeMap String (Nat × Pos × Bool) compare := {}
  let mut err : Option Error := none
  for (items, f) in w.files.zipIdx do
    let k := Package.packageOf files f
    for it in items do
      let (i, pub) := unpub it
      let n := itemName i
      let isModule := i matches .module .. | .extern ..
      let key := s!"{k}:{n.name}"
      if isModule then
        match modules.get? key with
        | some (g, b) =>
          if g != f then err := earlier err ⟨.S002, n.pos, moduleTwiceText n.name (path g) b⟩
        | none => modules := modules.insert key (f, n.pos)
      if pub && k != 0 then
        match pubs.get? key with
        | some (g, b, m) =>
          if g != f && !(isModule && m) then
            err := earlier err ⟨.S002, n.pos, exportedTwiceText n.name (path g) b⟩
        | none => pubs := pubs.insert key (f, n.pos, isModule)
  return err

/-!
The resolved items of all files of the workspace `w`, or the first error. Pass 2 runs over all
files in index order before pass 3 (section 6.2). Thus an `S002` of a later file comes before an
`S003` of an earlier file. The result holds the items of the root, then the items of each package
in index order, then the prelude structs. A `Ref.item` holds the index of an item in it. The root
comes first, so the index of a root item is its index in the root file.
-/
def resolve (w : Package.Workspace (List Source.Item)) : Except Error (Array Item) :=
  let sp := space w
  let table := w.table
  let r := (w.files.zip sp.bases).zipIdx.map fun ((f, base), file) =>
    scope w sp (Package.packageOf table file) base ((sp.tables[file]?).getD {}) f
      (f.toArray.mapM item)
  let dup := r.foldl (fun e x => match x.1 with | some d => earlier e d | none => e)
    (packageNames w)
  match dup, r.findSome? (·.2.1) with
  | some e, _ => .error e
  | none, some e => .error e
  | none, none => .ok (r.foldl (· ++ ·.2.2) #[] ++ (preludeStructs sp.items.size).toArray)

/-!
An expression in the scope of the root of the workspace `w`, such as the `EXPR` of `eval`, or its
first `S003`. A one-file root gives the scope of its file. A root directory has no flat surface,
because `pub` has no effect in the root. Thus the expression names an item of a member only as
`stem::x`, and it sees no import alias of a member (section 8, F83).
-/
def resolveExpr (w : Package.Workspace (List Source.Item)) (e : Source.Expr) :
    Except Error Expr :=
  let sp := space w
  let dir := w.root.any (·.name.isSome)
  let names : Names := if dir then {} else (sp.tables[0]?).getD {}
  let items : List Source.Item := if dir then [] else w.rootFiles.flatten
  match scope w sp 0 0 names items (expr e) with
  | (some e, _, _) => .error e
  | (none, some e, _) => .error e
  | (none, none, out) => .ok out

end Silicon.Source.Resolve
