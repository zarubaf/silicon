-- SPDX-License-Identifier: Apache-2.0
/-!
The source AST of slices 1 to 5, its source positions, the error codes of the front end, and
the prelude type names.
The AST dump prints each constructor name in lowercase, and the Rust front end uses the
same names. Each node keeps the position of the first token of its form.
-/
namespace Silicon.Source

/-!
A position is a file index, a line, and a column (section 9.7). The root file has the index 0.
The line and the column start at 1. A column counts characters. The fields come in position
order (section 6.2).
-/
structure Pos where
  file : Nat
  line : Nat
  col : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

/-! The position at the line `line` and the column `col` of the root file. -/
def Pos.root (line col : Nat) : Pos := ⟨0, line, col⟩

/-!
Position order (section 6.2): the lower file index, then the lower line, then the lower column.
This is the one definition of the order.
-/
def Pos.compare (a b : Pos) : Ordering :=
  (Ord.compare a.file b.file).then ((Ord.compare a.line b.line).then (Ord.compare a.col b.col))

/-! A name at a declaration or a selection keeps its own position for `S002` and `S003`. -/
structure Ident where
  pos : Pos
  name : String
  deriving Repr, DecidableEq, BEq, Inhabited

/-! The prefix operators `!`, `~`, and `-`. -/
inductive UnOp where
  | not | inv | neg
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
The infix operators. A name ending in `w` is the wrapping form: `+%`, `-%`, `*%`. `concat` is the
concatenation `##` of ADR 0049 (F86).
-/
inductive BinOp where
  | lor | land | or | xor | and
  | eq | ne | lt | le | gt | ge
  | concat
  | shl | shr
  | add | sub | addw | subw
  | mul | div | rem | mulw
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
A pattern of a `match` arm (slice 3) is `_`, an integer literal with its sign, `true`, or
`false`. It can also be a variant path with one binder or `_` for each payload value. A binder
`_` is `none`. A
variant pattern without binders has an empty list, so `E::V` and `E::V()` give one AST. A path of
three parts `a::E::V` has the first part `a` in `head` (slice 5). The position of a negative
literal is the position of its `-`.
-/
inductive Pattern where
  | wild (pos : Pos)
  | int (pos : Pos) (neg : Bool) (value : Nat)
  | bool (pos : Pos) (value : Bool)
  | variant (pos : Pos) (head : Option Ident) (ty v : Ident) (binders : List (Option Ident))
  deriving Repr, BEq, Inhabited

/-!
A builtin of slice 4 (section 9.3): `@TypeOf`, `@typeInfo`, `@Struct`, `@field`, and `@ports`
(F30).
-/
inductive Builtin where
  | typeOf | typeInfo | struct | field | ports
  deriving Repr, DecidableEq, BEq, Inhabited

/-! The name of a builtin after `@`. -/
def Builtin.name : Builtin → String
  | .typeOf => "TypeOf" | .typeInfo => "typeInfo" | .struct => "Struct" | .field => "field"
  | .ports => "ports"

/-! The builtin of a name after `@`, if it is one. -/
def Builtin.ofName : String → Option Builtin
  | "TypeOf" => some .typeOf
  | "typeInfo" => some .typeInfo
  | "Struct" => some .struct
  | "field" => some .field
  | "ports" => some .ports
  | _ => none

/-! The form of a builtin in section 9.3, for the fix of "Builtin arity". -/
def Builtin.form : Builtin → String
  | .typeOf => "@TypeOf(x)" | .typeInfo => "@typeInfo(T)" | .struct => "@Struct(fs)"
  | .field => "@field(x, k)" | .ports => "@ports(h)"

/-!
The function of a receiver call (ADR 0046): a name, or a path with the fields of the node `path`
of an expression. A path has two parts, or three with the first part in `head`.
-/
inductive Callee where
  | name (name : Ident)
  | path (pos : Pos) (head : Option Ident) (ty variant : Ident)
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
The callee as the source writes it, at its first token: the name, or the parts of the path with
`::` between them. A message names the function by this text.
-/
def Callee.ident : Callee → Ident
  | .name m => m
  | .path p h x y => ⟨p, ((h.map (·.name ++ "::")).getD "") ++ x.name ++ "::" ++ y.name⟩

/-!
An expression and a type expression. The two are mutually recursive, because an array type
`[T; N]` is also an expression (`arrayType`). Its element `T` is a type expression, and its
length `N` is an expression.

A type in an expression position, such as `UInt[8]`, is an `index`. A `tuple` holds at least one
element: `()` is `unit`. A `select` is the selector `.N` of a tuple. Its `litPos` is the position
of the number literal, for `S013`. A `method` is the receiver call `recv.f(args)`, and its `fn` is
a name or a path (`Callee`). Its position is the position of the receiver, the start of the
call. A `path` is a path `x::y` of two names (slice 3), or a path `a::x::y` of three names with
the first name in `head` (slice 5). A constructor `E::V(args)` is a `call` of a `path`. A
`match` holds its scrutinee and its arms, and an `Arm` holds a list of patterns and its
expression (slice 3, ADR 0054). The parser makes a list of one pattern. A `builtin` is
`@name(args)` at the position of its `@` (slice 4). Its `BuiltinArgs` names the builtin and
holds its operands in source order: one for `@TypeOf`, `@typeInfo`, `@Struct`, and `@ports`,
and two for `@field`. Thus each builtin node has the number of operands of its name. A `range`
is the bit range `base[hi:lo]` of ADR 0049 (F82). A bit index `x[i]` is an `index`. A `record`
is the record literal `head { f: e }` of ADR 0052 (F85), at the position of its head. A
`RecordEntry` holds the name of a field and its value in written order. A short entry `f` holds
the value `name f`. The `base` is the value `b` of the update form `..b`, if any. A `compr` is
the array comprehension `[comptime for i in lo..hi { e }]` of ADR 0055 (F90), at the position of
its `[`. It holds the binder, the two bounds, and the body.

A type expression is a type name, a type family with its static arguments, or the unit type
`()`. It can also be a tuple type, an array type `[T; N]`, or a function type
`fn (T, mut U) -> V`. A `tuple` holds at least one element type. A `builtin` is a builtin in a
type position (F39), with the fields of the expression form. A `path` is a type path `a::x` of
two names, or `a::x::y` of three names with the first name in `head` (slice 5). A `call` is a
call `T(args)` in a type position (slice 6a): its callee is the type before the `(`. A function type
in an expression is a `fnType`, a unary operand. A `FnParam` is a parameter type of a function
type, with its `mut` mark. It has no `comptime` mark, because that mark is `S001`.
-/
mutual
  inductive Expr where
    | num (pos : Pos) (value : Nat)
    | bool (pos : Pos) (value : Bool)
    | str (pos : Pos) (value : String)
    | name (pos : Pos) (name : String)
    | unary (pos : Pos) (op : UnOp) (arg : Expr)
    | binary (pos : Pos) (op : BinOp) (lhs rhs : Expr)
    | cond (pos : Pos) (cond yes no : Expr)
    | call (pos : Pos) (callee : Expr) (args : List Expr)
    | index (pos : Pos) (base : Expr) (args : List Expr)
    | field (pos : Pos) (base : Expr) (field : Ident)
    | unit (pos : Pos)
    | tuple (pos : Pos) (elems : List Expr)
    | array (pos : Pos) (elems : List Expr)
    | select (pos : Pos) (base : Expr) (litPos : Pos) (index : Nat)
    | arrayType (pos : Pos) (elem : TypeExpr) (len : Expr)
    | method (pos : Pos) (recv : Expr) (fn : Callee) (args : List Expr)
    | fnType (pos : Pos) (params : List FnParam) (ret : TypeExpr)
    | path (pos : Pos) (head : Option Ident) (ty variant : Ident)
    | «match» (pos : Pos) (scrut : Expr) (arms : List Arm)
    | builtin (pos : Pos) (args : BuiltinArgs)
    | range (pos : Pos) (base hi lo : Expr)
    | record (pos : Pos) (head : Expr) (fields : List RecordEntry) (base : Option Expr)
    | compr (pos : Pos) (var : Ident) (lo hi : Expr) (body : Expr)

  inductive BuiltinArgs where
    | typeOf (place : Expr)
    | typeInfo (arg : Expr)
    | struct (arg : Expr)
    | field (base key : Expr)
    | ports (place : Expr)

  inductive TypeExpr where
    | name (pos : Pos) (name : String)
    | index (pos : Pos) (base : TypeExpr) (args : List Expr)
    | unit (pos : Pos)
    | tuple (pos : Pos) (elems : List TypeExpr)
    | array (pos : Pos) (elem : TypeExpr) (len : Expr)
    | fn (pos : Pos) (params : List FnParam) (ret : TypeExpr)
    | builtin (pos : Pos) (args : BuiltinArgs)
    | path (pos : Pos) (head : Option Ident) (qual name : Ident)
    | call (pos : Pos) (callee : TypeExpr) (args : List Expr)

  inductive FnParam where
    | mk (mutable : Bool) (ty : TypeExpr)

  inductive Arm where
    | mk (pats : List Pattern) (value : Expr)

  inductive RecordEntry where
    | mk (name : Ident) (value : Expr)
end

deriving instance Repr, BEq, Inhabited for Expr, BuiltinArgs, TypeExpr, FnParam, Arm, RecordEntry

/-!
A place: a name, or a field, an index, a selector, or an `@field` selection of a place (section
9.3). The base of `@field` is its first operand. A bit range of a place is a place too (F82).
-/
def Expr.place : Expr → Bool
  | .name .. => true
  | .field _ b _ | .index _ b _ | .select _ b .. | .range _ b .. => b.place
  | .builtin _ (.field b _) => b.place
  | _ => false

/-! A head of a record literal (F85): a name, a path, or an index of a head. -/
def Expr.isHead : Expr → Bool
  | .name .. | .path .. => true
  | .index _ b _ => b.isHead
  | _ => false

/-! The builtin of the operands `a`. -/
def BuiltinArgs.builtin : BuiltinArgs → Builtin
  | .typeOf _ => .typeOf
  | .typeInfo _ => .typeInfo
  | .struct _ => .struct
  | .field .. => .field
  | .ports _ => .ports

/-! The operands `a` in source order. -/
def BuiltinArgs.list : BuiltinArgs → List Expr
  | .typeOf x | .typeInfo x | .struct x | .ports x => [x]
  | .field b k => [b, k]

/-! The operands of the builtin `b` from the list `xs`, if their number fits `b`. -/
def BuiltinArgs.ofList? : Builtin → List Expr → Option BuiltinArgs
  | .typeOf, [x] => some (.typeOf x)
  | .typeInfo, [x] => some (.typeInfo x)
  | .struct, [x] => some (.struct x)
  | .field, [b, k] => some (.field b k)
  | .ports, [x] => some (.ports x)
  | _, _ => none

/-!
The number of operands of a builtin (section 5.6): the least number that `BuiltinArgs.ofList?`
takes, so the two never differ. The search stops above each arity of section 9.3.
-/
def Builtin.arity (b : Builtin) : Nat :=
  ((List.range 4).find? fun n => (BuiltinArgs.ofList? b (List.replicate n default)).isSome).getD 0

/-! The `S001` text "Builtin arity" of section 6.2 for the builtin `b` with `m` operands. -/
def Builtin.arityText (b : Builtin) (m : Nat) : String :=
  s!"`@{b.name}` takes {b.arity} argument(s), but it has {m}; write `{b.form}`"

/-!
The operands `a` fit their builtin (section 9.3): the operand of `@TypeOf` and of `@ports` is a
place (F32). The operand of `@typeInfo` and of `@Struct` is any expression.
-/
def BuiltinArgs.ok : BuiltinArgs → Bool
  | .typeOf x | .ports x => x.place
  | .typeInfo _ | .struct _ | .field .. => true

/-!
The name form of a port (section 5.6). A `scalar` port has a name only. An `indexed` port has its
family key in `[ ]` after the name. A `keyed` port has an `as` key after the type. A port has one
form, so no port has both an index and an `as` key.
-/
inductive PortForm (α : Type) where
  | scalar
  | indexed (key : α)
  | keyed (key : α)
  deriving Repr, BEq, Inhabited

/-! The form of a port with the family key `k`, if it has one, and no `as` key. -/
def PortForm.ofIndex : Option α → PortForm α
  | some k => .indexed k
  | none => .scalar

/-! The family key of an indexed port. -/
def PortForm.index? : PortForm α → Option α
  | .indexed k => some k
  | _ => none

def PortForm.map (f : α → β) : PortForm α → PortForm β
  | .scalar => .scalar
  | .indexed k => .indexed (f k)
  | .keyed k => .keyed (f k)

/-!
An entry `c = p` of a domain map (slice 6b): the domain formal `c` of the child gets the domain
value `p` of the parent.
-/
structure DomainBinding where
  formal : Ident
  actual : Ident
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
A statement. A target of `assign` or `connect` is a `name` or a `field` expression. An `alias` is
the statement `type N = T;`. The module of an `inst` is a path: the parts before its last part
are in `quals`, for example `[a]` for `a::M` (slice 5). The `domain` of a port, a register, a
wire, or a memory is the name of its annotation `in d`, or `none` (slice 6b). The `map` of an
`inst` is its domain map `with { ... }`, or `none` without a `with` clause (slice 6b). The `init`
of a `reg` is its reset value, or `none` for a register without a reset value (`= _`, F81).
-/
inductive Stmt where
  | local (pos : Pos) (mutable : Bool) (name : Ident) (ty : Option TypeExpr) (value : Expr)
  | assign (pos : Pos) (target value : Expr)
  | connect (pos : Pos) (target value : Expr)
  | reg (pos : Pos) (name : Ident) (ty : TypeExpr) (domain : Option Ident) (init : Option Expr)
  | wire (pos : Pos) (name : Ident) (ty : TypeExpr) (domain : Option Ident)
  | mem (pos : Pos) (name : Ident) (word : TypeExpr) (depth : Expr) (domain : Option Ident)
  | input (pos : Pos) (name : Ident) (form : PortForm Expr) (ty : TypeExpr)
      (domain : Option Ident)
  | output (pos : Pos) (name : Ident) (form : PortForm Expr) (ty : TypeExpr)
      (domain : Option Ident)
  | inst (pos : Pos) (name : Ident) (quals : List Ident) (module : Ident) (args : List Expr)
      (map : Option (List DomainBinding))
  | ret (pos : Pos) (value : Option Expr)
  | ctIf (pos : Pos) (cond : Expr) (yes : List Stmt) (no : Option (List Stmt))
  | ctFor (pos : Pos) (var : Ident) (lo hi : Expr) (body : List Stmt)
  | block (pos : Pos) (body : List Stmt)
  | expr (pos : Pos) (value : Expr)
  | alias (pos : Pos) (name : Ident) (ty : TypeExpr)
  deriving Repr, BEq, Inhabited

/-! The mode of a parameter: no mark, `comptime`, or `mut`. -/
inductive ParamMode where
  | none | comptime | mut
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
A parameter of a function, a module, or a struct. A module parameter and a struct parameter always
have the mode `comptime`.
-/
structure Param where
  pos : Pos
  mode : ParamMode
  name : Ident
  ty : TypeExpr
  deriving Repr, BEq, Inhabited

/-!
The bit range of a part of a layout record (ADR 0057): `[hi:lo]`, or `[i]` with no `lo` for the
one bit `i`.
-/
structure BitRange where
  hi : Expr
  lo : Option Expr
  deriving Repr, BEq, Inhabited

/-!
A field of a struct: `name: ty`. A field of a layout record states its bit range:
`name[hi:lo]: ty` (ADR 0057).
-/
structure StructField where
  name : Ident
  range : Option BitRange
  ty : TypeExpr
  deriving Repr, BEq, Inhabited

/-!
A member of a struct in declaration order: a field, or the reserved bits `_[hi:lo]` of a layout
record (ADR 0057). Reserved bits have the position of their `_`, no name, and no type.
-/
inductive Member where
  | field (f : StructField)
  | reserved (pos : Pos) (range : BitRange)
  deriving Repr, BEq, Inhabited

/-! The fields of the members `ms`, in declaration order. -/
def Member.fields (ms : List Member) : List StructField :=
  ms.filterMap fun | .field f => some f | .reserved .. => none

/-!
A variant of an enum: `name(payload) = tag`. A variant without payload types has an empty
`payload`, so `Add` and `Add()` give one AST.
-/
structure Variant where
  name : Ident
  payload : List TypeExpr
  tag : Expr
  deriving Repr, BEq, Inhabited

/-!
The attachment `conforms c(xs) using p(ys)` of a module (slice 6a, front-end spec section 5.6).
`pos` is the position of the keyword `conforms`. Each path holds its parts before its last part,
and its last part, as the module of an `inst` does. Then come its arguments. The contract path
comes first, then the proof path.
-/
structure Attachment where
  pos : Pos
  contractQuals : List Ident
  contract : Ident
  contractArgs : List Expr
  proofQuals : List Ident
  proof : Ident
  proofArgs : List Expr
  deriving Repr, BEq, Inhabited

/-!
A top-level item. A `struct` without parameters has an empty list of parameters. A `struct` with
the word type `word` after its `:` is a layout record (ADR 0057). An `alias` is
the item `type N = T;`. The `domains` of a module are `none` without a `domains` clause, which
means the one default domain `clock`. An empty list means no domain: a combinational module.
An `enum` has its tag type and its variants. An
`import` binds the import alias `name` to the dependency `dep` (slice 5). A `pub` item holds the
item after `pub`. An `extern module` has no parameters, its `domains` as a module has, its artifact
key `key` at `keyPos`, and its body (slice 5b). The `attach` of a module is its attachment or
`none` (slice 6a).
-/
inductive Item where
  | const (pos : Pos) (name : Ident) (ty : TypeExpr) (value : Expr)
  | fn (pos : Pos) (comptime : Bool) (name : Ident) (params : List Param) (ret : TypeExpr)
      (body : List Stmt)
  | module (pos : Pos) (name : Ident) (params : List Param) (domains : Option (List Ident))
      (attach : Option Attachment) (body : List Stmt)
  | extern (pos : Pos) (name : Ident) (domains : Option (List Ident)) (keyPos : Pos) (key : String)
      (body : List Stmt)
  | struct (pos : Pos) (name : Ident) (params : List Param) (word : Option TypeExpr)
      (members : List Member)
  | alias (pos : Pos) (name : Ident) (ty : TypeExpr)
  | enum (pos : Pos) (name : Ident) (tag : TypeExpr) (variants : List Variant)
  | «import» (pos : Pos) (dep name : Ident)
  | pub (pos : Pos) (item : Item)
  deriving Repr, BEq, Inhabited

/-!
The front-end error codes of the spec. The spec defines no `S009`. The codes `C001` to `C008` of
the checker are in section 8.6 of the contracts spec (slice 6a).
-/
inductive ErrorCode where
  | S001 | S002 | S003 | S004 | S005 | S006 | S007 | S008
  | S010 | S011 | S012 | S013 | S014 | S015 | S016 | S017 | S018 | S019 | S020
  | S021 | S022 | S023 | S024
  | C001 | C002 | C003 | C004 | C005 | C006 | C007 | C008
  deriving Repr, DecidableEq, BEq, Inhabited

def ErrorCode.toString : ErrorCode → String
  | .S001 => "S001" | .S002 => "S002" | .S003 => "S003" | .S004 => "S004"
  | .S005 => "S005" | .S006 => "S006" | .S007 => "S007" | .S008 => "S008"
  | .S010 => "S010" | .S011 => "S011" | .S012 => "S012" | .S013 => "S013"
  | .S014 => "S014" | .S015 => "S015" | .S016 => "S016" | .S017 => "S017"
  | .S018 => "S018" | .S019 => "S019" | .S020 => "S020" | .S021 => "S021"
  | .S022 => "S022" | .S023 => "S023" | .S024 => "S024"
  | .C001 => "C001" | .C002 => "C002" | .C003 => "C003" | .C004 => "C004"
  | .C005 => "C005" | .C006 => "C006" | .C007 => "C007" | .C008 => "C008"

instance : ToString ErrorCode := ⟨ErrorCode.toString⟩

/-! An error has a code, the position of section 6.2 of the front-end spec, and a message. -/
structure Error where
  code : ErrorCode
  pos : Pos
  msg : String
  deriving Repr, DecidableEq, BEq, Inhabited

/-! A string in a message: at most 64 characters, then a note of the full length. -/
def strText (m : String) : String :=
  if m.length ≤ 64 then m else s!"{(m.take 64).toString}... ({m.length} characters)"

/-!
The prelude type names of section 5.6: the builtin types of `Resolve.prelude`, then the prelude
structs of `Resolve.preludeStructs`. A message names a user struct or enum with one of these
names as `crate::X`. The tests of the resolver hold this list equal to its two tables.
-/
def preludeTypeNames : List String :=
  ["Bool", "UInt", "SInt", "Nat", "Int", "Unit", "Type", "String", "List", "Reg", "Wire",
   "Input", "Mem", "Instance", "Domain", "ReadResponse", "FieldInfo", "TypeInfo", "VariantInfo",
   "PortKey", "PortInfo"]

end Silicon.Source
