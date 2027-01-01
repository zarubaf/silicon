-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Lex
import Silicon.Source.Print

/-!
The parser of slices 1 to 5. It reads the tokens of `Source.Lex`. It gives the items of the
file, or the first error in position order. `S001` is a token that the grammar does not accept.
`S004` is the syntax of a later slice or of a later phase of slice 3.

The parser reads the tokens from left to right. It stops at the first token that the grammar
does not accept, or at the first token of a later construct. It thus finds the errors in
position order, and it reports the first. This rule also orders a lexical error after an
`S004`. The lexer ends the tokens with an `error` token. The parser reports that token only
if it gets to it. `S004` is at these tokens:

- The keyword `conforms` after its form.
- A later token of the construct. These are the third `::` of a path and the first `::` of the
  path of an import. They are also the `(` after the name of an enum, which is an enum with
  parameters. The path of an import is the one exception
  to the position order. Its `S004` text names the import alias, so the parser reads the path,
  `as`, and the alias first. A syntax error up to the alias wins.

Two constructs need a look ahead. At `(`, the parser looks for `)` as the next token, or for
a `,` directly in the bracket: these give `()` or a tuple, else the bracket groups. At `[` in an
expression, it looks for a `;` directly in the bracket: this is an array type `[T; N]`. Both
scans count brackets of the three kinds as one depth. Before that scan, the token after the `[`
decides two cases (F90): `comptime` starts an array comprehension, and `for` is `S001`
"Comprehension without `comptime`" (`comprText`).

A unary `-` needs a look ahead too (section 1, F84). A `-` directly before a number literal whose
postfix is a call of `u` or `s` is `S001` "Minus before a width call" at the `-`. The parser
checks the tokens after the `-` before it reads the operand (`widthAt`): a number, `.`, a name or
a path whose last part is `u` or `s`, and `(`. Thus the rule also holds with a space after the
`-`, for the path form `-1.std::prelude::u(8)`, and for a function `u` of the file. The printer
writes such an operand in parentheses, so `-(1.u(8))` parses again.

The flag of the bracket pass decides the form at `[` in an expression, and the parser never
reads a token again. With a `;` directly in the bracket, the element `T` of `[T; N]` is a type.
The first token that is not part of a type is `S001`: `[0; 4]` is `S001` at the `0`, and
`[a, b; c]` is `S001` at the `,`.

The parse is linear in the number of tokens. Before the parse, one pass finds the matching
bracket of each opening bracket. It also records if a `,` or a `;` comes directly in that
bracket. Thus each look ahead takes constant time.

`@` followed by another name than a builtin is `S001` "Not a builtin" at that name: no slice
has that syntax.

A builtin `@TypeOf(x)`, `@typeInfo(T)`, `@Struct(fs)`, `@field(x, k)`, or `@ports(h)` is a
primary (section 9.3). The parser reads all its operands, then it checks their number: another
number is `S001` "Builtin arity" at the name after `@`. Then the operand of `@TypeOf` and of
`@ports` must be a place (`Expr.place`). Else it is `S001` "Query operand" at the first token of
the operand, also if that token is a `(`. These two checks come after the operands, so a syntax
error in an operand wins over them. The operand of `@typeInfo` and of `@Struct` can be any
expression. An `@field` selection of a place is a place, so it can be a target, and a statement
can start with `@`.

A builtin can also stand in a type position (F39): `@` starts a type too. The parser reads it as
in an expression, then the suffixes of a type. Thus `@TypeOf(x)[8]` parses as an index of the
builtin, and pass 4 rejects it with `S007`.
A module parameter or a struct parameter without `comptime` is `S001` at its name. With `mut`,
it is `S001` at `mut`. The v0.1 grammar has only `comptime` module parameters, and the front-end
spec keeps this rule for a struct (section 5.6). A function parameter has at most one mark,
`comptime` or `mut`. A second mark is `S001` at that mark, because the parser expects the name
there. At the end of the file, the position is the
end of the text of the lexer: the line after a final LF.

These rules settle the open points of the grammar:

- A statement that starts with `if` is an expression statement. The grammar has no `if`
  statement, so the conditional needs its `;`, and its arms hold only expressions.
- The `else` arm of an `if` expression is a block or the next `if` expression (ADR 0053). The
  chain `else if` gives the node of the `if` in the braces of the `else` arm, so the last `else`
  is not optional. Another token after `else` is `S001` "expected `{` or `if`". The `else` of a
  `comptime if` is a block: an `if` or a `comptime` after it is `S001` with `ctElseIfText`.
- A comparison does not chain. `a < b < c` is `S001` at the second `<`. Parentheses group:
  `(a < b) < c`.
- A path has two or three names with `::` between them (slice 5). This holds in an expression,
  in a pattern, in a type, and at the module of an `instance`. The same rule reads each of them
  (`pathRest`). The resolver gives the kind of the path. A third `::` is `S004` "Path of four
  parts" at it.
- An item is an import, `pub` and an item, or an item. `pub` comes before `const`, `type`,
  `struct`, `enum`, `fn`, `comptime fn`, `module`, and `extern module`. `pub` before `import` or
  `pub` is `S001` at that keyword. An import needs `as` and the alias:
  `import a;` is `S001` at `;`.
- A `match` is an expression at the level of `if`: `match (x) { p => e, ... }`. Its scrutinee
  is in parentheses. Each arm has a pattern, `=>`, and one expression. A `,` separates two arms,
  and a `,` can end the arms. A `match` can have zero arms.
- A pattern is a number, `-` and a number, `true`, `false`, `_`, or a variant path `E::V`. A
  variant path can have binders in parentheses: a name or `_` each, and a `,` can end them.
  `E::V` and `E::V()` give the same pattern. Each other token in a pattern is `S001` with the
  text of section 6.2. This rule also holds for the token after the pattern, which must be
  `=>`. Thus a bare name, a nested pattern, an expression, a range, and `|` are `S001`. A
  pattern path has two or three parts. A part after a `::` that is `_` is `S001`, and a fourth
  part of a path is `S004`, as in an expression.
- An enum has its tag type after `:`. Each variant has a name, the payload types in
  parentheses, and its tag value after `=`. The tag value is not optional: without `=`, the
  variant is `S001`. A `,` can end the variants and the payload types. `Add` and `Add()` give
  the same variant.
- The `domains` of a module are `none` without a clause and `some` with a clause.
- A struct without parentheses and a struct with `()` both have no parameters.
- Parentheses make no node. A node keeps the position of its first token, also if that token
  is a `(`: the `binary` node of `(a + b) * c` is at the `(`.
- `(a)` groups, `(a,)` is a tuple of one element, and `()` is the unit value. The same holds
  for a type: `(T)` groups, `(T,)` is a tuple type, and `()` is the unit type. A type suffix
  can follow each type form.
- A place is a name, or a field, an index, a selector `.N`, a bit range, or an `@field`
  selection of a place. The parser accepts an index with more than one argument as a place.
  The type rules reject it. The evaluator rejects a bit range or a bit index of a `UInt` as a
  place (F82).
- `x.m(args)` is a receiver call: a `method` node at the position of `x`. `t.0(x)` is a call of
  the element `t.0`, not a receiver call: a selector is no method name. `(x.m)(args)` calls the
  field `x.m`. After `.` and a name, `::` starts a path of two or three parts (ADR 0046), and the
  `(` of the arguments must follow the path: `x.b::f(args)`.
- A `{` after a head starts a record literal when `Ctx.records` holds (F85). A head is a name, a
  path, or an index of a head (`Expr.isHead`). The bounds of a `comptime for` read no record
  literal outside brackets (`bound`), and `expr` reads one again. An entry that does not start
  with a name or with `..` is `S001` "Entry of a record literal" at its first token. So is the
  token after the name of an entry when it is not `:`, `,`, or `}`. The base `..b` of the update
  form is an expression after `..`. It comes last, and a `}` must follow it.
- A function type `fn (T, mut U) -> V` is a type, and in an expression a unary operand. Its
  result type takes each suffix after it: `fn () -> UInt[8]` indexes `UInt`. A `,` can end the
  parameters. A `comptime` mark on a parameter is `S001` at the mark. `(fn () -> T)[8]` parses
  as an index of a function type: pass 4 rejects it with `S007`.
- The lexer gives the value of a hexadecimal or binary number. A value of 2^65536 or more is a
  lexical error at the literal. A selector `.N` takes each number literal, for example `t.0x1`.

The syntax depth N of section 5.4 bounds the native stack of the parser and of each later
pass over the AST:

- The lexer rejects a bracket at the depth N + 1. Each recursive call of the parser that can
  repeat without limit first reads a bracket. Thus the recursion of the parser stays below a
  constant times N, for each input.
- The parser builds each chain in a loop: binary operators, prefix operators, suffixes, and
  the arrows of function types. It also reads each list in a loop. These are the elements of a
  tuple, an array, or a tuple type, and the parameters of a function type. They are also the
  arms of a `match`, the binders of a pattern, and the links of an `else if` chain. The arms
  of an `if` and of a `match` are in brackets.
- The height of each outermost expression or type is at most N. A name, a number, a
  string, `true`, `false`, `()`, and `[]` have height 1. Each other node has the height 1 plus
  the largest height of its parts. Parentheses make no node. A type has the same rule: a type
  name and `()` have height 1. The parts of a function type are its parameter types and its
  result type. A `mut` mark adds no height. Thus a recursive pass over the AST goes at most
  about 2N deep: N for the blocks and N for an expression.

An outermost expression or type is not part of another one. Each argument of an `instance` is
an outermost expression. The parser computes each height when it builds the node, so it needs
no recursion over the AST. A height above N is `S001` at the first token of the first such
outermost expression or type. This check runs only after a parse without another error. Thus
each syntax error wins over a height error, also a later one.
-/
namespace Silicon.Source.Parse

open Lex

def isSym (s : String) (t : Token) : Bool := t.kind == .symbol s

def isKw (w : String) (t : Token) : Bool := t.kind == .keyword w

/-!
The tokens and the result of the bracket pass. `close` holds the index of the matching bracket
of each opening bracket, or the size of the array if no bracket matches. `comma` is true at an
opening bracket if a `,` comes at its depth before its match. `semi` is the same for `;`.
-/
structure Input where
  tokens : Array Token
  close : Array Nat
  comma : Array Bool
  semi : Array Bool

/-! The bracket pass. It counts brackets of the three kinds as one depth. -/
def Input.of (ts : Array Token) : Input := Id.run do
  let mut close := Array.replicate ts.size ts.size
  let mut comma := Array.replicate ts.size false
  let mut semi := Array.replicate ts.size false
  let mut open_ : List Nat := []
  for h : i in [0:ts.size] do
    let t := ts[i]
    if opening t then open_ := i :: open_
    else if closing t then
      if let j :: rest := open_ then
        close := close.set! j i
        open_ := rest
    else if isSym "," t then
      if let j :: _ := open_ then comma := comma.set! j true
    else if isSym ";" t then
      if let j :: _ := open_ then semi := semi.set! j true
  return ⟨ts, close, comma, semi⟩

/-!
The context of the parser: the tokens, the syntax depth, and whether a `{` after a head starts a
record literal (`records`, F85). The bounds of a `comptime for` read no record literal outside
brackets, and `expr` reads each bracketed expression with `records` again.
-/
structure Ctx where
  input : Input
  depth : Nat
  records : Bool

/-!
The state of the parser. `next` is the index of the next token. `high` is the first token of
the first outermost expression or type that is too high.
-/
structure St where
  next : Nat
  high : Option Pos

abbrev P := ReaderT Ctx (StateT St (Except Error))

def allBinOps : List BinOp :=
  [.lor, .land, .or, .xor, .and, .eq, .ne, .lt, .le, .gt, .ge, .concat, .shl, .shr,
   .add, .sub, .addw, .subw, .mul, .div, .rem, .mulw]

/-! The lexer ends the tokens with `eof` or `error`. The parser never reads past that token. -/
def tokenAt (inp : Input) (i : Nat) : Token :=
  inp.tokens.getD i (inp.tokens.getD (inp.tokens.size - 1) ⟨⟨0, 1, 1⟩, .eof⟩)

def peekAt (k : Nat) : P Token := return tokenAt (← read).input ((← get).next + k)

/-! A name of a width call after the dot: `u` or `s` (F84). -/
def widthName (k : Kind) : Bool := k == .ident "u" || k == .ident "s"

/-!
True when these tokens come after the token `i`: a number, `.`, the name of the function, and
`(` (section 1, F84). The name is `u` or `s`, or a path of two or three parts that ends in one.
-/
def widthAt (inp : Input) (i : Nat) : Bool :=
  let k (j : Nat) := (tokenAt inp (i + j)).kind
  let call (j : Nat) := widthName (k j) && k (j + 1) == .symbol "("
  let name (j : Nat) := k j matches .ident _
  (k 1 matches .number _) && k 2 == .symbol "." && name 3 &&
    (call 3 || k 4 == .symbol "::" && name 5 && (call 5 || k 6 == .symbol "::" && call 7))

/-! The `S001` text "Minus before a width call" of section 6.2 (F84). -/
def minusWidthText : String :=
  "a `-` before `1.u(8)` or `1.s(8)` applies after the call, not to the number; write the " ++
    "value, for example `255.u(8)`, or a signed value, for example `(-1).s(8)`"

/-!
`S001` "Minus before a width call" at the next token `t`, if it is the unary operator `op` `-`
and `widthAt` holds.
-/
def minusCheck (op : UnOp) (t : Token) : P Unit := do
  let s ← get
  let c ← read
  if op == .neg && widthAt c.input s.next then throw ⟨.S001, t.pos, minusWidthText⟩

def peek : P Token := peekAt 0

def bump : P Unit := modify fun s => { s with next := s.next + 1 }

/-! `S001` at `t`. A lexical error keeps the message of the lexer. -/
def unexpected (t : Token) (what : String) : P α :=
  match t.kind with
  | .error msg => throw ⟨.S001, t.pos, msg⟩
  | _ => throw ⟨.S001, t.pos, "expected " ++ what⟩

/-! The `S001` text "Entry of a record literal" of section 6.2 (F85). -/
def entryText : String :=
  "an entry of a record literal is `f: e`, or a name `f` for `f: f`; write the name of the " ++
    "field before its value"

/-! `S001` "Entry of a record literal" at `t`. A lexical error keeps the message of the lexer. -/
def badEntry (t : Token) : P α :=
  match t.kind with
  | .error msg => throw ⟨.S001, t.pos, msg⟩
  | _ => throw ⟨.S001, t.pos, entryText⟩

/-! The `S004` texts of section 6.2 with their fix. -/
def fourPartsText : String :=
  "a path has at most three parts in this slice, for example `a::E::V`; name the item through " ++
    "its import"

/-! The `S004` text "Import path" for the dependency `a` and the import alias `z`. -/
def importPathText (a z : String) : String :=
  "an import names one dependency in this slice, not a path; write the alias of the " ++
    s!"dependency, as in `import {a} as {z};`"

def enumParamsText : String :=
  "an enum has no parameters; remove the parameters, and give each payload a fixed type"

/-! The `S001` text "Extern without module" (slice 6a). -/
def externModuleText : String := "`extern` declares only an extern module; write `extern module`"

/-! The `S004` texts "Extern with parameters" and "Extern port form" (slice 5b). -/
def externParamsText : String :=
  "an extern module with parameters is not supported yet; remove the parameters, and give each " ++
    "port a fixed type"

def externPortText : String :=
  "a port of an extern module has a scalar type and no index in this slice; split the port " ++
    "into scalar ports"

/-! `S004` "Path of four parts" at the third `::` `t` of a path. -/
def fourParts (t : Token) : P α := throw ⟨.S004, t.pos, fourPartsText⟩

def sym (s : String) : P Unit := do
  let t ← peek
  if isSym s t then bump else unexpected t s!"`{s}`"

def kw (w : String) : P Unit := do
  let t ← peek
  if isKw w t then bump else unexpected t s!"`{w}`"

/-! The symbol `s`, or else the error that `other` gives at the token. -/
def symOr (s : String) (other : Token → P Unit) : P Unit := do
  let t ← peek
  if isSym s t then bump else other t

/-! The `S001` text "`else if` after a `comptime if`" of section 6.2. -/
def ctElseIfText : String :=
  "the `else` of a `comptime if` is a block; write `else { comptime if (c) { ... } }`"

/-! `S001` at an `if` or a `comptime` after the `else` of a `comptime if` statement. -/
def ctElse : P Unit := do
  let t ← peek
  if isKw "if" t || isKw "comptime" t then
    throw ⟨.S001, t.pos, ctElseIfText⟩

/-! The `S001` text "Comprehension without `comptime`" of section 6.2 (F90). -/
def comprText : String :=
  "an array comprehension starts with `comptime for`; write `[comptime for i in 0..N { e }]`"

/-! The `S001` text "Register without a reset value" of section 6.2. -/
def regResetText : String :=
  "a register needs `= VALUE` here, where `VALUE` is the value of the register after reset; " ++
    "write `= _` for a register without a reset value"

/-!
`S001` at the token `t` of a `reg` of the type `ty` that is not the `=` of its reset value. A
declaration that ends there gets the text of a register without a reset value. A type that is a
call keeps the plain text, because its parentheses can hold the value.
-/
def regReset (ty : TypeExpr) (t : Token) : P Unit :=
  if !(ty matches .call ..) && (isSym ";" t || t.kind == .eof) then
    throw ⟨.S001, t.pos, regResetText⟩
  else unexpected t "`=`"

/-!
The tokens `_` and `;` after the `=` of a `reg`: the form of a register without a reset value
(section 5.6). In each other place, `_` is a name.
-/
def noReset (u w : Token) : Bool := u.kind == .ident "_" && isSym ";" w

/-! The `S001` text "Wire with a value" of section 6.2. -/
def wireValueText : String :=
  "a wire has no reset value; end the declaration with `;`, and bind the wire in its own " ++
    "statement with `:=`"

/-! `S001` at the token `t` of a `wire` that is not the `;` of its declaration. -/
def wireEnd (t : Token) : P Unit :=
  if isSym "=" t || isSym ":=" t then
    throw ⟨.S001, t.pos, wireValueText⟩
  else unexpected t "`;`"

/-! The `S001` text "Operator after a conditional" of section 6.2, for the keyword `w`. -/
def operatorText (w : String) : String :=
  s!"the `{w}` expression ends at its `}`, and an operator cannot follow it; put the whole " ++
    s!"`{w}` expression in parentheses to use it as an operand"

/-! The keyword of the conditional expression `v`, or `none` for another expression. -/
def conditional : Expr → Option String
  | .cond .. => some "if"
  | .«match» .. => some "match"
  | _ => none

/-!
`S001` at the token `t` after the value `v` of a statement, which is not `;`. An infix operator
after an `if` expression or a `match` expression gets the text of section 6.2.
-/
def afterValue (v : Expr) (t : Token) : P Unit :=
  match conditional v with
  | some w =>
    if allBinOps.any (isSym ·.text t) then throw ⟨.S001, t.pos, operatorText w⟩
    else unexpected t "`;`"
  | none => unexpected t "`;`"

/-! The `,` after an element of a list that closes with `close`. The text names both tokens. -/
def listComma (close : String) : P Unit := do
  let t ← peek
  if isSym "," t then bump else unexpected t s!"`,` or `{close}`"

def acceptSym (s : String) : P Bool := do
  if isSym s (← peek) then bump; return true else return false

def acceptKw (w : String) : P Bool := do
  if isKw w (← peek) then bump; return true else return false

def ident : P Ident := do
  let t ← peek
  match t.kind with
  | .ident n => bump; return ⟨t.pos, n⟩
  | _ => unexpected t "a name"

/-!
The rest of a path after its first part `x` and its first `::`: one name, or two names with a
`::` between them. A third `::` is `S004` "Path of four parts" at it. The result is the first part
of a path of three parts, if it has three, and the last two parts.
-/
def pathRest (x : Ident) : P (Option Ident × Ident × Ident) := do
  let y ← ident
  if isSym "::" (← peek) then
    bump
    let z ← ident
    let t ← peek
    if isSym "::" t then fourParts t
    return (some x, y, z)
  return (none, x, y)

/-!
The module of an `instance`: a name, or a path of two or three parts. The result is the parts
before the module, and the module.
-/
def instModule : P (List Ident × Ident) := do
  let m ← ident
  if isSym "::" (← peek) then
    bump
    let (h, q, m) ← pathRest m
    return (h.toList ++ [q], m)
  else return ([], m)

/-! The `S001` text "Not a builtin" of section 6.2 for the name `x` after `@`. -/
def notBuiltinText (x : String) : String :=
  s!"`@{strText x}` is not a builtin; use `@TypeOf`, `@typeInfo`, `@Struct`, `@field`, or " ++
    "`@ports`"

/-! The `S001` text "Query operand" of section 6.2 for the builtin `b`. -/
def queryOperandText (b : Builtin) : String :=
  s!"`@{b.name}` takes a name or a selection of a name; bind the value with `let` and pass " ++
    "the name"

/-!
The token `u` after `@`, where it names no builtin: a name is `S001` "Not a builtin" at the name,
and another token is `S001` too.
-/
def notBuiltin (u : Token) : P α :=
  match u.kind with
  | .ident n => throw ⟨.S001, u.pos, notBuiltinText n⟩
  | _ => unexpected u "a builtin name"

/-!
The head `@name(` of a builtin at the `@` token: the name token and its builtin. Another name or
another token is the error of `notBuiltin`.
-/
def builtinHead : P (Token × Builtin) := do
  let u ← peekAt 1
  let .ident n := u.kind | notBuiltin u
  let some b := Builtin.ofName n | notBuiltin u
  bump
  bump
  sym "("
  return (u, b)

/-!
The checks of the builtin `b` after its operands `xs` (section 9.3). First the number of the
operands, at the name `u`. Then the form of the operand of `@TypeOf` and of `@ports`, at its
first token `o`.
The result holds the operands in the form of `b`.
-/
def builtinCheck (u : Token) (b : Builtin) (o : Pos) (xs : List Expr) : P BuiltinArgs := do
  let some a := BuiltinArgs.ofList? b xs | throw ⟨.S001, u.pos, b.arityText xs.length⟩
  unless a.ok do throw ⟨.S001, o, queryOperandText b⟩
  return a

/-! The domain annotation `in d` after the type of a declaration, or `none` (slice 6b). -/
def domain : P (Option Ident) := do
  let t ← peek
  if isKw "in" t then
    bump
    return some (← ident)
  else return none

def opAt (level : Nat) (t : Token) : Option BinOp :=
  allBinOps.find? fun op => op.level == level && isSym op.text t

def unOp (t : Token) : Option UnOp :=
  [UnOp.not, .inv, .neg].find? fun op => isSym op.text t

/-! The `S001` text of a token that is not valid in a pattern (section 6.2). -/
def patternText : String :=
  "expected a pattern: an integer, `true`, `false`, `E::V(..)`, or `_`; compare with a " ++
    "constant in an `if`"

/-! The `S001` text of the variant name `_` in a pattern (section 6.2). -/
def variantWildText : String :=
  "a variant pattern names a variant, not `_`; write `_` alone to match each other value"

/-! The `S001` text of `_` in a list of two or more patterns (section 6.2, ADR 0054). -/
def wildListText : String :=
  "the pattern `_` matches each other value, so it stands alone in its arm; remove `_` or " ++
    "the other patterns of the arm"

/-! The `S001` text of a binder in a list of two or more patterns (section 6.2, ADR 0054). -/
def binderListText : String :=
  "a pattern of a list binds no name; write `_` for each payload value, or give the variant " ++
    "its own arm"

/-!
The `S001` of a pattern in a list of two or more patterns (ADR 0054). It is at a `_` (`true`), or
at the first binder of a variant pattern (`false`).
-/
def patternError : Pattern → Option (Pos × Bool)
  | .wild p => some (p, true)
  | .variant _ _ _ _ bs =>
    match bs.findSome? id with
    | some b => some (b.pos, false)
    | none => none
  | _ => none

/-!
The `S001` of a list of patterns (ADR 0054). A list of two or more patterns gives its first `_`
or binder in source order. A list of one pattern gives none.
-/
def listError : List Pattern → Option (Pos × Bool)
  | [] | [_] => none
  | qs => qs.findSome? patternError

/-! `S001` at `t` in a pattern. A lexical error keeps the message of the lexer. -/
def badPattern (t : Token) : P α :=
  match t.kind with
  | .error msg => throw ⟨.S001, t.pos, msg⟩
  | _ => throw ⟨.S001, t.pos, patternText⟩

/-! A binder of a variant pattern: a name, or `_` for no name. -/
def binder : P (Option Ident) := do
  let t ← peek
  match t.kind with
  | .ident n => bump; return if n == "_" then none else some ⟨t.pos, n⟩
  | _ => badPattern t

/-! Fuel exhaustion cannot occur with the fuel of `parse`. -/
def exhausted : P α := do
  throw ⟨.S001, (← peek).pos, "parser fuel exhausted"⟩

/-! The binders of a variant pattern after its `(`, up to `)`. A `,` can end the list. -/
def binders : Nat → List (Option Ident) → P (List (Option Ident))
  | 0, _ => exhausted
  | f + 1, acc => do
    if ← acceptSym ")" then return acc.reverse
    let acc := (← binder) :: acc
    if ← acceptSym ")" then return acc.reverse
    let t ← peek
    if isSym "," t then bump; binders f acc else badPattern t

/-! A part after a `::` of a variant pattern: a name that is not `_`, else `S001`. -/
def variantPart : P Ident := do
  let u ← peek
  let .ident v := u.kind | badPattern u
  if v == "_" then throw ⟨.S001, u.pos, variantWildText⟩
  bump
  return ⟨u.pos, v⟩

/-! The binders of a variant pattern in parentheses, or none. -/
def variantBinders (f : Nat) : P (List (Option Ident)) := do
  if ← acceptSym "(" then binders f [] else pure []

/-!
A variant pattern after its first name `ty`: `::`, the variant name, and the binders. A path of
three parts has one more `::` and name (slice 5). A part after a `::` that is `_` is `S001` with
its own text, and a third `::` is `S004`, as in an expression.
-/
def variantPattern (f : Nat) (start : Pos) (ty : Ident) : P Pattern := do
  let c ← peek
  unless isSym "::" c do badPattern c
  bump
  let v ← variantPart
  let w ← peek
  if isSym "::" w then
    bump
    let y ← variantPart
    let t ← peek
    if isSym "::" t then fourParts t
    return .variant start (some ty) v y (← variantBinders f)
  else return .variant start none ty v (← variantBinders f)

/-! A pattern. -/
def pattern (f : Nat) : P Pattern := do
  let t ← peek
  let p ← match t.kind with
    | .number v => bump; pure (.int t.pos false v)
    | .symbol "-" => do
      bump
      let u ← peek
      let .number v := u.kind | badPattern u
      bump
      pure (.int t.pos true v)
    | .keyword "true" => bump; pure (.bool t.pos true)
    | .keyword "false" => bump; pure (.bool t.pos false)
    | .ident n =>
      bump
      if n == "_" then pure (.wild t.pos) else variantPattern f t.pos ⟨t.pos, n⟩
    | _ => badPattern t
  return p

/-!
The patterns of an arm with a `|` between two, then its `=>`, in a loop (ADR 0054). `acc` holds
the patterns before, the last first. Another token after a pattern is `S001` with the pattern
text. The checks of the list run at its `=>` (`listError`), so a syntax error inside the list
comes first.
-/
def patterns : Nat → List Pattern → P (List Pattern)
  | 0, _ => exhausted
  | f + 1, acc => do
    let p ← pattern f
    let a ← peek
    if isSym "|" a then
      bump
      patterns f (p :: acc)
    else if isSym "=>" a then
      bump
      let qs := (p :: acc).reverse
      match listError qs with
      | some (q, true) => throw ⟨.S001, q, wildListText⟩
      | some (q, false) => throw ⟨.S001, q, binderListText⟩
      | none => return qs
    else badPattern a

/-! The height of a node from the heights of its children. -/
def height (children : List Nat) : Nat := children.foldl max 0 + 1

/-!
Records the outermost expression or type at `start` with the height `h` if it is too high and
no earlier one is. Outermost forms do not overlap, so they end in the order of their start.
-/
def checkHeight (start : Pos) (h : Nat) : P Unit := do
  let d := (← read).depth
  modify fun s => if s.high.isNone && h > d then { s with high := some start } else s

/-!
The function types `acc` around the result type `r`, each with its height. `acc` holds the
position and the parameters of each function type, the innermost first.
-/
def fnFold (acc : List (Pos × List (FnParam × Nat))) (r : TypeExpr × Nat) : TypeExpr × Nat :=
  acc.foldl (fun r q => (.fn q.1 (q.2.map (·.1)) r.1, height (r.2 :: q.2.map (·.2)))) r

/-! An expression with its height. -/
structure Node where
  expr : Expr
  height : Nat

def leaf (e : Expr) : Node := ⟨e, 1⟩

/-!
The `if` expressions of a chain around the node `n` of its last `else` arm. `links` holds the
position of each `if` with the nodes of its condition and its first arm, the last link first.
Each link is the `else` arm of the link before it.
-/
def condFold (links : List (Pos × Node × Node)) (n : Node) : Node :=
  links.foldl (fun n (p, c, y) =>
    ⟨.cond p c.expr y.expr n.expr, height [c.height, y.height, n.height]⟩) n

/-! True at `(` if `()` follows, or if a `,` comes before the matching bracket. -/
def tupleAhead : P Bool := do
  let inp := (← read).input
  return isSym ")" (← peekAt 1) || inp.comma.getD (← get).next false

/-! True at `[` if a `;` comes before the matching bracket: an array type `[T; N]`. -/
def arrayTypeAhead : P Bool := do
  return (← read).input.semi.getD (← get).next false

/-!
A builtin at the `@` token, in an expression and in a type alike: its head, its operands from
`operands`, and their checks. The result is the operands in the form of the builtin, and
their nodes.
-/
def builtinOf (operands : P (List Node)) : P (BuiltinArgs × List Node) := do
  let (u, b) ← builtinHead
  let o := (← peek).pos
  let xs ← operands
  let a ← builtinCheck u b o (xs.map (·.expr))
  return (a, xs)

/-!
Each function takes one unit of fuel from its caller. The argument `l` is the binding level of
`Print`: 1 for `||` to 10 for `*`, and 11 for a prefix operator. `##` has the level 7 (F86).
-/
mutual
  def expr : Nat → P Node
    | 0 => exhausted
    | f + 1 => withReader (fun c => { c with records := true }) do
      let t ← peek
      if isKw "match" t then
        bump
        sym "("
        let s ← expr f
        sym ")"
        sym "{"
        let ms ← arms f []
        return ⟨.«match» t.pos s.expr (ms.map (·.1)), height (s.height :: ms.map (·.2))⟩
      else if isKw "if" t then
        bump
        ifChain f [] t.pos
      else operand f 1

  /--
  The links of an `if` chain after its `if` at `p`, in a loop (ADR 0053): `(c) { y } else`, then
  the `if` of the next link, or the last arm `{ n }`. `links` holds the links before this one,
  the last first. `condFold` nests them from the last link back, so the chain
  `if (a) { x } else if (b) { y } else { z }` gives the node of
  `if (a) { x } else { if (b) { y } else { z } }`.
  -/
  def ifChain : Nat → List (Pos × Node × Node) → Pos → P Node
    | 0, _, _ => exhausted
    | f + 1, links, p => do
      sym "("
      let c ← expr f
      sym ")"
      sym "{"
      let y ← expr f
      sym "}"
      kw "else"
      let t ← peek
      if isKw "if" t then
        bump
        ifChain f ((p, c, y) :: links) t.pos
      else
        symOr "{" (unexpected · "`{` or `if`")
        let n ← expr f
        sym "}"
        return condFold ((p, c, y) :: links) n

  /--
  The arms of a `match` after its `{`, up to `}`, each with the height of its expression. A `,`
  can end the list.
  -/
  def arms : Nat → List (Arm × Nat) → P (List (Arm × Nat))
    | 0, _ => exhausted
    | f + 1, acc => do
      if ← acceptSym "}" then return acc.reverse
      let ps ← patterns f []
      let e ← expr f
      let acc := (.mk ps e.expr, e.height) :: acc
      if ← acceptSym "}" then return acc.reverse
      let t ← peek
      if isSym "," t then bump; arms f acc else unexpected t "`,` or `}`"

  /-- An expression of binding level `l` or higher. -/
  def operand : Nat → Nat → P Node
    | 0, _ => exhausted
    | f + 1, l => do
      let start := (← peek).pos
      let e ← unary f []
      climb f l start e

  /-- The infix operators after `e`, from the highest level down to `l`. -/
  def climb : Nat → Nat → Pos → Node → P Node
    | 0, _, _, _ => exhausted
    | f + 1, l, start, e =>
      ((List.range (Print.unaryLevel - l)).map (Print.unaryLevel - 1 - ·)).foldlM
        (fun e k => infixOps f k start e) e

  /--
  The operators of level `l` after `lhs`, in a loop. The right operand binds tighter, so its
  recursion goes at most `Print.unaryLevel` levels deeper. A comparison takes one operator.
  -/
  def infixOps : Nat → Nat → Pos → Node → P Node
    | 0, _, _, _ => exhausted
    | f + 1, l, start, lhs => do
      match opAt l (← peek) with
      | none => return lhs
      | some op =>
        bump
        let rhs ← operand f (l + 1)
        let e := ⟨.binary start op lhs.expr rhs.expr, height [lhs.height, rhs.height]⟩
        if op.associative then infixOps f l start e
        else
          let t ← peek
          if (opAt l t).isSome then
            throw ⟨.S001, t.pos, "a comparison does not chain; use parentheses"⟩
          return e

  /-- The prefix operators in a loop, then their operand. `ops` holds them in reverse order. -/
  def unary : Nat → List (Pos × UnOp) → P Node
    | 0, _ => exhausted
    | f + 1, ops => do
      let t ← peek
      match unOp t with
      | some op =>
        minusCheck op t
        bump
        unary f ((t.pos, op) :: ops)
      | none =>
        let a ← if isKw "fn" t then do
            let ps ← fnHead f
            let (r, h) ← fnTypes f []
            pure ⟨.fnType t.pos (ps.map (·.1)) r, height (h :: ps.map (·.2))⟩
          else do
            let (a, _) ← postfixExpr f
            pure a
        return ops.foldl (fun a (p, op) => ⟨.unary p op a.expr, a.height + 1⟩) a

  /--
  A postfix form, and whether it is a place: a name, or a field, an index, a selector, or an
  `@field` selection of a place.
  -/
  def postfixExpr : Nat → P (Node × Bool)
    | 0 => exhausted
    | f + 1 => do
      let start := (← peek).pos
      let (e, place) ← primary f
      suffixes f start e place

  def suffixes : Nat → Pos → Node → Bool → P (Node × Bool)
    | 0, _, _, _ => exhausted
    | f + 1, start, e, place => do
      let t ← peek
      if isSym "(" t then
        bump
        let xs ← args f ")" true false
        let h := height (e.height :: xs.map (·.height))
        suffixes f start ⟨.call start e.expr (xs.map (·.expr)), h⟩ false
      else if isSym "[" t then
        bump
        match ← bracket f with
        | .inl (x, y) =>
          let h := height [e.height, x.height, y.height]
          suffixes f start ⟨.range start e.expr x.expr y.expr, h⟩ place
        | .inr xs =>
          let h := height (e.height :: xs.map (·.height))
          suffixes f start ⟨.index start e.expr (xs.map (·.expr)), h⟩ place
      else if isSym "." t then
        bump
        let s ← peek
        match s.kind with
        | .ident n =>
          bump
          if isSym "::" (← peek) then
            bump
            let (hd, x, y) ← pathRest ⟨s.pos, n⟩
            sym "("
            let xs ← args f ")" true false
            let h := height (e.height :: xs.map (·.height))
            suffixes f start ⟨.method start e.expr (.path s.pos hd x y) (xs.map (·.expr)), h⟩ false
          else if ← acceptSym "(" then
            let xs ← args f ")" true false
            let h := height (e.height :: xs.map (·.height))
            suffixes f start ⟨.method start e.expr (.name ⟨s.pos, n⟩) (xs.map (·.expr)), h⟩ false
          else suffixes f start ⟨.field start e.expr ⟨s.pos, n⟩, e.height + 1⟩ place
        | .number v =>
          bump
          suffixes f start ⟨.select start e.expr s.pos v, e.height + 1⟩ place
        | _ => unexpected s "a field name"
      else if isSym "{" t then
        if (← read).records && e.expr.isHead then
          bump
          let (fs, b) ← entries f []
          let h := height (e.height :: fs.map (·.2) ++ b.toList.map (·.height))
          suffixes f start ⟨.record start e.expr (fs.map (·.1)) (b.map (·.expr)), h⟩ false
        else return (e, place)
      else return (e, place)

  /--
  The entries of a record literal after its `{`, up to its `}`, each with the height of its value,
  and its base (F85). An entry is `f: e`, or a name `f` with the value `name f`. A `,` separates
  two entries, and a `,` can end them. The base `..b` comes in place of an entry, and a `}` must
  follow it, so it is last and no `,` follows it.
  -/
  def entries : Nat → List (RecordEntry × Nat) → P (List (RecordEntry × Nat) × Option Node)
    | 0, _ => exhausted
    | f + 1, acc => do
      let t ← peek
      if isSym "}" t then bump; return (acc.reverse, none)
      if isSym ".." t then
        bump
        let b ← expr f
        sym "}"
        return (acc.reverse, some b)
      let .ident n := t.kind | badEntry t
      bump
      let v ← entryValue f t.pos n
      let acc := (.mk ⟨t.pos, n⟩ v.expr, v.height) :: acc
      if ← acceptSym "}" then return (acc.reverse, none)
      let w ← peek
      if isSym "," w then bump; entries f acc else unexpected w "`,` or `}`"

  /--
  The value of an entry after the name `n` at `p`: `:` and an expression, or the name itself
  before `,` or `}` (a short entry).
  -/
  def entryValue : Nat → Pos → String → P Node
    | 0, _, _ => exhausted
    | f + 1, p, n => do
      let u ← peek
      if isSym ":" u then bump; expr f
      else if isSym "," u || isSym "}" u then return leaf (.name p n)
      else badEntry u

  def primary : Nat → P (Node × Bool)
    | 0 => exhausted
    | f + 1 => do
      let t ← peek
      match t.kind with
      | .ident n =>
        bump
        if isSym "::" (← peek) then
          bump
          let (h, x, v) ← pathRest ⟨t.pos, n⟩
          return (leaf (.path t.pos h x v), false)
        else return (leaf (.name t.pos n), true)
      | .number v => bump; return (leaf (.num t.pos v), false)
      | .string s => bump; return (leaf (.str t.pos s), false)
      | .keyword "true" => bump; return (leaf (.bool t.pos true), false)
      | .keyword "false" => bump; return (leaf (.bool t.pos false), false)
      | .symbol "(" =>
        if ← tupleAhead then
          bump
          let xs ← args f ")" true false
          let e : Node := match xs with
            | [] => leaf (.unit t.pos)
            | _ => ⟨.tuple t.pos (xs.map (·.expr)), height (xs.map (·.height))⟩
          return (e, false)
        bump
        let e ← expr f
        sym ")"
        return (e, false)
      | .symbol "[" =>
        let u ← peekAt 1
        if isKw "comptime" u then
          bump
          bump
          comprehension f t.pos
        else if isKw "for" u then throw ⟨.S001, u.pos, comprText⟩
        else if ← arrayTypeAhead then
          bump
          let (ty, h) ← typeExpr f
          sym ";"
          let n ← expr f
          sym "]"
          return (⟨.arrayType t.pos ty n.expr, height [h, n.height]⟩, false)
        else
          bump
          let xs ← args f "]" true false
          return (⟨.array t.pos (xs.map (·.expr)), height (xs.map (·.height))⟩, false)
      | .symbol "@" =>
        let (a, xs) ← builtinOf (args f ")" true false)
        let e := Expr.builtin t.pos a
        return (⟨e, height (xs.map (·.height))⟩, e.place)
      | _ => unexpected t "an expression"

  /--
  An array comprehension after its `[comptime` at `p` (ADR 0055, F90): `for`, the binder, `in`, the
  two bounds with `..` between them, the body in braces, and `]`. The bounds read as the bounds
  of a `comptime for` statement (`boundNode`), so the `{` after the second bound opens the body.
  -/
  def comprehension : Nat → Pos → P (Node × Bool)
    | 0, _ => exhausted
    | f + 1, p => do
      kw "for"
      let i ← ident
      kw "in"
      let lo ← boundNode f
      sym ".."
      let hi ← boundNode f
      sym "{"
      let b ← expr f
      sym "}"
      sym "]"
      return (⟨.compr p i lo.expr hi.expr b.expr, height [lo.height, hi.height, b.height]⟩, false)

  /--
  A bound of a `comptime for` header or of an array comprehension: an expression that reads no
  record literal outside brackets (F85). An `if` or a `match` ends at its `}`, and it reads each of
  its parts in brackets.
  -/
  def boundNode : Nat → P Node
    | 0 => exhausted
    | f + 1 => do
      let t ← peek
      if isKw "if" t || isKw "match" t then expr f
      else withReader (fun c => { c with records := false }) (operand f 1)

  /--
  The inside of the `[` of a postfix form, up to its `]` (F82). It is the bounds `hi:lo` of a bit
  range, or the arguments of an index. The token after the first expression decides: only `:`
  starts a range. A range has exactly two bounds, so a `,` after `lo` is `S001` with the text of
  an index.
  -/
  def bracket : Nat → P ((Node × Node) ⊕ List Node)
    | 0 => exhausted
    | f + 1 => do
      let x ← argument f false
      if ← acceptSym ":" then
        let y ← argument f false
        let t ← peek
        if isSym "]" t then
          bump
          return .inl (x, y)
        else unexpected t "`,` or `]`"
      else return .inr (← argsRest f "]" false [x])

  /--
  A list of expressions up to `close`. A `,` can end the list. Each is an outermost expression
  if `top`.
  -/
  def args : Nat → String → Bool → Bool → P (List Node)
    | 0, _, _, _ => exhausted
    | f + 1, close, allowEmpty, top => do
      if allowEmpty then
        if ← acceptSym close then return []
      let e ← argument f top
      argsRest f close top [e]

  def argsRest : Nat → String → Bool → List Node → P (List Node)
    | 0, _, _, _ => exhausted
    | f + 1, close, top, acc => do
      if ← acceptSym close then return acc.reverse
      let t ← peek
      if isSym "," t then
        bump
        if ← acceptSym close then return acc.reverse
        let e ← argument f top
        argsRest f close top (e :: acc)
      else unexpected t s!"`,` or `{close}`"

  /-- An argument. It is an outermost expression if `top`. -/
  def argument : Nat → Bool → P Node
    | 0, _ => exhausted
    | f + 1, top => do
      let start := (← peek).pos
      let e ← expr f
      if top then checkHeight start e.height
      return e

  /-- A type with its height. The limit of expressions also holds for types. -/
  def typeExpr : Nat → P (TypeExpr × Nat)
    | 0 => exhausted
    | f + 1 => do
      let t ← peek
      match t.kind with
      | .ident n =>
        bump
        if isSym "::" (← peek) then
          bump
          let (h, q, m) ← pathRest ⟨t.pos, n⟩
          typeSuffix f t.pos (.path t.pos h q m, 1)
        else typeSuffix f t.pos (.name t.pos n, 1)
      | .keyword "fn" => fnTypes f []
      | .symbol "(" =>
        if ← tupleAhead then
          bump
          if ← acceptSym ")" then typeSuffix f t.pos (.unit t.pos, 1)
          else
            let ts ← typeElems f []
            typeSuffix f t.pos (.tuple t.pos (ts.map (·.1)), height (ts.map (·.2)))
        else
          bump
          let ty ← typeExpr f
          sym ")"
          typeSuffix f t.pos ty
      | .symbol "[" =>
        bump
        let (ty, h) ← typeExpr f
        sym ";"
        let n ← expr f
        sym "]"
        typeSuffix f t.pos (.array t.pos ty n.expr, height [h, n.height])
      | .symbol "@" =>
        let (a, xs) ← builtinOf (args f ")" true false)
        typeSuffix f t.pos (.builtin t.pos a, height (xs.map (·.height)))
      | _ => unexpected t "a type"

  /-- The element types of a tuple type up to `)`. A `,` can end the list. -/
  def typeElems : Nat → List (TypeExpr × Nat) → P (List (TypeExpr × Nat))
    | 0, _ => exhausted
    | f + 1, acc => do
      let acc := (← typeExpr f) :: acc
      if ← acceptSym ")" then return acc.reverse
      let t ← peek
      if isSym "," t then
        bump
        if ← acceptSym ")" then return acc.reverse
        typeElems f acc
      else unexpected t "`,` or `)`"

  def typeSuffix : Nat → Pos → TypeExpr × Nat → P (TypeExpr × Nat)
    | 0, _, _ => exhausted
    | f + 1, start, (ty, h) => do
      let t ← peek
      if isSym "[" t then
        bump
        let xs ← args f "]" false false
        typeSuffix f start (.index start ty (xs.map (·.expr)), height (h :: xs.map (·.height)))
      else if isSym "(" t then
        bump
        let xs ← args f ")" true false
        typeSuffix f start (.call start ty (xs.map (·.expr)), height (h :: xs.map (·.height)))
      else return (ty, h)

  /-- `fn (params) ->`: the parameters with their heights. -/
  def fnHead : Nat → P (List (FnParam × Nat))
    | 0 => exhausted
    | f + 1 => do
      kw "fn"
      sym "("
      let ps ← fnParams f []
      sym "->"
      return ps

  /--
  The parameters of a function type up to `)`, with their heights. A `,` can end the list. A
  `comptime` mark is `S001` at the mark.
  -/
  def fnParams : Nat → List (FnParam × Nat) → P (List (FnParam × Nat))
    | 0, _ => exhausted
    | f + 1, acc => do
      if ← acceptSym ")" then return acc.reverse
      let t ← peek
      if isKw "comptime" t then
        throw ⟨.S001, t.pos, "a parameter of a function type has no `comptime` mark"⟩
      let m ← acceptKw "mut"
      let (ty, h) ← typeExpr f
      let acc := (.mk m ty, h) :: acc
      if ← acceptSym ")" then return acc.reverse
      let t ← peek
      if isSym "," t then
        bump
        fnParams f acc
      else unexpected t "`,` or `)`"

  /--
  A chain of function types `fn (A) -> fn (B) -> T` in a loop, then the result type `T` of the
  last. Arrows bind right. `acc` holds the position and the parameters of each `fn` before, in
  reverse order.
  -/
  def fnTypes : Nat → List (Pos × List (FnParam × Nat)) → P (TypeExpr × Nat)
    | 0, _ => exhausted
    | f + 1, acc => do
      let t ← peek
      if isKw "fn" t then
        let ps ← fnHead f
        fnTypes f ((t.pos, ps) :: acc)
      else return fnFold acc (← typeExpr f)
end

/-! An outermost type. -/
def typeTop (f : Nat) : P TypeExpr := do
  let start := (← peek).pos
  let (ty, h) ← typeExpr f
  checkHeight start h
  return ty

def typeAnnotation (f : Nat) : P TypeExpr := do
  sym ":"
  typeTop f

/-! An outermost expression, directly in a statement or an item. -/
def value (f : Nat) : P Expr := do
  let start := (← peek).pos
  let e ← expr f
  checkHeight start e.height
  return e.expr

/-!
A bound of a `comptime for` header: an outermost expression that reads no record literal outside
brackets (`boundNode`, F85). Thus the `{` after the second bound opens the body.
-/
def bound (f : Nat) : P Expr := do
  let start := (← peek).pos
  let e ← boundNode f
  checkHeight start e.height
  return e.expr

/-! `x = v;` or `x := v;` after the postfix form `e`, or else an expression statement. -/
def placeStmt (f : Nat) (start : Pos) (e : Node) (place : Bool) : P Stmt := do
  let t ← peek
  if isSym "=" t || isSym ":=" t then
    if !place then unexpected t "`;`"
    checkHeight start e.height
    bump
    let v ← value f
    symOr ";" (afterValue v)
    return if isSym "=" t then .assign start e.expr v else .connect start e.expr v
  else
    let e ← climb f 1 start e
    checkHeight start e.height
    sym ";"
    return .expr start e.expr

/-! `type N = T;` at an item or a statement. -/
def aliasDecl (f : Nat) (start : Pos) (make : Pos → Ident → TypeExpr → α) : P α := do
  kw "type"
  let n ← ident
  sym "="
  let ty ← typeTop f
  sym ";"
  return make start n ty

/-! The `S001` text "`as` on an indexed port" of section 6.2, for the family `x`. -/
def asIndexedText (x : String) : String :=
  s!"an indexed port takes no `as` key; declare a scalar port with `as PortKey(\"{x}\", true, k)`"

/-!
The head of a port declaration: the keyword, the name, and the key of a family entry in `[ ]`.
The key is one expression (section 5.6), so `[]` and `[a, b]` are `S001`.
-/
def portHead (f : Nat) : P (Ident × Option Expr) := do
  bump
  let n ← ident
  if ← acceptSym "[" then
    let k ← value f
    sym "]"
    return (n, some k)
  return (n, none)

/-!
The tail of a port declaration: the type, the domain annotation, the `as` key, and `;`. An indexed
port takes no `as` key (section 5.6), so `as` after its type is `S001`.
-/
def portTail (f : Nat) (p : Pos) (n : Ident) (k : Option Expr)
    (make : Pos → Ident → PortForm Expr → TypeExpr → Option Ident → Stmt) : P Stmt := do
  let ty ← typeAnnotation f
  let d ← domain
  let u ← peek
  if isKw "as" u then
    if k.isSome then throw ⟨.S001, u.pos, asIndexedText n.name⟩
    bump
    let e ← value f
    sym ";"
    return make p n (.keyed e) ty d
  sym ";"
  return make p n (.ofIndex k) ty d

def port : Nat → Token → (Pos → Ident → PortForm Expr → TypeExpr → Option Ident → Stmt) →
    P Stmt
  | 0, _, _ => exhausted
  | f + 1, t, make => do
    let h ← portHead f
    portTail f t.pos h.1 h.2 make

/-!
The entries `c = p` of a domain map after its `{`, up to `}` (slice 6b). A `,` can end the list.
-/
def mapEntries : Nat → List DomainBinding → P (List DomainBinding)
  | 0, _ => exhausted
  | f + 1, acc => do
    if ← acceptSym "}" then return acc.reverse
    let c ← ident
    sym "="
    let p ← ident
    if ← acceptSym "}" then return (⟨c, p⟩ :: acc).reverse
    listComma "}"
    mapEntries f (⟨c, p⟩ :: acc)

/-! The domain map `with { ... }` after the arguments of an `instance`, or `none` (slice 6b). -/
def domainMap (f : Nat) : P (Option (List DomainBinding)) := do
  if ← acceptKw "with" then
    sym "{"
    return some (← mapEntries f [])
  else return none

mutual
  def stmt : Nat → P Stmt
    | 0 => exhausted
    | f + 1 => do
      let t ← peek
      match t.kind with
      | .keyword "let" =>
        bump
        let m ← acceptKw "mut"
        let n ← ident
        let ty ← if isSym ":" (← peek) then some <$> typeAnnotation f else pure none
        sym "="
        let v ← value f
        symOr ";" (afterValue v)
        return .local t.pos m n ty v
      | .keyword "reg" =>
        bump
        let n ← ident
        let ty ← typeAnnotation f
        let dm ← domain
        symOr "=" (regReset ty)
        let u ← peek
        let w ← peekAt 1
        if noReset u w then
          bump
          bump
          return .reg t.pos n ty dm none
        else
          let v ← value f
          symOr ";" (afterValue v)
          return .reg t.pos n ty dm (some v)
      | .keyword "wire" =>
        bump
        let n ← ident
        let ty ← typeAnnotation f
        let dm ← domain
        symOr ";" wireEnd
        return .wire t.pos n ty dm
      | .keyword "mem" =>
        bump
        let n ← ident
        sym ":"
        sym "["
        let ty ← typeTop f
        sym ";"
        let d ← value f
        sym "]"
        let dm ← domain
        sym ";"
        return .mem t.pos n ty d dm
      | .keyword "input" => port f t .input
      | .keyword "output" => port f t .output
      | .keyword "instance" =>
        bump
        let n ← ident
        sym "="
        let (qs, m) ← instModule
        sym "("
        let xs := (← args f ")" true true).map (·.expr)
        let map ← domainMap f
        sym ";"
        return .inst t.pos n qs m xs map
      | .keyword "return" =>
        bump
        if ← acceptSym ";" then return .ret t.pos none
        let v ← value f
        symOr ";" (afterValue v)
        return .ret t.pos (some v)
      | .keyword "comptime" =>
        bump
        let u ← peek
        if isKw "if" u then
          bump
          sym "("
          let c ← value f
          sym ")"
          let y ← block f
          let n ← if ← acceptKw "else" then some <$> (ctElse >>= fun _ => block f)
            else pure none
          return .ctIf t.pos c y n
        else if isKw "for" u then
          bump
          let i ← ident
          kw "in"
          let lo ← bound f
          sym ".."
          let hi ← bound f
          return .ctFor t.pos i lo hi (← block f)
        else unexpected u "`if` or `for`"
      | .keyword "type" => aliasDecl f t.pos .alias
      | .symbol "{" => return .block t.pos (← block f)
      | .ident _ | .symbol "@" => withReader (fun c => { c with records := true }) do
        -- A statement reads record literals, as `expr` does.
        let (e, place) ← postfixExpr f
        placeStmt f t.pos e place
      | _ =>
        let e ← value f
        symOr ";" (afterValue e)
        return .expr t.pos e

  def block : Nat → P (List Stmt)
    | 0 => exhausted
    | f + 1 => do
      sym "{"
      stmts f []

  def stmts : Nat → List Stmt → P (List Stmt)
    | 0, _ => exhausted
    | f + 1, acc => do
      let t ← peek
      if isSym "}" t then bump; return acc.reverse
      if t.kind == .eof then unexpected t "`}`"
      let s ← stmt f
      stmts f (s :: acc)
end

/-!
The mode of a parameter. A module parameter and a struct parameter need `comptime`. A function
parameter can have `comptime` or `mut`.
-/
def paramMode : Bool → P ParamMode
  | true => kw "comptime" *> pure .comptime
  | false => do
    if ← acceptKw "comptime" then return .comptime
    if ← acceptKw "mut" then return .mut
    return .none

def param (f : Nat) (static : Bool) : P Param := do
  let t ← peek
  let m ← paramMode static
  let n ← ident
  return ⟨t.pos, m, n, ← typeAnnotation f⟩

def params : Nat → Bool → List Param → P (List Param)
  | 0, _, _ => exhausted
  | f + 1, static, acc => do
    if ← acceptSym ")" then return acc.reverse
    let p ← param f static
    if ← acceptSym ")" then return (p :: acc).reverse
    listComma ")"
    params f static (p :: acc)

/-! The names of a `domains` clause after its `(`, up to `)`. A `,` can end the list. -/
def domainNames : Nat → List Ident → P (List Ident)
  | 0, _ => exhausted
  | f + 1, acc => do
    if ← acceptSym ")" then return acc.reverse
    let n ← ident
    if ← acceptSym ")" then return (n :: acc).reverse
    listComma ")"
    domainNames f (n :: acc)

def fnRest (f : Nat) (start : Pos) (comptime : Bool) : P Item := do
  kw "fn"
  let n ← ident
  sym "("
  let ps ← params f false []
  sym "->"
  let r ← typeTop f
  let b ← block f
  return .fn start comptime n ps r b

/-!
A contract or a proof of an attachment (slice 6a). Its path has one to three parts, as the module
of an `instance` has. Its arguments in parentheses come after it.
-/
def application (f : Nat) : P (List Ident × Ident × List Expr) := do
  let (qs, m) ← instModule
  sym "("
  let xs := (← args f ")" true true).map (·.expr)
  return (qs, m, xs)

/-!
The attachment `conforms c(xs) using p(ys)` after the `domains` clause of a module or an extern
module (slice 6a, section 5.6). `conforms` starts it.
-/
def attachment (f : Nat) : P (Option Attachment) := do
  let t ← peek
  if !isKw "conforms" t then return none
  bump
  let (cq, c, cs) ← application f
  kw "using"
  let (pq, p, ps) ← application f
  return some ⟨t.pos, cq, c, cs, pq, p, ps⟩

def moduleItem (f : Nat) (start : Pos) : P Item := do
  kw "module"
  let n ← ident
  sym "("
  let ps ← params f true []
  let ds ← if ← acceptKw "domains" then sym "(" *> some <$> domainNames f [] else pure none
  let a ← attachment f
  return .module start n ps ds a (← block f)

/-!
The two `S001` texts of a member that breaks the rule of the layout (ADR 0057, section 6.2). They
are "Layout field without a range" and "Range without a word type". `s` is the name of the
struct, `t` the text of its word type, and `f` the name of the member.
-/
def layoutFieldText (s t f : String) : String :=
  s!"the struct `{s}` has the word type `{t}`, so each field states its bits: write " ++
    s!"`{f}[hi:lo]: T` or `_[hi:lo]`"

def rangeFieldText (f s : String) : String :=
  s!"the field `{f}` states its bits, but the struct `{s}` has no word type; write " ++
    s!"`struct {s}: UInt[W]`"

/-!
The bit range of a member of a layout record (ADR 0057), after its opening bracket. It has the
two bounds `hi` and `lo`, or one bit. Each bound is an outermost expression.
-/
def bitRange (f : Nat) : P BitRange := do
  let hi ← value f
  let t ← peek
  if isSym ":" t then
    bump
    let lo ← value f
    sym "]"
    return ⟨hi, some lo⟩
  else if isSym "]" t then
    bump
    return ⟨hi, none⟩
  else unexpected t "`:` or `]`"

/-!
A member of the struct `s`, up to its `,` or `}`. With the word type `word`, each member states
its bits: a field `f[hi:lo]: T`, or reserved bits `_[hi:lo]`. Without it, no member states bits.
A member that breaks this rule is `S001` at its name (ADR 0057).
-/
def member (s : Ident) (word : Option TypeExpr) (f : Nat) : P Member := do
  let n ← ident
  let t ← peek
  match word with
  | none =>
    if isSym "[" t then throw ⟨.S001, n.pos, rangeFieldText n.name s.name⟩
    else return .field ⟨n, none, ← typeAnnotation f⟩
  | some w =>
    if isSym "[" t then
      bump
      let r ← bitRange f
      if n.name == "_" then return .reserved n.pos r
      else return .field ⟨n, some r, ← typeAnnotation f⟩
    else throw ⟨.S001, n.pos, layoutFieldText s.name w.print n.name⟩

/-! The members of the struct `s` after its `{`, up to `}`. A `,` can end the list. -/
def members (s : Ident) (word : Option TypeExpr) : Nat → List Member → P (List Member)
  | 0, _ => exhausted
  | f + 1, acc => do
    if ← acceptSym "}" then return acc.reverse
    let acc := (← member s word f) :: acc
    if ← acceptSym "}" then return acc.reverse
    listComma "}"
    members s word f acc

/-!
A struct. Without parentheses and with `()`, it has no parameters. A word type after `:` makes it
a layout record (ADR 0057).
-/
def structItem (f : Nat) (start : Pos) : P Item := do
  kw "struct"
  let n ← ident
  let ps ← if ← acceptSym "(" then params f true [] else pure []
  let w ← if ← acceptSym ":" then some <$> typeTop f else pure none
  sym "{"
  return .struct start n ps w (← members n w f [])

/-! The payload types of a variant after its `(`, up to `)`. A `,` can end the list. -/
def payload : Nat → List TypeExpr → P (List TypeExpr)
  | 0, _ => exhausted
  | f + 1, acc => do
    if ← acceptSym ")" then return acc.reverse
    let acc := (← typeTop f) :: acc
    if ← acceptSym ")" then return acc.reverse
    listComma ")"
    payload f acc

/-! A variant: its name, its payload types in parentheses, `=`, and its tag value. -/
def variant (f : Nat) : P Variant := do
  let n ← ident
  let ps ← if ← acceptSym "(" then payload f [] else pure []
  sym "="
  return ⟨n, ps, ← value f⟩

/-! The variants of an enum after its `{`, up to `}`. A `,` can end the list. -/
def variants : Nat → List Variant → P (List Variant)
  | 0, _ => exhausted
  | f + 1, acc => do
    if ← acceptSym "}" then return acc.reverse
    let acc := (← variant f) :: acc
    if ← acceptSym "}" then return acc.reverse
    listComma "}"
    variants f acc

/-! An enum. A `(` after its name is an enum with parameters, which is `S004` (F66). -/
def enumItem (f : Nat) (start : Pos) : P Item := do
  kw "enum"
  let n ← ident
  let t ← peek
  if isSym "(" t then throw ⟨.S004, t.pos, enumParamsText⟩
  let ty ← typeAnnotation f
  sym "{"
  return .enum start n ty (← variants f [])

/-!
The parts of the path of an import after its first part, up to `as`. The result is the position
of the first `::`, if the path has more than one part.
-/
def importParts : Nat → Option Pos → P (Option Pos)
  | 0, _ => exhausted
  | f + 1, first => do
    let t ← peek
    if isSym "::" t then
      bump
      let _ ← ident
      importParts f (first <|> some t.pos)
    else return first

/-!
An import: `import`, a path, `as`, the import alias, and `;`. A path of more than one part is
`S004` "Import path" at its first `::`. Its text names the alias, so the parser reads the alias
first, and a syntax error before the alias wins.
-/
def importItem (f : Nat) (start : Pos) : P Item := do
  kw "import"
  let a ← ident
  let first ← importParts f none
  kw "as"
  let z ← ident
  if let some p := first then throw ⟨.S004, p, importPathText a.name z.name⟩
  sym ";"
  return .«import» start a z

/-! A port form and a type that an extern can have: a scalar port, and no array or tuple type. -/
def externPortOk (k : PortForm Expr) (t : TypeExpr) : Bool :=
  (k matches .scalar) && !(t matches .array .. | .tuple ..)

mutual
  /-- The position of the first port of `s` that an extern cannot have, in source order. -/
  def externPort : Stmt → Option Pos
    | .input p _ k t _ | .output p _ k t _ => if externPortOk k t then none else some p
    | .ctIf _ _ y none => externPorts y
    | .ctIf _ _ y (some n) =>
      match externPorts y with
      | some p => some p
      | none => externPorts n
    | .ctFor _ _ _ _ b | .block _ b => externPorts b
    | _ => none

  def externPorts : List Stmt → Option Pos
    | [] => none
    | s :: ss =>
      match externPort s with
      | some p => some p
      | none => externPorts ss
end

/-! The `S004` text "Contract on an extern" of section 6.2 (F60). -/
def contractOnExternText : String :=
  "an extern module takes no contract, because a design with an extern gets no certificate; " ++
    "remove the attachment"

/-! An extern module takes no attachment: `S004` "Contract on an extern" at `conforms` (F60). -/
def noAttachment (f : Nat) : P Unit := do
  match ← attachment f with
  | some a => throw ⟨.S004, a.pos, contractOnExternText⟩
  | none => pure ()

/-!
An extern module after `extern` (slice 5b). `externRest` reads the `=`, the key, and the body. A
token other than `)` after its `(` is `S004` "Extern with parameters" at the `(`. After the body,
the first port with an index, an `as` key, an array type, or a tuple type is `S004` "Extern port
form" (section 5.6). A token other than `module` after `extern` is `S001` "Extern without
module" at that token (F66), also `fn`. A lexical error there keeps the text of the lexer. The
parser reads an attachment after the `domains` clause, and then it gives `S004` "Contract on an
extern" at its `conforms` (F60).
-/
def externRest (f : Nat) (start : Pos) (n : Ident) (ds : Option (List Ident)) : P Item := do
  sym "="
  let k ← peek
  let key ← match k.kind with
    | .string s => bump *> pure s
    | _ => unexpected k "a string"
  let b ← block f
  match externPorts b with
  | some p => throw ⟨.S004, p, externPortText⟩
  | none => return .extern start n ds k.pos key b

def externItem (f : Nat) (start : Pos) : P Item := do
  kw "extern"
  let u ← peek
  if !(isKw "module" u || (u.kind matches .error _)) then throw ⟨.S001, u.pos, externModuleText⟩
  kw "module"
  let n ← ident
  let lp ← peek
  sym "("
  let close ← acceptSym ")"
  unless close do throw ⟨.S004, lp.pos, externParamsText⟩
  let ds ← if ← acceptKw "domains" then sym "(" *> some <$> domainNames f [] else pure none
  noAttachment f
  externRest f start n ds

/-! An item that can follow `pub`: each item but an import. -/
def declItem (f : Nat) : P Item := do
  let t ← peek
  match t.kind with
  | .keyword "const" =>
    bump
    let n ← ident
    let ty ← typeAnnotation f
    sym "="
    let v ← value f
    sym ";"
    return .const t.pos n ty v
  | .keyword "comptime" => bump; fnRest f t.pos true
  | .keyword "fn" => fnRest f t.pos false
  | .keyword "module" => moduleItem f t.pos
  | .keyword "struct" => structItem f t.pos
  | .keyword "type" => aliasDecl f t.pos .alias
  | .keyword "enum" => enumItem f t.pos
  | .keyword "extern" => externItem f t.pos
  | _ => unexpected t "an item"

/-!
An item: an import, `pub` and an item that can follow it (`declItem`), or such an item. `pub`
before an import or a second `pub` is `S001` at that keyword.
-/
def item (f : Nat) : P Item := do
  let t ← peek
  match t.kind with
  | .keyword "import" => importItem f t.pos
  | .keyword "pub" => bump; return .pub t.pos (← declItem f)
  | _ => declItem f

def items : Nat → List Item → P (List Item)
  | 0, _ => exhausted
  | f + 1, acc => do
    if (← peek).kind == .eof then return acc.reverse
    let i ← item f
    items f (i :: acc)

/-! The message of an expression or a type higher than the syntax depth `depth`. -/
def heightText (depth : Nat) : String :=
  s!"an expression or a type is higher than {depth} levels; raise --syntax-depth"

/-!
The items of a token list, or the first error. The fuel bounds the depth of the calls, not
their number. On a chain of active calls the token index never decreases. A loop step starts
after its previous step took a token. Fewer than 32 calls on a chain start at one index. The
longest such run goes from `items` through `stmt` and `expr` to `primary`. Thus
`32 * (n + 1)` fuel for `n` tokens never runs out. `depth` is the syntax depth. A height
error comes only after a parse without another error.
-/
def parse (depth : Nat) (tokens : List Token) : Except Error (List Item) := do
  let ts := tokens.toArray
  let (items, s) ← ((items (32 * (ts.size + 1)) []).run ⟨Input.of ts, depth, true⟩).run ⟨0, none⟩
  match s.high with
  | some p => throw ⟨.S001, p, heightText depth⟩
  | none => return items

/-!
An expression of the command line, such as the `EXPR` of `eval`, with the syntax depth `depth`.
The positions are in the text of the expression, with the file index `file`. A token after the
expression is `S001`.
-/
def parseExpr (depth : Nat) (s : String) (file : Nat := 0) : Except Error Expr := do
  let ts := (lex depth s file).toArray
  let act : P Expr := do
    let e ← value (32 * (ts.size + 1))
    let t ← peek
    unless t.kind == .eof do unexpected t "the end of the expression"
    return e
  let (e, st) ← (act.run ⟨Input.of ts, depth, true⟩).run ⟨0, none⟩
  match st.high with
  | some p => throw ⟨.S001, p, heightText depth⟩
  | none => return e

/-!
The items of the source text `s` of the file `file`, with the syntax depth `depth`. The root file
is the default.
-/
def parseSource (depth : Nat) (s : String) (file : Nat := 0) : Except Error (List Item) :=
  parse depth (lex depth s file)

end Silicon.Source.Parse
