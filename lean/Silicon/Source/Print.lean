-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Syntax

/-!
The AST dump of section 11.1 of the front-end design, and a source printer.

The Rust front end copies the dump byte for byte, so these rules fix each byte:

- A node prints as `(<constructor> <field> ...)`: the constructor name of `Source.Syntax` in
  lowercase, then each field in declaration order. One space separates two parts. A node with
  no fields prints as `(<constructor>)`, for example `(unit)`. Thus `(` is followed by a name,
  except in an empty list.
- The structure `Param` prints as `(param <mode> <name> <ty>)`. The structure `StructField`
  prints as `(structfield <name> <ty>)`, and with a bit range as `(structfield <name> <range>
  <ty>)` (ADR 0057). A `BitRange` prints as `(bitrange <hi> <lo>)`, with `lo` an `Option`. A
  `Member` prints as its field, or as `(reserved <range>)`. A `struct` prints as
  `(struct <name> <params> <members>)`, and with a word type as `(struct <name> <params> <word>
  <members>)`. The structure `Variant` prints as
  `(variant <name> <payload> <tag>)`. A `FnParam` prints as `(fnparam <mutable> <ty>)`. An
  `Arm` with one pattern prints as `(arm <pat> <value>)`, and an `Arm` with another number of
  patterns as `(arm (<pat> ...) <value>)` (ADR 0054).
- A `ParamMode` prints as its constructor name: `none`, `comptime`, or `mut`.
- A `Builtin` prints as its name after `@`, for example `TypeOf` or `field`. A `builtin` node
  prints as `(builtin <name> <args>)`.
- A `pos` field does not print. An `Ident` prints as its name, as a string.
- A `String` prints in double quotes. It escapes `"`, `\`, LF, CR, and tab as `\"`, `\\`,
  `\n`, `\r`, and `\t`, the escapes of the grammar. Each other character prints as itself.
- A `Nat` prints in decimal without leading zeros. A `Bool` prints as `true` or `false`.
- A `UnOp` or a `BinOp` prints as its constructor name, for example `addw` for `+%`.
- A `List` prints as `(<element> ...)` with one space between two elements, and `()` if it is
  empty.
- An `Option` prints as `none`, or as `(some <value>)`. The `domain` of a declaration is an
  `Option` of its name (slice 6b). The `map` of an `inst` is an `Option` of its list of entries,
  and an entry prints as `(domainbinding <formal> <actual>)`. The reset value of a `reg` is an
  `Option` of its expression (F81).
- A `PortForm` prints as the `Option` of its family key: `none` for `scalar`, and
  `(some <key>)` for `indexed`. `keyed` prints as `(keyed <key>)`.
- The `head` of a path of three parts (slice 5) prints as the first name of its node, and a
  `head` of `none` prints nothing: `(path "E" "V")` and `(path "a" "E" "V")`. The same holds for a
  variant pattern and a type path. The module of an `inst` prints as its name when it has no
  `quals`, else as `(path <quals> <module>)`, for example `(path "a" "M")`.
- The function of a `method` prints as its name when it is a name, else as the node `path` of an
  expression (ADR 0046), for example `(method (name "insn") (path "b" "bits") ((num 7)))`.
- A bit range prints as `(range <base> <hi> <lo>)` (F82), for example
  `(range (name "x") (num 7) (num 4))`. A bit index is an `index`.
- A record literal prints as `(record <head> <entries> <base>)` (F85). Its entries are a `List` in
  written order, and an entry prints as a pair `(<name> <value>)`, for example `("a" (name "x"))`.
  The base is an `Option`: `(record (name "P") (("a" (name "x"))) (some (name "b")))` for
  `P { a: x, ..b }`, and `(record (name "P") () none)` for `P {}`.
- An `import` prints as `(import <dep> <name>)`. A `pub` item prints as `(pub <item>)`. An
  `extern module` prints as `(extern <name> <domains> <key> <body>)`.
- A `module` prints as `(module <name> <params> <domains> <attach> <body>)`. An attachment
  prints as `(attachment <contract> <contractArgs> <proof> <proofArgs>)`. Each of its paths prints
  as the module of an `inst`, for example `(attachment (path "a" "C") ((num 4)) (path "b" "P") ())`.
- Each item prints on one line, and LF ends each line. The dump of no items is empty.
-/
namespace Silicon.Source.Print

/-! A string literal with the escapes of the grammar. The printer uses it too. -/
def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map escape) ++ "\""
where
  escape : Char → String
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
    | c => String.singleton c

def node (name : String) (fields : List String) : String :=
  "(" ++ " ".intercalate (name :: fields) ++ ")"

def list (xs : List String) : String := "(" ++ " ".intercalate xs ++ ")"

def boolean (b : Bool) : String := if b then "true" else "false"

def ident (i : Ident) : String := quote i.name

def args (xs : List String) : String := ", ".intercalate xs

def indent (depth : Nat) : String := "".pushn ' ' (4 * depth)

/-! The end of a tuple of `n` elements. A tuple of one element ends with `,)`. -/
def tupleEnd (n : Nat) : String := if n == 1 then ",)" else ")"

/-! The text of a function type from the texts of its parameter types and its result type. -/
def fnText (params : List String) (ret : String) : String :=
  "fn (" ++ args params ++ ") -> " ++ ret

def unaryLevel : Nat := 11
def postfixLevel : Nat := 12

end Print

open Print

def UnOp.name : UnOp → String
  | .not => "not" | .inv => "inv" | .neg => "neg"

def BinOp.name : BinOp → String
  | .lor => "lor" | .land => "land" | .or => "or" | .xor => "xor" | .and => "and"
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
  | .concat => "concat" | .shl => "shl" | .shr => "shr"
  | .add => "add" | .sub => "sub" | .addw => "addw" | .subw => "subw"
  | .mul => "mul" | .div => "div" | .rem => "rem" | .mulw => "mulw"

/-!
The dump appends to an accumulator, so its work is linear in the size of its output. The
elements of a list append in a loop, so no recursion grows with the length of a list.
-/

/-- `acc`, then the elements of `xs` as `f` writes them, with one space between two. -/
def Print.sepTo (f : String → α → String) (acc : String) : List α → String
  | [] => acc
  | [x] => f acc x
  | x :: xs => sepTo f (f acc x ++ " ") xs

def Print.listTo (f : String → α → String) (acc : String) (xs : List α) : String :=
  sepTo f (acc ++ "(") xs ++ ")"

def Print.optionTo (f : String → α → String) (acc : String) : Option α → String
  | none => acc ++ "none"
  | some x => f (acc ++ "(some ") x ++ ")"

/-! The first name of a path of three parts with its space, or nothing. -/
def Print.headTo (acc : String) : Option Ident → String
  | none => acc
  | some h => acc ++ ident h ++ " "

def Pattern.dumpTo (acc : String) : Pattern → String
  | .wild _ => acc ++ "(wild)"
  | .int _ neg v => acc ++ "(int " ++ boolean neg ++ " " ++ toString v ++ ")"
  | .bool _ v => acc ++ "(bool " ++ boolean v ++ ")"
  | .variant _ h t v bs =>
    listTo (optionTo fun acc i => acc ++ ident i)
      (headTo (acc ++ "(variant ") h ++ ident t ++ " " ++ ident v ++ " ") bs ++ ")"

/-! The function of a receiver call: a name as a string, or a path as the node `path`. -/
def Callee.dumpTo (acc : String) : Callee → String
  | .name m => acc ++ Print.ident m
  | .path _ h t v => headTo (acc ++ "(path ") h ++ Print.ident t ++ " " ++ Print.ident v ++ ")"

mutual
  def Expr.dumpTo (acc : String) : Expr → String
    | .num _ v => acc ++ "(num " ++ toString v ++ ")"
    | .bool _ v => acc ++ "(bool " ++ boolean v ++ ")"
    | .str _ v => acc ++ "(str " ++ quote v ++ ")"
    | .name _ n => acc ++ "(name " ++ quote n ++ ")"
    | .unary _ op a => a.dumpTo (acc ++ "(unary " ++ op.name ++ " ") ++ ")"
    | .binary _ op l r => r.dumpTo (l.dumpTo (acc ++ "(binary " ++ op.name ++ " ") ++ " ") ++ ")"
    | .cond _ c y n => n.dumpTo (y.dumpTo (c.dumpTo (acc ++ "(cond ") ++ " ") ++ " ") ++ ")"
    | .call _ f xs => Expr.dumpsTo (f.dumpTo (acc ++ "(call ") ++ " (") xs ++ "))"
    | .index _ b xs => Expr.dumpsTo (b.dumpTo (acc ++ "(index ") ++ " (") xs ++ "))"
    | .field _ b f => b.dumpTo (acc ++ "(field ") ++ " " ++ ident f ++ ")"
    | .unit _ => acc ++ "(unit)"
    | .tuple _ xs => Expr.dumpsTo (acc ++ "(tuple (") xs ++ "))"
    | .array _ xs => Expr.dumpsTo (acc ++ "(array (") xs ++ "))"
    | .select _ b _ i => b.dumpTo (acc ++ "(select ") ++ " " ++ toString i ++ ")"
    | .arrayType _ t n => n.dumpTo (t.dumpTo (acc ++ "(arraytype ") ++ " ") ++ ")"
    | .method _ r m xs =>
      Expr.dumpsTo (m.dumpTo (r.dumpTo (acc ++ "(method ") ++ " ") ++ " (") xs ++ "))"
    | .fnType _ ps r => r.dumpTo (FnParam.dumpsTo (acc ++ "(fntype (") ps ++ ") ") ++ ")"
    | .path _ h t v => headTo (acc ++ "(path ") h ++ ident t ++ " " ++ ident v ++ ")"
    | .«match» _ s arms => Arm.dumpsTo (s.dumpTo (acc ++ "(match ") ++ " (") arms ++ "))"
    | .builtin _ a => a.dumpTo (acc ++ "(builtin " ++ a.builtin.name ++ " (") ++ "))"
    | .range _ b h l => l.dumpTo (h.dumpTo (b.dumpTo (acc ++ "(range ") ++ " ") ++ " ") ++ ")"
    | .record _ h fs b =>
      let acc := RecordEntry.dumpsTo (h.dumpTo (acc ++ "(record ") ++ " (") fs ++ ") "
      match b with
      | none => acc ++ "none)"
      | some b => b.dumpTo (acc ++ "(some ") ++ "))"
    | .compr _ i lo hi b =>
      b.dumpTo (hi.dumpTo (lo.dumpTo (acc ++ "(compr " ++ ident i ++ " ") ++ " ") ++ " ") ++ ")"

  /-- The operands of a builtin, as `Expr.dumpsTo` dumps the list of them. -/
  def BuiltinArgs.dumpTo (acc : String) : BuiltinArgs → String
    | .typeOf x | .typeInfo x | .struct x | .ports x => x.dumpTo acc
    | .field b k => k.dumpTo (b.dumpTo acc ++ " ")

  /-- `sepTo Expr.dumpTo`, which the recursion over `Expr` needs as its own function. -/
  def Expr.dumpsTo (acc : String) : List Expr → String
    | [] => acc
    | [e] => e.dumpTo acc
    | e :: es => Expr.dumpsTo (e.dumpTo acc ++ " ") es

  def TypeExpr.dumpTo (acc : String) : TypeExpr → String
    | .name _ n => acc ++ "(name " ++ quote n ++ ")"
    | .index _ b xs => Expr.dumpsTo (b.dumpTo (acc ++ "(index ") ++ " (") xs ++ "))"
    | .unit _ => acc ++ "(unit)"
    | .tuple _ ts => TypeExpr.dumpsTo (acc ++ "(tuple (") ts ++ "))"
    | .array _ t n => n.dumpTo (t.dumpTo (acc ++ "(array ") ++ " ") ++ ")"
    | .fn _ ps r => r.dumpTo (FnParam.dumpsTo (acc ++ "(fn (") ps ++ ") ") ++ ")"
    | .builtin _ a => a.dumpTo (acc ++ "(builtin " ++ a.builtin.name ++ " (") ++ "))"
    | .path _ h q n => headTo (acc ++ "(path ") h ++ ident q ++ " " ++ ident n ++ ")"
    | .call _ f xs => Expr.dumpsTo (f.dumpTo (acc ++ "(call ") ++ " (") xs ++ "))"

  /-- `sepTo TypeExpr.dumpTo`, which the recursion over `TypeExpr` needs as its own function. -/
  def TypeExpr.dumpsTo (acc : String) : List TypeExpr → String
    | [] => acc
    | [t] => t.dumpTo acc
    | t :: ts => TypeExpr.dumpsTo (t.dumpTo acc ++ " ") ts

  def FnParam.dumpTo (acc : String) : FnParam → String
    | .mk m t => t.dumpTo (acc ++ "(fnparam " ++ boolean m ++ " ") ++ ")"

  /-- `sepTo FnParam.dumpTo`, which the recursion over `FnParam` needs as its own function. -/
  def FnParam.dumpsTo (acc : String) : List FnParam → String
    | [] => acc
    | [p] => p.dumpTo acc
    | p :: ps => FnParam.dumpsTo (p.dumpTo acc ++ " ") ps

  def Arm.dumpTo (acc : String) : Arm → String
    | .mk [p] v => v.dumpTo (p.dumpTo (acc ++ "(arm ") ++ " ") ++ ")"
    | .mk ps v => v.dumpTo (listTo Pattern.dumpTo (acc ++ "(arm ") ps ++ " ") ++ ")"

  /-- `sepTo Arm.dumpTo`, which the recursion over `Arm` needs as its own function. -/
  def Arm.dumpsTo (acc : String) : List Arm → String
    | [] => acc
    | [a] => a.dumpTo acc
    | a :: as => Arm.dumpsTo (a.dumpTo acc ++ " ") as

  def RecordEntry.dumpTo (acc : String) : RecordEntry → String
    | .mk f v => v.dumpTo (acc ++ "(" ++ ident f ++ " ") ++ ")"

  /-- `sepTo RecordEntry.dumpTo`, which the recursion needs as its own function. -/
  def RecordEntry.dumpsTo (acc : String) : List RecordEntry → String
    | [] => acc
    | [a] => a.dumpTo acc
    | a :: as => RecordEntry.dumpsTo (a.dumpTo acc ++ " ") as
end

/-! The module of an `inst`: its name, or `(path <quals> <module>)`. -/
def Print.moduleTo (acc : String) (qs : List Ident) (m : Ident) : String :=
  if qs.isEmpty then acc ++ ident m
  else qs.foldl (fun acc q => acc ++ ident q ++ " ") (acc ++ "(path ") ++ ident m ++ ")"

/-! The form of a port, as the `Option` of its family key, or `(keyed <key>)`. -/
def Print.formTo (acc : String) : PortForm Expr → String
  | .scalar => acc ++ "none"
  | .indexed k => k.dumpTo (acc ++ "(some ") ++ ")"
  | .keyed k => k.dumpTo (acc ++ "(keyed ") ++ ")"

/-! The domain annotation of a declaration, as the `Option` of its name (slice 6b). -/
def Print.domainTo (acc : String) : Option Ident → String :=
  optionTo (fun acc i => acc ++ ident i) acc

/-! The domain map of an `inst`, as the `Option` of its list of entries (slice 6b). -/
def Print.mapTo (acc : String) : Option (List DomainBinding) → String :=
  optionTo (listTo fun acc b => acc ++ "(domainbinding " ++ ident b.formal ++ " " ++
    ident b.actual ++ ")") acc

mutual
  def Stmt.dumpTo (acc : String) : Stmt → String
    | .local _ m n ty v =>
      let acc := acc ++ "(local " ++ boolean m ++ " " ++ ident n ++ " "
      v.dumpTo (optionTo TypeExpr.dumpTo acc ty ++ " ") ++ ")"
    | .assign _ t v => v.dumpTo (t.dumpTo (acc ++ "(assign ") ++ " ") ++ ")"
    | .connect _ t v => v.dumpTo (t.dumpTo (acc ++ "(connect ") ++ " ") ++ ")"
    | .reg _ n ty dm i =>
      let acc := domainTo (ty.dumpTo (acc ++ "(reg " ++ ident n ++ " ") ++ " ") dm ++ " "
      optionTo Expr.dumpTo acc i ++ ")"
    | .wire _ n ty dm => domainTo (ty.dumpTo (acc ++ "(wire " ++ ident n ++ " ") ++ " ") dm ++ ")"
    | .mem _ n ty d dm =>
      domainTo (d.dumpTo (ty.dumpTo (acc ++ "(mem " ++ ident n ++ " ") ++ " ") ++ " ") dm ++ ")"
    | .input _ n k ty dm =>
      domainTo (ty.dumpTo (formTo (acc ++ "(input " ++ ident n ++ " ") k ++ " ") ++ " ") dm ++ ")"
    | .output _ n k ty dm =>
      domainTo (ty.dumpTo (formTo (acc ++ "(output " ++ ident n ++ " ") k ++ " ") ++ " ") dm ++ ")"
    | .inst _ n qs m xs map =>
      let acc := listTo Expr.dumpTo (moduleTo (acc ++ "(inst " ++ ident n ++ " ") qs m ++ " ") xs
      mapTo (acc ++ " ") map ++ ")"
    | .ret _ v => optionTo Expr.dumpTo (acc ++ "(ret ") v ++ ")"
    | .ctIf _ c y none => Stmt.dumpsTo (c.dumpTo (acc ++ "(ctif ") ++ " (") y ++ ") none)"
    | .ctIf _ c y (some n) =>
      let acc := Stmt.dumpsTo (c.dumpTo (acc ++ "(ctif ") ++ " (") y ++ ") (some ("
      Stmt.dumpsTo acc n ++ ")))"
    | .ctFor _ i lo hi b =>
      let acc := hi.dumpTo (lo.dumpTo (acc ++ "(ctfor " ++ ident i ++ " ") ++ " ") ++ " ("
      Stmt.dumpsTo acc b ++ "))"
    | .block _ b => Stmt.dumpsTo (acc ++ "(block (") b ++ "))"
    | .expr _ v => v.dumpTo (acc ++ "(expr ") ++ ")"
    | .alias _ n ty => ty.dumpTo (acc ++ "(alias " ++ ident n ++ " ") ++ ")"

  /-- `sepTo Stmt.dumpTo`, which the recursion over `Stmt` needs as its own function. -/
  def Stmt.dumpsTo (acc : String) : List Stmt → String
    | [] => acc
    | [s] => s.dumpTo acc
    | s :: ss => Stmt.dumpsTo (s.dumpTo acc ++ " ") ss
end

def ParamMode.name : ParamMode → String
  | .none => "none" | .comptime => "comptime" | .mut => "mut"

def Param.dumpTo (acc : String) (p : Param) : String :=
  p.ty.dumpTo (acc ++ "(param " ++ p.mode.name ++ " " ++ ident p.name ++ " ") ++ ")"

def BitRange.dumpTo (acc : String) (r : BitRange) : String :=
  optionTo Expr.dumpTo (r.hi.dumpTo (acc ++ "(bitrange ") ++ " ") r.lo ++ ")"

def StructField.dumpTo (acc : String) (f : StructField) : String :=
  let acc := acc ++ "(structfield " ++ ident f.name ++ " "
  let acc := match f.range with
    | none => acc
    | some r => r.dumpTo acc ++ " "
  f.ty.dumpTo acc ++ ")"

def Member.dumpTo (acc : String) : Member → String
  | .field f => f.dumpTo acc
  | .reserved _ r => r.dumpTo (acc ++ "(reserved ") ++ ")"

def Variant.dumpTo (acc : String) (v : Variant) : String :=
  let acc := listTo TypeExpr.dumpTo (acc ++ "(variant " ++ ident v.name ++ " ") v.payload
  v.tag.dumpTo (acc ++ " ") ++ ")"

def Attachment.dumpTo (acc : String) (a : Attachment) : String :=
  let acc := listTo Expr.dumpTo (moduleTo (acc ++ "(attachment ") a.contractQuals a.contract ++
    " ") a.contractArgs
  listTo Expr.dumpTo (moduleTo (acc ++ " ") a.proofQuals a.proof ++ " ") a.proofArgs ++ ")"

def Item.dumpTo (acc : String) : Item → String
  | .«import» _ d n => acc ++ "(import " ++ ident d ++ " " ++ ident n ++ ")"
  | .pub _ i => i.dumpTo (acc ++ "(pub ") ++ ")"
  | .const _ n ty v => v.dumpTo (ty.dumpTo (acc ++ "(const " ++ ident n ++ " ") ++ " ") ++ ")"
  | .fn _ c n ps r b =>
    let acc := listTo Param.dumpTo (acc ++ "(fn " ++ boolean c ++ " " ++ ident n ++ " ") ps
    Stmt.dumpsTo (r.dumpTo (acc ++ " ") ++ " (") b ++ "))"
  | .module _ n ps ds a b =>
    let acc := listTo Param.dumpTo (acc ++ "(module " ++ ident n ++ " ") ps ++ " "
    let acc := optionTo (listTo fun acc i => acc ++ ident i) acc ds
    let acc := optionTo Attachment.dumpTo (acc ++ " ") a
    Stmt.dumpsTo (acc ++ " (") b ++ "))"
  | .extern _ n ds _ k b =>
    let acc := optionTo (listTo fun acc i => acc ++ ident i) (acc ++ "(extern " ++ ident n ++ " ")
      ds
    Stmt.dumpsTo (acc ++ " " ++ quote k ++ " (") b ++ "))"
  | .struct _ n ps w ms =>
    let acc := listTo Param.dumpTo (acc ++ "(struct " ++ ident n ++ " ") ps ++ " "
    let acc := match w with
      | none => acc
      | some w => w.dumpTo acc ++ " "
    listTo Member.dumpTo acc ms ++ ")"
  | .alias _ n ty => ty.dumpTo (acc ++ "(alias " ++ ident n ++ " ") ++ ")"
  | .enum _ n ty vs =>
    listTo Variant.dumpTo (ty.dumpTo (acc ++ "(enum " ++ ident n ++ " ") ++ " ") vs ++ ")"

def Expr.dump (e : Expr) : String := e.dumpTo ""
def TypeExpr.dump (t : TypeExpr) : String := t.dumpTo ""
def Stmt.dump (s : Stmt) : String := s.dumpTo ""
def Item.dump (i : Item) : String := i.dumpTo ""

/-! The AST dump of a source file. -/
def Print.dump (items : List Item) : String :=
  items.foldl (fun acc i => i.dumpTo acc ++ "\n") ""

/-!
The source printer. Its text parses back to the same AST up to positions, if the parser can
give that AST. Thus each name is a valid identifier, each `index` has an argument, and each
module parameter and each struct parameter has `comptime`. The printer does not keep comments.

The binding power of an expression follows the levels of the grammar, from 0 for `if` to 12
for a postfix form or a primary. A form prints in parentheses where its context needs a
higher level. A `field` prints in parentheses also as the callee of a `call`.

A `tuple` of one element prints as `(a,)`, so that it differs from `a` in parentheses. A
`select` is a postfix form, and its selector prints in decimal. An array type `[T; N]` in an
expression is a primary. A receiver call `x.m(a)` is a postfix form. A bit range `x[hi:lo]` is a
postfix form too (F82). A `-` prints its operand in parentheses when the operand is a postfix
form that starts with a number literal (`UnOp.argLevel`, F84).

A function type in an expression is a unary operand, because its result type takes each postfix
after it. Thus it prints in parentheses as the base of a postfix form. A function type as the
base of a type family index prints in parentheses for the same reason.

A struct without parameters prints without parentheses. Each field of a struct prints on its own
line and ends with `,`. Each variant of an enum prints on its own line and ends with `,` too. A
variant without payload types prints without parentheses. A variant path `E::V` is a primary.

A `match` has the level of `if`. It prints on one line, and each arm ends with `,`. A variant
pattern without binders prints without parentheses. A binder `none` prints as `_`.

A builtin `@name(args)` is a primary. In a type, it prints as in an expression, and an index
after it needs no parentheses.

A record literal `P { f: e, g }` is a postfix form (F85). It prints on one line, with a space inside
each brace, and `P {}` without an entry. An entry whose value is the name of its field prints in the
short form `f`. The base `..b` prints last, after a `,` when an entry comes before it, and `b`
prints at the level 0, because the parser reads an expression after `..`. A bound of a
`comptime for` prints in parentheses when a record literal is on its spine (`Expr.bare`), because
the parser reads no record literal there outside brackets.

A path prints its parts with `::` between them. An import prints as `import dep as name;`, and a
`pub` item as `pub ` and its item.
-/

def BinOp.text : BinOp → String
  | .lor => "||" | .land => "&&" | .or => "|" | .xor => "^" | .and => "&"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
  | .concat => "##" | .shl => "<<" | .shr => ">>"
  | .add => "+" | .sub => "-" | .addw => "+%" | .subw => "-%"
  | .mul => "*" | .div => "/" | .rem => "%" | .mulw => "*%"

def BinOp.level : BinOp → Nat
  | .lor => 1 | .land => 2 | .or => 3 | .xor => 4 | .and => 5
  | .eq | .ne | .lt | .le | .gt | .ge => 6
  | .concat => 7
  | .shl | .shr => 8
  | .add | .sub | .addw | .subw => 9
  | .mul | .div | .rem | .mulw => 10

/-! A comparison is not associative, so neither of its operands can be a comparison. -/
def BinOp.associative (op : BinOp) : Bool := op.level != 6

def UnOp.text : UnOp → String
  | .not => "!" | .inv => "~" | .neg => "-"

def Expr.level : Expr → Nat
  | .cond .. | .«match» .. => 0
  | .binary _ op .. => op.level
  | .unary .. | .fnType .. => unaryLevel
  | _ => postfixLevel

/-!
True when the text of `e` at the postfix level starts with a number literal. Thus `e` is a
number, or a postfix form whose base starts with one. A `field` callee of a `call` prints in
parentheses, so such a call starts with `(`.
-/
def Expr.numLead : Expr → Bool
  | .num .. => true
  | .call _ f _ => !(f matches .field ..) && f.numLead
  | .index _ b _ | .field _ b _ | .select _ b _ _ | .method _ b _ _ | .range _ b _ _
  | .record _ b _ _ => b.numLead
  | _ => false

/-!
The context of the operand `a` of the unary operator `op`. A `-` before a postfix form that starts
with a number literal prints its operand in parentheses. Thus a `-` never stands directly before
a width call such as `1.u(8)`, which is `S001` (section 1, F84), and `-(1.u(8))` parses again.
A number alone keeps no parentheses.
-/
def UnOp.argLevel (op : UnOp) (a : Expr) : Nat :=
  if op == .neg && a.numLead && !(a matches .num ..) then postfixLevel + 1 else unaryLevel

def Pattern.binderText : Option Ident → String
  | none => "_"
  | some i => i.name

/-! The first part of a path of three parts with its `::`, or nothing. -/
def Print.headText : Option Ident → String
  | none => ""
  | some h => h.name ++ "::"

/-! The function of a receiver call as the source writes it after the dot. -/
def Callee.print : Callee → String
  | .name m => m.name
  | .path _ h t v => headText h ++ t.name ++ "::" ++ v.name

def Pattern.print : Pattern → String
  | .wild _ => "_"
  | .int _ neg v => (if neg then "-" else "") ++ toString v
  | .bool _ v => boolean v
  | .variant _ h t v bs =>
    let binders := if bs.isEmpty then "" else "(" ++ args (bs.map Pattern.binderText) ++ ")"
    headText h ++ t.name ++ "::" ++ v.name ++ binders

/-! The value `v` is the name `f`, so its entry prints in the short form (F85). -/
def Expr.short (f : String) : Expr → Bool
  | .name _ n => n == f
  | _ => false

/-!
A record literal on the spine of `e` (F85). The spine is `e`, and the operand of a unary or a
binary operator and the base of a postfix form on the spine. A part in parentheses counts too, so
the rule bounds the parts outside brackets.
-/
def Expr.bare : Expr → Bool
  | .record .. => true
  | .unary _ _ a => a.bare
  | .binary _ _ l r => l.bare || r.bare
  | .call _ b _ | .index _ b _ | .field _ b _ | .select _ b .. | .method _ b .. | .range _ b .. =>
    b.bare
  | _ => false

/-! The context of a bound of a `comptime for`: parentheses for a record literal on its spine. -/
def Expr.boundLevel (e : Expr) : Nat := if e.bare then postfixLevel + 1 else 0

/-! The text of the record literal with the head text `h` and the texts of its parts `xs`. -/
def Print.recordText (h : String) (xs : List String) : String :=
  h ++ (if xs.isEmpty then " {}" else " { " ++ args xs ++ " }")

/-! The text of the arms of a `match` from the text of each arm. -/
def Print.armsText (arms : List String) : String := String.join (arms.map (" " ++ · ++ ","))

mutual
  /-- The text of `e` in a context that needs at least the level `ctx`. -/
  def Expr.print (ctx : Nat) (e : Expr) : String :=
    let text := match e with
      | .num _ v => toString v
      | .bool _ v => boolean v
      | .str _ v => quote v
      | .name _ n => n
      | .unary _ op a => op.text ++ a.print (op.argLevel a)
      | .binary _ op l r =>
        let lhs := if op.associative then op.level else op.level + 1
        l.print lhs ++ " " ++ op.text ++ " " ++ r.print (op.level + 1)
      | .cond _ c y n =>
        "if (" ++ c.print 0 ++ ") { " ++ y.print 0 ++ " } else { " ++ n.print 0 ++ " }"
      | .call _ f xs =>
        -- The parser reads `a.f(x)` as a receiver call, so a field callee needs parentheses.
        let callee := if f matches .field .. then "(" ++ f.print 0 ++ ")" else f.print postfixLevel
        callee ++ "(" ++ args (xs.map (Expr.print 0)) ++ ")"
      | .index _ b xs => b.print postfixLevel ++ "[" ++ args (xs.map (Expr.print 0)) ++ "]"
      | .field _ b f => b.print postfixLevel ++ "." ++ f.name
      | .unit _ => "()"
      | .tuple _ xs => "(" ++ args (xs.map (Expr.print 0)) ++ tupleEnd xs.length
      | .array _ xs => "[" ++ args (xs.map (Expr.print 0)) ++ "]"
      | .select _ b _ i => b.print postfixLevel ++ "." ++ toString i
      | .arrayType _ t n => "[" ++ t.print ++ "; " ++ n.print 0 ++ "]"
      | .method _ r m xs =>
        r.print postfixLevel ++ "." ++ m.print ++ "(" ++ args (xs.map (Expr.print 0)) ++ ")"
      | .fnType _ ps r => fnText (ps.map FnParam.print) r.print
      | .path _ h t v => headText h ++ t.name ++ "::" ++ v.name
      | .«match» _ s arms =>
        "match (" ++ s.print 0 ++ ") {" ++ armsText (arms.map Arm.print) ++ " }"
      | .builtin _ a => "@" ++ a.builtin.name ++ "(" ++ args a.print ++ ")"
      | .range _ b h l => b.print postfixLevel ++ "[" ++ h.print 0 ++ ":" ++ l.print 0 ++ "]"
      | .record _ h fs b =>
        let base := match b with
          | none => []
          | some b => [".." ++ b.print 0]
        recordText (h.print postfixLevel) (fs.map RecordEntry.print ++ base)
      | .compr _ i lo hi b =>
        "[comptime for " ++ i.name ++ " in " ++ lo.print lo.boundLevel ++ ".."
          ++ hi.print hi.boundLevel ++ " { " ++ b.print 0 ++ " }]"
    if e.level < ctx then "(" ++ text ++ ")" else text

  def TypeExpr.print : TypeExpr → String
    | .name _ n => n
    | .index _ b xs =>
      let base := if b matches .fn .. then "(" ++ b.print ++ ")" else b.print
      base ++ "[" ++ args (xs.map (Expr.print 0)) ++ "]"
    | .unit _ => "()"
    | .tuple _ ts => "(" ++ args (ts.map TypeExpr.print) ++ tupleEnd ts.length
    | .array _ t n => "[" ++ t.print ++ "; " ++ n.print 0 ++ "]"
    | .fn _ ps r => fnText (ps.map FnParam.print) r.print
    | .builtin _ a => "@" ++ a.builtin.name ++ "(" ++ args a.print ++ ")"
    | .path _ h q n => headText h ++ q.name ++ "::" ++ n.name
    | .call _ f xs =>
      let callee := if f matches .fn .. then "(" ++ f.print ++ ")" else f.print
      callee ++ "(" ++ args (xs.map (Expr.print 0)) ++ ")"

  /-- The text of each operand of a builtin, in source order. -/
  def BuiltinArgs.print : BuiltinArgs → List String
    | .typeOf x | .typeInfo x | .struct x | .ports x => [x.print 0]
    | .field b k => [b.print 0, k.print 0]

  def FnParam.print : FnParam → String
    | .mk m t => (if m then "mut " else "") ++ t.print

  def Arm.print : Arm → String
    | .mk ps v => " | ".intercalate (ps.map Pattern.print) ++ " => " ++ v.print 0

  def RecordEntry.print : RecordEntry → String
    | .mk f v => if v.short f.name then f.name else f.name ++ ": " ++ v.print 0
end

/-!
The text of a port after its name, with the type text `ty`: the family key in `[ ]`, the type,
and the `as` key.
-/
def Print.portText (k : PortForm Expr) (ty : String) : String :=
  match k with
  | .scalar => ": " ++ ty
  | .indexed e => "[" ++ e.print 0 ++ "]: " ++ ty
  | .keyed e => ": " ++ ty ++ " as " ++ e.print 0

/-! The text ` in d` of the domain annotation `d`, or no text (slice 6b). -/
def Print.domainText : Option Ident → String
  | some d => " in " ++ d.name
  | none => ""

/-! The expression is the name `_`. -/
def Expr.isWild : Expr → Bool
  | .name _ n => n == "_"
  | _ => false

/-!
The text of the reset value of a `reg` after its `=`. A register without a reset value prints `_`
(section 5.6). The name `_` prints as `(_)`, because `= _;` parses back as no value.
-/
def Print.resetText : Option Expr → String
  | none => "_"
  | some v => if v.isWild then "(_)" else v.print 0

/-! The text ` with { c = p, ... }` of a domain map, ` with {}` without entries, or no text. -/
def Print.mapText : Option (List DomainBinding) → String
  | none => ""
  | some [] => " with {}"
  | some bs => " with { " ++ args (bs.map fun b => b.formal.name ++ " = " ++ b.actual.name) ++ " }"

/-! The text of a port after its name, with its domain annotation `dm` before an `as` key. -/
def Print.portWith (k : PortForm Expr) (ty : String) (dm : Option Ident) : String :=
  portText k (ty ++ domainText dm)

mutual
  /-- The lines of a statement at the nesting depth `d`. Each line ends with LF. -/
  def Stmt.print (d : Nat) : Stmt → String
    | .local _ m n ty v =>
      let mut_ := if m then "mut " else ""
      let ty := (ty.map fun t => ": " ++ t.print).getD ""
      indent d ++ "let " ++ mut_ ++ n.name ++ ty ++ " = " ++ v.print 0 ++ ";\n"
    | .assign _ t v => indent d ++ t.print 0 ++ " = " ++ v.print 0 ++ ";\n"
    | .connect _ t v => indent d ++ t.print 0 ++ " := " ++ v.print 0 ++ ";\n"
    | .reg _ n ty dm i => indent d ++ "reg " ++ n.name ++ ": " ++ ty.print ++ domainText dm
      ++ " = " ++ resetText i ++ ";\n"
    | .wire _ n ty dm => indent d ++ "wire " ++ n.name ++ ": " ++ ty.print ++ domainText dm
      ++ ";\n"
    | .mem _ n ty e dm => indent d ++ "mem " ++ n.name ++ ": [" ++ ty.print ++ "; " ++ e.print 0
      ++ "]" ++ domainText dm ++ ";\n"
    | .input _ n k ty dm => indent d ++ "input " ++ n.name ++ portWith k ty.print dm ++ ";\n"
    | .output _ n k ty dm => indent d ++ "output " ++ n.name ++ portWith k ty.print dm ++ ";\n"
    | .inst _ n qs m xs map => indent d ++ "instance " ++ n.name ++ " = "
      ++ String.join (qs.map (·.name ++ "::")) ++ m.name ++ "("
      ++ args (xs.map (Expr.print 0)) ++ ")" ++ mapText map ++ ";\n"
    | .ret _ none => indent d ++ "return;\n"
    | .ret _ (some v) => indent d ++ "return " ++ v.print 0 ++ ";\n"
    | .ctIf _ c y none => indent d ++ "comptime if (" ++ c.print 0 ++ ") " ++ Stmt.body d y
      ++ "\n"
    | .ctIf _ c y (some n) => indent d ++ "comptime if (" ++ c.print 0 ++ ") "
      ++ Stmt.body d y ++ " else " ++ Stmt.body d n ++ "\n"
    | .ctFor _ i lo hi b => indent d ++ "comptime for " ++ i.name ++ " in "
      ++ lo.print lo.boundLevel ++ " .. " ++ hi.print hi.boundLevel ++ " " ++ Stmt.body d b
      ++ "\n"
    | .block _ b => indent d ++ Stmt.body d b ++ "\n"
    | .expr _ v => indent d ++ v.print 0 ++ ";\n"
    | .alias _ n ty => indent d ++ "type " ++ n.name ++ " = " ++ ty.print ++ ";\n"

  /-- A block at depth `d`: its statements one level deeper, and the `}` at depth `d`. -/
  def Stmt.body (d : Nat) : List Stmt → String
    | [] => "{}"
    | b => "{\n" ++ Stmt.lines (d + 1) b ++ indent d ++ "}"

  def Stmt.lines (d : Nat) : List Stmt → String
    | [] => ""
    | s :: ss => s.print d ++ Stmt.lines d ss
end

/-! The mark of a parameter mode, with its space. -/
def ParamMode.mark : ParamMode → String
  | .none => "" | .comptime => "comptime " | .mut => "mut "

def Param.print (p : Param) : String := p.mode.mark ++ p.name.name ++ ": " ++ p.ty.print

/-! The text of a bit range of a layout record: `[hi:lo]`, or `[i]` for one bit. -/
def BitRange.print (r : BitRange) : String :=
  "[" ++ r.hi.print 0 ++ ((r.lo.map fun l => ":" ++ l.print 0).getD "") ++ "]"

def StructField.print (f : StructField) : String :=
  f.name.name ++ ((f.range.map BitRange.print).getD "") ++ ": " ++ f.ty.print

def Member.print : Member → String
  | .field f => f.print
  | .reserved _ r => "_" ++ r.print

def Variant.print (v : Variant) : String :=
  let payload :=
    if v.payload.isEmpty then "" else "(" ++ args (v.payload.map TypeExpr.print) ++ ")"
  v.name.name ++ payload ++ " = " ++ v.tag.print 0

/-! A path of an attachment: each part before the last with its `::`, then the last part. -/
def Print.pathText (qs : List Ident) (m : Ident) : String :=
  String.join (qs.map (·.name ++ "::")) ++ m.name

/-! An attachment after the `domains` clause, with its space before `conforms`. -/
def Attachment.print (a : Attachment) : String :=
  " conforms " ++ pathText a.contractQuals a.contract ++ "(" ++
    args (a.contractArgs.map (Expr.print 0)) ++ ") using " ++ pathText a.proofQuals a.proof ++
    "(" ++ args (a.proofArgs.map (Expr.print 0)) ++ ")"

def Item.print : Item → String
  | .«import» _ d n => "import " ++ d.name ++ " as " ++ n.name ++ ";\n"
  | .pub _ i => "pub " ++ i.print
  | .const _ n ty v => "const " ++ n.name ++ ": " ++ ty.print ++ " = " ++ v.print 0 ++ ";\n"
  | .fn _ c n ps r b => (if c then "comptime " else "") ++ "fn " ++ n.name ++ "("
    ++ args (ps.map Param.print) ++ ") -> " ++ r.print ++ " " ++ Stmt.body 0 b ++ "\n"
  | .module _ n ps ds a b =>
    let domains := match ds with
      | none => ""
      | some ds => " domains(" ++ args (ds.map (·.name)) ++ ")"
    "module " ++ n.name ++ "(" ++ args (ps.map Param.print) ++ ")" ++ domains
      ++ (a.map Attachment.print).getD "" ++ " " ++ Stmt.body 0 b ++ "\n"
  | .extern _ n ds _ k b =>
    let domains := match ds with
      | none => ""
      | some ds => " domains(" ++ args (ds.map (·.name)) ++ ")"
    "extern module " ++ n.name ++ "()" ++ domains ++ " = " ++ quote k ++ " " ++ Stmt.body 0 b
      ++ "\n"
  | .struct _ n ps w ms =>
    let params := if ps.isEmpty then "" else "(" ++ args (ps.map Param.print) ++ ")"
    let word := (w.map fun w => ": " ++ w.print).getD ""
    let fields := if ms.isEmpty then "{}"
      else "{\n" ++ String.join (ms.map fun m => indent 1 ++ m.print ++ ",\n") ++ "}"
    "struct " ++ n.name ++ params ++ word ++ " " ++ fields ++ "\n"
  | .alias _ n ty => "type " ++ n.name ++ " = " ++ ty.print ++ ";\n"
  | .enum _ n ty vs =>
    let variants := if vs.isEmpty then "{}"
      else "{\n" ++ String.join (vs.map fun v => indent 1 ++ v.print ++ ",\n") ++ "}"
    "enum " ++ n.name ++ ": " ++ ty.print ++ " " ++ variants ++ "\n"

/-! The source text of a file. A blank line separates two items. -/
def Print.print (items : List Item) : String :=
  "\n".intercalate (items.map Item.print)

end Silicon.Source
