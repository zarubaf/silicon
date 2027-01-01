-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Parse
import Silicon.Source.Print

/-!
These tests fix the bytes of the AST dump, which the Rust front end must copy, and the
parentheses of the source printer.
-/

namespace Silicon.Source.Test.Print

open Silicon.Source

/-! The dump and the printer ignore positions, so one position serves each node. -/
def p : Pos := Pos.root 1 1
def nm (s : String) : Ident := ⟨p, s⟩
/-! The bare function name `s` of a receiver call. -/
def fn (s : String) : Callee := .name (nm s)
def n (v : Nat) : Expr := .num p v
def v (s : String) : Expr := .name p s
def t (s : String) : TypeExpr := .name p s
def bin (op : BinOp) (l r : Expr) : Expr := .binary p op l r
def u8 : TypeExpr := .index p (t "UInt") [n 8]

def exprDump (e : Expr) : String := e.dump
def stmtDump (s : Stmt) : String := s.dump
def exprText (e : Expr) : String := e.print 0

/-! Each expression kind. -/
#guard exprDump (n 42) == "(num 42)"
#guard exprDump (.bool p true) == "(bool true)"
#guard exprDump (.bool p false) == "(bool false)"
#guard exprDump (.str p "hi") == "(str \"hi\")"
#guard exprDump (v "x") == "(name \"x\")"
#guard exprDump (.unary p .neg (v "x")) == "(unary neg (name \"x\"))"
#guard exprDump (bin .addw (v "a") (n 1)) == "(binary addw (name \"a\") (num 1))"
#guard exprDump (.cond p (v "c") (n 1) (n 0)) == "(cond (name \"c\") (num 1) (num 0))"
#guard exprDump (.call p (v "f") []) == "(call (name \"f\") ())"
#guard exprDump (.call p (v "f") [n 1, n 2]) == "(call (name \"f\") ((num 1) (num 2)))"
#guard exprDump (.index p (v "UInt") [n 8]) == "(index (name \"UInt\") ((num 8)))"
#guard exprDump (.field p (v "x") (nm "0")) == "(field (name \"x\") \"0\")"
#guard exprDump (.path p none (nm "Op") (nm "Add")) == "(path \"Op\" \"Add\")"
#guard exprDump (.call p (.path p none (nm "Op") (nm "Load")) [n 1]) ==
  "(call (path \"Op\" \"Load\") ((num 1)))"
#guard exprText (.call p (.path p none (nm "Op") (nm "Load")) [n 1]) == "Op::Load(1)"
#guard exprText (.unary p .neg (.field p (.path p none (nm "E") (nm "V")) (nm "x"))) == "-E::V.x"

/-!
A `match` (slice 3) prints its scrutinee and its arms, and each arm its pattern and its value. A
binder `_` is `none`. Each arm ends with `,`, and a variant pattern without binders has no
parentheses.
-/
def arm (pat : Pattern) (e : Expr) : Arm := .mk [pat] e
def mat : Expr := .match p (v "x") [arm (.int p false 0) (n 1), arm (.int p true 3) (n 2),
  arm (.bool p true) (n 3), arm (.variant p none (nm "E") (nm "A") []) (n 4),
  arm (.variant p none (nm "E") (nm "B") [some (nm "a"), none]) (v "a"), arm (.wild p) (n 5)]
#guard exprDump mat == "(match (name \"x\") ((arm (int false 0) (num 1)) " ++
  "(arm (int true 3) (num 2)) (arm (bool true) (num 3)) (arm (variant \"E\" \"A\" ()) (num 4)) " ++
  "(arm (variant \"E\" \"B\" ((some \"a\") none)) (name \"a\")) (arm (wild) (num 5))))"
#guard exprText mat ==
  "match (x) { 0 => 1, -3 => 2, true => 3, E::A => 4, E::B(a, _) => a, _ => 5, }"
#guard exprDump (.match p (v "x") [.mk [.int p false 0, .int p true 3] (n 1)]) ==
  "(match (name \"x\") ((arm ((int false 0) (int true 3)) (num 1))))"
#guard exprText (.match p (v "x") [.mk [.int p false 0, .int p true 3, .wild p] (n 1)]) ==
  "match (x) { 0 | -3 | _ => 1, }"
#guard exprDump (.match p (v "x") []) == "(match (name \"x\") ())"
#guard exprText (.match p (v "x") []) == "match (x) { }"
#guard exprText (bin .add (.match p (v "x") []) (n 1)) == "(match (x) { }) + 1"


/-! Each container form of slice 2. A `select` prints its selector in decimal. -/
#guard exprDump (.unit p) == "(unit)"
#guard exprDump (.tuple p [n 1]) == "(tuple ((num 1)))"
#guard exprDump (.tuple p [n 1, v "x"]) == "(tuple ((num 1) (name \"x\")))"
#guard exprDump (.array p []) == "(array ())"
#guard exprDump (.array p [n 1, n 2]) == "(array ((num 1) (num 2)))"
#guard exprDump (.select p (v "t") p 16) == "(select (name \"t\") 16)"

/-! A receiver call prints its receiver, its name, and its arguments. -/
#guard exprDump (.method p (v "xs") (fn "push") [n 1]) ==
  "(method (name \"xs\") \"push\" ((num 1)))"
#guard exprDump (.method p (.method p (v "x") (fn "f") []) (fn "g") [n 1, v "y"]) ==
  "(method (method (name \"x\") \"f\" ()) \"g\" ((num 1) (name \"y\")))"

/-! A receiver call with a path prints the path as the node `path` (ADR 0046). -/
#guard exprDump (.method p (v "insn") (.path p none (nm "b") (nm "bits")) [n 7, n 5]) ==
  "(method (name \"insn\") (path \"b\" \"bits\") ((num 7) (num 5)))"
#guard exprDump (.method p (v "x") (.path p (some (nm "std")) (nm "prelude") (nm "resize")) []) ==
  "(method (name \"x\") (path \"std\" \"prelude\" \"resize\") ())"
#guard exprText (.method p (v "insn") (.path p none (nm "b") (nm "bits")) [n 7, n 5]) ==
  "insn.b::bits(7, 5)"
#guard exprText (.method p (.method p (v "x") (.path p (some (nm "a")) (nm "E") (nm "f")) [])
  (.path p none (nm "b") (nm "g")) []) == "x.a::E::f().b::g()"

/-! Each type kind. -/
#guard u8.dump == "(index (name \"UInt\") ((num 8)))"
#guard (t "Bool").dump == "(name \"Bool\")"
#guard (TypeExpr.unit p).dump == "(unit)"
#guard (TypeExpr.tuple p [u8]).dump == "(tuple ((index (name \"UInt\") ((num 8)))))"
#guard (TypeExpr.tuple p [t "Bool", .unit p]).dump == "(tuple ((name \"Bool\") (unit)))"
#guard (TypeExpr.array p (t "Bool") (v "N")).dump == "(array (name \"Bool\") (name \"N\"))"
#guard (TypeExpr.array p (.array p u8 (n 2)) (n 3)).dump ==
  "(array (array (index (name \"UInt\") ((num 8))) (num 2)) (num 3))"

/-! The escapes of the grammar, and a non-ASCII character as itself. -/
#guard exprDump (.str p "a\"b\\c\nd\re\tf") == "(str \"a\\\"b\\\\c\\nd\\re\\tf\")"
#guard exprDump (.str p "µ") == "(str \"µ\")"

/-! Each statement kind, with both forms of each `Option`. -/
#guard stmtDump (.local p true (nm "x") (some u8) (n 1)) ==
  "(local true \"x\" (some (index (name \"UInt\") ((num 8)))) (num 1))"
#guard stmtDump (.local p false (nm "x") none (n 1)) == "(local false \"x\" none (num 1))"
#guard stmtDump (.assign p (v "x") (n 1)) == "(assign (name \"x\") (num 1))"
#guard stmtDump (.connect p (v "o") (v "x")) == "(connect (name \"o\") (name \"x\"))"
#guard stmtDump (.reg p (nm "r") (t "Bool") none (some (.bool p false))) ==
  "(reg \"r\" (name \"Bool\") none (some (bool false)))"
#guard stmtDump (.reg p (nm "r") (t "Bool") none none) == "(reg \"r\" (name \"Bool\") none none)"
#guard stmtDump (.wire p (nm "w") (t "Bool") none) == "(wire \"w\" (name \"Bool\") none)"
#guard stmtDump (.mem p (nm "m") u8 (n 4) none) ==
  "(mem \"m\" (index (name \"UInt\") ((num 8))) (num 4) none)"
#guard stmtDump (.input p (nm "i") .scalar (t "Bool") none) ==
  "(input \"i\" none (name \"Bool\") none)"
#guard stmtDump (.output p (nm "o") .scalar (t "Bool") none) ==
  "(output \"o\" none (name \"Bool\") none)"
#guard stmtDump (.inst p (nm "u") [] (nm "M") [n 8] none) == "(inst \"u\" \"M\" ((num 8)) none)"
#guard stmtDump (.inst p (nm "u") [] (nm "M") [] (some [])) == "(inst \"u\" \"M\" () (some ()))"
#guard stmtDump (.inst p (nm "u") [] (nm "M") [] (some [⟨nm "c", nm "d"⟩, ⟨nm "e", nm "f"⟩])) ==
  "(inst \"u\" \"M\" () (some ((domainbinding \"c\" \"d\") (domainbinding \"e\" \"f\"))))"
#guard stmtDump (.ret p none) == "(ret none)"
#guard stmtDump (.ret p (some (n 1))) == "(ret (some (num 1)))"
#guard stmtDump (.ctIf p (v "c") [] none) == "(ctif (name \"c\") () none)"
#guard stmtDump (.ctIf p (v "c") [.ret p none] (some [])) ==
  "(ctif (name \"c\") ((ret none)) (some ()))"
#guard stmtDump (.ctFor p (nm "i") (n 0) (n 4) []) == "(ctfor \"i\" (num 0) (num 4) ())"
#guard stmtDump (.block p [.ret p none, .ret p none]) == "(block ((ret none) (ret none)))"
#guard stmtDump (.expr p (v "x")) == "(expr (name \"x\"))"
#guard stmtDump (.alias p (nm "B") (t "Bool")) == "(alias \"B\" (name \"Bool\"))"

/-! An array type in an expression holds a type expression and an expression. -/
#guard exprDump (.arrayType p u8 (n 4)) ==
  "(arraytype (index (name \"UInt\") ((num 8))) (num 4))"
#guard exprDump (.arrayType p (.array p (t "Bool") (n 2)) (v "N")) ==
  "(arraytype (array (name \"Bool\") (num 2)) (name \"N\"))"
#guard exprDump (.call p (.arrayType p (t "Bool") (n 2)) []) ==
  "(call (arraytype (name \"Bool\") (num 2)) ())"

/-!
A function type holds its parameter types with their `mut` marks, and its result type. In an
expression, it is a `fntype`.
-/
def fnU8 : TypeExpr := .fn p [.mk false u8, .mk true (t "Bool")] (.unit p)

#guard fnU8.dump ==
  "(fn ((fnparam false (index (name \"UInt\") ((num 8)))) " ++
  "(fnparam true (name \"Bool\"))) (unit))"
#guard (TypeExpr.fn p [] (t "Bool")).dump == "(fn () (name \"Bool\"))"
#guard (TypeExpr.call p (t "f") []).dump == "(call (name \"f\") ())"
#guard (TypeExpr.call p (.fn p [] u8) [n 8, v "x"]).dump ==
  "(call (fn () (index (name \"UInt\") ((num 8)))) ((num 8) (name \"x\")))"
#guard (TypeExpr.fn p [.mk false (.fn p [] u8)] (.fn p [] (t "Bool"))).dump ==
  "(fn ((fnparam false (fn () (index (name \"UInt\") ((num 8)))))) (fn () (name \"Bool\")))"
#guard (TypeExpr.index p (.fn p [] (t "UInt")) [n 8]).dump ==
  "(index (fn () (name \"UInt\")) ((num 8)))"
#guard exprDump (.fnType p [.mk true u8] (t "Bool")) ==
  "(fntype ((fnparam true (index (name \"UInt\") ((num 8))))) (name \"Bool\"))"
#guard exprDump (.index p (v "List") [.fnType p [] (t "Bool")]) ==
  "(index (name \"List\") ((fntype () (name \"Bool\"))))"
#guard stmtDump (.alias p (nm "F") (.fn p [] (t "Bool"))) ==
  "(alias \"F\" (fn () (name \"Bool\")))"

/-! Each item kind and the parameter structure. -/
def counter : Item :=
  .module p (nm "Counter") [⟨p, .comptime, nm "W", t "Nat"⟩] (some [nm "clk"]) none
    [.output p (nm "q") .scalar (.index p (t "UInt") [v "W"]) none]

def inc : Item :=
  .fn p false (nm "inc") [⟨p, .none, nm "x", u8⟩] u8 [.ret p (some (bin .addw (v "x") (n 1)))]

#guard (Item.const p (nm "N") (t "Nat") (n 3)).dump == "(const \"N\" (name \"Nat\") (num 3))"
#guard inc.dump ==
  "(fn false \"inc\" ((param none \"x\" (index (name \"UInt\") ((num 8))))) " ++
  "(index (name \"UInt\") ((num 8))) ((ret (some (binary addw (name \"x\") (num 1))))))"
#guard (Item.fn p false (nm "push") [⟨p, .mut, nm "xs", t "L"⟩, ⟨p, .none, nm "x", t "T"⟩]
    (.unit p) []).dump ==
  "(fn false \"push\" ((param mut \"xs\" (name \"L\")) (param none \"x\" (name \"T\"))) " ++
  "(unit) ())"
#guard counter.dump ==
  "(module \"Counter\" ((param comptime \"W\" (name \"Nat\"))) (some (\"clk\")) none " ++
  "((output \"q\" none (index (name \"UInt\") ((name \"W\"))) none)))"

/-! A struct with parameters and fields, a struct without either, and a type alias. -/
def packet : Item :=
  .struct p (nm "P") [⟨p, .comptime, nm "W", t "Nat"⟩] none
    [.field ⟨nm "a", none, .index p (t "UInt") [v "W"]⟩, .field ⟨nm "b", none, t "Bool"⟩]

def empty : Item := .struct p (nm "E") [] none []

def bits : Item := .alias p (nm "B") (.array p (t "Bool") (n 4))

#guard packet.dump ==
  "(struct \"P\" ((param comptime \"W\" (name \"Nat\"))) " ++
  "((structfield \"a\" (index (name \"UInt\") ((name \"W\")))) " ++
  "(structfield \"b\" (name \"Bool\"))))"
#guard empty.dump == "(struct \"E\" () ())"

/-!
A layout record (ADR 0057): a word type, a field with a range, reserved bits, and a field of one
bit. The parser makes no such AST yet, but the dump and the printer write each form.
-/
def layout : Item :=
  .struct p (nm "S") [] (some (.index p (t "UInt") [n 8]))
    [.field ⟨nm "a", some ⟨n 7, some (n 4)⟩, .index p (t "UInt") [n 4]⟩,
     .reserved p ⟨n 3, some (n 1)⟩, .field ⟨nm "b", some ⟨n 0, none⟩, t "Bool"⟩]

#guard layout.dump ==
  "(struct \"S\" () (index (name \"UInt\") ((num 8))) " ++
  "((structfield \"a\" (bitrange (num 7) (some (num 4))) (index (name \"UInt\") ((num 4)))) " ++
  "(reserved (bitrange (num 3) (some (num 1)))) " ++
  "(structfield \"b\" (bitrange (num 0) none) (name \"Bool\"))))"
#guard layout.print ==
  "struct S: UInt[8] {\n    a[7:4]: UInt[4],\n    _[3:1],\n    b[0]: Bool,\n}\n"
#guard bits.dump == "(alias \"B\" (array (name \"Bool\") (num 4)))"

/-! An enum with variants with and without payload types, and an enum without variants. -/
def op : Item :=
  .enum p (nm "Op") (.index p (t "UInt") [n 2])
    [⟨nm "Add", [], n 0⟩, ⟨nm "Load", [u8], n 1⟩, ⟨nm "Pair", [t "Bool", u8], n 2⟩]

def none_ : Item := .enum p (nm "E") (.index p (t "UInt") [n 1]) []

#guard op.dump ==
  "(enum \"Op\" (index (name \"UInt\") ((num 2))) ((variant \"Add\" () (num 0)) " ++
  "(variant \"Load\" ((index (name \"UInt\") ((num 8)))) (num 1)) " ++
  "(variant \"Pair\" ((name \"Bool\") (index (name \"UInt\") ((num 8)))) (num 2))))"
#guard none_.dump == "(enum \"E\" (index (name \"UInt\") ((num 1))) ())"

/-! One line for each item, each line ends with LF, and no items give an empty dump. -/
#guard Print.dump [] == ""
#guard Print.dump [.const p (nm "N") (t "Nat") (n 3)] == "(const \"N\" (name \"Nat\") (num 3))\n"
#guard (Print.dump [inc, counter]).splitOn "\n" == [inc.dump, counter.dump, ""]

/-!
A deep chain and a long block dump correctly. This test guards the linear dump against a
regression at these sizes. A quadratic dump also passes it at these sizes.
-/
def chain : Expr := (List.range 4096).foldl (fun e _ => bin .add e (n 1)) (n 0)

def long : Item := .fn p false (nm "f") [] (t "Unit") (List.replicate 100000 (.expr p (n 0)))

#guard chain.dump.length == "(num 0)".length + 4096 * "(binary add  (num 1))".length
#guard (Print.dump [long]).length ==
  "(fn false \"f\" () (name \"Unit\") ())\n".length + 100000 * "(expr (num 0)) ".length - 1

/-! The printer adds parentheses only where the precedence needs them. -/
#guard exprText (bin .add (v "a") (bin .mul (v "b") (v "c"))) == "a + b * c"
#guard exprText (bin .mul (bin .add (v "a") (v "b")) (v "c")) == "(a + b) * c"
#guard exprText (bin .sub (bin .sub (v "a") (v "b")) (v "c")) == "a - b - c"
#guard exprText (bin .sub (v "a") (bin .sub (v "b") (v "c"))) == "a - (b - c)"
#guard exprText (bin .lor (bin .land (v "a") (v "b")) (v "c")) == "a && b || c"
#guard exprText (bin .land (v "a") (bin .lor (v "b") (v "c"))) == "a && (b || c)"
#guard exprText (bin .lt (bin .lt (v "a") (v "b")) (v "c")) == "(a < b) < c"
#guard exprText (bin .eq (v "a") (bin .shl (v "b") (n 1))) == "a == b << 1"
#guard exprText (bin .and (bin .eq (v "a") (v "b")) (v "c")) == "a == b & c"
#guard exprText (bin .eq (bin .and (v "a") (v "b")) (v "c")) == "(a & b) == c"
#guard exprText (.unary p .neg (.unary p .neg (v "x"))) == "--x"
#guard exprText (.unary p .not (bin .or (v "a") (v "b"))) == "!(a | b)"
#guard exprText (bin .sub (v "a") (.unary p .neg (v "b"))) == "a - -b"
#guard exprText (.field p (.unary p .inv (v "x")) (nm "0")) == "(~x).0"
#guard exprText (.call p (.field p (v "a") (nm "f")) [n 1, bin .add (n 2) (n 3)]) ==
  "(a.f)(1, 2 + 3)"
#guard exprText (.index p (bin .add (v "a") (v "b")) [n 0]) == "(a + b)[0]"
#guard exprText (bin .addw (v "a") (.cond p (v "c") (v "x") (v "y"))) ==
  "a +% (if (c) { x } else { y })"
#guard exprText (.cond p (.cond p (v "c") (v "d") (v "e")) (v "x") (bin .add (v "y") (n 1))) ==
  "if (if (c) { d } else { e }) { x } else { y + 1 }"
#guard exprText (.str p "a\"b") == "\"a\\\"b\""

/-!
A tuple of one element ends with `,)`. A container is a primary, and its elements print at
level 0. A `select` is a postfix form.
-/
#guard exprText (.unit p) == "()"
#guard exprText (.tuple p [v "a"]) == "(a,)"
#guard exprText (.tuple p [bin .add (v "a") (n 1), .unit p]) == "(a + 1, ())"
#guard exprText (.tuple p [.tuple p [v "a"]]) == "((a,),)"
#guard exprText (.array p []) == "[]"
#guard exprText (.array p [.cond p (v "c") (n 1) (n 0), n 2]) ==
  "[if (c) { 1 } else { 0 }, 2]"
#guard exprText (.select p (v "t") p 0) == "t.0"
#guard exprText (.select p (.select p (v "t") p 1) p 2) == "t.1.2"
#guard exprText (.select p (.tuple p [n 1, n 2]) p 1) == "(1, 2).1"
#guard exprText (.select p (bin .add (v "a") (v "b")) p 0) == "(a + b).0"
#guard exprText (.select p (.unary p .neg (v "t")) p 0) == "(-t).0"
#guard exprText (.unary p .neg (.select p (v "t") p 0)) == "-t.0"
#guard exprText (.index p (.select p (.array p [n 1]) p 0) [n 0]) == "[1].0[0]"
#guard exprText (.field p (.select p (v "t") p 0) (nm "f")) == "t.0.f"

/-!
A receiver call is a postfix form. Its receiver prints at the postfix level, and its arguments
at level 0.
-/
#guard exprText (.method p (v "xs") (fn "push") [bin .add (v "a") (n 1)]) == "xs.push(a + 1)"
#guard exprText (.method p (v "x") (fn "f") []) == "x.f()"
#guard exprText (.method p (bin .add (v "a") (v "b")) (fn "f") [n 1, n 2]) == "(a + b).f(1, 2)"
#guard exprText (.method p (.method p (v "x") (fn "f") []) (fn "g") []) == "x.f().g()"
#guard exprText (.method p (.select p (v "t") p 0) (fn "f") []) == "t.0.f()"
#guard exprText (.unary p .neg (.method p (v "x") (fn "f") [])) == "-x.f()"
#guard exprText (.index p (.method p (v "x") (fn "f") []) [n 0]) == "x.f()[0]"

/-! A type prints `()`, a tuple type, and `[T; N]` with `N` at level 0. -/
#guard (TypeExpr.unit p).print == "()"
#guard (TypeExpr.tuple p [u8]).print == "(UInt[8],)"
#guard (TypeExpr.tuple p [t "Bool", .unit p]).print == "(Bool, ())"
#guard (TypeExpr.array p (.array p u8 (n 2)) (bin .add (v "N") (n 1))).print ==
  "[[UInt[8]; 2]; N + 1]"

/-! An array type in an expression is a primary, and its length prints at level 0. -/
#guard exprText (.arrayType p u8 (bin .add (v "N") (n 1))) == "[UInt[8]; N + 1]"
#guard exprText (.call p (.arrayType p (.array p (t "Bool") (n 2)) (n 3)) []) ==
  "[[Bool; 2]; 3]()"
#guard exprText (.unary p .neg (.arrayType p (t "Bool") (n 2))) == "-[Bool; 2]"
#guard exprText (.array p [.arrayType p (t "Bool") (n 2)]) == "[[Bool; 2]]"

/-!
A function type prints `mut` before a marked parameter type. Its result type takes each postfix
after it. Thus a function type as the base of an index prints in parentheses. This applies in a
type and in an expression. The arrow binds to the right.
-/
#guard fnU8.print == "fn (UInt[8], mut Bool) -> ()"
#guard (TypeExpr.fn p [] u8).print == "fn () -> UInt[8]"
#guard (TypeExpr.fn p [] (.fn p [.mk true u8] (t "Bool"))).print ==
  "fn () -> fn (mut UInt[8]) -> Bool"
#guard (TypeExpr.fn p [.mk false (.fn p [] u8)] (t "Bool")).print ==
  "fn (fn () -> UInt[8]) -> Bool"
#guard (TypeExpr.index p (.fn p [] (t "UInt")) [n 8]).print == "(fn () -> UInt)[8]"
#guard (TypeExpr.call p (t "f") []).print == "f()"
#guard (TypeExpr.call p (.index p (.call p (t "f") [n 1]) [n 2]) [v "x", n 3]).print ==
  "f(1)[2](x, 3)"
#guard (TypeExpr.call p (.fn p [] (t "UInt")) [n 8]).print == "(fn () -> UInt)(8)"
#guard (TypeExpr.fn p [] (.call p (t "f") [n 8])).print == "fn () -> f(8)"
#guard (TypeExpr.array p (.fn p [] (t "Bool")) (n 2)).print == "[fn () -> Bool; 2]"
#guard (TypeExpr.tuple p [.fn p [] (t "Bool")]).print == "(fn () -> Bool,)"
#guard exprText (.fnType p [.mk true u8] (t "Bool")) == "fn (mut UInt[8]) -> Bool"
#guard exprText (.index p (v "List") [.fnType p [] (t "Bool")]) == "List[fn () -> Bool]"
#guard exprText (.index p (.fnType p [] (t "UInt")) [n 8]) == "(fn () -> UInt)[8]"
#guard exprText (.call p (.fnType p [] (t "Bool")) []) == "(fn () -> Bool)()"
#guard exprText (.unary p .neg (.fnType p [] (t "Bool"))) == "-fn () -> Bool"
#guard exprText (bin .eq (.fnType p [] (t "Bool")) (v "f")) == "fn () -> Bool == f"
#guard (Stmt.local p false (nm "f") (some (.fn p [.mk false u8] u8)) (v "inc")).print 0 ==
  "let f: fn (UInt[8]) -> UInt[8] = inc;\n"

/-! Statements and items print as indented lines. -/
#guard Print.print [counter, inc] ==
  "module Counter(comptime W: Nat) domains(clk) {\n" ++
  "    output q: UInt[W];\n" ++
  "}\n\n" ++
  "fn inc(x: UInt[8]) -> UInt[8] {\n" ++
  "    return x +% 1;\n" ++
  "}\n"
#guard (Stmt.ctIf p (v "c") [.local p true (nm "x") none (n 1)] (some [])).print 0 ==
  "comptime if (c) {\n    let mut x = 1;\n} else {}\n"
#guard (Stmt.ctFor p (nm "i") (n 0) (n 4) [.block p [.connect p (v "o") (v "i")]]).print 0 ==
  "comptime for i in 0 .. 4 {\n    {\n        o := i;\n    }\n}\n"
#guard (Stmt.alias p (nm "B") (.tuple p [t "Bool"])).print 1 == "    type B = (Bool,);\n"
#guard (Stmt.mem p (nm "m") (.array p u8 (n 2)) (bin .add (v "N") (n 1)) none).print 1 ==
  "    mem m: [[UInt[8]; 2]; N + 1];\n"

/-! Each parameter mode prints its mark. -/
#guard Print.print [.fn p true (nm "f")
    [⟨p, .comptime, nm "T", t "Type"⟩, ⟨p, .mut, nm "xs", t "L"⟩, ⟨p, .none, nm "x", t "T"⟩]
    (.unit p) []] ==
  "comptime fn f(comptime T: Type, mut xs: L, x: T) -> () {}\n"

/-!
A struct without parameters prints without parentheses. Each field prints on its own line and
ends with `,`.
-/
#guard Print.print [packet, empty, bits] ==
  "struct P(comptime W: Nat) {\n" ++
  "    a: UInt[W],\n" ++
  "    b: Bool,\n" ++
  "}\n\n" ++
  "struct E {}\n\n" ++
  "type B = [Bool; 4];\n"

/-!
Each variant of an enum prints on its own line and ends with `,`. A variant without payload
types prints without parentheses.
-/
#guard Print.print [op, none_] ==
  "enum Op: UInt[2] {\n" ++
  "    Add = 0,\n" ++
  "    Load(UInt[8]) = 1,\n" ++
  "    Pair(Bool, UInt[8]) = 2,\n" ++
  "}\n\n" ++
  "enum E: UInt[1] {}\n"

/-!
A domain map prints after the arguments of an `instance` (slice 6b): ` with {}` without entries,
else ` with { c = p, ... }`. The printed text parses again to the same dump.
-/
def mapped : Item :=
  .module p (nm "Top") [] (some [nm "a", nm "b"]) none
    [.inst p (nm "u") [] (nm "C") [] (some [⟨nm "clock", nm "a"⟩]),
     .inst p (nm "w") [] (nm "D") [n 1] (some [⟨nm "x", nm "a"⟩, ⟨nm "y", nm "b"⟩]),
     .inst p (nm "z") [] (nm "E") [] (some [])]

#guard Print.print [mapped] ==
  "module Top() domains(a, b) {\n" ++
  "    instance u = C() with { clock = a };\n" ++
  "    instance w = D(1) with { x = a, y = b };\n" ++
  "    instance z = E() with {};\n" ++
  "}\n"
#guard (Parse.parseSource Lex.defaultSyntaxDepth (Print.print [mapped])).toOption.map Print.dump ==
  some (Print.dump [mapped])

/-!
A `fn` without `comptime` with a register, a wire, a memory, an instance, and a `:=` prints,
and the printed text parses again to the same dump.
-/
def helper : Item :=
  .fn p false (nm "mk") [⟨p, .none, nm "x", t "Bool"⟩] (t "Bool")
    [.reg p (nm "r") (t "Bool") none (some (v "x")), .wire p (nm "w") (t "Bool") none,
     .mem p (nm "m") u8 (n 4) none, .inst p (nm "u") [] (nm "C") [n 8] none,
     .connect p (v "w") (v "r"), .ret p (some (v "w"))]

#guard Print.print [helper] ==
  "fn mk(x: Bool) -> Bool {\n" ++
  "    reg r: Bool = x;\n" ++
  "    wire w: Bool;\n" ++
  "    mem m: [UInt[8]; 4];\n" ++
  "    instance u = C(8);\n" ++
  "    w := r;\n" ++
  "    return w;\n" ++
  "}\n"
#guard (Parse.parseSource Lex.defaultSyntaxDepth (Print.print [helper])).toOption.map Print.dump ==
  some (Print.dump [helper])

/-!
A register without a reset value prints as `= _` (ADR 0047). A reset value that is the name `_`
prints as `= (_)`, because `= _` parses back as no value. Both texts parse to the same dump.
-/
def wild : Item :=
  .fn p false (nm "mk") [] (t "Bool")
    [.reg p (nm "r") (t "Bool") none none, .reg p (nm "s") (t "Bool") (some (nm "d")) none,
     .reg p (nm "q") (t "Bool") none (some (v "_")),
     .reg p (nm "x") (t "Bool") none (some (.binary p .addw (v "_") (n 1))),
     .reg p (nm "y") (t "Bool") none (some (v "_x")), .ret p (some (v "r"))]

#guard Print.print [wild] ==
  "fn mk() -> Bool {\n" ++
  "    reg r: Bool = _;\n" ++
  "    reg s: Bool in d = _;\n" ++
  "    reg q: Bool = (_);\n" ++
  "    reg x: Bool = _ +% 1;\n" ++
  "    reg y: Bool = _x;\n" ++
  "    return r;\n" ++
  "}\n"
#guard (Parse.parseSource Lex.defaultSyntaxDepth (Print.print [wild])).toOption.map Print.dump ==
  some (Print.dump [wild])

/-! A family entry prints its key in `[ ]` after the name, and the text parses again. -/
def family : Item :=
  .module p (nm "F") [⟨p, .comptime, nm "N", t "Nat"⟩] none none
    [.ctFor p (nm "i") (n 0) (v "N") [.input p (nm "req") (.indexed (v "i")) (t "T") none],
     .output p (nm "g") (.indexed (bin .add (v "N") (n 1))) (t "T") none]

#guard (Stmt.input p (nm "req") (.indexed (v "i")) (t "T") none).print 0 == "input req[i]: T;\n"
#guard (Stmt.output p (nm "g") (.indexed (bin .add (v "N") (n 1))) (t "T") none).print 1 ==
  "    output g[N + 1]: T;\n"
#guard stmtDump (.input p (nm "req") (.indexed (v "i")) (t "T") none) ==
  "(input \"req\" (some (name \"i\")) (name \"T\") none)"
#guard (Parse.parseSource Lex.defaultSyntaxDepth (Print.print [family])).toOption.map Print.dump ==
  some (Print.dump [family])

/-!
An `as` key prints after the type, in a module and in a `fn`, and the text parses again. The
dump writes the form `(keyed <key>)`.
-/
def keyed : List Item :=
  [.module p (nm "K") [] none none
    [.input p (nm "pin") (.keyed (.str p "req_0")) (t "Bool") none,
     .output p (nm "o") (.keyed (.call p (v "PortKey") [.str p "gnt", .bool p true, n 0])) (t "T")
       none],
   .fn p false (nm "lane") [] (t "T")
    [.input p (nm "x") (.keyed (bin .add (.str p "x") (v "s"))) (t "Bool") none]]

#guard (Stmt.input p (nm "pin") (.keyed (.str p "req_0")) (t "Bool") none).print 0 ==
  "input pin: Bool as \"req_0\";\n"
#guard (Stmt.output p (nm "o") (.keyed (v "k")) (.index p (t "UInt") [n 8]) none).print 1 ==
  "    output o: UInt[8] as k;\n"
#guard stmtDump (.input p (nm "pin") (.keyed (.str p "x")) (t "T") none) ==
  "(input \"pin\" (keyed (str \"x\")) (name \"T\") none)"
#guard (Parse.parseSource Lex.defaultSyntaxDepth (Print.print keyed)).toOption.map Print.dump ==
  some (Print.dump keyed)

/-!
A builtin (slice 4) dumps its name after `@` and its operands. It prints as a primary, so it
takes each suffix without parentheses.
-/
def bi (a : BuiltinArgs) : Expr := .builtin p a
#guard exprDump (bi (.typeOf (v "x"))) == "(builtin TypeOf ((name \"x\")))"
#guard exprDump (bi (.field (v "x") (.str p "a"))) == "(builtin field ((name \"x\") (str \"a\")))"
#guard exprText (bi (.typeOf (.field p (v "x") (nm "f")))) == "@TypeOf(x.f)"
#guard exprText (bi (.field (v "x") (.str p "a"))) == "@field(x, \"a\")"
#guard exprText (.field p (bi (.field (v "x") (n 0))) (nm "b")) == "@field(x, 0).b"
#guard exprText (.call p (bi (.field (v "x") (n 0))) [n 1]) == "@field(x, 0)(1)"
#guard exprText (bin .mul (bi (.typeOf (v "x"))) (bin .add (v "a") (n 1))) == "@TypeOf(x) * (a + 1)"
#guard stmtDump (.assign p (bi (.field (v "x") (n 0))) (n 1)) ==
  "(assign (builtin field ((name \"x\") (num 0))) (num 1))"

/-! `@typeInfo` dumps and prints as the other builtins. -/
#guard exprDump (bi (.typeInfo (v "T"))) == "(builtin typeInfo ((name \"T\")))"
#guard exprText (bi (.typeInfo (.index p (v "UInt") [n 8]))) == "@typeInfo(UInt[8])"
#guard exprText (.field p (bi (.typeInfo (v "T"))) (nm "fields")) == "@typeInfo(T).fields"

/-! `@ports` dumps and prints as the other builtins. -/
#guard exprDump (bi (.ports (v "u"))) == "(builtin ports ((name \"u\")))"
#guard exprText (bi (.ports (.index p (v "us") [n 0]))) == "@ports(us[0])"
#guard exprText (.index p (bi (.ports (v "u"))) [n 0]) == "@ports(u)[0]"

/-! The bit range of ADR 0049 (F82): its dump node and its postfix text. -/
#guard exprDump (.range p (v "x") (n 7) (n 4)) == "(range (name \"x\") (num 7) (num 4))"
#guard exprText (.range p (v "x") (n 7) (n 4)) == "x[7:4]"
#guard exprText (.range p (.index p (v "r") [n 3]) (bin .sub (v "N") (n 1)) (n 0)) ==
  "r[3][N - 1:0]"
#guard exprText (.range p (bin .shr (v "s") (v "r")) (n 0) (n 0)) == "(s >> r)[0:0]"
#guard exprText (.range p (.unary p .not (v "x")) (n 1) (n 0)) == "(!x)[1:0]"
#guard exprText (.unary p .not (.range p (v "x") (n 1) (n 0))) == "!x[1:0]"
#guard exprText (.range p (v "x") (.cond p (v "c") (n 1) (n 2)) (n 0)) ==
  "x[if (c) { 1 } else { 2 }:0]"

/-! The concatenation `##` of ADR 0049 (F86): its dump name and its text with parentheses. -/
#guard exprDump (bin .concat (v "a") (v "b")) == "(binary concat (name \"a\") (name \"b\"))"
#guard exprText (bin .concat (bin .concat (v "a") (v "b")) (v "c")) == "a ## b ## c"
#guard exprText (bin .concat (v "a") (bin .concat (v "b") (v "c"))) == "a ## (b ## c)"
#guard exprText (bin .concat (v "a") (bin .addw (v "b") (v "c"))) == "a ## b +% c"
#guard exprText (bin .addw (bin .concat (v "a") (v "b")) (v "c")) == "(a ## b) +% c"
#guard exprText (bin .concat (bin .shl (v "a") (n 1)) (v "b")) == "a << 1 ## b"
#guard exprText (bin .shl (v "a") (bin .concat (n 1) (v "b"))) == "a << (1 ## b)"
#guard exprText (bin .eq (bin .concat (v "a") (v "b")) (v "c")) == "a ## b == c"
#guard exprText (bin .concat (bin .eq (v "a") (v "b")) (v "c")) == "(a == b) ## c"
#guard exprText (bin .and (bin .concat (v "a") (v "b")) (v "c")) == "a ## b & c"
#guard exprText (bin .concat (.unary p .not (v "a")) (v "b")) == "!a ## b"
#guard exprText (.range p (bin .concat (v "a") (v "b")) (n 3) (n 0)) == "(a ## b)[3:0]"


-- A `-` before a postfix form that starts with a number prints its operand in parentheses (F84).
#guard exprText (.unary p .neg (.method p (n 1) (fn "u") [n 8])) == "-(1.u(8))"
#guard exprText (.unary p .neg (.index p (.method p (n 1) (fn "s") [n 8]) [n 0])) ==
  "-(1.s(8)[0])"
#guard exprText (.unary p .neg (n 1)) == "-1"
#guard exprText (.unary p .neg (.method p (v "x") (fn "u") [n 8])) == "-x.u(8)"
#guard exprText (.unary p .inv (.method p (n 1) (fn "u") [n 8])) == "~1.u(8)"
#guard exprText (.method p (.unary p .neg (n 1)) (fn "s") [n 8]) == "(-1).s(8)"


-- The record literal (F85): one line and the short form.
#guard exprText (.record p (v "P") [.mk (nm "a") (v "x"), .mk (nm "b") (v "b")] none) ==
  "P { a: x, b }"
#guard exprText (.record p (v "P") [] none) == "P {}"
#guard exprText (.field p (.record p (v "P") [.mk (nm "a") (n 1)] none) (nm "a")) == "P { a: 1 }.a"
#guard exprDump (.record p (v "P") [.mk (nm "a") (v "x")] none) ==
  "(record (name \"P\") ((\"a\" (name \"x\"))) none)"
#guard exprDump (.record p (v "P") [.mk (nm "a") (v "a")] none) ==
  "(record (name \"P\") ((\"a\" (name \"a\"))) none)"
#guard exprDump (.record p (v "P") [] none) == "(record (name \"P\") () none)"
-- The base prints last, after a `,` when an entry comes before it, at the level 0.
#guard exprText (.record p (v "P") [.mk (nm "a") (v "x")] (some (v "b"))) == "P { a: x, ..b }"
#guard exprText (.record p (v "P") [] (some (.call p (v "P") []))) == "P { ..P() }"
#guard exprText (.record p (v "P") [] (some (.cond p (v "c") (v "x") (v "y")))) ==
  "P { ..if (c) { x } else { y } }"
#guard exprText (.record p (v "P") [] (some (bin .add (v "a") (v "b")))) == "P { ..a + b }"
#guard exprDump (.record p (v "P") [.mk (nm "a") (v "x")] (some (v "b"))) ==
  "(record (name \"P\") ((\"a\" (name \"x\"))) (some (name \"b\")))"
#guard (Stmt.ctFor p (nm "i") (n 0) (.field p (.record p (v "P") [] (some (v "b"))) (nm "n"))
    []).print 0 == "comptime for i in 0 .. (P { ..b }.n) {}\n"
-- A bound of a `comptime for` with a record literal on its spine prints in parentheses.
#guard (Stmt.ctFor p (nm "i") (n 0) (.field p (.record p (v "P") [.mk (nm "n") (n 2)] none)
    (nm "n")) []).print 0 == "comptime for i in 0 .. (P { n: 2 }.n) {}\n"
#guard (Stmt.ctFor p (nm "i") (n 0) (bin .concat (.record p (v "P") [] none) (v "b")) []).print 0 ==
  "comptime for i in 0 .. (P {} ## b) {}\n"
#guard (Stmt.ctFor p (nm "i") (n 0) (.cond p (v "c") (.field p (.record p (v "P")
    [.mk (nm "n") (n 2)] none) (nm "n")) (n 3)) []).print 0 ==
  "comptime for i in 0 .. if (c) { P { n: 2 }.n } else { 3 } {}\n"
#guard (Stmt.ctFor p (nm "i") (.call p (v "f") [.record p (v "P") [] none]) (v "N") []).print 0 ==
  "comptime for i in f(P {}) .. N {}\n"

-- The array comprehension (F90): one line, one space inside each brace, and no space around `..`.
#guard exprText (.compr p (nm "i") (n 0) (v "N") (.field p (.index p (v "xs") [v "i"]) (nm "f"))) ==
  "[comptime for i in 0..N { xs[i].f }]"
#guard exprDump (.compr p (nm "i") (n 0) (v "N") (v "i")) ==
  "(compr \"i\" (num 0) (name \"N\") (name \"i\"))"
#guard exprText (.compr p (nm "i") (n 0) (.field p (.record p (v "P") [.mk (nm "n") (n 2)] none)
    (nm "n")) (v "i")) == "[comptime for i in 0..(P { n: 2 }.n) { i }]"
#guard exprText (.compr p (nm "i") (bin .sub (v "a") (n 1)) (.cond p (v "c") (n 1) (n 2))
    (bin .add (v "i") (n 1))) == "[comptime for i in a - 1..if (c) { 1 } else { 2 } { i + 1 }]"
#guard exprText (bin .mul (.compr p (nm "i") (n 0) (n 2) (v "i")) (n 3)) ==
  "[comptime for i in 0..2 { i }] * 3"

end Silicon.Source.Test.Print
