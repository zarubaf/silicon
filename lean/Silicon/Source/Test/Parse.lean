-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Parse

/-!
These tests check the parser at its public boundary. They check the AST dump of each slice 1
construct, and precedence and associativity. They check the code and the position of each
error. They also check that the parser reads the text of the printer back to the same AST.
-/

namespace Silicon.Source.Test.Parse

open Silicon.Source Parse
open Silicon.Source.Lex (defaultSyntaxDepth)

def errorText (e : Error) : String := s!"error {e.code} {e.pos.line}:{e.pos.col}"

def dump (s : String) : String :=
  match parseSource defaultSyntaxDepth s with
  | .ok items => Print.dump items
  | .error e => errorText e

def fails (s : String) (code : ErrorCode) (line col : Nat)
    (depth : Nat := defaultSyntaxDepth) : Bool :=
  match parseSource depth s with
  | .error e => e.code == code && e.pos == Pos.root line col
  | .ok _ => false

/-! The value of `const X: T = <s>;`. Its first token is at column 14. -/
def constValue (s : String) (depth : Nat := defaultSyntaxDepth) : Except Error Expr :=
  match parseSource depth ("const X: T = " ++ s ++ ";") with
  | .ok [.const _ _ _ v] => .ok v
  | .ok _ => .error ⟨.S001, Pos.root 0 0, "not one const"⟩
  | .error e => .error e

def ex (s : String) (depth : Nat := defaultSyntaxDepth) : String :=
  match constValue s depth with
  | .ok v => v.dump
  | .error e => errorText e

/-!
The body `s` of a `comptime fn`. The body starts on line 2. The parser accepts each statement
there. The pre-check rejects a resource in it.
-/
def ctBody (s : String) : String := "comptime fn f() -> T {\n" ++ s ++ "\n}"

/-! The dump of the one statement `s` in a function body. -/
def st (s : String) (depth : Nat := defaultSyntaxDepth) : String :=
  match parseSource depth (ctBody s) with
  | .ok [.fn _ _ _ _ _ [x]] => x.dump
  | .ok _ => "not one statement"
  | .error e => errorText e

/-! `S001` or `S004` in the body `s` of a function, which starts on line 2. -/
def stFails (s : String) (code : ErrorCode) (col : Nat)
    (depth : Nat := defaultSyntaxDepth) : Bool :=
  fails (ctBody s) code 2 col depth

def roundtrip (items : List Item) : Bool :=
  match parseSource defaultSyntaxDepth (Print.print items) with
  | .ok parsed => Print.dump parsed == Print.dump items
  | .error _ => false

/-! Items. -/
#guard dump "" == ""
#guard dump "const N: Nat = 3;" == "(const \"N\" (name \"Nat\") (num 3))\n"
#guard dump "fn inc(x: UInt[8],) -> UInt[8] { return x +% 1; }" ==
  "(fn false \"inc\" ((param none \"x\" (index (name \"UInt\") ((num 8))))) " ++
  "(index (name \"UInt\") ((num 8))) ((ret (some (binary addw (name \"x\") (num 1))))))\n"
#guard dump "comptime fn g(comptime n: Nat) -> Nat { return n; }" ==
  "(fn true \"g\" ((param comptime \"n\" (name \"Nat\"))) (name \"Nat\") " ++
  "((ret (some (name \"n\")))))\n"
#guard dump "module M() {}" == "(module \"M\" () none none ())\n"
#guard dump "module M() domains() {}" == "(module \"M\" () (some ()) none ())\n"
#guard dump "module M(comptime W: Nat, comptime B: Bool,) domains(clk,) {}" ==
  "(module \"M\" ((param comptime \"W\" (name \"Nat\")) (param comptime \"B\" (name \"Bool\"))) " ++
  "(some (\"clk\")) none ())\n"
#guard dump "const A: T = 1;\nconst B: T = 2;" ==
  "(const \"A\" (name \"T\") (num 1))\n(const \"B\" (name \"T\") (num 2))\n"
#guard dump "const A: T[1][2] = 0;" ==
  "(const \"A\" (index (index (name \"T\") ((num 1))) ((num 2))) (num 0))\n"

/-! Statements. -/
#guard st "let x = 1;" == "(local false \"x\" none (num 1))"
#guard st "let mut x: Bool = true;" == "(local true \"x\" (some (name \"Bool\")) (bool true))"
#guard st "x = 1;" == "(assign (name \"x\") (num 1))"
#guard st "u.d := x;" == "(connect (field (name \"u\") \"d\") (name \"x\"))"
#guard st "reg r: UInt[4] = 0;" ==
  "(reg \"r\" (index (name \"UInt\") ((num 4))) none (some (num 0)))"
#guard st "wire w: Bool;" == "(wire \"w\" (name \"Bool\") none)"
#guard st "input i: Bool;" == "(input \"i\" none (name \"Bool\") none)"
#guard st "output o: Bool;" == "(output \"o\" none (name \"Bool\") none)"

/-! A family entry has one key expression in `[ ]`. `[]` and `[a, b]` are `S001`. -/
#guard st "input req[i]: T;" == "(input \"req\" (some (name \"i\")) (name \"T\") none)"
#guard st "output g[N + 1]: T;" ==
  "(output \"g\" (some (binary add (name \"N\") (num 1))) (name \"T\") none)"
#guard stFails "input req[]: T;" .S001 11
#guard stFails "input req[a, b]: T;" .S001 12
#guard stFails "input req[a: T;" .S001 12

/-!
An `as` key is one expression after the type (section 5.6). An indexed port with `as` is `S001`
at `as`, with the text "`as` on an indexed port" of section 6.2.
-/
#guard st "input pin: Bool as \"req_0\";" ==
  "(input \"pin\" (keyed (str \"req_0\")) (name \"Bool\") none)"
#guard st "output o: T as PortKey(\"gnt\", true, i + 1);" ==
  "(output \"o\" (keyed (call (name \"PortKey\") ((str \"gnt\") (bool true) " ++
    "(binary add (name \"i\") (num 1))))) (name \"T\") none)"
#guard stFails "output o[0]: T as k;" .S001 16
#guard stFails "input i: T as;" .S001 14
#guard stFails "input i: T as k as j;" .S001 17
#guard st "instance u = M(8, true);" == "(inst \"u\" \"M\" ((num 8) (bool true)) none)"
#guard st "instance u = M();" == "(inst \"u\" \"M\" () none)"
#guard st "return;" == "(ret none)"
#guard st "return x;" == "(ret (some (name \"x\")))"
#guard st "comptime if (c) { return; }" == "(ctif (name \"c\") ((ret none)) none)"
#guard st "comptime if (c) {} else {}" == "(ctif (name \"c\") () (some ()))"
#guard st "comptime for i in 0 .. N + 1 {}" ==
  "(ctfor \"i\" (num 0) (binary add (name \"N\") (num 1)) ())"
#guard st "{ x; { } }" == "(block ((expr (name \"x\")) (block ())))"
#guard st "static_assert(N > 0, \"positive\");" ==
  "(expr (call (name \"static_assert\") ((binary gt (name \"N\") (num 0)) (str \"positive\"))))"
#guard st "x + 1;" == "(expr (binary add (name \"x\") (num 1)))"
#guard st "x.y.z;" == "(expr (field (field (name \"x\") \"y\") \"z\"))"

/-!
A place is a name, or a field, an index, or a selector of a place. A call is no place. An
index with two arguments parses: the type rules reject it.
-/
#guard st "a[i] = 1;" == "(assign (index (name \"a\") ((name \"i\"))) (num 1))"
#guard st "t.0 := x;" == "(connect (select (name \"t\") 0) (name \"x\"))"
#guard st "a[i].0x1.f[j] = 1;" ==
  "(assign (index (field (select (index (name \"a\") ((name \"i\"))) 1) \"f\") " ++
  "((name \"j\"))) (num 1))"
#guard st "a[i, j] = 1;" ==
  "(assign (index (name \"a\") ((name \"i\") (name \"j\"))) (num 1))"
#guard st "a[i] + 1;" == "(expr (binary add (index (name \"a\") ((name \"i\"))) (num 1)))"
#guard st "t.1;" == "(expr (select (name \"t\") 1))"
#guard st "(a, b);" == "(expr (tuple ((name \"a\") (name \"b\"))))"
#guard st "[a];" == "(expr (array ((name \"a\"))))"
#guard stFails "f(x)[0] = 1;" .S001 9
#guard stFails "a.0(x) = 1;" .S001 8
#guard stFails "(a,) = 1;" .S001 6
#guard stFails "[a][0] = 1;" .S001 8
#guard stFails "a[] = 1;" .S001 3
#guard stFails "a.x(1) = 1;" .S001 8
#guard stFails "x.f().g = 1;" .S001 9
#guard st "mem m: [T; 4];" == "(mem \"m\" (name \"T\") (num 4) none)"
#guard st "mem m: [UInt[8]; N + 1];" ==
  "(mem \"m\" (index (name \"UInt\") ((num 8))) (binary add (name \"N\") (num 1)) none)"
#guard stFails "mem m: T;" .S001 8
#guard stFails "mem m: [T; 4] = 0;" .S001 15
#guard st "[T; 4];" == "(expr (arraytype (name \"T\") (num 4)))"
#guard stFails "[T; 4] = 1;" .S001 8
#guard match parseSource defaultSyntaxDepth (ctBody "a.1[0] = x;") with
  | .ok [.fn _ _ _ _ _ [.assign p (.index q (.select r _ l 1) _) _]] =>
    p == Pos.root 2 1 && q == Pos.root 2 1 && r == Pos.root 2 1 && l == Pos.root 2 3
  | _ => false

/-! A statement that starts with `if` is an expression statement, and needs its `;`. -/
#guard st "if (c) { a } else { b };" == "(expr (cond (name \"c\") (name \"a\") (name \"b\")))"
#guard fails "fn f() -> T {\nif (c) { a } else { b }\n}" .S001 3 1
#guard stFails "if (c) { x = 1; } else { b };" .S001 12

/-! Expressions: each primary and postfix form. -/
#guard ex "42" == "(num 42)"
#guard ex "0x1F" == "(num 31)"
#guard ex "0b101" == "(num 5)"
#guard ex "123456789012345678901234567890" == "(num 123456789012345678901234567890)"
#guard ex "\"a\\n\"" == "(str \"a\\n\")"
#guard ex "false" == "(bool false)"
#guard ex "UInt[8](3)" == "(call (index (name \"UInt\") ((num 8))) ((num 3)))"
#guard ex "resize(UInt[A + B], a)" ==
  "(call (name \"resize\") ((index (name \"UInt\") ((binary add (name \"A\") (name \"B\")))) " ++
  "(name \"a\")))"
#guard ex "f(1,)" == "(call (name \"f\") ((num 1)))"
#guard ex "(f)(x)" == "(call (name \"f\") ((name \"x\")))"
#guard ex "if (c) { 1 } else { 2 }" == "(cond (name \"c\") (num 1) (num 2))"
#guard ex "(if (c) { 1 } else { 2 }) + 1" ==
  "(binary add (cond (name \"c\") (num 1) (num 2)) (num 1))"

/-!
The container forms. `(a)` groups, and `(a,)` is a tuple. A selector `.N` takes each number
literal. `t.0(x)` calls the element `t.0`.
-/
#guard ex "()" == "(unit)"
#guard ex "(a)" == "(name \"a\")"
#guard ex "(a,)" == "(tuple ((name \"a\")))"
#guard ex "(a, (b, c),)" == "(tuple ((name \"a\") (tuple ((name \"b\") (name \"c\")))))"
#guard ex "[]" == "(array ())"
#guard ex "[a, [], ()]" == "(array ((name \"a\") (array ()) (unit)))"
#guard ex "[if (c) { 1 } else { 2 },]" == "(array ((cond (name \"c\") (num 1) (num 2))))"
#guard ex "t.0" == "(select (name \"t\") 0)"
#guard ex "t.0x1.0b10" == "(select (select (name \"t\") 1) 2)"
#guard ex "(x, true).0" == "(select (tuple ((name \"x\") (bool true))) 0)"
#guard ex "t.0(x)" == "(call (select (name \"t\") 0) ((name \"x\")))"
#guard ex "a[0].1.f" == "(field (select (index (name \"a\") ((num 0))) 1) \"f\")"
#guard ex "-t.1" == "(unary neg (select (name \"t\") 1))"
#guard match constValue "(a, b).0x1" with
  | .ok (.select p (.tuple q _) l 1) =>
    p == Pos.root 1 14 && q == Pos.root 1 14 && l == Pos.root 1 21
  | _ => false
#guard match constValue "[()]" with
  | .ok (.array p [.unit q]) => p == Pos.root 1 14 && q == Pos.root 1 15
  | _ => false

/-!
An array type `[T; N]` in an expression. Its element is a type, and its length is an
expression. A suffix can follow it.
-/
#guard ex "[UInt[8]; 4]" == "(arraytype (index (name \"UInt\") ((num 8))) (num 4))"
#guard ex "f(a, [T; 4])" == "(call (name \"f\") ((name \"a\") (arraytype (name \"T\") (num 4))))"
#guard ex "[[T; 2]; N + 1]" ==
  "(arraytype (array (name \"T\") (num 2)) (binary add (name \"N\") (num 1)))"
#guard ex "[(T, ()); 4]" == "(arraytype (tuple ((name \"T\") (unit))) (num 4))"
#guard ex "[(T); 4]" == "(arraytype (name \"T\") (num 4))"
#guard ex "[T; 4]()" == "(call (arraytype (name \"T\") (num 4)) ())"
#guard ex "[T; 4][1]" == "(index (arraytype (name \"T\") (num 4)) ((num 1)))"
#guard ex "[[T; 2], [U; 3]]" ==
  "(array ((arraytype (name \"T\") (num 2)) (arraytype (name \"U\") (num 3))))"
#guard match constValue "[UInt[8]; (n)]" with
  | .ok (.arrayType p (.index q (.name r _) [.num s 8]) (.name u _)) =>
    p == Pos.root 1 14 && q == Pos.root 1 15 && r == Pos.root 1 15 && s == Pos.root 1 20 &&
      u == Pos.root 1 25
  | _ => false

/-!
`S001` at an array type in an expression. A `;` directly in the bracket makes an array type, so
the element is a type. The first token that is not part of a type is `S001`.
-/
#guard ex "[0; 4]" == "error S001 1:15"
#guard ex "[a, b; c]" == "error S001 1:16"
#guard ex "[a + b; 4]" == "error S001 1:17"
#guard ex "[a.b; 4]" == "error S001 1:16"
#guard ex "[[a, b]; 4]" == "error S001 1:17"
#guard ex "[[0; 2]; 4]" == "error S001 1:16"
#guard ex "[T $; 4]" == "error S001 1:17"
#guard ex "[$; 4]" == "error S001 1:15"
#guard ex "[T; ]" == "error S001 1:18"
#guard ex "[T; 4; 5]" == "error S001 1:19"
#guard ex "[(a; b)]" == "error S001 1:17"
#guard ex "[f(x); 4]" == "(arraytype (call (name \"f\") ((name \"x\"))) (num 4))"
#guard ex "[a.f(x); 4]" == "error S001 1:16"
#guard ex "[fn() -> T; 4]" == "(arraytype (fn () (name \"T\")) (num 4))"
#guard ex "[@TypeOf(x); 4]" == "(arraytype (builtin TypeOf ((name \"x\"))) (num 4))"
#guard ex "[a::T; 4]" == "(arraytype (path \"a\" \"T\") (num 4))"

/-! `S001` and `S004` at the other container forms. -/
#guard ex "(T; 4)" == "error S001 1:16"
#guard ex "(,)" == "error S001 1:15"
#guard ex "(a b)" == "error S001 1:17"
#guard ex "(a,,)" == "error S001 1:17"
#guard ex "[,]" == "error S001 1:15"
#guard ex "[a b]" == "error S001 1:17"
#guard ex "t.\"s\"" == "error S001 1:16"

/-!
A receiver call `x.m(args)` is a `method` node at the position of the receiver. A suffix can
follow it. `(x.m)(args)` calls the field `x.m`, and `t.0(x)` calls the element `t.0`.
-/
#guard ex "t.f(x)" == "(method (name \"t\") \"f\" ((name \"x\")))"
#guard ex "t.0.f(x)" == "(method (select (name \"t\") 0) \"f\" ((name \"x\")))"
#guard ex "xs.push(1,)" == "(method (name \"xs\") \"push\" ((num 1)))"
#guard ex "x.f()" == "(method (name \"x\") \"f\" ())"
#guard ex "a.b.c(1).d" ==
  "(field (method (field (name \"a\") \"b\") \"c\" ((num 1))) \"d\")"
#guard ex "x.f(a)(b)" == "(call (method (name \"x\") \"f\" ((name \"a\"))) ((name \"b\")))"
#guard ex "x.f()[0].g(y.h())" ==
  "(method (index (method (name \"x\") \"f\" ()) ((num 0))) \"g\" " ++
  "((method (name \"y\") \"h\" ())))"
#guard ex "-x.f() + 1" == "(binary add (unary neg (method (name \"x\") \"f\" ())) (num 1))"
#guard ex "(x.f)(1)" == "(call (field (name \"x\") \"f\") ((num 1)))"
#guard ex "(a + b).f(c)" ==
  "(method (binary add (name \"a\") (name \"b\")) \"f\" ((name \"c\")))"
#guard match constValue "(a).f(x)" with
  | .ok (.method p (.name q _) m [.name r _]) =>
    p == Pos.root 1 14 && q == Pos.root 1 15 && m.ident.pos == Pos.root 1 18 &&
      r == Pos.root 1 20
  | _ => false
#guard match constValue "x.f().g()" with
  | .ok (.method p (.method q _ _ _) m []) =>
    p == Pos.root 1 14 && q == Pos.root 1 14 && m.ident.pos == Pos.root 1 20
  | _ => false
#guard st "xs.push(x);" == "(expr (method (name \"xs\") \"push\" ((name \"x\"))))"
#guard ex "x.f(" == "error S001 1:18"
#guard ex "x.f(a b)" == "error S001 1:20"
#guard ex "x.f(a,,)" == "error S001 1:20"

/-!
A function type `fn (T, mut U) -> V` is a type. Arrows bind right, and the result type takes
each suffix after it. A `,` can end the parameters. `(fn () -> T)[8]` is an index of a function
type: the parser accepts it, and pass 4 rejects it.
-/
#guard dump "const A: fn (fn () -> Bool) -> fn () -> UInt[8] = 0;" ==
  "(const \"A\" (fn ((fnparam false (fn () (name \"Bool\")))) " ++
  "(fn () (index (name \"UInt\") ((num 8))))) (num 0))\n"
#guard dump "const A: fn (T,) -> U = 0;" ==
  "(const \"A\" (fn ((fnparam false (name \"T\"))) (name \"U\")) (num 0))\n"
#guard dump "const A: fn (mut T, U) -> V = 0;" ==
  "(const \"A\" (fn ((fnparam true (name \"T\")) (fnparam false (name \"U\"))) " ++
  "(name \"V\")) (num 0))\n"
#guard dump "const A: List[fn () -> Bool] = 0;" ==
  "(const \"A\" (index (name \"List\") ((fntype () (name \"Bool\")))) (num 0))\n"
#guard dump "const A: (fn () -> UInt)[8] = 0;" ==
  "(const \"A\" (index (fn () (name \"UInt\")) ((num 8))) (num 0))\n"
#guard match parseSource defaultSyntaxDepth "const A: (fn (B) -> C)[8] = 0;" with
  | .ok [.const _ _ (.index p (.fn q [.mk false (.name r _)] _) _) _] =>
    p == Pos.root 1 10 && q == Pos.root 1 11 && r == Pos.root 1 15
  | _ => false

/-! In an expression, a function type is a unary operand. A suffix after it is on its result. -/
#guard ex "fn () -> UInt[8]" == "(fntype () (index (name \"UInt\") ((num 8))))"
#guard ex "-fn (A) -> B + 1" ==
  "(binary add (unary neg (fntype ((fnparam false (name \"A\"))) (name \"B\"))) (num 1))"
#guard ex "(fn () -> B)(x)" == "(call (fntype () (name \"B\")) ((name \"x\")))"
#guard ex "f(List[fn () -> Bool])" ==
  "(call (name \"f\") ((index (name \"List\") ((fntype () (name \"Bool\"))))))"
#guard st "fn () -> T;" == "(expr (fntype () (name \"T\")))"
#guard match constValue "fn (mut A) -> B" with
  | .ok (.fnType p [.mk true (.name q _)] (.name r _)) =>
    p == Pos.root 1 14 && q == Pos.root 1 22 && r == Pos.root 1 28
  | _ => false

/-! `S001` at a function type, and at a `comptime` mark on a parameter type. -/
#guard ex "fn () -> B.x" == "error S001 1:24"
#guard ex "fn (,) -> B" == "error S001 1:18"
#guard ex "fn (T U) -> B" == "error S001 1:20"
#guard ex "fn () B" == "error S001 1:20"
#guard ex "fn () -> fn" == "error S001 1:25"
#guard ex "fn () -> UInt(8)" == "(fntype () (call (name \"UInt\") ((num 8))))"
#guard fails "const A: fn (comptime T) -> V = 0;" .S001 1 14
#guard fails "const A: fn (T, comptime U) -> V = 0;" .S001 1 17
#guard fails "const A: fn (mut comptime U) -> V = 0;" .S001 1 18

/-! The container types. `(T)` groups, and a suffix can follow each type form. -/
#guard dump "const A: () = ();" == "(const \"A\" (unit) (unit))\n"
#guard dump "const A: (T) = 0;" == "(const \"A\" (name \"T\") (num 0))\n"
#guard dump "const A: (T,) = 0;" == "(const \"A\" (tuple ((name \"T\"))) (num 0))\n"
#guard dump "const A: (T, (), [U; N + 1],) = 0;" ==
  "(const \"A\" (tuple ((name \"T\") (unit) (array (name \"U\") " ++
  "(binary add (name \"N\") (num 1))))) (num 0))\n"
#guard dump "const A: [[Bool; 2]; 3] = 0;" ==
  "(const \"A\" (array (array (name \"Bool\") (num 2)) (num 3)) (num 0))\n"
#guard dump "const A: (T)[1] = 0;" ==
  "(const \"A\" (index (name \"T\") ((num 1))) (num 0))\n"
#guard fails "const A: (,) = 0;" .S001 1 11
#guard fails "const A: (T U) = 0;" .S001 1 13
#guard fails "const A: (T, U V) = 0;" .S001 1 16
#guard fails "const A: [] = 0;" .S001 1 11
#guard fails "const A: [T] = 0;" .S001 1 12
#guard fails "const A: [T, U] = 0;" .S001 1 12
#guard fails "const A: [T; ] = 0;" .S001 1 14
#guard dump "const A: (fn() -> T,) = 0;" == "(const \"A\" (tuple ((fn () (name \"T\")))) (num 0))\n"
#guard dump "const A: (T)(x) = 0;" ==
  "(const \"A\" (call (name \"T\") ((name \"x\"))) (num 0))\n"
#guard dump "const A: [T; 2](x) = 0;" ==
  "(const \"A\" (call (array (name \"T\") (num 2)) ((name \"x\"))) (num 0))\n"

/-! Precedence: each level binds tighter than the one before it. -/
#guard ex "a || b && c" == "(binary lor (name \"a\") (binary land (name \"b\") (name \"c\")))"
#guard ex "a && b | c" == "(binary land (name \"a\") (binary or (name \"b\") (name \"c\")))"
#guard ex "a | b ^ c" == "(binary or (name \"a\") (binary xor (name \"b\") (name \"c\")))"
#guard ex "a ^ b & c" == "(binary xor (name \"a\") (binary and (name \"b\") (name \"c\")))"
#guard ex "a & b == c" == "(binary and (name \"a\") (binary eq (name \"b\") (name \"c\")))"
#guard ex "a != b << c" == "(binary ne (name \"a\") (binary shl (name \"b\") (name \"c\")))"
#guard ex "a >> b +% c" == "(binary shr (name \"a\") (binary addw (name \"b\") (name \"c\")))"
#guard ex "a -% b *% c" == "(binary subw (name \"a\") (binary mulw (name \"b\") (name \"c\")))"
#guard ex "a / -b" == "(binary div (name \"a\") (unary neg (name \"b\")))"
#guard ex "!a.b" == "(unary not (field (name \"a\") \"b\"))"
#guard ex "~-x" == "(unary inv (unary neg (name \"x\")))"
#guard ex "a * b + c" == "(binary add (binary mul (name \"a\") (name \"b\")) (name \"c\"))"
#guard ex "a < b == c" == "error S001 1:20"
#guard ex "a <= b" == "(binary le (name \"a\") (name \"b\"))"
#guard ex "a >= b" == "(binary ge (name \"a\") (name \"b\"))"
#guard ex "a % b" == "(binary rem (name \"a\") (name \"b\"))"

/-! Each binary level is left-associative, except comparisons, which do not chain. -/
#guard ex "a - b - c" == "(binary sub (binary sub (name \"a\") (name \"b\")) (name \"c\"))"
#guard ex "a - (b - c)" == "(binary sub (name \"a\") (binary sub (name \"b\") (name \"c\")))"
#guard ex "a || b || c" == "(binary lor (binary lor (name \"a\") (name \"b\")) (name \"c\"))"
#guard ex "a < b < c" == "error S001 1:20"
#guard ex "(a < b) < c" == "(binary lt (binary lt (name \"a\") (name \"b\")) (name \"c\"))"
#guard ex "a == b & c == d" ==
  "(binary and (binary eq (name \"a\") (name \"b\")) (binary eq (name \"c\") (name \"d\")))"

/-! `if` is not an operand without parentheses. -/
#guard ex "a + if (c) { 1 } else { 2 }" == "error S001 1:18"

/-! A node is at its first token, also at a `(`. -/
#guard match constValue "(a + b) * c" with
  | .ok (.binary p .mul (.binary q .add ..) _) => p == Pos.root 1 14 && q == Pos.root 1 15
  | _ => false
#guard match constValue "x.f[1]" with
  | .ok (.index p (.field q _ f) _) =>
    p == Pos.root 1 14 && q == Pos.root 1 14 && f.pos == Pos.root 1 16
  | _ => false

/-!
More names in a `domains` clause, and the annotation `in d` after the type of a declaration
(slice 6b). A `,` can end the clause. The name after `in` is a name. A domain map `with { ... }`
comes after the arguments of an `instance`: names with `=`, and a `,` can end the list.
-/
#guard dump "module M() domains(a, b) {}" == "(module \"M\" () (some (\"a\" \"b\")) none ())\n"
#guard dump "module M() domains(a, b, c,) {}" ==
  "(module \"M\" () (some (\"a\" \"b\" \"c\")) none ())\n"
#guard fails "module M() domains(a b) {}" .S001 1 22
#guard fails "module M() domains(a,, b) {}" .S001 1 22
#guard st "@TypeOf(x);" == "(expr (builtin TypeOf ((name \"x\"))))"
#guard st "@typeInfo(T);" == "(expr (builtin typeInfo ((name \"T\"))))"
#guard st "reg r: T in d = 0;" == "(reg \"r\" (name \"T\") (some \"d\") (some (num 0)))"

/-!
A register without a reset value (ADR 0047): `= _;` gives `none`, also with spaces and comments
between `=`, `_`, and `;`, and after a domain. In each other place, `_` is a name: `(_)`, `_ +% 1`,
and `_x` are values. At the end of the file, `= _` has no `;`. A `reg` without `=` is `S001` with
the text of section 6.2.
-/
#guard st "reg r: UInt[8] = _;" == "(reg \"r\" (index (name \"UInt\") ((num 8))) none none)"
#guard st "reg r: T in d = _;" == "(reg \"r\" (name \"T\") (some \"d\") none)"
#guard st "reg r: T =/* a */_ // b\n  ;" == "(reg \"r\" (name \"T\") none none)"
#guard st "reg r: T = (_);" == "(reg \"r\" (name \"T\") none (some (name \"_\")))"
#guard st "reg r: T = _ +% 1;" ==
  "(reg \"r\" (name \"T\") none (some (binary addw (name \"_\") (num 1))))"
#guard st "reg r: T = _x;" == "(reg \"r\" (name \"T\") none (some (name \"_x\")))"
#guard fails "module M() {\n  reg r: T = _" .S001 2 15
#guard (match parseSource defaultSyntaxDepth (ctBody "reg r: T;") with
  | .error e => e.code == .S001 && e.msg == Parse.regResetText
  | .ok _ => false)
#guard Parse.regResetText == "a register needs `= VALUE` here, where `VALUE` is the value of " ++
  "the register after reset; write `= _` for a register without a reset value"
#guard st "wire w: T in d;" == "(wire \"w\" (name \"T\") (some \"d\"))"
#guard st "mem m: [T; 4] in d;" == "(mem \"m\" (name \"T\") (num 4) (some \"d\"))"
#guard st "input i: T in d;" == "(input \"i\" none (name \"T\") (some \"d\"))"
#guard st "input i[0]: T in d;" == "(input \"i\" (some (num 0)) (name \"T\") (some \"d\"))"
#guard st "output o: T in d as \"p\";" ==
  "(output \"o\" (keyed (str \"p\")) (name \"T\") (some \"d\"))"
#guard stFails "reg r: T in 1 = 0;" .S001 13
#guard stFails "input i: T as \"p\" in d;" .S001 19
#guard st "instance u = M() with {};" == "(inst \"u\" \"M\" () (some ()))"
#guard st "instance u = M() with { clock = d };" ==
  "(inst \"u\" \"M\" () (some ((domainbinding \"clock\" \"d\"))))"
#guard st "instance u = M(1) with { a = b, c = d, };" ==
  "(inst \"u\" \"M\" ((num 1)) (some ((domainbinding \"a\" \"b\") (domainbinding \"c\" \"d\"))))"
#guard stFails "instance u = M() with a = b;" .S001 23
#guard stFails "instance u = M() with { a b };" .S001 27
#guard stFails "instance u = M() with { a = b c = d };" .S001 31
#guard stFails "instance u = M() with { a = 1 };" .S001 29
#guard stFails "instance u = M() with { , };" .S001 25
#guard st "@field(a, \"i\") = 1;" ==
  "(assign (builtin field ((name \"a\") (str \"i\"))) (num 1))"
#guard st "@field(a.b, \"c\") := 1;" ==
  "(connect (builtin field ((field (name \"a\") \"b\") (str \"c\"))) (num 1))"

/-! The message of the error of `s`, or the empty string. -/
def message (s : String) : String :=
  match parseSource defaultSyntaxDepth s with
  | .error e => e.msg
  | .ok _ => ""

/-!
An import is `import`, the dependency, `as`, the alias, and `;`. `pub` comes before each item but
an import. An import path of more than one part is `S004` "Import path" at its first `::`. The
parser checks it after the alias, so a syntax error before the alias wins. The `;` comes last.
-/
#guard dump "import axi as a;" == "(import \"axi\" \"a\")\n"
#guard dump "pub type A = T;" == "(pub (alias \"A\" (name \"T\")))\n"
#guard dump "pub struct P {}" == "(pub (struct \"P\" () ()))\n"
#guard fails "pub import a as b;" .S001 1 5
#guard fails "pub pub type A = T;" .S001 1 5
#guard dump "pub extern module M() = \"m\" {}" == "(pub (extern \"M\" none \"m\" ()))\n"

/-!
The attachment of slice 6a: a path of one to three parts with its arguments, after the `domains`
clause. A path of four parts is `S004` at its third `::`. An attachment on an extern module is
`S004` "Contract on an extern" at `conforms`, after the parse of the attachment.
-/
#guard dump "module M(comptime W: Nat) domains(d) conforms a::C(W, 1) using b::x::P() {}" ==
  "(module \"M\" ((param comptime \"W\" (name \"Nat\"))) (some (\"d\")) (some (attachment " ++
  "(path \"a\" \"C\") ((name \"W\") (num 1)) (path \"b\" \"x\" \"P\") ())) ())\n"
#guard dump "module M() conforms C() using D(true,) {}" ==
  "(module \"M\" () none (some (attachment \"C\" () \"D\" ((bool true)))) ())\n"
#guard match parseSource defaultSyntaxDepth "module M() conforms a::C() using b::P() {}" with
  | .ok [.module _ _ _ _ (some a) _] => a.pos == Pos.root 1 12 && a.contract.pos == Pos.root 1 24
  | _ => false
#guard fails "module M() conforms a::b::c::C() using P() {}" .S004 1 28
#guard fails "module M() conforms C using P() {}" .S001 1 23
#guard fails "module M() conforms C() P() {}" .S001 1 25
#guard fails "module M() conforms C() using P {}" .S001 1 33
#guard fails "extern module M() domains(c) conforms C() using P() = \"m\" {}" .S004 1 30
#guard message "extern module M() conforms C() using P() = \"m\" {}" ==
  "an extern module takes no contract, because a design with an extern gets no certificate; " ++
    "remove the attachment"
/-! A syntax error in the attachment comes first, and an earlier `S004` of the extern wins. -/
#guard fails "extern module M() conforms C( using P() = \"m\" {}" .S001 1 31
#guard fails "extern module M(x) conforms C() using P() = \"m\" {}" .S004 1 16

/-! An extern module (slice 5b): no parameters, a `domains` clause, a key, and a body. -/
#guard dump "extern module M() domains(clk) = \"v::m\" {\ninput a: Bool;\n}" ==
  "(extern \"M\" (some (\"clk\")) \"v::m\" ((input \"a\" none (name \"Bool\") none)))\n"
#guard dump "extern module M() domains() = \"m\" {}" == "(extern \"M\" (some ()) \"m\" ())\n"
#guard fails "extern module M(comptime N: Nat) = \"m\" {}" .S004 1 16
#guard fails "extern module M(" .S004 1 16
#guard fails "extern module M() = m {}" .S001 1 21
#guard fails "extern module M() {}" .S001 1 19
#guard fails "extern x;" .S001 1 8
/-! "Extern without module" (F66): the token after `extern`, also `fn`. -/
#guard fails "extern fn f() -> T;" .S001 1 8
#guard message "extern fn f() -> T;" ==
  "`extern` declares only an extern module; write `extern module`"
#guard fails "pub extern fn f() -> T;" .S001 1 12
/-! "Extern port form": an index, an `as` key, an array type, or a tuple type, also nested. -/
#guard fails "extern module M() = \"m\" {\ninput a[0]: Bool;\n}" .S004 2 1
#guard fails "extern module M() = \"m\" {\noutput a: Bool as \"b\";\n}" .S004 2 1
#guard fails "extern module M() = \"m\" {\ninput a: Bool;\ninput b: [Bool; 2];\n}" .S004 3 1
#guard fails "extern module M() = \"m\" {\ncomptime if (c) {} else {\noutput b: (Bool, Bool);\n}\n}"
  .S004 3 1
#guard fails "extern module M() = \"m\" {\n{\ncomptime for i in 0..2 {\ninput q: [T; 1];\n}\n}\n}"
  .S004 4 1
#guard (parseSource defaultSyntaxDepth
  "extern module M() = \"m\" {\ninput a: (Bool);\ninput b: UInt[8];\n}").toBool
/-! A syntax error in the body comes before "Extern port form". -/
#guard fails "extern module M() = \"m\" {\ninput a[0]: Bool;\nx $;\n}" .S001 3 3
#guard fails "import a;" .S001 1 9
#guard fails "import a as b" .S001 1 14
#guard fails "import a as b::c;" .S001 1 14
#guard fails "import a::b;" .S001 1 12
#guard fails "import a::b as c;" .S004 1 9
#guard fails "import a::b::c as d;" .S004 1 9
#guard fails "import a::b as c" .S004 1 9
#guard message "import a::b as c;" == Parse.importPathText "a" "c"
#guard Parse.importPathText "a" "c" == "an import names one dependency in this slice, not a " ++
  "path; write the alias of the dependency, as in `import a as c;`"

/-! A function type is a list that closes with `)`, so its text names both tokens. -/
#guard message "fn f(g: fn (x: Nat) -> Nat) -> Nat {}" == "expected `,` or `)`"

/-!
The parameters, the `domains` clause, and the payload types are lists that close with `)`, and
the fields and the variants are lists that close with `}`. After an element, each text names both
tokens.
-/
#guard message "fn f(a: Nat b: Nat) -> Nat {}" == "expected `,` or `)`"
#guard message "module M(comptime a: Nat comptime b: Nat) {}" == "expected `,` or `)`"
#guard message "struct P(comptime a: Nat;) {}" == "expected `,` or `)`"
#guard message "module M() domains(a b) {}" == "expected `,` or `)`"
#guard message "enum E: T { A(Nat Nat) = 0 }" == "expected `,` or `)`"
#guard message "struct P { a: Nat b: Nat }" == "expected `,` or `}`"
#guard message "enum E: T { A = 0 B = 1 }" == "expected `,` or `}`"

/-! The text "`as` on an indexed port" names the family in its fix. -/
#guard message (ctBody "output o[0]: T as k;") == Parse.asIndexedText "o"
#guard Parse.asIndexedText "o" == "an indexed port takes no `as` key; declare a scalar port " ++
  "with `as PortKey(\"o\", true, k)`"

/-!
An enum (slice 3): the tag type, and each variant with its payload types and its tag value. A
`,` can end the variants and the payload types. `A` and `A()` give one variant. A variant
without a tag value is `S001`. An enum with parameters is `S004` at its `(`.
-/
#guard dump "enum Op: UInt[2] { Add = 0, Load(UInt[8]) = 1, Pair(Bool, UInt[4],) = 2, }" ==
  "(enum \"Op\" (index (name \"UInt\") ((num 2))) ((variant \"Add\" () (num 0)) " ++
  "(variant \"Load\" ((index (name \"UInt\") ((num 8)))) (num 1)) " ++
  "(variant \"Pair\" ((name \"Bool\") (index (name \"UInt\") ((num 4)))) (num 2))))\n"
#guard dump "enum E: UInt[1] {}" == "(enum \"E\" (index (name \"UInt\") ((num 1))) ())\n"
#guard dump "enum E: T { A() = 0 }" == dump "enum E: T { A = 0 }"
#guard dump "enum E: T { A = N + 1 }" ==
  "(enum \"E\" (name \"T\") ((variant \"A\" () (binary add (name \"N\") (num 1)))))\n"
#guard fails "enum E: T { A }" .S001 1 15
#guard fails "enum E: T { A(B) }" .S001 1 18
#guard fails "enum E: T { A = 0 B = 1 }" .S001 1 19
#guard fails "enum E: T { A = 0,, }" .S001 1 19
#guard fails "enum E { A = 0 }" .S001 1 8
#guard fails "enum E: T { A(,) = 0 }" .S001 1 15
#guard fails "enum E(comptime W: Nat): T { A = 0 }" .S004 1 7
#guard fails "module M() {}\nenum E(): T {}" .S004 2 7
#guard message "enum E(T): U {}" ==
  "an enum has no parameters; remove the parameters, and give each payload a fixed type"

/-!
A path `E::V` or `a::E::V` is a primary, and a path with arguments is a call of it. A path has
two or three parts in an expression, in a type, and at the module of an `instance`. A third `::`
is `S004` "Path of four parts" at it.
-/
#guard ex "Op::Add" == "(path \"Op\" \"Add\")"
#guard ex "Op::Load(x, 1)" == "(call (path \"Op\" \"Load\") ((name \"x\") (num 1)))"
#guard ex "Op::Load()" == "(call (path \"Op\" \"Load\") ())"
#guard ex "-a::b" == "(unary neg (path \"a\" \"b\"))"
#guard ex "x+a::f(1)" ==
  "(binary add (name \"x\") (call (path \"a\" \"f\") ((num 1))))"
#guard ex "a::b.c" == "(field (path \"a\" \"b\") \"c\")"
#guard ex "a::b == c::d" == "(binary eq (path \"a\" \"b\") (path \"c\" \"d\"))"
#guard ex "a::b::c" == "(path \"a\" \"b\" \"c\")"
#guard ex "a::b::c(1)" == "(call (path \"a\" \"b\" \"c\") ((num 1)))"
#guard ex "a::b::c.d" == "(field (path \"a\" \"b\" \"c\") \"d\")"
#guard ex "a::b::c::d" == "error S004 1:21"

#guard ex "a::b::c::" == "error S004 1:21"
#guard ex "a::b::" == "error S001 1:20"
#guard ex "a::b::1" == "error S001 1:20"
#guard ex "a::(b)" == "error S001 1:17"
#guard ex "a::1" == "error S001 1:17"
#guard ex "a::" == "error S001 1:17"
#guard st "Op::Load(x);" == "(expr (call (path \"Op\" \"Load\") ((name \"x\"))))"
#guard st "let y = Op::Add;" == "(local false \"y\" none (path \"Op\" \"Add\"))"
#guard stFails "Op::Add = 1;" .S001 9
#guard stFails "Op::Add.x := 1;" .S001 11
#guard st "let y: a::T = 1;" == "(local false \"y\" (some (path \"a\" \"T\")) (num 1))"
#guard st "let y: a::E::V = 1;" ==
  "(local false \"y\" (some (path \"a\" \"E\" \"V\")) (num 1))"
#guard !(dump "fn f(x: a::T) -> T::U {}").startsWith "error"
#guard fails "fn f() -> a::b::c::d {}" .S004 1 18
#guard fails "fn f() -> a:: {}" .S001 1 15
#guard st "instance u = p::M();" == "(inst \"u\" (path \"p\" \"M\") () none)"
#guard st "instance u = a::b::M(1);" == "(inst \"u\" (path \"a\" \"b\" \"M\") ((num 1)) none)"
#guard stFails "instance u = a::b::c::M();" .S004 21
#guard stFails "instance u = p::(M)();" .S001 17
#guard message "const X: T = a::b::c::d;" == Parse.fourPartsText
#guard message (ctBody "instance u = a::b::c::M();") == Parse.fourPartsText
#guard Parse.fourPartsText == "a path has at most three parts in this slice, for example " ++
  "`a::E::V`; name the item through its import"

/-!
The function of a receiver call is a name or a path of two or three parts (ADR 0046). A path
needs the `(` right after it: another token is `S001` "expected `(`" at that token. A token
other than a name after a `::` is `S001` "expected a name", and a fourth part is `S004` at the
third `::`. A selector stays a number, so `t.0::f(x)` is `S001` at the `::`. A keyword is no
name after the dot.
-/
#guard ex "insn.b::bits(7, 5)" ==
  "(method (name \"insn\") (path \"b\" \"bits\") ((num 7) (num 5)))"
#guard ex "x.std::prelude::resize(T)" ==
  "(method (name \"x\") (path \"std\" \"prelude\" \"resize\") ((name \"T\")))"
#guard ex "x.b::f().b::g(1)" ==
  "(method (method (name \"x\") (path \"b\" \"f\") ()) (path \"b\" \"g\") ((num 1)))"
#guard ex "b::f(x).b::g()[0]" ==
  "(index (method (call (path \"b\" \"f\") ((name \"x\"))) (path \"b\" \"g\") ()) ((num 0)))"
#guard ex "x.y.b::f(1).z" ==
  "(field (method (field (name \"x\") \"y\") (path \"b\" \"f\") ((num 1))) \"z\")"
#guard ex "t.0.b::f()" == "(method (select (name \"t\") 0) (path \"b\" \"f\") ())"
#guard ex "x.b::f" == "error S001 1:20"
#guard message "const X: T = x.b::f;" == "expected `(`"
#guard ex "x.b::f[3]" == "error S001 1:20"
#guard message "const X: T = x.b::f[3];" == "expected `(`"
#guard ex "x.b::f.g()" == "error S001 1:20"
#guard ex "x.b::(1)" == "error S001 1:19"
#guard message "const X: T = x.b::(1);" == "expected a name"
#guard ex "x.a::b::c::d()" == "error S004 1:23"
#guard message "const X: T = x.a::b::c::d();" == Parse.fourPartsText
#guard ex "t.0::f(x)" == "error S001 1:17"
#guard ex "x.in(1)" == "error S001 1:16"
#guard ex "x.b::in(1)" == "error S001 1:19"
#guard stFails "x.b::f() = 1;" .S001 10
#guard match parseSource defaultSyntaxDepth "const X: T = x.a::E::f(1).b::g()[0].std::h();" with
  | .ok items => roundtrip items
  | .error _ => false

/-!
A `match` (slice 3) is an expression at the level of `if`, also as an argument. Each pattern
kind, a negative literal, binders with `_`, and a trailing `,`. `E::V()` is the pattern `E::V`.
A `match` can have zero arms. An operand of an operator needs parentheses around it.
-/
#guard ex ("match (x) { 0 => 1, -3 => 2, true => a, false => b, Op::Add => 3, " ++
    "Op::Load(v) => v, Op::Pair(a, _,) => a, _ => 2, }") ==
  "(match (name \"x\") ((arm (int false 0) (num 1)) (arm (int true 3) (num 2)) " ++
  "(arm (bool true) (name \"a\")) (arm (bool false) (name \"b\")) " ++
  "(arm (variant \"Op\" \"Add\" ()) (num 3)) " ++
  "(arm (variant \"Op\" \"Load\" ((some \"v\"))) (name \"v\")) " ++
  "(arm (variant \"Op\" \"Pair\" ((some \"a\") none)) (name \"a\")) (arm (wild) (num 2))))"
#guard ex "match (x) { Op::Add() => 1 }" == ex "match (x) { Op::Add => 1 }"
#guard ex "match (x) {}" == "(match (name \"x\") ())"
#guard ex "match (x) { _ => match (y) { _ => 1 } }" ==
  "(match (name \"x\") ((arm (wild) (match (name \"y\") ((arm (wild) (num 1)))))))"
#guard ex "if (match (x) { _ => c }) { 1 } else { 2 }" ==
  "(cond (match (name \"x\") ((arm (wild) (name \"c\")))) (num 1) (num 2))"
#guard ex "f(match (x) { _ => 1 })" ==
  "(call (name \"f\") ((match (name \"x\") ((arm (wild) (num 1))))))"
#guard ex "a + (match (x) { _ => 1 })" ==
  "(binary add (name \"a\") (match (name \"x\") ((arm (wild) (num 1)))))"
#guard st "return match (x) { _ => 0 };" ==
  "(ret (some (match (name \"x\") ((arm (wild) (num 0))))))"
#guard st "match (x) { _ => 0 };" == "(expr (match (name \"x\") ((arm (wild) (num 0)))))"
#guard stFails "let match = 1;" .S001 5
#guard ex "a + match (x) { _ => 1 }" == "error S001 1:18"
#guard ex "match (x) { _ => 1 } + 1" == "error S001 1:35"
#guard ex "a => b" == "error S001 1:16"
#guard ex "match x { _ => 1 }" == "error S001 1:20"
#guard ex "match (x) { 1 => 1 2 => 3 }" == "error S001 1:33"
#guard ex "match (x) { 1 => 1,, }" == "error S001 1:33"
#guard ex "match (x) { _ => 1 " == "error S001 1:33"

/-!
`S001` in a pattern is at the first token that is not valid, with the text of section 6.2.
These are a bare name, a nested pattern, an expression, a range, and a `-` without a
number. The variant name `_` has its own text. A pattern path has two or three parts, and a
third `::` is `S004` "Path of four parts", as in an expression.
-/
#guard ex "match (x) { a => 1 }" == "error S001 1:28"
#guard ex "match (x) { E::V(F::W) => 1 }" == "error S001 1:32"
#guard ex "match (x) { E::V(1) => 1 }" == "error S001 1:31"
#guard ex "match (x) { E::V(a b) => 1 }" == "error S001 1:33"
#guard ex "match (x) { E::1 => 1 }" == "error S001 1:29"
#guard ex "match (x) { (1) => 1 }" == "error S001 1:26"
#guard ex "match (x) { 1 + 2 => 1 }" == "error S001 1:28"
#guard ex "match (x) { 1..3 => 1 }" == "error S001 1:27"
#guard ex "match (x) { - x => 1 }" == "error S001 1:28"
#guard ex "match (x) { _::V => 1 }" == "error S001 1:27"
#guard ex "match (x) { a::E::V(b) => b }" ==
  "(match (name \"x\") ((arm (variant \"a\" \"E\" \"V\" ((some \"b\"))) (name \"b\"))))"
#guard ex "match (x) { E::V::W::X => 1 }" == "error S004 1:33"
#guard ex "match (x) { E::V::_ => 1 }" == "error S001 1:32"
#guard ex "match (x) { E::_ => 1 }" == "error S001 1:29"
#guard ex "match (x) { E::_(a) => 1 }" == "error S001 1:29"
#guard message "const X: T = match (x) { E::_ => 1 };" == Parse.variantWildText
#guard Parse.variantWildText == "a variant pattern names a variant, not `_`; write `_` alone " ++
  "to match each other value"

/-!
An arm can list patterns with a `|` between two (ADR 0054). A `|` after `=>` is the bit OR of the
value. No `|` comes before the first pattern or after the last. In a list of two or more
patterns, the first `_` or binder in source order is `S001` at it, with its own text. These
checks run at the `=>`, so a syntax error inside the list comes first. A `,` ends an arm, so it
does not separate patterns.
-/
#guard ex "match (x) { 1 | 2 => 1 }" ==
  "(match (name \"x\") ((arm ((int false 1) (int false 2)) (num 1))))"
#guard ex "match (x) { -1 | 0 | 0x7 => a | b, _ => 0 }" ==
  "(match (name \"x\") ((arm ((int true 1) (int false 0) (int false 7)) " ++
    "(binary or (name \"a\") (name \"b\"))) (arm (wild) (num 0))))"
#guard ex "match (x) { E::V(_) | a::E::W | true => 1 }" ==
  "(match (name \"x\") ((arm ((variant \"E\" \"V\" (none)) (variant \"a\" \"E\" \"W\" ()) " ++
    "(bool true)) (num 1))))"
#guard ex "match (x) { E::V(a) => a, _ => 0 }" ==
  "(match (name \"x\") ((arm (variant \"E\" \"V\" ((some \"a\"))) (name \"a\")) " ++
    "(arm (wild) (num 0))))"
#guard ex "match (x) { | 1 => 1 }" == "error S001 1:26"
#guard ex "match (x) { 1 | => 1 }" == "error S001 1:30"
#guard ex "match (x) { 1 || 2 => 1 }" == "error S001 1:28"
#guard ex "match (x) { 0, 1 => 1 }" == "error S001 1:27"
#guard ex "match (x) { 1 | _ => 1 }" == "error S001 1:30"
#guard ex "match (x) { _ | 1 => 1 }" == "error S001 1:26"
#guard ex "match (x) { E::V(a) | E::W => 1 }" == "error S001 1:31"
#guard ex "match (x) { E::V(_) | E::W(_, b) => 1 }" == "error S001 1:44"
#guard ex "match (x) { E::V(a) | _ => 1 }" == "error S001 1:31"
#guard ex "match (x) { _ | 1 + 2 => 1 }" == "error S001 1:32"
#guard message "const X: T = match (x) { 1 | _ => 1 };" == Parse.wildListText
#guard message "const X: T = match (x) { _ | 1 => 1 };" == Parse.wildListText
#guard message "const X: T = match (x) { E::V(a) | _ => 1 };" == Parse.binderListText
#guard message "const X: T = match (x) { | 1 => 1 };" == Parse.patternText
#guard message "const X: T = match (x) { 1 | => 1 };" == Parse.patternText
#guard message "const X: T = match (x) { _ | 1 + 2 => 1 };" == Parse.patternText
#guard Parse.wildListText == "the pattern `_` matches each other value, so it stands alone in " ++
  "its arm; remove `_` or the other patterns of the arm"
#guard Parse.binderListText == "a pattern of a list binds no name; write `_` for each payload " ++
  "value, or give the variant its own arm"

/-! A list of 10,000 patterns parses in a loop. -/
def longList (n : Nat) : String :=
  "match (x) { " ++ " | ".intercalate ((List.range n).map toString) ++ " => 1, _ => 0 }"
#guard (ex (longList 10000)).startsWith "(match (name \"x\") ((arm ((int false 0) (int false 1) "
#guard message "const X: T = match (x) { a => 1 };" == Parse.patternText
#guard message "const X: T = match (x) { E::V::W::X => 1 };" == Parse.fourPartsText
#guard Parse.patternText == "expected a pattern: an integer, `true`, `false`, `E::V(..)`, " ++
  "or `_`; compare with a constant in an `if`"

/-!
A `fn` without `comptime` parses a port (F37), also in a nested block, and each other statement:
a resource, an instance, and a `:=`.
-/
def plainBody (s : String) : String := "fn f() -> T {\n" ++ s ++ "\n}"
#guard (parseSource defaultSyntaxDepth
  (plainBody "input i: Bool;\noutput o: Bool as \"q\";")).toBool
#guard (parseSource defaultSyntaxDepth
  (plainBody "let x = 1;\n{\ncomptime if (c) { input i[0]: Bool; }\n}")).toBool
#guard (parseSource defaultSyntaxDepth
  (plainBody "comptime for i in 0..2 {\noutput o: Bool as \"o\" + str(i);\n}")).toBool
#guard (parseSource defaultSyntaxDepth (plainBody "let x = 1;\nx = 2;\nreturn x;")).toBool
#guard (parseSource defaultSyntaxDepth (plainBody
  "reg r: Bool = false;\nwire w: Bool;\nmem m: [Bool; 4];\ninstance u = M();\nw := r;")).toBool
#guard (parseSource defaultSyntaxDepth (plainBody
  "let x = 1;\n{\ncomptime if (c) { wire w: Bool; }\n}")).toBool
#guard (parseSource defaultSyntaxDepth (plainBody
  "comptime for i in 0..2 {\nreg r: Bool = false;\n}")).toBool
#guard (parseSource defaultSyntaxDepth (ctBody "input i: Bool;\nreturn 1;")).toBool
#guard (parseSource defaultSyntaxDepth (ctBody "wire w: Bool;\nreturn 1;")).toBool
#guard (parseSource defaultSyntaxDepth "module M() {\nwire w: Bool;\n}").toBool
#guard (parseSource defaultSyntaxDepth "module M() {\nmem m: [Bool; 4];\n}").toBool
#guard st "@field(a, 0) = 1;" == "(assign (builtin field ((name \"a\") (num 0))) (num 1))"
#guard st "@field(a, b) = 1;" == "(assign (builtin field ((name \"a\") (name \"b\"))) (num 1))"
#guard ex "@typeInfo(a, b)" == "error S001 1:15"
#guard ex "@TypeOf(a.b, c)" == "error S001 1:15"
#guard ex "(f(a, b))" == "(call (name \"f\") ((name \"a\") (name \"b\")))"
#guard ex "@Struct(T)" == "(builtin Struct ((name \"T\")))"
#guard ex "@Struct()" == "error S001 1:15"
#guard ex "@Struct(a, b)" == "error S001 1:15"
#guard ex "@ports(M)" == "(builtin ports ((name \"M\")))"
#guard ex "@field(x, \"f\")" == "(builtin field ((name \"x\") (str \"f\")))"
#guard ex "@TypeOf(x)" == "(builtin TypeOf ((name \"x\")))"
#guard ex "@TypeOf(f(a, b), (c)), d)" == "error S001 1:15"

/-!
A struct, with and without parameters, and a `type` alias at an item and at a statement. A
struct without parentheses and a struct with `()` have no parameters. A `,` can end the fields.
-/
#guard dump "struct P(comptime W: Nat) { a: UInt[W], b: Bool, }" ==
  "(struct \"P\" ((param comptime \"W\" (name \"Nat\"))) ((structfield \"a\" " ++
  "(index (name \"UInt\") ((name \"W\")))) (structfield \"b\" (name \"Bool\"))))\n"
#guard dump "struct P {}" == "(struct \"P\" () ())\n"
#guard dump "struct P() {}" == "(struct \"P\" () ())\n"
#guard dump "struct P(comptime A: Nat, comptime B: Type,) { a: [T; A] }" ==
  "(struct \"P\" ((param comptime \"A\" (name \"Nat\")) (param comptime \"B\" (name \"Type\"))) " ++
  "((structfield \"a\" (array (name \"T\") (name \"A\")))))\n"
#guard dump "type A = [UInt[8]; 4];" ==
  "(alias \"A\" (array (index (name \"UInt\") ((num 8))) (num 4)))\n"
#guard st "type A = (T, U);" == "(alias \"A\" (tuple ((name \"T\") (name \"U\"))))"
#guard dump "fn f() -> T { type A = T; }" ==
  "(fn false \"f\" () (name \"T\") ((alias \"A\" (name \"T\"))))\n"
#guard match parseSource defaultSyntaxDepth "struct P(comptime W: Nat) {\n  a: T,\n}" with
  | .ok [.struct p n [q] none [.field f]] =>
    p == Pos.root 1 1 && n.pos == Pos.root 1 8 && q.pos == Pos.root 1 10 &&
      q.name.pos == Pos.root 1 19 && f.name.pos == Pos.root 2 3
  | _ => false
#guard match parseSource defaultSyntaxDepth "\ntype A = T;" with
  | .ok [.alias p n (.name q _)] => p == Pos.root 2 1 && n.pos == Pos.root 2 6 && q == Pos.root 2 10
  | _ => false
#guard match parseSource defaultSyntaxDepth (ctBody "  type A = T;") with
  | .ok [.fn _ _ _ _ _ [.alias p n _]] => p == Pos.root 2 3 && n.pos == Pos.root 2 8
  | _ => false

/-!
A function parameter has the mode none, `comptime`, or `mut`. A `comptime fn` can have a `mut`
parameter.
-/
#guard dump "fn f(mut xs: L, comptime T: Type, x: T) -> T {}" ==
  "(fn false \"f\" ((param mut \"xs\" (name \"L\")) (param comptime \"T\" (name \"Type\")) " ++
  "(param none \"x\" (name \"T\"))) (name \"T\") ())\n"
#guard dump "comptime fn g(mut n: Nat) -> () {}" ==
  "(fn true \"g\" ((param mut \"n\" (name \"Nat\"))) (unit) ())\n"
#guard match parseSource defaultSyntaxDepth "fn f(x: T,\n  mut y: T) -> T {}" with
  | .ok [.fn _ _ _ [_, q] _ _] => q.pos == Pos.root 2 3 && q.name.pos == Pos.root 2 7
  | _ => false

/-!
`S001` at the second mark of a parameter, and at `mut` of a module or a struct parameter. The
parser expects the name after the first mark.
-/
#guard fails "fn f(comptime mut x: T) -> T {}" .S001 1 15
#guard fails "fn f(mut comptime x: T) -> T {}" .S001 1 10
#guard fails "fn f(mut mut x: T) -> T {}" .S001 1 10
#guard fails "fn f(comptime comptime x: T) -> T {}" .S001 1 15
#guard fails "fn f(x: T, mut: T) -> T {}" .S001 1 15
#guard fails "comptime fn f(comptime mut x: T) -> T {}" .S001 1 24
#guard fails "module M(comptime mut W: Nat) {}" .S001 1 19
#guard fails "struct P(comptime mut W: Nat) {}" .S001 1 19

/-!
`S001` at a struct and at an alias. A struct parameter without `comptime` is `S001` at its
name, and with `mut` it is `S001` at `mut`, as at a module.
-/
#guard fails "struct P(W: Nat) {}" .S001 1 10
#guard fails "struct P(mut W: Nat) {}" .S001 1 10
#guard fails "struct P(comptime W: Nat, V: Nat) {}" .S001 1 27
#guard fails "struct P(comptime W: Nat {}" .S001 1 26
#guard fails "struct P { a: T b: U }" .S001 1 17
#guard fails "struct P { a T }" .S001 1 14
#guard fails "struct P { a: T,, }" .S001 1 17
#guard fails "struct P { , }" .S001 1 12
#guard fails "struct P;" .S001 1 9
#guard fails "struct { }" .S001 1 8
#guard fails "struct P { a: T" .S001 1 16
#guard fails "type A = ;" .S001 1 10
#guard fails "type A: T;" .S001 1 7
#guard fails "type A = T" .S001 1 11
#guard fails "type A = 1;" .S001 1 10
#guard stFails "type A = T U;" .S001 12
/-! A call in a type position (slice 6a): the callee is the type before the `(`. -/
#guard dump "const A: f() = 0;" == "(const \"A\" (call (name \"f\") ()) (num 0))\n"
#guard dump "const A: a::f(x)[1](y,) = 0;" ==
  "(const \"A\" (call (index (call (path \"a\" \"f\") ((name \"x\"))) ((num 1))) " ++
    "((name \"y\"))) (num 0))\n"
#guard dump "const A: (fn () -> T)(x) = 0;" ==
  "(const \"A\" (call (fn () (name \"T\")) ((name \"x\"))) (num 0))\n"
#guard dump "const A: fn () -> T(x) = 0;" ==
  "(const \"A\" (fn () (call (name \"T\") ((name \"x\")))) (num 0))\n"
#guard dump "const A: (T, U)(x) = 0;" ==
  "(const \"A\" (call (tuple ((name \"T\") (name \"U\"))) ((name \"x\"))) (num 0))\n"
#guard fails "const A: f(x = 0;" .S001 1 14
#guard fails "const A: f(,) = 0;" .S001 1 12
#guard match parseSource defaultSyntaxDepth "const A: (f)(x)[1] = 0;" with
  | .ok [.const _ _ (.index p (.call q (.name r _) _) _) _] =>
    p == Pos.root 1 10 && q == Pos.root 1 10 && r == Pos.root 1 11
  | _ => false
#guard dump "struct P { a: T(x) }" ==
  "(struct \"P\" () ((structfield \"a\" (call (name \"T\") ((name \"x\"))))))\n"

/-! `S001`: the first token that does not match, a lexical error, or the end of the file. -/
#guard fails "x" .S001 1 1
#guard fails "comptime module M() {}" .S001 1 10
#guard fails "const N: T = ;" .S001 1 14
#guard fails "const N: T = 1" .S001 1 15
#guard fails "const N: T = 1\n" .S001 2 1
#guard fails "module M() {\n" .S001 2 1
#guard fails "module M(W: Nat) {}" .S001 1 10
#guard fails "module M(mut W: Nat) {}" .S001 1 10
#guard fails "module M() domains(a,,) {}" .S001 1 22
#guard fails "fn f() {}" .S001 1 8
#guard fails "const N: T[] = 1;" .S001 1 12
#guard fails "const N: T = @foo(1);" .S001 1 15
#guard fails "const N: T = f(1 2);" .S001 1 18
#guard fails "const N: T = 1 $ 2;" .S001 1 16
#guard stFails "f(x) = 1;" .S001 6
#guard stFails "(a) = 1;" .S001 5
#guard stFails "a + b = 1;" .S001 7
#guard stFails "comptime while (c) {}" .S001 10
#guard stFails "comptime if (c) {} else comptime if (d) {}" .S001 25

/-! The first error in position order: an `S001` before a lexical error, and back. -/
#guard fails "extern fn $" .S001 1 8
#guard fails "extern fn \"open" .S001 1 8
#guard fails "extern $" .S001 1 8
#guard message "extern $" == message "const N: T = $;"
#guard fails "const N: T = $; extern x;" .S001 1 14
#guard ex "@ports(a, $)" == "error S001 1:24"
#guard fails ("extern fn " ++ "".pushn '9' 20000) .S001 1 8
#guard fails ("const N: T = " ++ "".pushn '9' 20000 ++ " 1;") .S001 1 14

/-!
A small syntax depth of 64. Brackets nest at most 64 deep, and the 65th is `S001` at that
bracket. An outermost expression or type of height 65 is `S001` at its first token.
-/
def parens (n : Nat) : String := "".pushn '(' n ++ "x" ++ "".pushn ')' n
def negs (n : Nat) : String := "".pushn '-' n ++ "x"
def chain (n : Nat) : String := " + ".intercalate (List.replicate n "a")
def calls (n : Nat) : String := String.join (List.replicate n "f(") ++ "x" ++ "".pushn ')' n
def fields (n : Nat) : String := "x" ++ String.join (List.replicate n ".f")
def blocks (n : Nat) : String := "".pushn '{' n ++ "".pushn '}' n
def methods (n : Nat) : String := "x" ++ String.join (List.replicate n ".f()")
def fnChain (n : Nat) : String := String.join (List.replicate n "fn () -> ") ++ "T"

#guard (constValue (parens 64) 64).toBool
#guard ex (parens 65) 64 == "error S001 1:78"
#guard ex (parens 1000) 64 == "error S001 1:78"
#guard !((st (blocks 63) 64).startsWith "error")
#guard stFails (blocks 64) .S001 64 64
#guard stFails ("comptime if (c) " ++ blocks 64) .S001 80 64
#guard fails ("module M() " ++ blocks 64 ++ "\n" ++ "x") .S001 2 1 64
#guard !((st ("{ x[" ++ parens 61 ++ "]; }") 64).startsWith "error")
#guard stFails ("{ x[" ++ parens 62 ++ "]; }") .S001 66 64

#guard (constValue (negs 63) 64).toBool
#guard ex (negs 64) 64 == "error S001 1:14"
#guard (constValue (chain 64) 64).toBool
#guard ex (chain 65) 64 == "error S001 1:14"
#guard (constValue (calls 63) 64).toBool
#guard (constValue (methods 63) 64).toBool
#guard ex (methods 64) 64 == "error S001 1:14"
#guard stFails (methods 64 ++ ";") .S001 1 64
#guard (constValue (fnChain 63) 64).toBool
#guard ex (fnChain 64) 64 == "error S001 1:14"
#guard fails ("const A: " ++ fnChain 64 ++ " = 0;") .S001 1 10 64
#guard ex (calls 64) 64 == "error S001 1:14"
#guard ex ("y + " ++ negs 63) 64 == "error S001 1:14"
#guard ex ("g(" ++ chain 65 ++ ")") 64 == "error S001 1:14"
#guard fails ("const N: T[" ++ chain 65 ++ "] = 1;") .S001 1 10 64
#guard stFails ("y + " ++ negs 63 ++ ";") .S001 1 64
#guard stFails ("x.a = " ++ negs 64 ++ ";") .S001 7 64
#guard stFails (fields 64 ++ " = 1;") .S001 1 64
#guard stFails ("instance u = M(a, " ++ negs 64 ++ ");") .S001 19 64
#guard stFails ("let x: T[" ++ chain 65 ++ "] = 1;") .S001 8 64

/-!
The height check runs only after a parse without another error. Thus an earlier and a later
syntax error both win over a height error.
-/
def high : String := "const B: T = " ++ chain 65 ++ ";"
#guard fails ("const A: T = ;\n" ++ high) .S001 1 14 64
#guard fails (high ++ "\nconst A: T = ;") .S001 2 14 64
#guard fails (high ++ "\nconst A: T = $;") .S001 2 14 64
#guard fails (high ++ "\nconst A: T = " ++ parens 65 ++ ";") .S001 2 78 64
#guard fails (high ++ "\nextern fn x;") .S001 2 8 64
#guard fails (high ++ "\n" ++ high) .S001 1 14 64

/-! The message of the first parse error. A message of the syntax depth names its flag. -/
def parseMsg (s : String) (depth : Nat) : String :=
  match parseSource depth s with
  | .error e => e.msg
  | .ok _ => "no error"

#guard parseMsg high 64 == "an expression or a type is higher than 64 levels; raise --syntax-depth"
#guard parseMsg ("const A: T = " ++ parens 65 ++ ";") 64 ==
  "brackets nest deeper than 64 levels; raise --syntax-depth"

/-! The default syntax depth: depth and height 4096 pass, and 4097 fails. -/
def elifs (n : Nat) : String :=
  String.join (List.replicate n "if (c) { x } else { ") ++ "x" ++ "".pushn '}' n
#guard (constValue (parens 4096)).toBool
#guard ex (parens 4097) == "error S001 1:4110"
#guard !((st (blocks 4095)).startsWith "error")
#guard stFails (blocks 4096) .S001 4096
#guard (constValue (chain 4096)).toBool
#guard ex (chain 4097) == "error S001 1:14"
#guard ex (chain 5000) == "error S001 1:14"
#guard (constValue (negs 4095)).toBool
#guard ex (negs 5000) == "error S001 1:14"
#guard (constValue (elifs 4095)).toBool
#guard ex (elifs 4096) == "error S001 1:14"
#guard (constValue (fields 4095)).toBool
#guard ex (fields 4096) == "error S001 1:14"
#guard (constValue (methods 4095)).toBool
#guard ex (methods 4096) == "error S001 1:14"
#guard (constValue (fnChain 4095)).toBool
#guard ex (fnChain 4096) == "error S001 1:14"

/-!
An `else` arm is a block or the next `if` (ADR 0053). The chain gives the node of the nested
form, so the dumps are equal. The last `else` is not optional. A token after `else` that is not
`{` and not `if` is `S001` "expected `{` or `if`". The `else` of a `comptime if` stays a block.
-/
def nest2 : String := "if (a) { x } else { if (b) { y } else { z } }"
#guard ex "if (a) { x } else if (b) { y } else { z }" ==
  "(cond (name \"a\") (name \"x\") (cond (name \"b\") (name \"y\") (name \"z\")))"
#guard ex "if (a) { x } else if (b) { y } else { z }" == ex nest2
#guard ex "if (a) { 1 } else if (b) { 2 } else if (c) { 3 } else { 0 }" ==
  ex "if (a) { 1 } else { if (b) { 2 } else { if (c) { 3 } else { 0 } } }"
#guard ex "if (a) { x } else if (b) { y } else { if (c) { z } else { w } }" ==
  ex "if (a) { x } else { if (b) { y } else { if (c) { z } else { w } } }"
#guard ex "(if (a) { 1 } else if (b) { 2 } else { 3 }) + 1" ==
  ex ("(" ++ "if (a) { 1 } else { if (b) { 2 } else { 3 } }) + 1")
#guard ex "f(if (a) { 1 } else if (b) { 2 } else { 3 })" ==
  ex "f(if (a) { 1 } else { if (b) { 2 } else { 3 } })"
#guard ex "if (if (a) { b } else if (c) { d } else { e }) { 1 } else if (g) { 2 } else { 3 }" ==
  ex "if (if (a) { b } else { if (c) { d } else { e } }) { 1 } else { if (g) { 2 } else { 3 } }"
#guard st "y := if (a) { x } else if (b) { y } else { z };" == st ("y := " ++ nest2 ++ ";")
#guard st "if (a) { x } else if (b) { y } else { z };" == st (nest2 ++ ";")
#guard dump "const X: T = if (a) { 1 } else if (b) { 2 } else { 3 };" ==
  dump "const X: T = if (a) { 1 } else { if (b) { 2 } else { 3 } };"
-- The inner node keeps the position of its own `if`, as in the nested form.
#guard (match constValue "if (a) { x } else if (b) { y } else { z }" with
  | .ok (.cond p _ _ (.cond q _ _ _)) => p == Pos.root 1 14 && q == Pos.root 1 32
  | _ => false)
#guard ex "if (a) { x } else if (b) { y }" == "error S001 1:44"
#guard message "const X: T = if (a) { x } else if (b) { y };" == "expected `else`"
#guard ex "if (a) { x } else 0" == "error S001 1:32"
#guard message "const X: T = if (a) { x } else 0;" == "expected `{` or `if`"
#guard ex "if (a) { x } else if (b) { y } else 0" == "error S001 1:50"
#guard message "const X: T = if (a) { x } else if 0;" == "expected `(`"
#guard ex "if (a) { x } else if (b) { y } else if" == "error S001 1:52"
#guard ex "if (a) { x } else if (b) { y } else { z } + 1" == "error S001 1:56"
#guard stFails "comptime if (c) {} else if (d) {}" .S001 25
#guard message (ctBody "comptime if (c) {} else if (d) {}") == Parse.ctElseIfText
#guard Parse.ctElseIfText ==
  "the `else` of a `comptime if` is a block; write `else { comptime if (c) { ... } }`"
#guard (st "comptime if (c) {} else { comptime if (d) {} }").startsWith "(ctif"

/-!
A chain of `n` conditions has the height `n + 1`. The parser reads its links in a loop. A chain
above the syntax depth is `S001` "Expression height" at its first `if`, also at the depth 65536.
The parse has no deep recursion. The build runs these tests in the interpreter. Thus the chain
here has 100,000 links. The binary `silicon-check` reads a chain of 1,000,000 links in the same
loop.
-/
def elseIfs (n : Nat) : String :=
  "if (c) { x }" ++ String.join (List.replicate (n - 1) " else if (c) { x }") ++ " else { x }"
#guard ex (elseIfs 63) 64 == ex (elifs 63) 64
#guard ex (elseIfs 64) 64 == "error S001 1:14"
-- A nested form of N levels has the height error too. From N + 1 levels, and inside other
-- brackets, it passes the bracket depth where the chain parses.
#guard ex (elifs 64) 64 == "error S001 1:14"
#guard ex (elifs 65) 64 == "error S001 1:1297"
#guard (constValue ("".pushn '(' 62 ++ elseIfs 63 ++ "".pushn ')' 62) 64).toBool
#guard ex ("".pushn '(' 62 ++ elifs 63 ++ "".pushn ')' 62) 64 == "error S001 1:119"
#guard ex (elseIfs 4000) == ex (elifs 4000)
#guard (constValue (elseIfs 4095)).toBool
#guard ex (elseIfs 4096) == "error S001 1:14"
#guard ex (elseIfs 4100) == "error S001 1:14"
#guard parseMsg ("const X: T = " ++ elseIfs 4100 ++ ";") defaultSyntaxDepth ==
  "an expression or a type is higher than 4096 levels; raise --syntax-depth"
#guard ex (elseIfs 100000) == "error S001 1:14"
#guard ex (elseIfs 100000) 65536 == "error S001 1:14"

/-! A raised syntax depth accepts a deeper input. -/
#guard (constValue (parens 10000) 20000).toBool
#guard (constValue (chain 10000) 20000).toBool

/-!
The parse is linear. A quadratic look ahead makes these inputs too slow for the build. Each
statement starts with a name or a `(`.
-/
def body (n : Nat) (s : String) : String :=
  "fn f() -> T {\n" ++ String.join (List.replicate n s) ++ "}"
#guard (parseSource defaultSyntaxDepth (body 20000 "x;\n")).toBool
#guard (parseSource defaultSyntaxDepth (body 20000 "(x);\n")).toBool
#guard (parseSource defaultSyntaxDepth (body 10000 "x.a = (f(y, z));\n")).toBool
#guard (parseSource defaultSyntaxDepth (body 10000 "x[i].0 = ((y,), [z, ()]);\n")).toBool
#guard (parseSource defaultSyntaxDepth (body 10000 "x = [[(T, U); 2]; 3]();\n")).toBool
#guard (parseSource defaultSyntaxDepth (body 10000 "x.f(y).g(z.h());\n")).toBool
#guard ex ("".pushn '[' 4000 ++ "0" ++ String.join (List.replicate 4000 "; 1]")) ==
  "error S001 1:4014"

/-! The parser reads the text of the printer back to the same AST. -/
def p : Pos := Pos.root 1 1
def nm (s : String) : Ident := ⟨p, s⟩
def n (v : Nat) : Expr := .num p v
def v (s : String) : Expr := .name p s
def t (s : String) : TypeExpr := .name p s
def bin (op : BinOp) (l r : Expr) : Expr := .binary p op l r
def uint (w : Expr) : TypeExpr := .index p (t "UInt") [w]

def exprs : List Expr :=
  [bin .sub (bin .sub (v "a") (v "b")) (v "c"), bin .sub (v "a") (bin .sub (v "b") (v "c")),
   bin .lt (bin .lt (v "a") (v "b")) (v "c"), bin .eq (v "a") (bin .shl (v "b") (n 1)),
   bin .mul (bin .add (v "a") (v "b")) (.unary p .neg (.unary p .neg (v "x"))),
   bin .addw (v "a") (.cond p (.cond p (v "c") (v "d") (v "e")) (v "x") (v "y")),
   .unary p .not (bin .lor (v "a") (bin .land (v "b") (v "c"))),
   .call p (.index p (v "UInt") [n 8, v "W"]) [.str p "q\"\n", .bool p false],
   .field p (.unary p .inv (v "x")) (nm "y"), .index p (bin .add (v "a") (v "b")) [n 0]]

def counter : Item :=
  .module p (nm "Counter") [⟨p, .comptime, nm "W", t "Nat"⟩] (some [nm "clk"]) none
    [.input p (nm "en") .scalar (t "Bool") none, .output p (nm "q") .scalar (uint (v "W")) none,
     .reg p (nm "r") (uint (v "W")) none (some (n 0)), .wire p (nm "w") (t "Bool") none,
     .connect p (v "q") (v "r"), .connect p (.field p (v "u") (nm "d")) (v "w"),
     .inst p (nm "u") [] (nm "Child") [bin .add (v "W") (n 1)] none,
     .expr p (.cond p (v "en") (n 1) (n 0)),
     .ctFor p (nm "i") (n 0) (v "W") [.block p [], .ctIf p (v "c") [] (some [])]]

def helper : Item :=
  .fn p true (nm "g") [⟨p, .comptime, nm "n", t "Nat"⟩, ⟨p, .none, nm "x", uint (n 8)⟩] (t "Nat")
    [.local p true (nm "y") (some (t "Nat")) (v "n"), .local p false (nm "z") none (n 1),
     .assign p (v "y") (bin .add (v "y") (v "z")),
     .ctIf p (v "b") [.ret p (some (v "y"))] none, .ret p none]

#guard exprs.all fun e => roundtrip [.const p (nm "X") (t "T") e]
#guard roundtrip [counter, helper, .const p (nm "N") (uint (n 4)) (n 3)]
#guard roundtrip [.module p (nm "C") [] (some []) none [], .module p (nm "D") [] none none []]
#guard roundtrip
  [.module p (nm "M") [] none none [.mem p (nm "m") (uint (n 8)) (bin .add (v "N") (n 1)) none]]
#guard roundtrip []
#guard roundtrip [.alias p (nm "R") (.builtin p (.struct (v "fs"))),
  .const p (nm "X") (.index p (.builtin p (.typeOf (v "a"))) [n 8]) (.builtin p (.struct (v "fs"))),
  .fn p false (nm "f") [⟨p, .none, nm "x", .builtin p (.typeOf (v "a"))⟩]
    (.tuple p [.builtin p (.typeInfo (v "T")), .array p (.builtin p (.field (v "a") (n 0))) (n 2)])
    [.local p false (nm "y") (some (.builtin p (.struct (.array p [])))) (v "x")]]

/-! Parse, print, and parse again. The second parse gives the AST of the first. -/
def reparse (s : String) : Bool :=
  match parseSource defaultSyntaxDepth s with
  | .ok items => roundtrip items
  | .error _ => false

#guard reparse "const X: T = (a.b)(x);"
#guard reparse "const X: T = ((a.b)(x).c)(y)[0];"
#guard reparse "fn f() -> T { (a.b)(x); return -(a.b)(x).c; }"
#guard reparse "const X: T = 1.f + --x - -(if (c) { a } else { b }).g + (\"s\".h)(1)[2];"
#guard reparse "fn f() -> T { x.a.b = y; comptime for i in a.b .. c {} (x)(y); }"
#guard reparse "fn f() -> T { x[i].0.b = (y,); t.1[f(())] := [[], (a, b)]; t.0(x); }"
#guard reparse "const X: ((T,), [U[2]; 3], ()) = 0;"
#guard reparse "struct P(comptime W: Nat,) { a: UInt[W], b: [(T, ()); W + 1], } struct Q() {}"
#guard reparse "type A = [UInt[8]; 4]; fn f() -> T { type B = (A,); return [[A; 2]; 3](); }"
#guard reparse "const X: T = f([T; 4], [(U); (n)][0], -[V; 1]().0);"
#guard reparse "fn f(mut xs: L, comptime T: Type) -> T { xs.push(x.f(1).g()); return (a + b).h(); }"
#guard reparse "comptime fn g(mut n: Nat, x: T) -> T { (x.f)(t.0.m()); return -x.f()[0]; }"
#guard reparse ("const X: (fn (mut A, fn () -> B) -> fn () -> C)[1] = " ++
  "(fn () -> UInt)[8] + -fn () -> D;")
#guard reparse ("fn f(g: fn (mut L,) -> ()) -> fn () -> T { fn () -> T; " ++
  "let h: List[fn () -> Bool] = g; return (fn () -> T)(x).y; }")
#guard reparse ("enum Op: UInt[2] { Add = 0, Load(UInt[8],) = 1, Pair(Bool, (T,)) = -x, }" ++
  "enum E: UInt[1] {} enum F: T { A() = if (c) { 1 } else { 2 } }")
#guard reparse "fn f() -> Op { Op::Load(x); return -Op::Add + E::V(a::b).c[0]; }"
#guard reparse ("fn f() -> T { match (x) { _ => 0 }; return match (match (y) {}) { -0 => a, " ++
  "1 => if (c) { b } else { match (z) { true => 1, false => 2, } }, E::V(a, _) => a, " ++
  "E::W() => (match (q) { _ => 1 }) + 1, _ => f(match (r) { E::X => 1 }), }; }")

/-!
The edge cases of the printer for `parse_print`. Each pair of operators nests in both
operands, and a prefix operator is on each operand.
-/
def constRoundtrip (e : Expr) : Bool := roundtrip [.const p (nm "X") (t "T") e]
def fnRoundtrip (ss : List Stmt) : Bool := roundtrip [.fn p false (nm "f") [] (t "T") ss]
def unOps : List UnOp := [.neg, .not, .inv]

#guard allBinOps.all fun o => allBinOps.all fun q =>
  constRoundtrip (bin o (bin q (v "a") (v "b")) (v "c")) &&
    constRoundtrip (bin o (v "a") (bin q (v "b") (v "c")))
#guard allBinOps.all fun o => allBinOps.all fun q => unOps.all fun u =>
  constRoundtrip (bin o (.unary p u (v "a")) (bin q (.unary p u (v "b")) (.unary p u (n 1))))
#guard unOps.all fun u => unOps.all fun w => constRoundtrip (.unary p u (.unary p w (v "x")))
#guard constRoundtrip (.call p (.field p (v "a") (nm "f")) [v "x"])
#guard constRoundtrip (.field p (n 5) (nm "f")) && constRoundtrip (.field p (n 0) (nm "x"))
#guard constRoundtrip (.str p "a\nb\rc\td\"e\\f") && constRoundtrip (.str p "")
#guard constRoundtrip (n (2 ^ 65536 - 1)) && !constRoundtrip (n (2 ^ 65536))
#guard fnRoundtrip [.expr p (.cond p (v "c") (v "a") (v "b")),
  .expr p (bin .add (.cond p (v "c") (v "a") (v "b")) (n 1)),
  .ctIf p (v "c") [] (some []), .ctIf p (v "c") [] none, .block p [],
  .ctFor p (nm "i") (.field p (n 0) (nm "x")) (n 5) [],
  .expr p (.index p (v "x") [n 1]), .expr p (bin .eq (.field p (v "x") (nm "y")) (v "y")),
  .assign p (.field p (.field p (v "a") (nm "b")) (nm "c")) (v "d")]

/-!
The printer and the parser agree on the container forms. A tuple with no element prints as
`()`, which is the unit value, so a tuple needs an element.
-/
def tupT (ts : List TypeExpr) : TypeExpr := .tuple p ts
#guard constRoundtrip (.unit p) && constRoundtrip (.tuple p [v "a"])
#guard constRoundtrip (.tuple p [.tuple p [n 1, .unit p], .array p []])
#guard !constRoundtrip (.tuple p [])
#guard constRoundtrip (.array p [.array p [n 0], .select p (v "t") p 2])
#guard constRoundtrip (.call p (.select p (.select p (v "t") p 0) p 1) [])
#guard constRoundtrip (.unary p .neg (.select p (.index p (v "a") [n 0]) p 0))
#guard constRoundtrip (.select p (bin .add (v "a") (v "b")) p 3)
#guard [TypeExpr.unit p, tupT [t "T"], tupT [t "T", .unit p], .array p (tupT [t "T"]) (n 4),
  .index p (tupT [t "T"]) [n 1], .array p (.array p (t "T") (v "N")) (bin .add (n 1) (n 2))].all
  fun ty => roundtrip [.const p (nm "X") ty (n 0)]
#guard constRoundtrip (.arrayType p (.array p (uint (n 8)) (n 2)) (bin .add (v "N") (n 1)))
#guard constRoundtrip (.call p (.arrayType p (tupT [t "T", .unit p]) (n 4)) [])
#guard constRoundtrip (.array p [.arrayType p (.index p (tupT [t "T"]) [n 1]) (n 0)])
#guard roundtrip [.struct p (nm "P") [⟨p, .comptime, nm "W", t "Nat"⟩] none
    [.field ⟨nm "a", none, uint (v "W")⟩, .field ⟨nm "b", none, .array p (t "Bool") (n 2)⟩],
  .struct p (nm "Q") [] none [], .alias p (nm "A") (tupT [t "T"]),
  .fn p false (nm "f") [] (t "T") [.alias p (nm "B") (.array p (t "A") (n 3))]]
#guard fnRoundtrip [.assign p (.index p (v "a") [n 0]) (n 1),
  .connect p (.select p (.field p (v "u") (nm "d")) p 1) (v "x"),
  .assign p (.field p (.index p (.select p (v "t") p 0) [v "i", v "j"]) (nm "f")) (v "y")]

/-! The printer and the parser agree on function types, in a type and in an expression. -/
def fnT (ps : List FnParam) (r : TypeExpr) : TypeExpr := .fn p ps r
#guard [fnT [] (t "T"), fnT [.mk true (t "A"), .mk false (fnT [] (t "B"))] (fnT [] (uint (n 8))),
  .index p (fnT [] (t "T")) [n 8], tupT [fnT [] (t "T")], .array p (fnT [] (t "T")) (n 2),
  .index p (t "List") [.fnType p [] (t "Bool")]].all
  fun ty => roundtrip [.const p (nm "X") ty (n 0)]
#guard constRoundtrip (.fnType p [.mk true (fnT [] (t "A"))] (fnT [] (t "B")))
#guard constRoundtrip (.call p (.fnType p [] (t "T")) [v "x"])
#guard constRoundtrip (.index p (.fnType p [] (t "T")) [n 1])
#guard constRoundtrip (.unary p .neg (.fnType p [] (t "T")))
#guard constRoundtrip (bin .add (.fnType p [] (t "T")) (.fnType p [] (t "U")))
#guard fnRoundtrip [.expr p (.fnType p [] (t "T"))]

/-!
The printer and the parser agree on a `match`. The tests cover each pattern kind, a binder `_`,
and zero arms. They also cover a `match` as an operand, as a scrutinee, and as an arm.
-/
def mat (s : Expr) (arms : List (Pattern × Expr)) : Expr :=
  .match p s (arms.map fun a => .mk [a.1] a.2)
def pv (ty w : String) (bs : List (Option String)) : Pattern :=
  .variant p none (nm ty) (nm w) (bs.map (·.map nm))
#guard constRoundtrip (mat (v "x") [(.int p false 0, n 1), (.int p true 0, n 2),
  (.int p true 7, n 3), (.bool p true, v "a"), (.bool p false, v "b"),
  (pv "E" "V" [], n 4), (pv "E" "W" [some "a", none, some "b"], v "a"), (.wild p, n 5)])
#guard constRoundtrip (mat (mat (v "x") []) [(.wild p, mat (v "y") [(.wild p, n 1)])])
#guard constRoundtrip (bin .add (mat (v "x") [(.wild p, n 1)]) (.unary p .neg (mat (v "y") [])))
#guard constRoundtrip (.field p (mat (v "x") [(.wild p, .cond p (v "c") (n 1) (n 2))]) (nm "f"))
#guard fnRoundtrip [.expr p (mat (v "x") [(.wild p, n 0)]), .ret p (some (mat (n 1) []))]
#guard constRoundtrip (.match p (v "x") [.mk [.int p false 0, .int p true 1, pv "E" "V" [none]]
  (bin .or (v "a") (v "b")), .mk [.bool p true, pv "a" "E" []] (n 2), .mk [.wild p] (n 3)])

/-!
The builtins `@TypeOf` and `@field` (section 9.3). A builtin is a primary at its `@`. The operand
of `@TypeOf` is a place: a name, parentheses, a field, a selector, an index, or an `@field`
selection of a place, at any depth.
-/
#guard ex "@TypeOf((x))" == "(builtin TypeOf ((name \"x\")))"
#guard ex "@TypeOf(x.f)" == "(builtin TypeOf ((field (name \"x\") \"f\")))"
#guard ex "@TypeOf(t.0)" == "(builtin TypeOf ((select (name \"t\") 0)))"
#guard ex "@TypeOf(xs[i + 1])" ==
  "(builtin TypeOf ((index (name \"xs\") ((binary add (name \"i\") (num 1))))))"
#guard ex "@TypeOf(@field(x, \"a\"))" ==
  "(builtin TypeOf ((builtin field ((name \"x\") (str \"a\")))))"
#guard ex "@TypeOf((@field((x).f, k)[0]).1)" ==
  "(builtin TypeOf ((select (index (builtin field ((field (name \"x\") \"f\") (name \"k\"))) " ++
  "((num 0))) 1)))"
#guard ex "@TypeOf(UInt[8])" == "(builtin TypeOf ((index (name \"UInt\") ((num 8)))))"
#guard ex "@field(f(x), 0)" == "(builtin field ((call (name \"f\") ((name \"x\"))) (num 0)))"
#guard ex "@field(x, 0).a + 1" ==
  "(binary add (field (builtin field ((name \"x\") (num 0))) \"a\") (num 1))"
#guard ex "f(@TypeOf(x))" == "(call (name \"f\") ((builtin TypeOf ((name \"x\")))))"
#guard ex "x[@TypeOf(y)]" == "(index (name \"x\") ((builtin TypeOf ((name \"y\")))))"
#guard ex "-@TypeOf(x)" == "(unary neg (builtin TypeOf ((name \"x\"))))"
#guard ex "@ field (x, 0,)" == "(builtin field ((name \"x\") (num 0)))"
#guard match constValue "@TypeOf(x)" with
  | .ok (.builtin q (.typeOf (.name r "x"))) => q == Pos.root 1 14 && r == Pos.root 1 22
  | _ => false

/-! Each other form of the operand of `@TypeOf` is `S001` "Query operand" at its first token. -/
#guard ex "@TypeOf(f(x))" == "error S001 1:22"
#guard ex "@TypeOf(1)" == "error S001 1:22"
#guard ex "@TypeOf(\"s\")" == "error S001 1:22"
#guard ex "@TypeOf(a + b)" == "error S001 1:22"
#guard ex "@TypeOf((a + b))" == "error S001 1:22"
#guard ex "@TypeOf(x.m())" == "error S001 1:22"
#guard ex "@TypeOf(x.m().f)" == "error S001 1:22"
#guard ex "@TypeOf(E::V)" == "error S001 1:22"
#guard ex "@TypeOf(-x)" == "error S001 1:22"
#guard ex "@TypeOf((x,))" == "error S001 1:22"
#guard ex "@TypeOf([x])" == "error S001 1:22"
#guard ex "@TypeOf(@TypeOf(x))" == "error S001 1:22"
#guard ex "@TypeOf(@field(f(x), 0))" == "error S001 1:22"
#guard ex "@TypeOf(a.b[@TypeOf(c + d)])" == "error S001 1:34"
#guard message "const X: T = @TypeOf((a + b));" ==
  "`@TypeOf` takes a name or a selection of a name; bind the value with `let` and pass the name"

/-!
`@ports` (section 9.3) is a primary at its `@`, in an expression and in a type. Its operand is a
place, as for `@TypeOf` (F32). Each other form is `S001` "Query operand" with the builtin
`@ports`, and another number of operands is `S001` "Builtin arity".
-/
#guard ex "@ports(u)" == "(builtin ports ((name \"u\")))"
#guard ex "@ports((us[0]).1.a)" ==
  "(builtin ports ((field (select (index (name \"us\") ((num 0))) 1) \"a\")))"
#guard ex "@ports(@field(us, 0))" == "(builtin ports ((builtin field ((name \"us\") (num 0)))))"
#guard ex "@ports(u)[0].ty" ==
  "(field (index (builtin ports ((name \"u\"))) ((num 0))) \"ty\")"
#guard st "let y: @ports(u) = x;" ==
  "(local false \"y\" (some (builtin ports ((name \"u\")))) (name \"x\"))"
#guard st "@ports(u);" == "(expr (builtin ports ((name \"u\"))))"
#guard match constValue "@ports(u)" with
  | .ok (.builtin q (.ports (.name r "u"))) => q == Pos.root 1 14 && r == Pos.root 1 21
  | _ => false
#guard ex "@ports(f(u))" == "error S001 1:21"
#guard ex "@ports((a + b))" == "error S001 1:21"
#guard ex "@ports(@ports(u))" == "error S001 1:21"
#guard ex "@TypeOf(@ports(u))" == "error S001 1:22"
#guard fails "fn f() -> @ports(M()) {}" .S001 1 18
#guard message "const X: T = @ports(u.m());" ==
  "`@ports` takes a name or a selection of a name; bind the value with `let` and pass the name"
#guard ex "@ports()" == "error S001 1:15"
#guard ex "@ports(u, v)" == "error S001 1:15"
#guard message "const X: T = @ports();" ==
  "`@ports` takes 1 argument(s), but it has 0; write `@ports(h)`"
#guard reparse "fn f() -> @ports(u) { return @ports(us[0])[1].key; }"

/-!
A builtin has the number of operands of its name, else `S001` "Builtin arity" at the name after
`@`. The parser reads the operands first, so an error in an operand wins.
-/
#guard ex "@TypeOf()" == "error S001 1:15"
#guard ex "@TypeOf(1, 2)" == "error S001 1:15"
#guard ex "@field(x)" == "error S001 1:15"
#guard ex "@field(x, 0, 1)" == "error S001 1:15"
#guard ex "@ field()" == "error S001 1:16"
#guard ex "@TypeOf(a, $)" == "error S001 1:25"
#guard ex "@typeInfo(a, $)" == "error S001 1:27"
#guard ex "@typeInfo()" == "error S001 1:15"
#guard message "const X: T = @field(x);" ==
  "`@field` takes 2 argument(s), but it has 1; write `@field(x, k)`"
#guard message "const X: T = @TypeOf(a, b);" ==
  "`@TypeOf` takes 1 argument(s), but it has 2; write `@TypeOf(x)`"
#guard message "const X: T = @TypeOf();" ==
  "`@TypeOf` takes 1 argument(s), but it has 0; write `@TypeOf(x)`"
#guard message "const X: T = @typeInfo(A, B);" ==
  "`@typeInfo` takes 1 argument(s), but it has 2; write `@typeInfo(T)`"

/-!
Another name after `@` is `S001` "Not a builtin" at the name, in an expression and in a type. The
name has the limit of a string in a message (section 5.5).
-/
#guard message "const X: T = @foo(1);" ==
  "`@foo` is not a builtin; use `@TypeOf`, `@typeInfo`, `@Struct`, `@field`, or `@ports`"
#guard ex "@typeof(x)" == "error S001 1:15"
#guard fails "fn f() -> @foo {}" .S001 1 12
#guard message "fn f() -> @Field {}" ==
  "`@Field` is not a builtin; use `@TypeOf`, `@typeInfo`, `@Struct`, `@field`, or `@ports`"
#guard message ("const X: T = @" ++ "".pushn 'a' 100 ++ ";") ==
  "`@" ++ "".pushn 'a' 64 ++ "... (100 characters)` is not a builtin; use `@TypeOf`, " ++
  "`@typeInfo`, `@Struct`, `@field`, or `@ports`"
#guard ex "@1" == "error S001 1:15"


/-!
Each builtin can stand in a type position (F39). The parser reads it as in an expression, with
the same checks of its operands, then the suffixes of a type. Thus an index after it parses, and
pass 4 rejects it. A `(` after it is a type function call.
-/
#guard st "let y: @TypeOf(x) = x;" ==
  "(local false \"y\" (some (builtin TypeOf ((name \"x\")))) (name \"x\"))"
#guard st "let y: [@field(x, 0); 2] = x;" ==
  "(local false \"y\" (some (array (builtin field ((name \"x\") (num 0))) (num 2))) " ++
    "(name \"x\"))"
#guard st "let y: @TypeOf(x)[8] = x;" ==
  "(local false \"y\" (some (index (builtin TypeOf ((name \"x\"))) ((num 8)))) (name \"x\"))"
#guard st "type R = @Struct(fs);" == "(alias \"R\" (builtin Struct ((name \"fs\"))))"
#guard dump "fn f() -> @Struct(x) {}" ==
  "(fn false \"f\" () (builtin Struct ((name \"x\"))) ())\n"
#guard dump "fn f() -> @typeInfo(x) {}" ==
  "(fn false \"f\" () (builtin typeInfo ((name \"x\"))) ())\n"
#guard dump "fn f() -> @field(x, \"f\") {}" ==
  "(fn false \"f\" () (builtin field ((name \"x\") (str \"f\"))) ())\n"
#guard dump "fn f(x: UInt[8]) -> (@TypeOf(x), fn (@Struct(fs)) -> Bool) {}" ==
  "(fn false \"f\" ((param none \"x\" (index (name \"UInt\") ((num 8))))) " ++
    "(tuple ((builtin TypeOf ((name \"x\"))) (fn ((fnparam false " ++
    "(builtin Struct ((name \"fs\"))))) (name \"Bool\")))) ())\n"
#guard dump "fn f() -> @TypeOf(x)(1) {}" ==
  "(fn false \"f\" () (call (builtin TypeOf ((name \"x\"))) ((num 1))) ())\n"
#guard fails "fn f() -> @Struct() {}" .S001 1 12
#guard fails "fn f() -> @TypeOf(1) {}" .S001 1 19

/-!
An `@field` selection of a place is a place: it is a target, and a statement starts with it.
Another builtin is no target.
-/
#guard st "@field(@field(u, \"a\"), 1) := 1;" ==
  "(connect (builtin field ((builtin field ((name \"u\") (str \"a\"))) (num 1))) (num 1))"
#guard st "@field(x, 0).f[1] = 2;" ==
  "(assign (index (field (builtin field ((name \"x\") (num 0))) \"f\") ((num 1))) (num 2))"
#guard st "@field(x, 0);" == "(expr (builtin field ((name \"x\") (num 0))))"
#guard st "@field(x, 0).m(1);" ==
  "(expr (method (builtin field ((name \"x\") (num 0))) \"m\" ((num 1))))"
#guard st "@TypeOf(x) == T;" ==
  "(expr (binary eq (builtin TypeOf ((name \"x\"))) (name \"T\")))"
#guard stFails "@field(f(x), 0) = 1;" .S001 17
#guard stFails "@TypeOf(x) = 1;" .S001 12
#guard stFails "@typeInfo(T) = 1;" .S001 14
#guard stFails "@field(x, 0).m() = 1;" .S001 18

/-! The parser reads the printed text of each form back to the same AST. -/
def bi (a : BuiltinArgs) : Expr := .builtin p a
#guard [bi (.typeOf (v "x")), bi (.typeOf (.field p (v "x") (nm "f"))),
    bi (.typeOf (.select p (v "t") p 1)), bi (.typeOf (.index p (v "xs") [bin .add (v "i") (n 1)])),
    bi (.typeOf (.select p (bi (.field (.field p (v "x") (nm "f")) (.str p "a"))) p 0)),
    bi (.typeOf (.index p (v "UInt") [n 8])), bi (.field (.call p (v "f") []) (n 0)),
    .field p (bi (.field (v "x") (n 0))) (nm "a"), bin .add (bi (.typeOf (v "x"))) (n 1),
    .call p (bi (.field (v "x") (n 0))) [n 1],
    .method p (bi (.field (v "x") (n 0))) (.name (nm "m")) [],
    .unary p .neg (bi (.typeOf (v "x"))),
    .index p (v "x") [bi (.typeOf (bi (.field (v "y") (bi (.typeOf (v "z"))))))],
    bi (.typeInfo (v "T")), bi (.typeInfo (.index p (v "UInt") [n 8])),
    bi (.typeInfo (bi (.typeOf (.index p (v "xs") [n 0])))), bi (.typeInfo (.call p (v "f") [n 1])),
    .field p (bi (.typeInfo (v "T"))) (nm "fields"),
    bi (.field (bi (.typeInfo (v "T"))) (.str p "element"))].all constRoundtrip
#guard fnRoundtrip [.assign p (bi (.field (v "x") (n 0))) (n 1),
  .connect p (.field p (bi (.field (.field p (v "u") (nm "a")) (n 0))) (nm "b")) (n 1),
  .expr p (bi (.typeOf (v "x"))), .expr p (bin .eq (bi (.field (v "x") (n 0))) (n 1))]

/-!
The bit range `x[hi:lo]` of ADR 0049 (F82). The token after the first expression in the `[`
decides: only `:` starts a range. A range has exactly two bounds, each a full expression. A
range of a place is a place. A bit index is an index.
-/
#guard ex "x[7:4]" == "(range (name \"x\") (num 7) (num 4))"
#guard ex "x[3]" == "(index (name \"x\") ((num 3)))"
#guard ex "x[N - 1:0]" == "(range (name \"x\") (binary sub (name \"N\") (num 1)) (num 0))"
#guard ex "x[b::W - 1:0]" ==
  "(range (name \"x\") (binary sub (path \"b\" \"W\") (num 1)) (num 0))"
#guard ex "x[if (c) { 1 } else { 2 }:0]" ==
  "(range (name \"x\") (cond (name \"c\") (num 1) (num 2)) (num 0))"
#guard ex "regs[3][7:0]" ==
  "(range (index (name \"regs\") ((num 3))) (num 7) (num 0))"
#guard ex "insn[19:15][1:0]" ==
  "(range (range (name \"insn\") (num 19) (num 15)) (num 1) (num 0))"
#guard ex "(s >> r)[0]" == "(index (binary shr (name \"s\") (name \"r\")) ((num 0)))"
#guard ex "f(x)[3:0] + 1" ==
  "(binary add (range (call (name \"f\") ((name \"x\"))) (num 3) (num 0)) (num 1))"
#guard ex "x.f[3:0]" == "(range (field (name \"x\") \"f\") (num 3) (num 0))"
#guard st "v[3:0] = p;" == "(assign (range (name \"v\") (num 3) (num 0)) (name \"p\"))"
#guard st "r[3] := b;" == "(connect (index (name \"r\") ((num 3))) (name \"b\"))"
#guard st "a.f[7:4][1:0] := b;" ==
  "(connect (range (range (field (name \"a\") \"f\") (num 7) (num 4)) (num 1) (num 0)) " ++
  "(name \"b\"))"
/-! A third bound, a missing bound, and a `::` are `S001`. A type takes no range. -/
#guard fails "const X: T = x[1:0, 2];" .S001 1 19
#guard fails "const X: T = x[1:0:2];" .S001 1 19
#guard fails "const X: T = x[1:];" .S001 1 18
#guard fails "const X: T = x[:0];" .S001 1 16
#guard fails "const X: T = x[7::0];" .S001 1 17
#guard fails "const X: UInt[7:0] = 0;" .S001 1 16
#guard (match parseSource defaultSyntaxDepth "const X: T = x[1:0, 2];" with
  | .error e => e.msg
  | .ok _ => "") == "expected `,` or `]`"
#guard (match parseSource defaultSyntaxDepth "const X: UInt[7:0] = 0;" with
  | .error e => e.msg
  | .ok _ => "") == "expected `,` or `]`"
#guard [.range p (v "x") (n 7) (n 4), .range p (.index p (v "r") [n 3]) (n 7) (n 0),
    .range p (.range p (v "i") (n 19) (n 15)) (n 1) (n 0),
    .range p (v "x") (bin .sub (.path p (some (nm "b")) (nm "W") (nm "N")) (n 1)) (n 0),
    .range p (v "x") (.cond p (v "c") (n 1) (n 2)) (.match p (v "k") []),
    .range p (bin .add (v "a") (v "b")) (n 1) (n 0),
    .index p (.range p (v "x") (n 3) (n 0)) [n 1],
    bi (.typeOf (.range p (v "x") (n 3) (n 0)))].all constRoundtrip
#guard fnRoundtrip [.assign p (.range p (v "v") (n 3) (n 0)) (v "p"),
  .connect p (.range p (.field p (v "r") (nm "f")) (n 1) (n 0)) (v "b")]

/-!
The concatenation `##` of ADR 0049 (F86): a level between the comparisons and the shifts. It binds
weaker than `+%` and `<<`, stronger than `==` and `&`, and it is left-associative.
-/
#guard ex "a ## b" == "(binary concat (name \"a\") (name \"b\"))"
#guard ex "a ## b ## c" ==
  "(binary concat (binary concat (name \"a\") (name \"b\")) (name \"c\"))"
#guard ex "a ## (b ## c)" ==
  "(binary concat (name \"a\") (binary concat (name \"b\") (name \"c\")))"
#guard ex "a ## b +% c" ==
  "(binary concat (name \"a\") (binary addw (name \"b\") (name \"c\")))"
#guard ex "a +% b ## c" ==
  "(binary concat (binary addw (name \"a\") (name \"b\")) (name \"c\"))"
#guard ex "a << 1 ## b" ==
  "(binary concat (binary shl (name \"a\") (num 1)) (name \"b\"))"
#guard ex "a ## b >> 1" ==
  "(binary concat (name \"a\") (binary shr (name \"b\") (num 1)))"
#guard ex "a ## b == c" ==
  "(binary eq (binary concat (name \"a\") (name \"b\")) (name \"c\"))"
#guard ex "a == b ## c" ==
  "(binary eq (name \"a\") (binary concat (name \"b\") (name \"c\")))"
#guard ex "a ## b & c" ==
  "(binary and (binary concat (name \"a\") (name \"b\")) (name \"c\"))"
#guard ex "!a ## b" == "(binary concat (unary not (name \"a\")) (name \"b\"))"
#guard ex "c[12] ## c[10:9] ## x" ==
  "(binary concat (binary concat (index (name \"c\") ((num 12))) " ++
  "(range (name \"c\") (num 10) (num 9))) (name \"x\"))"
#guard ex "a ## b < c ## d" ==
  "(binary lt (binary concat (name \"a\") (name \"b\")) " ++
  "(binary concat (name \"c\") (name \"d\")))"
/-! A single `#` is no token, and `##` needs both operands. -/
#guard ex "a # b" == "error S001 1:16"
#guard ex "a ## " == "error S001 1:19"
#guard ex "## a" == "error S001 1:14"
/-! `##` after an `if` expression in a statement gets the text "Operator after a conditional". -/
#guard stFails "if (c) { a } else { b } ## x;" .S001 25
#guard (match parseSource defaultSyntaxDepth (ctBody "if (c) { a } else { b } ## x;") with
  | .error e => e.msg
  | .ok _ => "") == operatorText "if"
#guard [bin .concat (v "a") (v "b"), bin .concat (bin .concat (v "a") (v "b")) (v "c"),
    bin .concat (v "a") (bin .concat (v "b") (v "c")),
    bin .concat (v "a") (bin .addw (v "b") (v "c")),
    bin .addw (bin .concat (v "a") (v "b")) (v "c"),
    bin .concat (bin .shl (v "a") (n 1)) (v "b"),
    bin .shl (v "a") (bin .concat (n 1) (v "b")),
    bin .eq (bin .concat (v "a") (v "b")) (v "c"),
    bin .concat (bin .eq (v "a") (v "b")) (v "c"),
    bin .and (bin .concat (v "a") (v "b")) (v "c"),
    bin .concat (bin .and (v "a") (v "b")) (v "c"),
    bin .concat (.unary p .not (v "a")) (v "b"),
    .unary p .not (bin .concat (v "a") (v "b")),
    .range p (bin .concat (v "a") (v "b")) (n 3) (n 0)].all constRoundtrip


/-!
A unary `-` directly before a number literal whose postfix is a call of `u` or `s` is `S001`
"Minus before a width call" at the `-` (section 1, F84). The rule reads only the tokens.
-/
#guard ex "-1.u(8)" == "error S001 1:14"
#guard ex "- 1.u(8)" == "error S001 1:14"
#guard ex "-1.s(8)" == "error S001 1:14"
#guard ex "-0x13.u(8)" == "error S001 1:14"
#guard ex "-1.std::prelude::u(8)" == "error S001 1:14"
#guard ex "-1.b::s(8)" == "error S001 1:14"
#guard ex "--1.u(8)" == "error S001 1:15"
#guard ex "a + -1.u(8)" == "error S001 1:18"
#guard ex "(-1.u(8))" == "error S001 1:15"
#guard (match constValue "-1.u(8)" with
  | .error e => e.msg == minusWidthText
  | .ok _ => false)
#guard ex "-(1.u(8))" ==
  "(unary neg (method (num 1) \"u\" ((num 8))))"
#guard ex "(-1).s(8)" ==
  "(method (unary neg (num 1)) \"s\" ((num 8)))"
#guard ex "-x.u(8)" == "(unary neg (method (name \"x\") \"u\" ((num 8))))"
#guard ex "a - 1.u(8)" ==
  "(binary sub (name \"a\") (method (num 1) \"u\" ((num 8))))"
#guard ex "-1.f(8)" == "(unary neg (method (num 1) \"f\" ((num 8))))"
#guard ex "-1.u" == "(unary neg (field (num 1) \"u\"))"
#guard ex "-1" == "(unary neg (num 1))"
#guard ex "~1.u(8)" == "(unary inv (method (num 1) \"u\" ((num 8))))"
-- A pattern takes no call: `-1.u(8)` there is the `S001` of a pattern at the `.`.
#guard fails "fn f(x: Int) -> Int { return match (x) { -1.u(8) => 1, _ => 0 }; }" .S001 1 44
-- The printer writes the operand in parentheses, so the text parses again.
#guard [.unary p .neg (.method p (n 1) (.name (nm "u")) [n 8]),
    .unary p .neg (.method p (n 1) (.path p (some (nm "std")) (nm "prelude") (nm "s")) [n 8]),
    .unary p .neg (.range p (.method p (n 1) (.name (nm "u")) [n 8]) (n 3) (n 0)),
    .unary p .neg (.unary p .neg (.method p (n 1) (.name (nm "u")) [n 8])),
    .unary p .neg (.method p (v "x") (.name (nm "u")) [n 8])].all constRoundtrip

/-!
The record literal of ADR 0052 (F85): a head, then the entries in braces in written order. A
short entry holds the name of its field. The base `..b` of the update form comes last.
-/
#guard ex "P { a: x, b }" ==
  "(record (name \"P\") ((\"a\" (name \"x\")) (\"b\" (name \"b\"))) none)"
#guard ex "P {}" == "(record (name \"P\") () none)"
#guard ex "P { a: 1, }" == "(record (name \"P\") ((\"a\" (num 1))) none)"
#guard ex "P { a: x, ..b }" ==
  "(record (name \"P\") ((\"a\" (name \"x\"))) (some (name \"b\")))"
#guard ex "P { ..P() }" == "(record (name \"P\") () (some (call (name \"P\") ())))"
#guard ex "P { a, b: 1, ..Q { ..r } }" ==
  "(record (name \"P\") ((\"a\" (name \"a\")) (\"b\" (num 1))) " ++
  "(some (record (name \"Q\") () (some (name \"r\")))))"
#guard ex "P { ..if (c) { x } else { y } }" ==
  "(record (name \"P\") () (some (cond (name \"c\") (name \"x\") (name \"y\"))))"
#guard ex "P { ..a + b }" ==
  "(record (name \"P\") () (some (binary add (name \"a\") (name \"b\"))))"
/-! The base comes last: no `,` follows it, and a `,` stands before it after an entry. -/
#guard fails "const X: T = P { ..b, };" .S001 1 21
#guard fails "const X: T = P { ..b, a: x };" .S001 1 21
#guard fails "const X: T = P { ..b c };" .S001 1 22
#guard fails "const X: T = P { .. };" .S001 1 21
#guard (match constValue "P { ..b, }" with
  | .error e => e.msg
  | .ok _ => "") == "expected `}`"
#guard ex "b::Valid[T] { data: x, valid }" ==
  "(record (index (path \"b\" \"Valid\") ((name \"T\"))) ((\"data\" (name \"x\")) " ++
  "(\"valid\" (name \"valid\"))) none)"
#guard ex "P { a: 1 }.a" == "(field (record (name \"P\") ((\"a\" (num 1))) none) \"a\")"
#guard ex "P { a: Q { b: R { c } } }" ==
  "(record (name \"P\") ((\"a\" (record (name \"Q\") ((\"b\" (record (name \"R\") " ++
  "((\"c\" (name \"c\"))) none))) none))) none)"
#guard ex "P { a: x[7:4], b: y ## z }" ==
  "(record (name \"P\") ((\"a\" (range (name \"x\") (num 7) (num 4))) " ++
  "(\"b\" (binary concat (name \"y\") (name \"z\")))) none)"
#guard ex "if (P { a: x }.a) { y } else { z }" ==
  "(cond (field (record (name \"P\") ((\"a\" (name \"x\"))) none) \"a\") (name \"y\") (name \"z\"))"
/-! Only a head takes a record suffix: a call, a field, and a bit range do not. -/
#guard fails "const X: T = f(x) { a: 1 };" .S001 1 19
#guard fails "const X: T = x.f { a: 1 };" .S001 1 18
#guard fails "const X: T = x[1:0] { a: 1 };" .S001 1 21
/-! The entries: `S001` with the texts of section 6.2. -/
#guard fails "const X: T = P { a: x ..b };" .S001 1 23
#guard fails "const X: T = P { x + 1 };" .S001 1 20
#guard fails "const X: T = P { 1 };" .S001 1 18
#guard fails "const X: T = P { a: x b: y };" .S001 1 23
#guard (match constValue "P { a: x ..b }" with
  | .error e => e.msg
  | .ok _ => "") == "expected `,` or `}`"
#guard (match constValue "P { , }" with
  | .error e => e.msg == entryText
  | .ok _ => false)
#guard (match constValue "P { x + 1 }" with
  | .error e => e.msg == entryText
  | .ok _ => false)
#guard (match constValue "P { 1 }" with
  | .error e => e.msg == entryText
  | .ok _ => false)
/-! No record literal in a type, a pattern, or a query operand. -/
#guard fails "const X: P { a: 1 } = 0;" .S001 1 12
#guard fails "const X: T = @TypeOf(P { a: x });" .S001 1 22
#guard fails "const X: T = match (x) { P { a } => 1 };" .S001 1 28
/-!
The bounds of a `comptime for` read no record literal outside brackets, so the `{` after a head
opens the body. Parentheses, brackets, and the braces of an arm hold a record literal.
-/
#guard st "comptime for i in 0..N { }" == "(ctfor \"i\" (num 0) (name \"N\") ())"
#guard st "comptime for i in M..N {}" == "(ctfor \"i\" (name \"M\") (name \"N\") ())"
#guard st "comptime for i in 0..(P { n: 2 }.n) { }" ==
  "(ctfor \"i\" (num 0) (field (record (name \"P\") ((\"n\" (num 2))) none) \"n\") ())"
#guard st "comptime for i in 0..[P { n: 2 }][0].n { }" ==
  "(ctfor \"i\" (num 0) (field (index (array ((record (name \"P\") ((\"n\" (num 2))) none))) " ++
  "((num 0))) \"n\") ())"
#guard st "comptime for i in 0..f(P { n: 2 }) { }" ==
  "(ctfor \"i\" (num 0) (call (name \"f\") ((record (name \"P\") ((\"n\" (num 2))) none))) ())"
#guard st "comptime for i in 0..if (c) { P { n: 1 }.n } else { 2 } { }" ==
  "(ctfor \"i\" (num 0) (cond (name \"c\") (field (record (name \"P\") ((\"n\" (num 1))) none) " ++
  "\"n\") (num 2)) ())"
#guard st "comptime for i in 0..(if (c) { P { n: 2 }.n } else { 3 }) { }" ==
  "(ctfor \"i\" (num 0) (cond (name \"c\") (field (record (name \"P\") ((\"n\" (num 2))) none) " ++
  "\"n\") (num 3)) ())"
#guard st "comptime for i in (P { n: 0 }.n)..N { }" ==
  "(ctfor \"i\" (field (record (name \"P\") ((\"n\" (num 0))) none) \"n\") (name \"N\") ())"
#guard stFails "comptime for i in 0..P { n: 2 }.n { }" .S001 27
#guard stFails "comptime for i in P { n: 0 }.n..N { }" .S001 21
/-! A statement can start with a record literal, and a `:=` takes one. -/
#guard st "P { a: x }.f(y);" ==
  "(expr (method (record (name \"P\") ((\"a\" (name \"x\"))) none) \"f\" ((name \"y\"))))"
#guard st "y := P { a: x, b };" ==
  "(connect (name \"y\") (record (name \"P\") ((\"a\" (name \"x\")) (\"b\" (name \"b\"))) none))"
/-! The printer writes each form back, and a bound with a record literal in parentheses. -/
#guard [.record p (v "P") [.mk (nm "a") (v "x"), .mk (nm "b") (v "b")] none,
    .record p (v "P") [] none, .record p (v "P") [.mk (nm "a") (.record p (v "Q") [] none)] none,
    .record p (.index p (.path p none (nm "b") (nm "Valid")) [v "T"]) [.mk (nm "d") (n 1)] none,
    .field p (.record p (v "P") [.mk (nm "a") (n 1)] none) (nm "a"),
    .unary p .neg (.field p (.record p (v "P") [.mk (nm "a") (n 1)] none) (nm "a")),
    bin .add (.record p (v "P") [] none) (n 1), bin .concat (v "a") (.record p (v "P") [] none),
    .call p (.record p (v "P") [] none) [n 1],
    .record p (v "P") [.mk (nm "a") (v "x")] (some (v "b")),
    .record p (v "P") [] (some (.call p (v "P") [])),
    .record p (v "P") [.mk (nm "a") (v "a")] (some (.cond p (v "c") (v "x") (v "y"))),
    .record p (v "P") [] (some (.record p (v "Q") [] (some (v "r")))),
    .record p (v "P") [] (some (bin .add (v "a") (v "b"))),
    .record p (v "P") [] (some (.unary p .neg (v "b"))),
    .record p (v "P") [] (some (.«match» p (v "s") [.mk [.wild p] (v "x")]))].all constRoundtrip
#guard fnRoundtrip [.ctFor p (nm "i") (n 0)
    (.field p (.record p (v "P") [.mk (nm "n") (n 2)] none) (nm "n")) [],
  .ctFor p (nm "i") (bin .add (.record p (v "P") [] none) (n 1)) (v "N") [],
  .ctFor p (nm "i") (n 0) (bin .concat (v "a") (.record p (v "P") [] none)) [],
  .ctFor p (nm "i") (n 0) (.index p (.record p (v "P") [] none) [n 0]) [],
  .ctFor p (nm "i") (.cond p (v "c") (.record p (v "P") [] none) (n 2)) (v "N") [],
  .connect p (v "y") (.record p (v "P") [.mk (nm "a") (v "x")] none),
  .ctFor p (nm "i") (n 0) (.field p (.record p (v "P") [] (some (v "b"))) (nm "n")) [],
  .ctFor p (nm "i") (.cond p (v "c") (.record p (v "P") [] (some (v "b"))) (n 2)) (v "N") [],
  .connect p (v "r") (.record p (v "P") [.mk (nm "n") (bin .addw (.field p (v "r") (nm "n"))
    (n 1))] (some (v "r")))]

/-!
The array comprehension of ADR 0055 (F90): a `[` with `comptime`, the header of a `comptime for`,
one expression in braces, and `]`. The parser tests `comptime` after `[` before the flag of an
array type. A bound reads no record literal outside brackets, as in the statement, so the `{`
after the second bound opens the body. A `for` directly after `[` has its own `S001` text. Each
other fault has the text of the same fault in a `comptime for` statement or in an array literal.
-/
#guard ex "[comptime for i in 0..N { xs[i].f }]" ==
  "(compr \"i\" (num 0) (name \"N\") (field (index (name \"xs\") ((name \"i\"))) \"f\"))"
#guard ex "[comptime for i in 0..N { [comptime for j in 0..M { x[i][j] }] }]" ==
  "(compr \"i\" (num 0) (name \"N\") (compr \"j\" (num 0) (name \"M\") " ++
    "(index (index (name \"x\") ((name \"i\"))) ((name \"j\")))))"
#guard ex "[comptime for i in a - 1..if (c) { 2 } else { 3 } { i }][0]" ==
  "(index (compr \"i\" (binary sub (name \"a\") (num 1)) (cond (name \"c\") (num 2) (num 3)) " ++
    "(name \"i\")) ((num 0)))"
#guard ex "y + [comptime for i in 0..(P { n: 2 }.n) { P { a: i } }].len()" ==
  "(binary add (name \"y\") (method (compr \"i\" (num 0) (field (record (name \"P\") " ++
    "((\"n\" (num 2))) none) \"n\") (record (name \"P\") ((\"a\" (name \"i\"))) none)) " ++
    "\"len\" ()))"
#guard ex "[comptime for i in 0..N { if (c) { i } else { 0 } }]" ==
  "(compr \"i\" (num 0) (name \"N\") (cond (name \"c\") (name \"i\") (num 0)))"
#guard ex "[for i in 0..2 { i }]" == "error S001 1:15"
#guard message "const X: T = [for i in 0..2 { i }];" == Parse.comprText
#guard Parse.comprText == "an array comprehension starts with `comptime for`; write " ++
  "`[comptime for i in 0..N { e }]`"
#guard ex "[comptime if (c) { 1 }]" == "error S001 1:24"
#guard message "const X: T = [comptime if (c) { 1 }];" == "expected `for`"
#guard ex "[comptime for 1 in 0..2 { 1 }]" == "error S001 1:28"
#guard ex "[comptime for i 0..2 { i }]" == "error S001 1:30"
#guard ex "[comptime for i in 0 2 { i }]" == "error S001 1:35"
#guard ex "[comptime for i in 0..2 i ]" == "error S001 1:38"
#guard ex "[comptime for i in 0..2 { i; }]" == "error S001 1:41"
#guard ex "[comptime for i in 0..2 { i }, 1]" == "error S001 1:43"
#guard ex "[comptime for i in 0..2 { }]" == "error S001 1:40"
#guard ex "[comptime for i in 0..P { n: 2 }.n { i }]" == "error S001 1:41"
#guard ex "(comptime for i in 0..2 { i })" == "error S001 1:15"
#guard ex "[comptime]" == "error S001 1:23"
/-!
The comprehension has the height 1 plus the largest height of its bounds and its body. Its body is
in braces inside its brackets, so the depth 2 holds it.
-/
#guard ex "[comptime for i in 0..1 { x }]" 1 == "error S001 1:38"
#guard ex "[comptime for i in 0..1 { x }]" 2 == "(compr \"i\" (num 0) (num 1) (name \"x\"))"
#guard ex "[comptime for i in 0..1 { [comptime for j in 0..1 { x }] }]" 3 == "error S001 1:64"
/-! The printer writes each form back, with a bound in parentheses for a record literal. -/
def compr (lo hi b : Expr) : Expr := .compr p (nm "i") lo hi b
#guard [compr (n 0) (v "N") (.field p (.index p (v "xs") [v "i"]) (nm "f")),
    compr (n 0) (v "N") (compr (n 0) (v "M") (.index p (v "x") [v "i"])),
    compr (bin .sub (v "a") (n 1)) (.cond p (v "c") (n 2) (n 3)) (v "i"),
    compr (n 0) (.field p (.record p (v "P") [.mk (nm "n") (n 2)] none) (nm "n")) (v "i"),
    compr (.record p (v "P") [] none) (bin .concat (v "a") (.record p (v "P") [] none)) (v "i"),
    compr (.cond p (v "c") (.record p (v "P") [] none) (n 2)) (v "N") (.record p (v "P") [] none),
    compr (.unary p .neg (n 1)) (.«match» p (v "s") [.mk [.wild p] (n 1)])
      (.cond p (v "c") (n 1) (n 2)),
    .index p (compr (n 0) (n 2) (v "i")) [n 0], bin .add (compr (n 0) (n 2) (v "i")) (n 1),
    .unary p .neg (compr (n 0) (n 2) (v "i")),
    .method p (compr (n 0) (n 2) (v "i")) (.name (nm "f")) []]
    |>.all constRoundtrip

/-!
A layout record (ADR 0057) states its word type after `:` and the bits of each member: a field
`f[hi:lo]: T` or `f[i]: T`, or reserved bits `_[hi:lo]`. A struct without a word type states no
bits. A member that breaks this rule is `S001` at its name, with the text of its case.
-/
#guard dump "struct S: UInt[8] {\n  a[7:4]: UInt[4],\n  _[3:1],\n  b[0]: Bool,\n}" ==
  "(struct \"S\" () (index (name \"UInt\") ((num 8))) ((structfield \"a\" (bitrange (num 7) " ++
  "(some (num 4))) (index (name \"UInt\") ((num 4)))) " ++
  "(reserved (bitrange (num 3) (some (num 1)))) " ++
  "(structfield \"b\" (bitrange (num 0) none) (name \"Bool\"))))\n"
#guard dump "struct R(comptime N: Nat): UInt[N + 1] { v[N]: Bool, id[N - 1:0]: UInt[N] }" ==
  "(struct \"R\" ((param comptime \"N\" (name \"Nat\"))) (index (name \"UInt\") ((binary add " ++
  "(name \"N\") (num 1)))) ((structfield \"v\" (bitrange (name \"N\") none) (name \"Bool\")) " ++
  "(structfield \"id\" (bitrange (binary sub (name \"N\") (num 1)) (some (num 0))) " ++
  "(index (name \"UInt\") ((name \"N\"))))))\n"
#guard dump "struct S: UInt[2] {}" == "(struct \"S\" () (index (name \"UInt\") ((num 2))) ())\n"
#guard dump "struct S { _: Bool }" == "(struct \"S\" () ((structfield \"_\" (name \"Bool\"))))\n"
#guard fails "struct S: UInt[8] { a: Bool }" .S001 1 21
#guard message "struct S: UInt[N + 1] { a: Bool }" ==
  Silicon.Source.Parse.layoutFieldText "S" "UInt[N + 1]" "a"
#guard message "struct S: UInt[8] { a: Bool }" ==
  "the struct `S` has the word type `UInt[8]`, so each field states its bits: write " ++
    "`a[hi:lo]: T` or `_[hi:lo]`"
#guard fails "struct S: UInt[8] { a[7:1]: UInt[7], _: Bool }" .S001 1 38
#guard message "struct S: UInt[8] { a[7:1]: UInt[7], _: Bool }" ==
  Silicon.Source.Parse.layoutFieldText "S" "UInt[8]" "_"
#guard fails "struct S { a[3]: Bool }" .S001 1 12
#guard message "struct S { a[3]: Bool }" ==
  "the field `a` states its bits, but the struct `S` has no word type; write " ++
    "`struct S: UInt[W]`"
#guard fails "struct S { a: Bool, _[3:0] }" .S001 1 21
#guard message "struct S { a: Bool, _[3:0] }" == Silicon.Source.Parse.rangeFieldText "_" "S"
#guard fails "struct S { a: Bool, b[0]: Bool }" .S001 1 21
#guard fails "struct S: UInt[8] { a: Bool, b[0]: Bool }" .S001 1 21
#guard fails "struct S: UInt[8] { a[7:1]: UInt[7], b: Bool }" .S001 1 38
#guard fails "struct S: UInt[8] { a[3 4]: Bool }" .S001 1 25
#guard message "struct S: UInt[8] { a[3 4]: Bool }" == "expected `:` or `]`"
#guard fails "struct S: UInt[8] { a[3:0, 1]: Bool }" .S001 1 26
#guard message "struct S: UInt[8] { a[3:0, 1]: Bool }" == "expected `]`"
#guard fails "struct S: UInt[8] { _[3:0]: UInt[4] }" .S001 1 27
#guard message "struct S: UInt[8] { _[3:0]: UInt[4] }" == "expected `,` or `}`"
#guard fails "struct S: UInt[8] { a[]: Bool }" .S001 1 23
#guard fails "struct S: UInt[8] { a[7:0] UInt[8] }" .S001 1 28
/-! The printer writes each form back: a field of one bit, reserved bits, and a generic word. -/
#guard roundtrip [.struct p (nm "S") [] (some (.index p (t "UInt") [n 8]))
    [.field ⟨nm "a", some ⟨n 7, some (n 4)⟩, .index p (t "UInt") [n 4]⟩,
     .reserved p ⟨n 3, some (n 2)⟩, .reserved p ⟨n 1, none⟩,
     .field ⟨nm "b", some ⟨n 0, some (n 0)⟩, t "Bool"⟩],
  .struct p (nm "R") [⟨p, .comptime, nm "N", t "Nat"⟩]
    (some (.index p (t "UInt") [bin .add (v "N") (n 1)]))
    [.field ⟨nm "v", some ⟨v "N", none⟩, t "Bool"⟩,
     .field ⟨nm "id", some ⟨bin .sub (v "N") (n 1), some (n 0)⟩, .index p (t "UInt") [v "N"]⟩],
  .struct p (nm "E") [] (some (.index p (t "UInt") [n 1])) [.reserved p ⟨n 0, none⟩],
  .struct p (nm "B") [] (some (t "W"))
    [.field ⟨nm "a", some ⟨.field p (.record p (v "P") [.mk (nm "n") (n 7)] none) (nm "n"),
      some (.cond p (v "c") (n 4) (n 0))⟩, t "T"⟩,
     .reserved p ⟨.«match» p (v "s") [.mk [.wild p] (n 3)], some (bin .concat (v "a") (v "b"))⟩]]

end Silicon.Source.Test.Parse
