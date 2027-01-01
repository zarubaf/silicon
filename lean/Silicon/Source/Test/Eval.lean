-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Cli

/-!
These tests check the static evaluator at the boundary of `eval` and `cost`. They check each
operator with its boundary cases, the fit rule, the static faults, and the table of constants.
They also check the calls and the exact charges of the cost model at the budget limits.

The static containers of slice 2 come next. Their tests check the literals, the typed uses,
the index, the selector, and `len`. They also check the equality, the join, the depth bound,
and the nested doubling of section 11.3.

The types as values of slice 2 come next. Their tests check the type constructors with their
charges, the aliases, the table of struct specializations, and the struct cases of section 11.3.

The function types of slice 2 come next. Their tests check the type constructor with its
charge, the typed use, `==`, the join, the constructor, the index, and the hardware `if`.

The function names as values of slice 2 come next. Their tests check the charges of a name,
the generic functions and the builtins, the depth, and the flow through bindings, arguments,
returns, containers, and `==`.

The calls through function values of slice 2 come next. Their tests check the charges, the
number of arguments, the callee rule, the `mut` actuals, and the wait of the callee.

The windows of the `mut` actuals at run time come last. Their tests check `S008` in pass 5
through function values, and its agreement with pass 4 on the calls of function items.
-/

namespace Silicon.Source.Test.Eval

open Silicon.Source

/-! The result of `eval`: the serialization, or the code and the position of the error. -/
def out (src expr : String) (fuel : Nat := 100000000) (depth : Nat := 1000) : String :=
  match Cli.evalText { budget := { fuel, depth } } src expr with
  | .ok (v, _) => v.serialize #[]
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col}"

/-! The fuel that `eval` uses with the default budgets. -/
def cost (src expr : String) : Nat :=
  match Cli.evalText {} src expr with
  | .ok (_, used) => used
  | .error _ => 0

/-! The cost is `units`. This fuel passes, and one unit less gives `S015`. -/
def exact (src expr : String) (units : Nat) : Bool :=
  cost src expr == units && !(out src expr units).startsWith "S" &&
    (out src expr (units - 1)).startsWith "S015"

/-! The result of `cost` with the top selection `t`. -/
def top (src t : String) (fuel : Nat := 100000000) (depth : Nat := 1000) : String :=
  match Cli.costText { budget := { fuel, depth } } src t with
  | .ok text => text
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col}"
  | .reject line => line
  | .usage _ => "usage"
  | .defect _ => "defect"

/-! The ordinary operators on `Int` do not wrap. Division truncates toward zero. -/
#guard out "" "1 + 2" == "(int 3)"
#guard out "" "1 - 2" == "(int -1)"
#guard out "" "18446744073709551615 + 1" == "(int 18446744073709551616)"
#guard out "" "4294967296 * 4294967296" == "(int 18446744073709551616)"
#guard out "" "7 / 2" == "(int 3)"
#guard out "" "-7 / 2" == "(int -3)"
#guard out "" "7 / -2" == "(int -3)"
#guard out "" "-7 % 2" == "(int -1)"
#guard out "" "7 % -2" == "(int 1)"
#guard out "" "-(-5)" == "(int 5)"

/-! The wrapping operators keep the finite type. A static integer takes the other type. -/
#guard out "" "UInt[8](250) +% 10" == "(uint 8 4)"
#guard out "" "UInt[8](0) -% 1" == "(uint 8 255)"
#guard out "" "UInt[8](16) *% 16" == "(uint 8 0)"
#guard out "" "SInt[8](127) +% 1" == "(sint 8 -128)"
#guard out "" "SInt[8](-128) -% 1" == "(sint 8 127)"
#guard out "" "1 +% UInt[1](1)" == "(uint 1 0)"
#guard out "" "-UInt[8](1)" == "(uint 8 255)"
#guard out "" "-SInt[8](-128)" == "(sint 8 -128)"

/-! The bitwise operators. An `Int` uses infinite two's complement. -/
#guard out "" "UInt[8](12) & 10" == "(uint 8 8)"
#guard out "" "UInt[8](12) | 10" == "(uint 8 14)"
#guard out "" "UInt[8](12) ^ 10" == "(uint 8 6)"
#guard out "" "~UInt[8](0)" == "(uint 8 255)"
#guard out "" "~SInt[8](0)" == "(sint 8 -1)"
#guard out "" "~5" == "(int -6)"
#guard out "" "~-1" == "(int 0)"
#guard out "" "-6 & 3" == "(int 2)"
#guard out "" "-6 | 3" == "(int -5)"
#guard out "" "-6 ^ 3" == "(int -7)"
#guard out "" "-6 & -3" == "(int -8)"
#guard out "" "-6 | -3" == "(int -1)"
#guard out "" "-6 ^ -3" == "(int 7)"
#guard out "" "12 & 10" == "(int 8)"

/-! The Boolean operators. `&&` and `||` skip the right operand when the left decides. -/
#guard out "" "!true" == "(bool false)"
#guard out "" "true && false" == "(bool false)"
#guard out "" "false || true" == "(bool true)"
#guard out "" "false && 1 / 0 == 0" == "(bool false)"
#guard out "" "true || 1 / 0 == 0" == "(bool true)"
#guard out "" "true && 1 / 0 == 0" == "S013 1:9"
#guard out "" "if (true) { 1 } else { 1 / 0 }" == "(int 1)"

/-! Equality and order. `UInt` orders unsigned, `SInt` signed. -/
#guard out "" "3 == 3" == "(bool true)"
#guard out "" "true != false" == "(bool true)"
#guard out "" "\"a\" == \"a\"" == "(bool true)"
#guard out "" "UInt[8] == UInt[8]" == "(bool true)"
#guard out "" "UInt[8] == SInt[8]" == "(bool false)"
#guard out "" "UInt[8](255) > 1" == "(bool true)"
#guard out "" "SInt[8](-1) < 1" == "(bool true)"
#guard out "" "SInt[8](-128) <= SInt[8](-128)" == "(bool true)"
#guard out "" "-1 >= 0" == "(bool false)"
#guard out "" "UInt[8](300 - 45) == 255" == "(bool true)"

/-! Shifts. A finite shift of the width or more gives zero or the sign bits. -/
#guard out "" "1 << 8" == "(int 256)"
#guard out "" "-3 >> 1" == "(int -2)"
#guard out "" "-3 >> 100" == "(int -1)"
#guard out "" "3 >> 100" == "(int 0)"
#guard out "" "1 << 64" == "(int 18446744073709551616)"
#guard out "" "UInt[8](1) << 7" == "(uint 8 128)"
#guard out "" "UInt[8](1) << 8" == "(uint 8 0)"
#guard out "" "UInt[8](128) >> 7" == "(uint 8 1)"
#guard out "" "SInt[8](-128) >> 7" == "(sint 8 -1)"
#guard out "" "SInt[8](-128) >> 1000" == "(sint 8 -1)"
#guard out "" "SInt[8](64) >> 1000" == "(sint 8 0)"
#guard out "" "UInt[8](1) << UInt[2](3)" == "(uint 8 8)"
#guard out "" "1 << -1" == "S013 1:1"
#guard out "" "UInt[8](1) << -1" == "S013 1:1"
#guard out "" "UInt[8](1) << SInt[2](1)" == "S010 1:1"
#guard out "" "1 << UInt[2](1)" == "S010 1:1"
#guard out "" "true << 1" == "S010 1:1"

/-! `resize` keeps the signedness, and `reinterpret` keeps the width. -/
#guard out "" "resize(UInt[16], UInt[8](255))" == "(uint 16 255)"
#guard out "" "resize(SInt[16], SInt[8](-1))" == "(sint 16 -1)"
#guard out "" "resize(UInt[4], UInt[8](250))" == "(uint 4 10)"
#guard out "" "resize(SInt[4], SInt[8](-7))" == "(sint 4 -7)"
#guard out "" "resize(SInt[16], UInt[8](1))" == "S010 1:1"
#guard out "" "resize(UInt[16], 1)" == "S010 1:1"
#guard out "" "reinterpret(SInt[8], UInt[8](255))" == "(sint 8 -1)"
#guard out "" "reinterpret(UInt[8], SInt[8](-128))" == "(uint 8 128)"
#guard out "" "reinterpret(UInt[4], SInt[8](1))" == "S010 1:1"

/-! The fit rule `S012`: a value fits its finite type, a `Nat` is not negative, a width is 1 to
65536. -/
#guard out "" "UInt[8](255)" == "(uint 8 255)"
#guard out "" "UInt[8](256)" == "S012 1:1"
#guard out "" "UInt[8](-1)" == "S012 1:1"
#guard out "" "SInt[8](-128)" == "(sint 8 -128)"
#guard out "" "SInt[8](127)" == "(sint 8 127)"
#guard out "" "SInt[8](-129)" == "S012 1:1"
#guard out "" "SInt[8](128)" == "S012 1:1"
#guard out "" "SInt[1](-1)" == "(sint 1 -1)"
#guard out "" "SInt[1](1)" == "S012 1:1"
#guard out "" "Nat(0)" == "(int 0)"
#guard out "" "Nat(-1)" == "S012 1:1"
#guard out "" "UInt[8](1) +% 256" == "S012 1:1"
#guard out "" "UInt[0]" == "S012 1:1"
#guard out "" "UInt[65536]" == "(type (uint 65536))"
#guard out "" "UInt[65537]" == "S012 1:1"

/-! The type rule `S010` on static operands. -/
#guard out "" "UInt[8](1) + 1" == "S010 1:1"
#guard out "" "1 +% 1" == "S010 1:1"
#guard out "" "true + 1" == "S010 1:1"
#guard out "" "UInt[8](1) +% SInt[8](1)" == "S010 1:1"
#guard out "" "UInt[8](1) == UInt[4](1)" == "S010 1:1"
#guard out "" "true < false" == "S010 1:1"
#guard out "" "!1" == "S010 1:1"
#guard out "" "if (1) { 1 } else { 2 }" == "S010 1:1"
#guard out "" "UInt[true]" == "S010 1:1"
#guard out "" "Bool(1)" == "S010 1:1"

/-! The static faults `S013` and the assertions `S014`. -/
#guard out "" "1 / 0" == "S013 1:1"
#guard out "" "1 % 0" == "S013 1:1"
def asserts : String :=
  "comptime fn check(n: Nat) -> Nat {\n" ++
  "    static_assert(n < 4, \"n is small\");\n" ++
  "    comptime if (n == 3) { error(\"three\"); }\n" ++
  "    return n;\n" ++
  "}"
#guard out asserts "check(2)" == "(int 2)"
#guard out asserts "check(3)" == "S014 3:28"
#guard out asserts "check(4)" == "S014 2:5"
#guard out asserts "static_assert(true, \"x\")" == "S010 1:1"

/-! Locals, assignment, `comptime for`, and recursion. -/
def program : String :=
  "comptime fn fact(n: Nat) -> Nat {\n" ++
  "    comptime if (n == 0) { return 1; }\n" ++
  "    return n * fact(n - 1);\n" ++
  "}\n" ++
  "comptime fn sum(n: Nat) -> Int {\n" ++
  "    let mut s = 0;\n" ++
  "    comptime for i in 0..n { s = s + i; }\n" ++
  "    return s;\n" ++
  "}\n" ++
  "comptime fn fib(n: Nat) -> Nat {\n" ++
  "    comptime if (n < 2) { return n; } else { return fib(n - 1) + fib(n - 2); }\n" ++
  "}\n" ++
  "comptime fn mask(comptime w: Nat) -> UInt[w] {\n" ++
  "    let x: UInt[w] = 0;\n" ++
  "    return ~x;\n" ++
  "}\n" ++
  "comptime fn bad(n: Nat) -> Nat {\n" ++
  "    let x = n;\n" ++
  "    x = 1;\n" ++
  "    return n - 5;\n" ++
  "}\n" ++
  "comptime fn none(n: Nat) -> Nat {\n" ++
  "    comptime if (n == 0) { return 0; }\n" ++
  "}\n" ++
  "fn wraps(x: UInt[8]) -> UInt[8] { return x +% 1; }"
#guard out program "fact(20)" == "(int 2432902008176640000)"
#guard out program "fact(0)" == "(int 1)"
#guard out program "sum(10)" == "(int 45)"
#guard out program "sum(0)" == "(int 0)"
#guard out program "fib(15)" == "(int 610)"
#guard out program "mask(12)" == "(uint 12 4095)"
#guard out program "wraps(255)" == "(uint 8 0)"
#guard out program "wraps(256)" == "S012 1:1"
#guard out program "fact(-1)" == "S012 1:1"
#guard out program "bad(1)" == "S010 19:5"
#guard out program "none(0)" == "(int 0)"
#guard out program "none(1)" == "S010 1:1"
#guard out program "fact" == "(function root fact)"
#guard out program "mask" == "S010 1:1"
#guard out program "resize" == "S010 1:1"

/-! A return checks its type. A `Nat` result is not negative. -/
#guard out "comptime fn f(n: Int) -> Nat {\n    return n;\n}" "f(-1)" == "S012 2:5"
#guard out "comptime fn f(n: Int) -> Bool {\n    return n;\n}" "f(1)" == "S010 2:5"
#guard out "comptime fn f(n: Int) -> Int {\n    let x: Nat = n;\n    return x;\n}" "f(-2)" ==
  "S012 2:5"

/-!
A `comptime fn` makes no hardware: a helper that it calls declares a register, so the register
is `S011` at its statement (section 9.4).
-/
#guard out ("fn g() -> Int {\n    reg r: UInt[8] = 0;\n    return 1;\n}\n" ++
  "comptime fn cf() -> Int {\n    return g();\n}") "cf()" == "S011 2:5"

/-!
The expression of `eval` belongs to no instantiation, so it runs in the static mode of the `eval`
command (section 9.4). Each declaration and each `:=` that it reaches is `S011` at the statement,
with the text "Hardware in `eval`", before the `S017` of a combinational module.
-/
def evalHw : String :=
  "fn w() -> Int {\n    wire q: UInt[8];\n    q := 1;\n    return 1;\n}\n" ++
  "fn r() -> Int {\n    reg q: UInt[8] = 0;\n    return 1;\n}\n" ++
  "fn m() -> Int {\n    mem q: [UInt[8]; 4];\n    return 1;\n}\n" ++
  "fn i() -> Int {\n    instance u = C();\n    return 1;\n}\n" ++
  "fn p() -> Int {\n    output q: Bool as \"q\";\n    return 1;\n}\n" ++
  "fn outer() -> Int {\n    return w();\n}\n" ++
  "comptime fn cw() -> Int {\n    return w();\n}\n" ++
  "module C() domains() {\n}\n"
def evalSaid (src expr : String) : String :=
  match Cli.evalText {} src expr with
  | .ok _ => "ok"
  | .error e => e.msg
def evalHwText (k h : String) : String :=
  s!"the `eval` command makes no hardware, but its expression reaches this {k} in `{h}`; " ++
    s!"evaluate an expression that makes no hardware, or elaborate a module that calls `{h}`"
#guard out evalHw "w()" == "S011 2:5"
#guard out evalHw "outer()" == "S011 2:5"
#guard out evalHw "r()" == "S011 7:5"
#guard out evalHw "m()" == "S011 11:5"
#guard out evalHw "i()" == "S011 15:5"
#guard out evalHw "cw()" == "S011 2:5"
#guard evalSaid evalHw "w()" == evalHwText "wire" "w"
#guard evalSaid evalHw "outer()" == evalHwText "wire" "w"
#guard evalSaid evalHw "r()" == evalHwText "register" "r"
#guard evalSaid evalHw "m()" == evalHwText "memory" "m"
#guard evalSaid evalHw "i()" == evalHwText "instance" "i"
#guard evalSaid evalHw "cw()" == evalHwText "wire" "w"
-- A port is hardware too (slice 4): the mode comes before its type and its key.
#guard out evalHw "p()" == "S011 19:5"
#guard evalSaid evalHw "p()" == evalHwText "output" "p"

/-! Constants evaluate once. A constant that depends on itself is `S019` at the use. -/
def consts : String :=
  "const A: Nat = 2;\n" ++
  "const B: UInt[8] = A + 250;\n" ++
  "const C: Nat = C + 1;\n" ++
  "const D: Nat = E;\n" ++
  "const E: Nat = D;\n" ++
  "const F: Nat = 1 / 0;\n" ++
  "const G: Nat = A - 3;"
#guard out consts "A" == "(int 2)"
#guard out consts "B" == "(uint 8 252)"
#guard out consts "B +% B" == "(uint 8 248)"
#guard out consts "C" == "S019 3:16"
#guard out consts "D" == "S019 5:16"
#guard out consts "E" == "S019 4:16"
#guard out consts "F" == "S013 6:16"
#guard out consts "G" == "S012 7:1"

/-!
Exact charges. `1 + 2`: the node 1, each literal 1 and its size 1, and the sum of the operand
sizes 2. A use of a done constant charges only its node.
-/
#guard exact "" "1 + 2" 7
#guard exact "" "true" 2
#guard exact "" "\"abc\"" 5
#guard exact "" "-5" 4
#guard exact "" "UInt[8]" 6
#guard exact "" "UInt[8](3)" 12
#guard exact "" "3 * 4" 6
#guard exact "" "18446744073709551616 * 18446744073709551616" 11
#guard exact "" "1 << 64" 7
#guard exact "" "1 << 63" 6
#guard exact "" "true && false" 5
#guard exact "" "false && true" 3
#guard exact "" "if (true) { 1 } else { 2 }" 5
#guard exact "const A: Nat = 2;" "A + A" 8
#guard exact "const A: Nat = 2;\nconst B: Nat = A;" "B" 7
#guard exact "comptime fn f(n: Nat) -> Nat { return n; }" "f(1)" 11
#guard exact "comptime fn s() -> Int { comptime for i in 0..3 {} return 0; }" "s()" 21
#guard exact "comptime fn s() -> Int { let x = 1; let y = x; return y; }" "s()" 13
/-! A block statement charges its unit once. A builtin argument is a copy: `resize` pays 3. -/
#guard exact "comptime fn s() -> Int { { } return 0; }" "s()" 9
#guard exact "comptime fn s() -> Int { return 0; }" "s()" 8
#guard exact "" "resize(UInt[16], UInt[8](1))" 25
#guard exact "comptime fn s() -> Int { static_assert(true, \"abc\"); return 0; }" "s()" 23
#guard exact program "fact(10)" (cost program "fact(10)")
#guard exact program "sum(100)" (cost program "sum(100)")

/-! A large shift fails before it runs: its charge is the size of its result. -/
#guard out "" "1 << 100000000000" == "S015 1:1"
#guard out "" "1 << 6400000000" 100000000 == "S015 1:1"
#guard cost "" "1 << 64000" == 1006

/-! A shift with an enormous count makes no value above its charge. These pass with 20 units. -/
#guard out "" "0 << 100000000000" 20 == "(int 0)"
#guard out "" "0 << 18446744073709551616" 20 == "(int 0)"
#guard out "" "-1 << 100000000000" 20 == "S015 1:1"
#guard out "" "0 >> 100000000000" 20 == "(int 0)"
#guard out "" "1 >> 100000000000" 20 == "(int 0)"
#guard out "" "-1 >> 100000000000" 20 == "(int -1)"

/-!
The size limit of section 5.4 (issue #255). A static integer has at most 2^32 bits. A string
has at most 2^32 bytes, and a list at most 2^32 elements. The check comes before the
charge, so the largest fuel cannot pay for a larger value. A value at the limit passes the
check, so a small fuel then fails at the charge.
-/
def said (src expr : String) (fuel : Nat) : String :=
  match Cli.evalText { budget := { fuel, depth := 1000 } } src expr with
  | .ok (v, _) => v.serialize #[]
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col} {e.msg}"

def maxFuel : Nat := 2 ^ 64 - 1
def intLimit : String := s!"S015 1:1 {Eval.intLimitText}"

#guard Eval.limit == 4294967296
#guard !Eval.over Eval.limit && Eval.over (Eval.limit + 1)
#guard Eval.bitLength 0 == 0 && Eval.bitLength 1 == 1 && Eval.bitLength 255 == 8
#guard Eval.bitLength (-256) == 9

/-! `<<`: the repro of issue #255, with each sign of the operand. -/
#guard said "" "1 << 4294967296" maxFuel == intLimit
#guard said "" "-1 << 4294967296" maxFuel == intLimit
#guard said "" "3 << 4294967295" maxFuel == intLimit
#guard said "" "1 << 4294967295" 1000 ==
  "S015 1:1 the fuel cannot pay 67108864 unit(s); 995 remain; raise --fuel"
#guard said "" "0 << 18446744073709551616" maxFuel == "(int 0)"
#guard Eval.shlBits 1 (Eval.limit - 1) == Eval.limit && Eval.shlBits 0 (2 ^ 64) == 0

/-!
The other integer operators check a bound from the bit lengths of the operands. Operands at the
limit need a value of 2^32 bits, so these guards check the bounds and `capped` directly.
-/
def passes (b : Nat) : Bool := Eval.capped b ⟨0, fun _ => .ok .unit⟩ matches .ok _
#guard passes Eval.limit && !passes (Eval.limit + 1)
#guard Eval.intBound .add (Eval.limit - 1) 7 == Eval.limit
#guard Eval.intBound .sub Eval.limit 0 == Eval.limit + 1
#guard Eval.intBound .mul (2 ^ 31) (2 ^ 31) == Eval.limit
#guard Eval.intBound .mul (2 ^ 31) (2 ^ 31 + 1) == Eval.limit + 1
#guard Eval.intBound .and Eval.limit 1 == Eval.limit + 1
#guard Eval.intBound .or (Eval.limit - 1) 1 == Eval.limit
#guard Eval.intBound .xor 3 Eval.limit == Eval.limit + 1
#guard Eval.intBound .div Eval.limit Eval.limit == Eval.limit
#guard Eval.intBound .rem Eval.limit Eval.limit == Eval.limit
#guard said "" "~(1 << 4294967295)" 1000 ==
  "S015 1:3 the fuel cannot pay 67108864 unit(s); 994 remain; raise --fuel"
#guard out "" "(1 << 100) * (1 << 100) + ~7 - (5 ^ 3)" == out "" "(1 << 200) - 8 - 6"

/-!
`[T; N]`: the metadata products check the bound of `*`, with 1 more for the zero size. A large
length alone passes, because the zero of the type charges its size before it exists. A tuple
type checks a bound of its sums before they run (`sumBits`).
-/
def metaLimit : String := s!"S015 1:1 {Eval.metaLimitText}"
def zeroLimit : String := s!"S015 1:1 {Eval.zeroLimitText}"
#guard said "" "[Bool; 18446744073709551616]" maxFuel ==
  "(type (array bool 18446744073709551616))"
#guard (said "" "[Bool; 1 << 4294967296]" maxFuel) == s!"S015 1:8 {Eval.intLimitText}"
#guard said "" "[Bool; 18446744073709551616]()" maxFuel == zeroLimit
#guard said "" "[[Bool; 2305843009213693952]; 0]()" maxFuel ==
  "(array (array bool 2305843009213693952) ())"
#guard said "" "[[[(); 2305843009213693952]; 0]; 2]()" maxFuel ==
  "(array (array (array unit 2305843009213693952) 0) " ++
  "((array (array unit 2305843009213693952) ()) (array (array unit 2305843009213693952) ())))"
#guard Eval.arrayBits (Meta.finite 1) (2 ^ 32 - 1) == 32 + 2
#guard Eval.arrayBits ⟨2 ^ 70, 1, 1, 1, true, false, false, false⟩ 1 == 71 + 1
#guard Eval.arrayBits (Meta.finite 8) 4 == 3 + 4
#guard Eval.arrayBits Meta.unit 4 == 3 + 2
#guard Eval.metaBits (Meta.finite 8) == 4 && Eval.metaBits Meta.static == 1
#guard Eval.sumBits [Meta.finite 8, Meta.finite 8] == 4 + 2 && Eval.sumBits [] == 0
#guard Eval.sumBits [⟨2 ^ 70, 1, 1, 1, true, false, false, false⟩] == 71 + 1

/-!
A value that a type makes has a zero size of at most 2^32. A zero above it fails before its
charge, so the runtime never allocates it. A zero at the limit passes the check.
-/
#guard said "" "[Bool; 2305843009213693952]()" maxFuel == zeroLimit
#guard said "" "[[Bool; 65536]; 65536]()" maxFuel == zeroLimit
#guard (said "" "[Bool; 4294967295]()" 1000).startsWith "S015 1:1 the fuel cannot pay 4294967296"
#guard Eval.shlBits 1 (2 ^ 100) == Eval.limit + 1 && Eval.shlBits 1 Eval.limit == Eval.limit + 1
#guard said "" "1 << 340282366920938463463374607431768211456" maxFuel == intLimit
#guard out "" "\"\"" == "(string \"\")"
#guard said "" "data_bits([[UInt[65536]; 4294967296]; 4294967296])" maxFuel ==
  "(int 1208925819614629174706176)"

/-!
`s + t` checks the sum of the byte lengths, and `push` the length of the list plus 1. A value at
the limit needs 2^32 bytes or elements, so the guards check the small cases end to end.
-/
#guard out "" "\"ab\" + \"ü\"" == "(string \"abü\")"
#guard out "comptime fn f() -> Int { let mut xs = list(Int); push(xs, 1); return len(xs); }"
  "f()" == "(int 1)"

/-! A `comptime for` pays its range and each loop value. A large offset thus pays its size. -/
def bigFor : String :=
  "comptime fn f() -> Int { let a = 1 << 64000000; comptime for i in a..a + 10000 {} return 0; }"
#guard out bigFor "f()" 4000000 == "S015 1:49"
def wideFor : String :=
  "comptime fn f() -> Int { let a = 1 << 6400; comptime for i in a..a + 3 {} return 0; }"
#guard exact wideFor "f()" (cost wideFor "f()")
#guard cost wideFor "f()" == 731

/-!
A frame holds only the bindings that run. `f` and `r` declare `locals` locals in a branch that
does not run, so a call does not pay for them in fuel or in memory.
-/
def skipped (locals : Nat) : String :=
  let dead := String.join ((List.range locals).map fun i => s!"let x{i} = 0; ")
  s!"comptime fn f() -> Int \{ comptime if (false) \{ {dead}} let y = 0; return y; }\n" ++
  "comptime fn g(n: Nat) -> Int { comptime for i in 0..n { let z = f(); } return 0; }\n" ++
  s!"comptime fn r(n: Nat) -> Int \{ comptime if (false) \{ {dead}}\n" ++
  "  comptime if (n == 0) { return 0; } return r(n - 1); }\n"
#guard out (skipped 2000) "g(100)" == "(int 0)"
#guard out (skipped 2000) "r(500)" == "(int 0)"
#guard cost (skipped 2000) "g(100)" == cost (skipped 1) "g(100)"

/-! A message prints a large integer as its bit length and cuts a long string. -/
#guard intText (2 ^ 256 - 1) == toString ((2 : Int) ^ 256 - 1)
#guard intText (2 ^ 256) == "an integer of 257 bits"
#guard intText (-(2 ^ 6400000)) == "a negative integer of 6400001 bits"
#guard strText "abc" == "abc"
#guard strText (String.ofList (List.replicate 100 'a')) ==
  String.ofList (List.replicate 64 'a') ++ "... (100 characters)"
#guard out "" "UInt[1 << 6400000]" 100008 == "S012 1:1"
#guard out "" "Nat(-(1 << 6400000))" 400000 == "S012 1:1"
#guard out "" "UInt[8](1 << 6400000)" 400000 == "S012 1:1"
#guard out "" "1 << -(1 << 6400000)" 300000 == "S013 1:1"
#guard out "" "1 << (1 << 6400)" 1000 == "S015 1:1"

/-! A right shift reads its operand in full, so it pays the size of its operand. -/
#guard exact "" "-(1 << 6400) >> 6399" 312
#guard out "" "UInt[8](1) << 100000000000" 20 == "(uint 8 0)"
#guard out "" "SInt[8](-1) >> 100000000000" 20 == "(sint 8 -1)"
#guard out "" "UInt[65536](1) << 100000000000" 20 == "S015 1:1"
#guard out "" "resize(UInt[65536], UInt[8](1))" 20 == "S015 1:1"

/-!
The nesting depth counts active calls. `d(5)` has 6 active calls. The call that goes above the
limit fails.
-/
def deep : String :=
  "comptime fn d(n: Nat) -> Nat {\n" ++
  "    comptime if (n == 0) { return 0; }\n" ++
  "    return d(n - 1);\n" ++
  "}"
#guard out deep "d(5)" (depth := 6) == "(int 0)"
#guard out deep "d(5)" (depth := 5) == "S015 3:12"
#guard out deep "d(0)" (depth := 0) == "S015 1:1"
#guard out deep "d(2000)" == "S015 3:12"

/-! The message of the first error of `eval`. Each budget message names its flag (section 6.2). -/
def msg (src expr : String) (fuel : Nat := 100000000) (depth : Nat := 1000) : String :=
  match Cli.evalOutcome { budget := { fuel, depth } } src expr with
  | .error e => e.msg
  | _ => "no error"

#guard msg deep "d(5)" (depth := 5) == "the nesting depth goes above 5; raise --depth"
#guard msg "" "1 << 4000000000" 1000 ==
  "the fuel cannot pay 62500001 unit(s); 995 remain; raise --fuel"
/-! The result of `eval` is the last charge, so its message names the fuel that suffices. -/
#guard cost "" "[1, 2]" == 8
#guard msg "" "[1, 2]" 18 ==
  "the fuel cannot pay 29 unit(s) of the result; 10 remain; raise --fuel to at least 37"
#guard msg "" "[1, 2]" 37 == "no error"

/-!
A chain of 300 acyclic constants. `eval` nests the 300 constants. The top selection nests one
level more, as section 11.3 states. The typed use of the argument evaluates the parameter type.
Thus the depth 301 passes, and 300 gives `S015`. The typed use belongs to the top selection, not
to `Top`. The argument converts to `UInt[300]`, a finite integer, so the emitted name is
`Top$5`.
-/
def chain : String := Id.run do
  let mut s := "const C0: Nat = 0;\n"
  for k in [1:300] do
    s := s ++ s!"const C{k}: Nat = C{k - 1} + 1;\n"
  return s ++ "module Top(comptime x: UInt[C299 + 1]) {\n}\n"
#guard out chain "C299" (depth := 300) == "(int 299)"
#guard exact chain "C299" 2097
#guard out chain "C299" (depth := 299) == "S015 2:17"
#guard top chain "Top(5)" (depth := 301) ==
  s!"total {cost chain "C299" + 122}\nTop$5 26\n"
#guard top chain "Top(5)" (depth := 300) == "S015 2:17"

/-!
`cost` covers the top selection: its arguments with their `instance` charge, its serialization
of 50 bytes, and its emitted name of 12 bytes. The parameter types charge at the top selection
too, and the size of each argument charges right after its typed use. The fuel 5 thus ends at
the size of `8`, and the fuel 6 ends at the type `Bool`. Then its instantiation charges its
body. The lowering charges 42: the module and its name 11, the domain ports 20, and the design
and its name 11.
-/
def counter : String := "module Counter(comptime W: Nat, comptime E: Bool) {\n}"
#guard top counter "Counter(8, true)" == "total 114\nCounter$8$1b 32\n"
#guard top counter "Counter(8, true)" (fuel := 5) == "S015 1:1"
#guard top counter "Counter(8, true)" (fuel := 6) == "S015 1:45"
#guard top counter "Counter(-1, true)" == "S012 1:1"
#guard top counter "Counter(8, 1)" == "S010 1:1"
#guard top counter "Counter(8)" == "S007 1:1"
#guard top counter "Counter(8, true)" (depth := 0) == "S015 1:1"
#guard top counter "Counter(8 + 1, true)" == "usage"
#guard top counter "Nope(8)" == "usage"

/-! `()`, tuples, and arrays. A literal charges its node, its elements, and its size. -/
#guard out "" "()" == "(unit)"
#guard out "" "(1,)" == "(tuple ((int 1)))"
#guard out "" "(1, true)" == "(tuple ((int 1) (bool true)))"
#guard out "" "[1, 2]" == "(array int ((int 1) (int 2)))"
#guard out "" "[[1, 2], [3, 4]]" ==
  "(array (array int 2) ((array int ((int 1) (int 2))) (array int ((int 3) (int 4)))))"
#guard exact "" "()" 2
#guard exact "" "(1, true)" 8
#guard exact "" "[1, 2]" 8

/-!
The elements of an array take their common type by the operand rule. `UInt[8](2)` charges 12,
and the conversion of `1` charges 2.
-/
#guard out "" "[1, UInt[8](2)]" == "(array (uint 8) ((uint 8 1) (uint 8 2)))"
#guard exact "" "[1, UInt[8](2)]" 20
#guard out "" "[1, true]" == "S010 1:1"
#guard out "" "[[1], [2, 3]]" == "S010 1:1"
#guard out "" "[UInt[8](1), UInt[16](2)]" == "S010 1:1"
#guard out "" "[300, UInt[8](1)]" == "S012 1:1"

/-! `[]` takes its type only at a typed use. As an element or an operand, it is `S010` there. -/
def empty : String :=
  "fn f(x: [UInt[8]; 0]) -> Int { return len(x); }\n" ++
  "fn g(comptime x: [Bool; 0]) -> Int { return len(x); }\n" ++
  "fn h() -> [Bool; 0] { return []; }\n" ++
  "const E: [Bool; 0] = [];"
#guard out empty "f([])" == "(int 0)"
#guard out empty "g([])" == "(int 0)"
#guard out empty "h()" == "(array bool ())"
#guard out empty "E" == "(array bool ())"
#guard out "" "[]" == "S010 1:1"
#guard out "" "[[]]" == "S010 1:2"
#guard out "" "len([])" == "S010 1:5"
#guard out "" "[] == []" == "S010 1:1"
#guard out "fn f() -> Int { let a = []; return 0; }" "f()" == "S010 1:25"
#guard out "fn f() -> Int { []; return 0; }" "f()" == "S010 1:17"
#guard out "fn f() -> Int { let a: [Bool; 1] = []; return 0; }" "f()" == "S010 1:17"

/-!
A typed use of a container converts each element. It charges the size of the value plus the
size of the result: 3 + 3 here. The type `[UInt[8]; 2]` charges 13, and its metadata 3.
-/
def typed (ty v : String) : String := s!"fn f() -> Int \{ let a: {ty} = {v}; return 0; }"
#guard cost (typed "[UInt[8]; 2]" "[1, 2]") "f()" ==
  cost "fn f() -> Int { let a = [1, 2]; return 0; }" "f()" + 16 + 6
#guard out "fn f(a: [UInt[8]; 2]) -> UInt[8] { return a[1]; }" "f([1, 2])" == "(uint 8 2)"
#guard out "fn f(a: [UInt[8]; 2]) -> UInt[8] { return a[1]; }" "f([1, 256])" == "S012 1:1"
#guard out "fn f(a: [UInt[8]; 2]) -> UInt[8] { return a[1]; }" "f([1, 2, 3])" == "S010 1:1"
#guard out "fn f() -> [Nat; 2] { let a: [Nat; 2] = [1, 2]; return a; }" "f()" ==
  "(array nat ((int 1) (int 2)))"
#guard out (typed "[Nat; 2]" "[1, -1]") "f()" == "S012 1:17"
#guard out (typed "(UInt[8], Bool)" "(1, true)") "f()" == "(int 0)"
#guard out (typed "(UInt[8], Bool)" "(1, 2)") "f()" == "S010 1:17"
#guard out (typed "()" "()") "f()" == "(int 0)"
#guard out (typed "Unit" "()") "f()" == "(int 0)"

/-! A `()` part of a container keeps its value when another part converts. -/
#guard out "fn f() -> (Nat, ()) { let x: (Nat, ()) = (1, ()); return x; }" "f()" ==
  "(tuple ((int 1) (unit)))"
#guard out (typed "((), Nat)" "((), 1)") "f()" == "(int 0)"
#guard out (typed "[(Nat, ()); 1]" "[(1, ())]") "f()" == "(int 0)"
def unitArg : String :=
  "module C(comptime A: ([Nat; 2], ())) {\n  output y: Bool;\n  y := true;\n}\n" ++
  "module M() {\n  output y: Bool;\n  instance c = C(([1, 2], ()));\n  y := c.y;\n}\n"
#guard (top unitArg "M()").startsWith "total"
#guard out "fn f() -> Int { let mut a: [Int; 1] = [1]; a = [2]; return a[0]; }" "f()" ==
  "(int 2)"

/-!
The length of an array type is a static `Nat` at its expression. A container type checks its
depth.
-/
#guard out (typed "[Bool; -1]" "[]") "f()" == "S012 1:31"
#guard out (typed "[Bool; true]" "[]") "f()" == "S010 1:31"
#guard out (typed "[[Bool; 1]; 1]" "[[true]]") "f()" (depth := 3) == "(int 0)"
#guard out (typed "[[Bool; 1]; 1]" "[[true]]") "f()" (depth := 2) == "S015 1:24"
#guard out (typed "([Bool; 1],)" "([true],)") "f()" (depth := 2) == "S015 1:24"

/-!
An index and a selector refer to an element, and `len` refers to its array. They charge no
size. The selector can be any number literal.
-/
#guard out "" "[1, 2][1]" == "(int 2)"
#guard out "" "(1, true)[1]" == "(bool true)"
#guard out "" "(1, 2).1" == "(int 2)"
#guard out "" "(1, 2).0x1" == "(int 2)"
#guard out "" "len([1, 2, 3])" == "(int 3)"
#guard exact "" "[1, 2][0]" 11
#guard exact "" "(1, 2).0" 9
#guard exact "" "len([1, 2])" 10
#guard out "" "[1, 2][2]" == "S013 1:8"
#guard out "" "[1, 2][-1]" == "S013 1:8"
#guard out "" "(1, 2).2" == "S013 1:8"
#guard out "" "[1, 2][true]" == "S010 1:8"
#guard out "" "[1, 2][0, 1]" == "S010 1:1"
#guard out "" "[1, 2].0" == "S010 1:1"
#guard out "" "1[0]" == "S010 1:1"
#guard out "" "len(1)" == "S010 1:1"

/-!
A binding of an element copies it. `a[0]` charges 4 and its copy 3, where the literal `[1, 2]`
charges 8.
-/
#guard cost "fn f() -> Int { let a = [[1, 2]]; let b = a[0]; return 0; }" "f()" ==
  cost "fn f() -> Int { let a = [[1, 2]]; let b = [1, 2]; return 0; }" "f()" - 8 + 4 + 3

/-!
`==` and `!=` on containers need a common type for each pair of elements. They charge the sum
of the sizes. The orderings take no container.
-/
#guard out "" "[1, 2] == [1, 2]" == "(bool true)"
#guard out "" "[1, 2] != [1, 3]" == "(bool true)"
#guard out "" "() == ()" == "(bool true)"
#guard out "" "(1, (2, 3)) == (1, (2, 4))" == "(bool false)"
#guard out "" "(\"a\", 1) == (\"a\", 1)" == "(bool true)"
#guard out "" "[1, 2] == [UInt[8](1), 2]" == "(bool true)"
#guard exact "" "[1, 2] == [1, 2]" 23
#guard out "" "[300] == [UInt[8](1)]" == "S012 1:1"
#guard out "" "[1] == [1, 2]" == "S010 1:1"
#guard out "" "(1,) == (1, 2)" == "S010 1:1"
#guard out "" "[1] == (1,)" == "S010 1:1"
#guard out "" "[1] == 1" == "S010 1:1"
#guard out "" "[1] < [2]" == "S010 1:1"
#guard out "" "() >= ()" == "S010 1:1"
#guard out "" "[1] + [2]" == "S010 1:1"

/-! A new container above the nesting depth is `S015` at the node that makes it. -/
#guard out "fn f() -> Int { let a = [[[1]]]; return 0; }" "f()" (depth := 4) == "(int 0)"
#guard out "fn f() -> Int { let a = [[[1]]]; return 0; }" "f()" (depth := 3) == "S015 1:25"
#guard out "fn f() -> Int { let a = (((1,),),); return 0; }" "f()" (depth := 3) == "S015 1:25"
#guard msg "fn f() -> Int { let a = [[[1]]]; return 0; }" "f()" (depth := 3) ==
  "the depth 4 goes above the nesting depth 3; raise --depth to at least 4"

/-!
A container holds hardware elements and handles (section 5.1). An element is `raw`, so `[r]`
holds the handle of `r`. A hardware index is `S011` at the index.
-/
def hw (body : String) : String :=
  "module M(comptime N: Nat) {\n  input x: UInt[8];\n  output y: UInt[8];\n" ++
  "  reg r: UInt[8] = 0;\n" ++ body ++ "\n  r := x;\n  y := r;\n}\n"
#guard top (hw "  let t = (1, x);") "M(1)" == "total 146\nM$1 103\n"
#guard top (hw "  let t = [r];") "M(1)" == "total 138\nM$1 95\n"
#guard top (hw "  let t = [r];") "M(1)" (fuel := 137) == "S015 1:1"
#guard top (hw "  let h = x +% 1;\n  let u = [1, 2][h];") "M(1)" == "S011 6:18"
#guard top (hw "  let h = x +% 1;\n  let u: [Int; h] = [1];") "M(1)" == "S011 6:16"
#guard top (hw "  let u = x.0;") "M(1)" == "S010 5:11"
#guard top (hw "  let u = len(x);") "M(1)" == "S010 5:11"
#guard top (hw "  let t = [1, 2] == x;") "M(1)" == "S010 5:11"
#guard top (hw "  let t = [1, 2];\n  let u = t[N];") "M(2)" == "S013 6:13"
#guard (top (hw "  let t = [1, 2];\n  let u = t[N];") "M(1)").startsWith "total"

/-!
The charges of a family entry (section 5.4). The key `3` charges its node and its size, 2 units,
and nothing else. A selection `req[3]` charges the index node, the name node, and its key: 3
units more than the name `req`. A target `g[3]` charges its index step and its key: 3 units
more than the root `g`. The lowering charges the made field `3f` as an integer of the size 1, so
each core name `req$3f` or `g$3f` costs 1 unit more. Each pair thus differs by 7 units.
-/
def famIn (port use : String) : String :=
  s!"module M() \{\n  input {port}: Bool;\n  output o: Bool;\n  o := {use};\n}\n"
def famOut (port use : String) : String :=
  s!"module M() \{\n  input a: Bool;\n  output {port}: Bool;\n  {use} := a;\n}\n"
#guard top (famIn "req" "req") "M" == "total 70\nM 42\n"
#guard top (famIn "req[3]" "req[3]") "M" == "total 77\nM 49\n"
#guard top (famIn "req[3]" "req[3]") "M" (fuel := 76) == "S015 1:1"
#guard top (famOut "g" "g") "M" == "total 66\nM 38\n"
#guard top (famOut "g[3]" "g[3]") "M" == "total 73\nM 45\n"
#guard top (famOut "g[3]" "g[3]") "M" (fuel := 72) == "S015 1:1"
-- A key is below 2^32, so a key of the size 2 is out of its range.
#guard top (famIn "req[1 << 64]" "req[1 << 64]") "M" == "S012 2:13"

/-!
The nested doubling of section 11.3: making `a_k` charges `2^(k + 2) - 1`. Each `let` adds 4
units: the statement, the literal, and the two names. The join of the two element types
visits `k` pairs of arrays. With the fuel 1000000, the sum first goes above the fuel at the
`let` of `a17`.
-/
def doubling (k : Nat) : String :=
  "fn d() -> Int {\n" ++ String.join ((List.range (k + 1)).map fun i =>
    if i == 0 then "  let a0 = [0, 0];\n" else s!"  let a{i} = [a{i - 1}, a{i - 1}];\n") ++
  "  return 0;\n}"
#guard exact (doubling 0) "d()" 17
#guard (List.range 6).all fun k =>
  cost (doubling (k + 1)) "d()" == cost (doubling k) "d()" + 2 ^ (k + 3) - 1 + 4 + (k + 1)
#guard out (doubling 20) "d()" 1000000 == "S015 19:13"

/-!
The expected type flows into the elements of a literal, so a nested `[]` takes its type there.
Without a typed use, the first `[]` is `S010`. The shape of the literal must match the type.
-/
#guard out "fn f() -> [[Bool; 0]; 1] { let x: [[Bool; 0]; 1] = [[]]; return x; }" "f()" ==
  "(array (array bool 0) ((array bool ())))"
#guard out "fn f() -> ([Bool; 0], Int) { return ([], 1); }" "f()" ==
  "(tuple ((array bool ()) (int 1)))"
#guard out "fn g(x: [[Bool; 0]; 2]) -> Int { return len(x); }" "g([[], []])" == "(int 2)"
#guard out "fn f() -> Int { let x: [Bool; 0] = [[]]; return 0; }" "f()" == "S010 1:17"
#guard out "fn f() -> Int { let x = ([], 1); return 0; }" "f()" == "S010 1:26"
#guard out "" "[1, []]" == "S010 1:5"

/-!
An assignment to a place with an index or a selector `.N` replaces the selected part. The
right side takes the element type. A binding that shares the root keeps its value.
-/
def body (s : String) : String := s!"fn f() -> Int \{ {s} }"
#guard out (body "let mut a = [1, 2]; a[0] = 5; return a[0];") "f()" == "(int 5)"
#guard out "fn f() -> [[Int; 2]; 2] { let mut a = [[1, 2], [3, 4]]; a[1][0] = 9; return a; }"
  "f()" == "(array (array int 2) ((array int ((int 1) (int 2))) (array int ((int 9) (int 4)))))"
#guard out ("fn f() -> (Int, (Bool, Int)) { let mut a = (1, (true, 2)); a.1.0 = false; " ++
  "a.1.1 = 7; return a; }") "f()" == "(tuple ((int 1) (tuple ((bool false) (int 7)))))"
#guard out "fn f() -> [(Int, Int); 1] { let mut a = [(1, 2)]; a[0].1 = 5; return a; }" "f()" ==
  "(array (tuple (int int)) ((tuple ((int 1) (int 5)))))"
#guard out "fn f() -> [[Int; 2]; 1] { let mut a = [[1, 2]]; let b = a; a[0][0] = 9; return b; }"
  "f()" == "(array (array int 2) ((array int ((int 1) (int 2)))))"
#guard out "fn f() -> Int { let mut x: [[Bool; 0]; 1] = [[]]; x[0] = []; return len(x[0]); }"
  "f()" == "(int 0)"

/-!
The indices of the place evaluate first, from left to right, each with its checks. Then the
right side evaluates.
-/
#guard out (body "let mut a = [[1, 2]]; a[1 / 0][0] = 1 / 0; return 0;") "f()" == "S013 1:41"
#guard out (body "let mut a = [[1, 2]]; a[0][1 / 0] = 1 / 0; return 0;") "f()" == "S013 1:44"
#guard out (body "let mut a = [[1, 2]]; a[0][5] = 1 / 0; return 0;") "f()" == "S013 1:44"
#guard out (body "let mut a = [[1, 2]]; a[0][0] = 1 / 0; return 0;") "f()" == "S013 1:49"
#guard out (body "let mut a = (1, 2); a.2 = 3; return 0;") "f()" == "S013 1:39"
#guard out (body "let mut a: [UInt[8]; 2] = [1, 2]; a[0] = 256; return 0;") "f()" ==
  "S012 1:51"
#guard out (body "let mut a: [UInt[8]; 2] = [1, 2]; a[0] = true; return 0;") "f()" ==
  "S010 1:51"
#guard out (body "let a = [1, 2]; a[0] = 3; return 0;") "f()" == "S010 1:33"
#guard out (body "let mut a = [1, 2]; a[0, 1] = 3; return 0;") "f()" == "S010 1:37"
#guard out (body "let mut a = 1; a[0] = 3; return 0;") "f()" == "S010 1:32"

/-!
Each step of the place charges 1 at its node before it applies. The update copies only the
containers on its path, so it charges nothing more. The statement and the step `[0]` charge 1
each, and the index `0` and the right side `5` charge 2 each. A reference on the right side pays its
copy: the name `b` charges 1, and its copy 3.
-/
#guard cost (body "let mut a = [1, 2]; a[0] = 5; return 0;") "f()" ==
  cost (body "let mut a = [1, 2]; return 0;") "f()" + 6
#guard cost (body "let mut a = [[1, 2]]; let b = [3, 4]; a[0] = b; return 0;") "f()" ==
  cost (body "let mut a = [[1, 2]]; let b = [3, 4]; return 0;") "f()" + 1 + 1 + 2 + 1 + 3

/-! Each selector `.N` charges 1: the statement, the three steps, and the right side add 6. -/
#guard cost (body "let mut a = ((1, (2, 3)), 4); a.0.1.0 = 5; return 0;") "f()" ==
  cost (body "let mut a = ((1, (2, 3)), 4); return 0;") "f()" + 1 + 3 + 2

/-!
The step `[1]` charges at its node `1:39` after the index `0` at `1:41` and before the index
`1`. The index `1`, the right side `5`, and `return 0;` charge 8 units after it.
-/
def twoSteps : String := body "let mut a = [[1, 2]]; a[0][1] = 5; return 0;"
#guard out twoSteps "f()" (cost twoSteps "f()" - 9) == "S015 1:39"
#guard out twoSteps "f()" (cost twoSteps "f()" - 10) == "S015 1:41"

/-!
A join charges 1 for each pair of container types that it visits. `[1, 2]` joins no container,
and `[[1], [2]]` visits one pair of arrays: it charges 1 more than the tuple `([1], [2])`. `==`
on two arrays joins their element types. The outer pair of the equality below visits one pair
of arrays, after the two literals and before the sum of the sizes.
-/
#guard cost "" "[[1], [2]]" == cost "" "([1], [2])" + 1
#guard exact "" "[[1], [2]] == [[1], [2]]" (1 + 2 * cost "" "[[1], [2]]" + 1 + 10)

/-!
A type is a static value of type `Type`. `[T; N]` in an expression is a type. A type equality
charges the sum of the sizes: `Bool == Bool` charges its node, the two names, and 2.
`[UInt[8]; 4]` charges its node, 6 for `UInt[8]`, and 2 for `4`. Then it charges its size 4
and the three products of its metadata, 3.
-/
#guard out "" "Bool" == "(type bool)"
#guard out "" "Type" == "(type type)"
#guard out "" "[UInt[8]; 4]" == "(type (array (uint 8) 4))"
#guard out "" "[[Bool; 2]; 3]" == "(type (array (array bool 2) 3))"
#guard out "" "(Bool, Nat)" == "(tuple ((type bool) (type nat)))"
#guard out "" "[Bool, UInt[8]]" == "(array type ((type bool) (type (uint 8))))"
#guard out "" "[Bool; 2] == [Bool; 2]" == "(bool true)"
#guard out "" "[Bool; 2] != [Bool; 3]" == "(bool true)"
#guard exact "" "Bool == Bool" 5
#guard exact "" "[UInt[8]; 4]" 16
#guard out "" "[Bool; -1]" == "S012 1:8"
#guard out "" "[Bool; 2][0]" == "S007 1:1"
#guard out "" "[[Bool; 1]; 1]" (depth := 2) == "S015 1:1"

/-!
A tuple type charges its size, then the sums of its metadata. The sums charge the sizes of the
four integers of each element, then the sizes of the four new integers. Here these are the node
1, the two names 2, the size 3, the reads 8, and the metadata 4, less the node of `Bool`.
-/
def body2 (s : String) : String := s!"fn f() -> Type \{ {s} }"
#guard out (body2 "type X = (Bool, UInt[8]); return X;") "f()" ==
  "(type (tuple (bool (uint 8))))"
#guard cost (body "type X = (Bool, Bool); return 0;") "f()" ==
  cost (body "type X = Bool; return 0;") "f()" + 17

/-!
A local of type `Type` is a static value and can be a type. A local that holds another value is
`S010` at the type name. An index of a local is `S007` in `Elab`.
-/
#guard out "fn f(comptime T: Type, x: T) -> T { return x; }" "f(UInt[8], 3)" == "(uint 8 3)"
#guard out "fn f(T: Type) -> Type { return [T; 2]; }" "f(Bool)" == "(type (array bool 2))"
#guard out "fn f(comptime T: Type) -> Type { let mut u = T; u = (T, T); return u; }" "f(Bool)" ==
  "S010 1:49"
#guard out "fn f(Bool: Nat, x: Bool) -> Int { return 0; }" "f(1, 2)" == "S010 1:20"
#guard out "fn f(comptime T: Type) -> Int { let x: T[2] = 0; return 0; }" "f(Bool)" == "S007 1:40"
#guard out "fn f(comptime T: Type) -> Int { let x = T[2]; return 0; }" "f(Bool)" == "S007 1:41"

/-!
A `type` item is a constant of type `Type`. It evaluates at its first use. A `type` statement
binds a local of type `Type`. A cycle of aliases is `S019` at the use in progress.
-/
def aliases : String :=
  "type T = UInt[8];
type U = V;
type V = U;
const C: Type = [T; 2];
" ++
  "fn f() -> T { type X = [T; 2]; let x: X = [1, 2]; return x[1]; }"
#guard out aliases "T" == "(type (uint 8))"
#guard out aliases "T == UInt[8]" == "(bool true)"
#guard out aliases "C" == "(type (array (uint 8) 2))"
#guard out aliases "f()" == "(uint 8 2)"
#guard out aliases "U" == "S019 3:10"
#guard out aliases "V" == "S019 2:10"

/-!
A struct type is a static value. Its identity is the struct item and its static arguments. The
first use charges the size of the struct type, evaluates the field types in the scope of the
struct, and charges the metadata. `P[8]` charges its node, its name, the argument 2, the size
2, the parameter type 1, the field types 6, and the metadata 8 + 4. A later use charges only
its node, its name, its argument, and its parameter type.
-/
def structs : String :=
  "struct P(comptime W: Nat) { a: UInt[W], b: Bool }
struct Q { p: P[8], q: [P[4]; 2] }
" ++
  "struct R { r: R }
struct A { b: B }
struct B { a: A }
" ++
  "struct L(comptime T: Type) { a: T }
struct S { a: X }
type X = S;
" ++
  "struct F(comptime W: Nat) { a: UInt[W - 1] }"
#guard out structs "P[8]" == "(type (struct root P ((int 8))))"
#guard out structs "Q" == "(type (struct root Q ()))"
#guard out structs "L[L[Bool]]" ==
  "(type (struct root L ((type (struct root L ((type bool)))))))"
#guard out structs "P[8] == P[8]" == "(bool true)"
#guard out structs "P[8] == P[9]" == "(bool false)"
#guard out structs "[P[8]; 2]" == "(type (array (struct root P ((int 8))) 2))"
#guard exact structs "P[8]" 26
#guard exact structs "P[8] == P[8]" 37
#guard out structs "P[-1]" == "S012 1:1"
#guard out structs "P[true]" == "S010 1:1"
#guard out structs "F[1]" == "S012 9:32"
#guard out structs "R" == "S019 3:15"
#guard out structs "A" == "S019 5:15"
#guard out structs "S" == "S019 8:10"

/-!
The key of a specialization holds each argument after its typed use at its parameter type: the
normalized identity. Thus `N[8]` and `N[UInt[4](8)]` are one type. Each use pays the conversion
and gets its errors. A typed use at `Nat` does not convert a `UInt`.
-/
def norm : String :=
  "struct N(comptime W: UInt[4]) { a: Bool }
struct P(comptime W: Nat) { a: Bool }"
#guard out norm "N[8]" == "(type (struct root N ((uint 4 8))))"
#guard out norm "N[UInt[4](8)]" == "(type (struct root N ((uint 4 8))))"
#guard out norm "N[8] == N[UInt[4](8)]" == "(bool true)"
#guard exact norm "N[8] == N[8]" 42
#guard exact norm "N[8] == N[UInt[4](8)]" 50
#guard out norm "N[16]" == "S012 1:1"
#guard out norm "N[UInt[8](8)]" == "S010 1:1"
#guard out norm "P[UInt[4](8)]" == "S010 1:1"

/-!
A literal with `[]` as a struct argument takes the type of its parameter, as a module argument
does. This holds also for a nested literal and for a parameter type that depends on an earlier
argument. A literal of another shape is `S010` at the use.
-/
def empties : String :=
  "struct P(comptime X: [Bool; 0]) { a: Bool }
struct Q(comptime n: Nat, comptime X: [[Bool; 0]; n]) { a: Bool }"
#guard out empties "P[[]]" == "(type (struct root P ((array bool ()))))"
#guard out empties "P[[]] == P[[Bool; 0]()]" == "(bool true)"
#guard out empties "Q[1, [[]]]" ==
  "(type (struct root Q ((int 1) (array (array bool 0) ((array bool ()))))))"
#guard out empties "Q[2, [[]]]" == "S010 1:1"
#guard out empties "P[[[]]]" == "S010 1:1"

/-!
A use of a struct while its own parameter types evaluate is a cycle: `S019` at the use. This
holds also for a cycle of two structs through their parameter types.
-/
def paramCycle : String :=
  "struct P(comptime x: P[1]) { a: Bool }
struct A(comptime x: B[1]) { a: Bool }
struct B(comptime y: A[1]) { a: Bool }"
#guard out paramCycle "P[1]" == "S019 1:22"
#guard out paramCycle "A[1]" == "S019 3:22"

/-!
The struct chain of section 11.3, specialized from the innermost struct outward. `S_k` has the
depth `k + 2`. It runs at the exact depth, and one level above it gives `S015` at its use.
-/
def structChain (k : Nat) : String :=
  "struct S0 { a: Bool }
" ++
  String.join ((List.range k).map fun i => s!"struct S{i + 1} \{ a: S{i} }\n") ++
  "fn f() -> Int {\n" ++
  String.join ((List.range (k + 1)).map fun i => s!"  type T{i} = S{i};\n") ++ "  return 0;\n}"
#guard out (structChain 5) "f()" (depth := 7) == "(int 0)"
#guard out (structChain 5) "f()" (depth := 6) == "S015 13:13"

/-!
The chain of 300 acyclic structs of section 11.3. The first use specializes each struct in
turn, so the call and the 300 specializations nest 301 levels deep. One level below gives
`S015` at the use of the last struct.
-/
def structDeep (k : Nat) : String :=
  String.join ((List.range (k - 1)).map fun i => s!"struct S{i} \{ a: S{i + 1} }\n") ++
  s!"struct S{k - 1} \{ a: Bool }\n" ++ "fn f() -> Int { type X = S0; return 0; }"
#guard out (structDeep 300) "f()" (depth := 301) == "(int 0)"
#guard out (structDeep 300) "f()" (depth := 300) == "S015 299:18"

/-!
The loop `t = P[t];` of section 11.3. The type `t` nests its arguments, so each step adds 1 to
its depth. The loop runs at the exact depth, and one more step gives `S015` at the node `P[t]`.
-/
def nest (k : Nat) : String :=
  "struct P(comptime T: Type) { x: Bool }
" ++
  s!"fn f() -> Int \{\n  let mut t: Type = Bool;\n  comptime for i in 0..{k} \{\n" ++
  "    t = P[t];
  }
  return 0;
}"
#guard out (nest 9) "f()" (depth := 10) == "(int 0)"
#guard out (nest 10) "f()" (depth := 10) == "S015 5:9"

/-!
The doubling chain of section 11.3: each `S_k` has two fields of `S_(k-1)`, so its width is
`64 * 2^k`. The metadata stays cheap: each step charges 17 units while the four integers fit
one word, and 200 steps charge less than 6000 units.
-/
def wide (k : Nat) : String :=
  "struct S0 { a: UInt[64] }
" ++
  String.join ((List.range k).map fun i => s!"struct S{i + 1} \{ a: S{i}, b: S{i} }\n") ++
  "fn f() -> Int {\n" ++
  String.join ((List.range (k + 1)).map fun i => s!"  type T{i} = S{i};\n") ++ "  return 0;\n}"
#guard (List.range 50).all fun k => cost (wide (k + 1)) "f()" == cost (wide k) "f()" + 17
#guard cost (wide 200) "f()" < 6000
#guard out (wide 3) "S3" == "(type (struct root S3 ()))"

/-!
A record constructor charges the copies of its arguments, the typed use of each field in
declaration order, and the size of the record. `P[8](1, true)` adds 12 units to `P[8]`: the call
1, the arguments 4, their copies 2, the conversion of `1` 2, and the size 3. A field type that
differs is `S010`, and a value that does not fit is `S012`. A field `.f` only refers, so it
charges its node. A missing field is `S010`.
-/
def recs : String :=
  "struct P(comptime W: Nat) { a: UInt[W], b: Bool }
struct Q { p: P[8], q: [P[4]; 2] }
struct E {}
struct T { t: Type }
type X = P[8];
"
#guard out recs "P[8](1, true)" == "(record (struct root P ((int 8))) ((uint 8 1) (bool true)))"
#guard exact recs "P[8](1, true)" 38
#guard exact recs "P[8](1, true).a" 39
#guard out recs "P[8](1, true).a" == "(uint 8 1)"
#guard out recs "X(1, true).b" == "(bool true)"
#guard out recs "T(Bool).t" == "(type bool)"
#guard out recs "E" == "(type (struct root E ()))"
#guard out recs "P[8](256, true)" == "S012 1:1"
#guard out recs "P[8](1, 2)" == "S010 1:1"
#guard out recs "P[8]([], true)" == "S010 1:1"
#guard out recs "P[8](1, true).c" == "S010 1:1"
#guard out recs "(1, 2).a" == "S010 1:1"
#guard out recs "X(1)" == "S007 1:1"
#guard out recs "[P[8](1, true), P[8](2, false)]" ==
  "(array (struct root P ((int 8))) " ++
  "((record (struct root P ((int 8))) ((uint 8 1) (bool true))) " ++
  "(record (struct root P ((int 8))) ((uint 8 2) (bool false)))))"

/-!
`==` on two records needs one struct type. The join of the two types charges as a type equality,
2 + 2 here. The operator then charges the sum of the sizes, 3 + 3. The second constructor uses
the done specialization.
-/
#guard out recs "P[8](1, true) == P[8](1, true)" == "(bool true)"
#guard out recs "P[8](1, true) != P[8](1, false)" == "(bool true)"
#guard exact recs "P[8](1, true) == P[8](1, true)" 67
#guard out recs "P[8](1, true) == P[4](1, true)" == "S010 1:1"
#guard out recs "P[8](1, true) == (1, true)" == "S010 1:1"
#guard out recs "P[8](1, true) < P[8](1, true)" == "S010 1:1"

/-!
`T()` is the zero of a hardware data type, also of a struct type. It charges its node and the
size of the zero from the metadata, before it exists. A type that is not hardware data is
`S010`, also a struct with a field that is not. A struct without fields is hardware data with no
bit. The zero checks its depth first: a record is one level deeper than its struct type.
-/
#guard out recs "Bool()" == "(bool false)"
#guard out recs "SInt[8]()" == "(sint 8 0)"
#guard out recs "Unit()" == "(unit)"
#guard out recs "[UInt[8]; 2]()" == "(array (uint 8) ((uint 8 0) (uint 8 0)))"
#guard out recs "P[8]()" == "(record (struct root P ((int 8))) ((uint 8 0) (bool false)))"
#guard out recs "E()" == "(record (struct root E ()) ())"
#guard out recs "Q()" ==
  "(record (struct root Q ()) ((record (struct root P ((int 8))) ((uint 8 0) (bool false))) " ++
  "(array (struct root P ((int 4))) " ++
  "((record (struct root P ((int 4))) ((uint 4 0) (bool false))) " ++
  "(record (struct root P ((int 4))) ((uint 4 0) (bool false)))))))"
#guard exact recs "Bool()" 3
#guard exact recs "P[8]()" 30
#guard out recs "Int()" == "S010 1:1"
#guard out recs "Type()" == "S010 1:1"
#guard out recs "T()" == "S010 1:1"
#guard out recs "[[UInt[8]; 1048576]; 1048576]()" == "S015 1:1"
#guard out recs "[[Bool; 1]; 1]()" (depth := 3) ==
  "(array (array bool 1) ((array bool ((bool false)))))"
#guard out recs "Q()" (depth := 4) == "S015 1:1"
#guard (out recs "Q()" (depth := 5)).startsWith "(record"

/-!
`data_bits(T)` charges its node, its name, and the size of the width: the metadata of `T` holds
the width. A value that is not a type and a type that is not hardware data are `S010`.
-/
#guard out recs "data_bits(Q)" == "(int 19)"
#guard out recs "data_bits([P[3]; 3])" == "(int 12)"
#guard out recs "data_bits(E)" == "(int 0)"
#guard out recs "data_bits(Unit)" == "(int 0)"
#guard exact recs "data_bits(P[8])" 29
#guard out recs "data_bits(T)" == "S010 1:1"
#guard out recs "data_bits(Int)" == "S010 1:1"
#guard out recs "data_bits(1)" == "S010 1:1"

/-! `T.data_bits()` binds its receiver to `T`, the parameter without `comptime`. -/
#guard out recs "Q.data_bits()" == "(int 19)"
#guard out recs "Int.data_bits()" == "S010 1:1"

/-!
A field is a step of a place. Each step charges 1 before it applies. The right side is a typed
use at the type of the field. Thus `q.p.b = false;` costs 4 units more than an empty block: the
statement 1, the two steps 2, and the literal 2, without the block 1. An error of a step or of
the typed use is at 6:32, where the statement and its target start.
-/
def place (s : String) : String :=
  recs ++ s!"fn f() -> Q \{ let mut q = Q(); {s} return q; }"
#guard out (place "q.q[1].b = true; q.p.a = 300 - 45;") "f()" ==
  "(record (struct root Q ()) ((record (struct root P ((int 8))) ((uint 8 255) (bool false))) " ++
  "(array (struct root P ((int 4))) " ++
  "((record (struct root P ((int 4))) ((uint 4 0) (bool false))) " ++
  "(record (struct root P ((int 4))) ((uint 4 0) (bool true)))))))"
#guard cost (place "q.p.b = false;") "f()" == cost (place "{ }") "f()" + 4
#guard out (place "q.p.a = 256;") "f()" == "S012 6:32"
#guard out (place "q.p.b = 1;") "f()" == "S010 6:32"
#guard out (place "q.r = 1;") "f()" == "S010 6:32"
#guard out (place "q.p = P[4](1, true);") "f()" == "S010 6:32"

/-! Errors of the earlier passes come first, also in `EXPR`. -/
#guard out "const A: Nat = ;" "1" == "S001 1:16"
#guard out "" "x" == "S003 1:1"
#guard out "" "1 +" == "S001 1:4"
#guard out "" "UInt[8, 9]" == "S007 1:1"
#guard out "module M() { reg r: Bool = false; }" "M" == "S003 1:1"

/-!
Strings (section 5.1). `+` joins two strings and charges the sum of their sizes: 1 for the
node, 4 for each literal, and 6 for the join. No ordering takes a string.
-/
#guard out "" "\"ab\" + \"cd\"" == "(string \"abcd\")"
#guard exact "" "\"ab\" + \"cd\"" 15
#guard out "" "\"a\" == \"a\"" == "(bool true)"
#guard out "" "\"a\" != \"b\"" == "(bool true)"
#guard out "" "\"a\" < \"b\"" == "S010 1:1"
#guard out "" "\"a\" * \"b\"" == "S010 1:1"
#guard out "" "\"a\" + 1" == "S010 1:1"
#guard out "" "String" == "(type string)"
#guard out "comptime fn f(s: String) -> String { return s + \"!\"; }" "f(\"a\")" ==
  "(string \"a!\")"
#guard out "comptime fn f() -> String { let mut s = \"a\"; s = s + \"b\"; return s; }" "f()" ==
  "(string \"ab\")"
#guard out "comptime fn f() -> String { let s: String = 1; return s; }" "f()" == "S010 1:29"

/-!
`s[i]` gives a string with the scalar `i` of `s`. It charges the size of `s` after the type of
the index and before its range. The units are 1 for the node, 7 for the literal, 2 for the
index, and 6 for the scan. Thus a fuel of 11 fails at the charge, and 12 reaches the range check.
-/
#guard out "" "\"héllo\"[1]" == "(string \"é\")"
#guard exact "" "\"héllo\"[1]" 16
#guard out "" "\"abc\"[UInt[8](2)]" == "(string \"c\")"
#guard out "" "\"abc\"[3]" == "S013 1:7"
#guard out "" "\"abc\"[-1]" == "S013 1:7"
#guard out "" "\"abc\"[true]" == "S010 1:7"
#guard out "" "\"abc\"[5]" (fuel := 11) == "S015 1:1"
#guard out "" "\"abc\"[5]" (fuel := 12) == "S013 1:7"

/-! `len(s)` counts the scalars and charges the size of `s` before the scan. -/
#guard out "" "len(\"héllo\")" == "(int 5)"
#guard out "" "len(\"\")" == "(int 0)"
#guard exact "" "len(\"abc\")" 11

/-!
`str(n)` gives the decimal form of an `Int`. It charges the copy of `n`, the square of its
size, and the size of the result. Thus `str(-5)` charges 4 for `-5`, then 1, 1, and 3.
-/
#guard out "" "str(-5)" == "(string \"-5\")"
#guard exact "" "str(-5)" 11
#guard out "" "str(1 << 64)" == "(string \"18446744073709551616\")"
#guard exact "" "str(1 << 64)" (cost "" "1 << 64" + 2 + 2 + 4 + 21)
#guard out "" "str(UInt[8](1))" == "S010 1:1"
#guard out "" "str(\"a\")" == "S010 1:1"

/-!
`List[T]` is a type with the size 1 plus `T`. `list(T)` makes an empty list. It charges its
node, the callee, the copy of `T`, and 1 for the list.
-/
#guard out "" "List[Int]" == "(type (list int))"
#guard exact "" "List[Int]" 5
#guard out "" "List" == "S007 1:1"
#guard out "" "List[1]" == "S010 1:1"
#guard out "" "list(Int)" == "(list int ())"
#guard exact "" "list(Int)" 5
#guard out "" "list(1)" == "S010 1:1"
#guard out "" "List[List[Int]]" (depth := 2) == "S015 1:1"
#guard out "" "list(List[Int])" (depth := 2) == "S015 1:1"

/-! The list functions on a `let mut` place, each on its own line. -/
def lists : String :=
  "comptime fn f() -> List[Int] { let mut xs = list(Int); push(xs, 1); push(xs, 2); " ++
    "return xs; }\n" ++
  "comptime fn g() -> Int { let mut xs = list(Int); push(xs, 7); return pop(xs); }\n" ++
  "comptime fn h() -> Int { let mut xs = list(Int); return pop(xs); }\n" ++
  "comptime fn i() -> List[Int] { let mut xs = f(); xs[0] = 5; return xs; }\n" ++
  "comptime fn u() -> List[UInt[8]] { let mut xs = list(UInt[8]); push(xs, 1); return xs; }\n" ++
  "comptime fn v() -> Int { let mut xs = list(UInt[8]); push(xs, 300); return 0; }\n" ++
  "comptime fn w() -> Int { let mut xs = list(Int); push(xs, true); return 0; }\n" ++
  "comptime fn a() -> Int { let mut x = 1; push(x, 1); return 0; }\n" ++
  "comptime fn t() -> (List[Int], Int) { let mut t = (list(Int), 1); push(t.0, 3); return t; }\n" ++
  "comptime fn d() -> Int { let mut xs = list(Type); push(xs, List[List[Int]]); return 0; }\n" ++
  "comptime fn e() -> List[[Int; 0]] { let mut xs = list([Int; 0]); push(xs, []); return xs; }\n"

/-!
`push` and `pop` change the list place. `pop` of an empty list is `S013` at the call. `push`
makes the typed use of its element, and a value that does not fit is `S012` at the call.
-/
#guard out lists "f()" == "(list int ((int 1) (int 2)))"
#guard out lists "g()" == "(int 7)"
#guard out lists "h()" == "S013 3:57"
#guard out lists "u()" == "(list (uint 8) ((uint 8 1)))"
#guard out lists "v()" == "S012 6:54"
#guard out lists "w()" == "S010 7:50"
#guard out lists "a()" == "S010 8:41"
#guard out lists "t()" == "(tuple ((list int ((int 3))) (int 1)))"
#guard out lists "e()" == "(list (array int 0) ((array int ())))"

/-!
`f()` costs 31 units: the call 2, its result type 5, its body block 1, the `let` 6, each `push`
6, and the `return` 5. Each `push` costs its statement 1, its node 1, its callee 1, the literal
2, and the size of the element 1.
-/
#guard exact lists "f()" 31
#guard exact lists "g()" 21

/-! The new depth of a list comes from the element alone. -/
#guard out lists "d()" (depth := 3) == "S015 10:51"
#guard out lists "d()" (depth := 4) == "(int 0)"

/-!
The new depth of the root counts the steps of the place. Here the list is two tuples deep, so
the push makes the root 5 deep: the limit 5 passes, and 4 fails at the call.
-/
def deepList : String :=
  "comptime fn d() -> Int { let mut t = ((list(Type),),); push(t.0.0, List[Int]); return 0; }\n"
#guard out deepList "d()" (depth := 5) == "(int 0)"
#guard out deepList "d()" (depth := 4) == "S015 1:56"

/-!
A `mut` write-back checks the new depth of the root as `push` does. The push in `add` makes its
list 3 deep. The write-back adds the two steps of the place. Thus the limit 5 passes, and 4 fails
at the call.
-/
def deepBack : String :=
  "comptime fn add(mut xs: List[Type]) -> () { push(xs, List[Int]); return (); }\n" ++
  "comptime fn d() -> Int { let mut t = ((list(Type),),); add(t.0.0); return 0; }\n"
#guard out deepBack "d()" (depth := 5) == "(int 0)"
#guard out deepBack "d()" (depth := 4) == "S015 2:56"

/-! `len` and an index refer to a list. An index of a list is also a step of a place. -/
#guard out lists "len(f())" == "(int 2)"
#guard out lists "f()[1]" == "(int 2)"
#guard out lists "f()[2]" == "S013 1:5"
#guard out lists "i()" == "(list int ((int 5) (int 2)))"

/-!
`==` on two lists joins their element types. Two lists of different lengths are unequal. No
ordering takes a list. An array of lists joins the list types.
-/
#guard out lists "f() == f()" == "(bool true)"
#guard out lists "f() == list(Int)" == "(bool false)"
#guard out lists "f() == u()" == "(bool false)"
#guard out lists "list(Int) == list(Bool)" == "S010 1:1"
#guard out lists "f() < f()" == "S010 1:1"
#guard out lists "[f(), list(Int)]" ==
  "(array (list int) ((list int ((int 1) (int 2))) (list int ())))"
#guard out "" "[(\"a\", 1)]" == "(array (tuple (string int)) ((tuple ((string \"a\") (int 1)))))"

/-!
A receiver call binds its receiver at the first parameter without `comptime`, and it charges as
its plain call. The receiver evaluates first, so its `S013` comes before the `S013` of the
argument. The prelude functions take a receiver too.
-/
def calls : String :=
  "fn f(comptime n: Int, x: Int) -> Int { return n * 10 + x; }\n" ++
  "fn g() -> Int { let a = 3; return a.f(7); }\n" ++
  "fn h() -> Int { let a = 3; return f(7, a); }\n" ++
  "fn p() -> Int { return [1][5].f(1 / 0); }\n" ++
  "fn q() -> Int { let mut xs = list(Int); xs.push(4); xs.push(5); let y = xs.pop(); " ++
    "return y + xs.len(); }\n" ++
  "fn r() -> UInt[4] { return UInt[8](3).resize(UInt[4]); }\n" ++
  "fn s() -> String { return 12.str(); }\n"
#guard out calls "g()" == "(int 73)"
#guard cost calls "g()" == cost calls "h()"
#guard out calls "p()" == "S013 4:28"
#guard out calls "q()" == "(int 6)"
#guard out calls "r()" == "(uint 4 3)"
#guard out calls "s()" == "(string \"12\")"

/-!
A `mut` actual copies its place into the formal. At the return, the final value of the formal
goes back into the place, also through steps of the place and through a receiver. The place
has the type of the formal, else `S010` at the call. A `comptime fn` writes back its static
at its own node.
-/
def muts : String :=
  "fn inc(mut x: Int) -> () { x = x + 1; return (); }\n" ++
  "fn two(mut x: Int, mut y: [Int; 2]) -> Int { x = x + y[0]; y[1] = 9; return x; }\n" ++
  "comptime fn ct(mut x: Int) -> Int { x = 2; return 0; }\n" ++
  "fn k() -> Int { let mut a = 1; inc(a); a.inc(); return a; }\n" ++
  "fn l() -> [Int; 2] { let mut a = [1, 2]; inc(a[1]); return a; }\n" ++
  "fn m() -> Int { let mut a: Nat = 1; inc(a); return a; }\n" ++
  "fn o() -> (Int, [Int; 2]) { let mut a = 5; let mut b = [1, 2]; let r = two(a, b); " ++
    "return (a, b); }\n" ++
  "fn u() -> Int { let mut a = 1; let z = ct(a); return a; }\n"
#guard out muts "k()" == "(int 3)"
#guard out muts "l()" == "(array int ((int 1) (int 3)))"
#guard out muts "m()" == "S010 6:37"
#guard out muts "o()" == "(tuple ((int 6) (array int ((int 1) (int 9)))))"
#guard out muts "u()" == "(int 2)"

/-!
A `mut` actual charges the copy in and the write-back, but its root name charges no node. With
a value of size 2, the call thus costs one unit more than the call with a copy only.
-/
def keep : String :=
  "fn keep(mut x: Int) -> () { return (); }\n" ++
  "fn id(x: Int) -> () { return (); }\n" ++
  "fn a() -> Int { let mut a = 18446744073709551616; keep(a); return 0; }\n" ++
  "fn b() -> Int { let mut a = 18446744073709551616; id(a); return 0; }\n"
#guard cost keep "a()" == cost keep "b()" + 1

/-!
A mutation of a held root charges the size of the root before the change (section 5.4). In
`a()`, the argument `xs` waits while `xs.pop()` evaluates, so the `pop` charges the size 3 of
the list `[1, 2]`, and the copy of `xs` is 1 unit larger than in `b()`. In `b()`, `xs` evaluates
after the `pop`, so nothing holds it. The index in `c()` reads the list before the `pop`.
-/
def holds : String :=
  "fn firstl(a: List[Int], b: Int) -> Int { return len(a); }\n" ++
  "fn secondl(b: Int, a: List[Int]) -> Int { return len(a); }\n" ++
  "fn mk() -> List[Int] { let mut xs = list(Int); xs.push(1); xs.push(2); return xs; }\n" ++
  "fn a() -> Int { let mut xs = mk(); return firstl(xs, xs.pop()); }\n" ++
  "fn b() -> Int { let mut xs = mk(); return secondl(xs.pop(), xs); }\n" ++
  "fn c() -> Int { let mut xs = mk(); return xs[xs.pop() - 1]; }\n"
#guard out holds "a()" == "(int 2)"
#guard out holds "b()" == "(int 1)"
#guard out holds "c()" == "(int 2)"
#guard cost holds "a()" == cost holds "b()" + 4

/-!
An index that changes its own root charges the size of its result, and the result is a new value
(section 5.4). Each pair differs only in the local that the index changes: `t` or `u`. In `a()`,
the `push` charges the size 5 of the held root `t`, and the read charges the size 3 of the old
list `[1, 2]`. `v()` gives that old list. In `c()`, the binding of the result is not a copy, so
it charges only the held root more than `d()`, where the binding copies the list. `b()`, `d()`,
`f()`, and `h()` keep their charges. In `e()`, the inner and the outer read each charge 3, and the
`push` charges the held root once. In `g()`, each iteration charges the root and the list that
it holds then: 5 and 3, 6 and 4, 7 and 5. The cost line of `M` shows the 8 units of `a()`.
-/
def changes : String :=
  "fn mk() -> (Int, List[Int]) { let mut xs = list(Int); xs.push(1); xs.push(2); " ++
    "return (0, xs); }\n" ++
  "fn a() -> Int { let mut t = mk(); let mut u = mk(); t[(t.1.push(3), 1).1]; return 0; }\n" ++
  "fn b() -> Int { let mut t = mk(); let mut u = mk(); t[(u.1.push(3), 1).1]; return 0; }\n" ++
  "fn c() -> Int { let mut t = mk(); let mut u = mk(); " ++
    "let y = t[(t.1.push(3), 1).1]; return 0; }\n" ++
  "fn d() -> Int { let mut t = mk(); let mut u = mk(); " ++
    "let y = t[(u.1.push(3), 1).1]; return 0; }\n" ++
  "fn e() -> Int { let mut t = mk(); let mut u = mk(); " ++
    "t[(t[(t.1.push(3), 1).1], 1).1]; return 0; }\n" ++
  "fn f() -> Int { let mut t = mk(); let mut u = mk(); " ++
    "t[(t[(u.1.push(3), 1).1], 1).1]; return 0; }\n" ++
  "fn g() -> Int { let mut t = mk(); let mut u = mk(); " ++
    "comptime for i in 0..3 { t[(t.1.push(i), 1).1]; } return 0; }\n" ++
  "fn h() -> Int { let mut t = mk(); let mut u = mk(); " ++
    "comptime for i in 0..3 { t[(u.1.push(i), 1).1]; } return 0; }\n" ++
  "fn v() -> Int { let mut t = mk(); return len(t[(t.1.push(3), 1).1]); }\n" ++
  "module M() { output o: UInt[8]; o := UInt[8](a()); }\n" ++
  "module N() { output o: UInt[8]; o := UInt[8](b()); }\n"
#guard out changes "v()" == "(int 2)"
#guard exact changes "a()" 152
#guard exact changes "b()" 144
#guard exact changes "c()" 152
#guard exact changes "d()" 147
#guard exact changes "e()" 166
#guard exact changes "f()" 155
#guard exact changes "g()" 216
#guard exact changes "h()" 186
#guard top changes "M" == "total 226\nM 198\n"
#guard top changes "N" == "total 218\nN 190\n"

/-!
An assignment to a place with a step checks the new depth of the root, as `push` does. The
depth is the steps of the place plus the depth of the value. Each case makes a root 4 deep, by
an index, a `.N` selector, a field, and two steps. Thus the limit 4 passes, and 3 fails at the
assignment.
-/
def assigns : String :=
  "struct R { f: Type }\n" ++
  "comptime fn a() -> Int { let mut xs = list(Type); xs.push(Int); " ++
    "xs[0] = List[List[Int]]; return 0; }\n" ++
  "comptime fn b() -> Int { let mut t = (Int, 0); t.0 = List[List[Int]]; return 0; }\n" ++
  "comptime fn c() -> Int { let mut r = R(Int); r.f = List[List[Int]]; return 0; }\n" ++
  "comptime fn m() -> Int { let mut t = (list(Type), 0); t.0.push(Int); " ++
    "t.0[0] = List[Int]; return 0; }\n"
#guard ["a()", "b()", "c()", "m()"].all fun e => out assigns e (depth := 4) == "(int 0)"
#guard out assigns "a()" (depth := 3) == "S015 2:65"
#guard out assigns "b()" (depth := 3) == "S015 3:48"
#guard out assigns "c()" (depth := 3) == "S015 4:46"
#guard out assigns "m()" (depth := 3) == "S015 5:70"

/-!
A function type is a type. Its parameter types evaluate, then its result type. It charges its
node, its parts, and its size, and a `mut` mark is one more node of the size. `fn () -> Bool`
charges 1, 1 for `Bool`, and the size 2. `fn (fn () -> Bool) -> UInt[8]` charges 1, 4, 6 for
`UInt[8]`, and the size 5. A function type checks its depth: `fn () -> Bool` is 2 deep.
-/
#guard out "" "fn () -> Bool" == "(type (fn () bool))"
#guard out "" "fn (Bool, mut UInt[8]) -> (Bool, Nat)" ==
  "(type (fn (bool (mut (uint 8))) (tuple (bool nat))))"
#guard out "const C: Type = fn (mut [Bool; 2]) -> Bool;" "C" ==
  "(type (fn ((mut (array bool 2))) bool))"
#guard out "fn f(T: Type) -> Type { return fn (T) -> T; }" "f(Bool)" == "(type (fn (bool) bool))"
#guard exact "" "fn () -> Bool" 4
#guard exact "" "fn (Bool) -> Bool" 6
#guard exact "" "fn (mut Bool) -> Bool" 7
#guard exact "" "fn (fn () -> Bool) -> UInt[8]" 16
#guard out "" "fn () -> Bool" (depth := 2) == "(type (fn () bool))"
#guard out "" "fn () -> Bool" (depth := 1) == "S015 1:1"

/-! A function type in a type charges as in an expression: 1, 1, 1, and the size 4. -/
def fnBody (s : String) : String := s!"fn f() -> Bool \{ {s} }"
#guard cost (fnBody "type X = fn (mut Bool) -> Bool; return true;") "f()" ==
  cost (fnBody "type X = Bool; return true;") "f()" + 6

/-!
A typed use at a function type needs a function of that exact type, also in the `mut` marks.
It charges nothing. Another value is `S010` at the typed use.
-/
def fnG : Value := .function 0 "g" #[] .bool
def typedFn (t : Ty) (v : Value) : String :=
  match Eval.convertLeaf none t v with
  | .ok s => match s.run () with
    | .ok w => s!"{w.serialize #[]} {s.charge}"
    | .error (c, _) => s!"{c}"
  | .error (c, _) => s!"{c}"
#guard typedFn (.fn #[] .bool) fnG == "(function root g) 0"
#guard typedFn (.fn #[.mk true .bool] .bool) (.function 0 "g" #[.mk true .bool] .bool) ==
  "(function root g) 0"
#guard typedFn (.fn #[.mk true .bool] .bool) (.function 0 "g" #[.mk false .bool] .bool) == "S010"
#guard typedFn (.fn #[] .bool) (.bool true) == "S010"
#guard typedFn .bool fnG == "S010"
#guard out (fnBody "let x: fn () -> Bool = true; return x;") "f()" == "S010 1:18"

/-!
A unary operator on a function type is `S010` at the operator, before its charge. A constructor
of a function type is `S010` at the call, after its callee and before its arguments, also with
a wrong number of arguments.
-/
#guard out "" "-fn () -> Bool" 5 == "S010 1:1"
#guard out "" "-fn () -> Bool" 4 == "S015 1:2"
#guard out "" "(fn () -> Bool)()" == "S010 1:1"
#guard out "" "(fn () -> Bool)(1)" == "S010 1:1"
#guard out "" "(fn () -> Bool)(1, 2, 3)" 5 == "S010 1:1"
#guard out "" "(fn () -> Bool)(1, 2, 3)" 4 == "S015 1:2"

/-!
`==` and `!=` are `S010` at the operator when the type of an operand holds a function type. The
check comes after both operands and before the join and the charge of the operator: the two
operands use 19 units here. Two function types are types, so they compare and charge the sum of
their sizes.
-/
def fnEq : String := "list(fn () -> Bool) == list(fn () -> Bool)"
#guard out "" fnEq 19 == "S010 1:1"
#guard out "" fnEq 18 == "S015 1:24"
#guard out "" "list(fn () -> Bool) != 1" == "S010 1:1"
#guard out (fnBody "let a: [fn () -> Bool; 0] = []; return a == a;") "f()" == "S010 1:57"
#guard out (fnBody "let a: [fn () -> Bool; 0] = []; return (1, [a]) != (1, [a]);") "f()" ==
  "S010 1:57"
#guard out "" "(fn () -> Bool) == (fn () -> Bool)" == "(bool true)"
#guard out "" "(fn () -> Bool) == (fn (mut Bool) -> Bool)" == "(bool false)"
#guard exact "" "(fn () -> Bool) == (fn () -> Bool)" 13

/-!
A join of two function types charges as a type equality, the sum of the two sizes. The two
types are equal, also in their `mut` marks, else the join fails: `S010` at the literal. The
array below charges 1 for the pair of lists and 4 for the pair of function types more than the
tuple.
-/
def fnLists (t u : String) : String := s!"[list({t}), list({u})]"
#guard out "" (fnLists "fn () -> Bool" "fn () -> Bool") ==
  "(array (list (fn () bool)) ((list (fn () bool) ()) (list (fn () bool) ())))"
#guard cost "" (fnLists "fn () -> Bool" "fn () -> Bool") ==
  cost "" "(list(fn () -> Bool), list(fn () -> Bool))" + 5
#guard out "" (fnLists "fn () -> Bool" "fn (mut Bool) -> Bool") == "S010 1:1"
#guard out "" (fnLists "fn (Bool) -> Bool" "fn (mut Bool) -> Bool") == "S010 1:1"

/-!
An index of a function type in a local is `S007` in pass 5, at the index, in an expression and
in a type.
-/
#guard out (fnBody "type T = fn () -> Bool; let x = T[8]; return true;") "f()" == "S007 1:50"
#guard out (fnBody "let T = fn () -> Bool; let x: T[8] = 1; return true;") "f()" ==
  "S007 1:48"

/-!
A hardware `if` with two function arms: one function item gives the static value, and two
different items are `S011` at the `if`. The pair charges as a static equality, 1 + 1, before the
comparison. A function and another value are `S010`.
-/
def fnArms (v w : Value) (fuel : Nat := 100) : String :=
  let p : Pos := Pos.root 1 1
  let c := Eval.Hw.mk p .bool (.lit (.bool true)) []
  match Eval.run { fuel } #[] (fun _ => Eval.mux p c (.static v) (.static w) [p, p]) with
  | .ok (.static v, used) => s!"{v.serialize #[]} {used}"
  | .ok _ => "hardware"
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col}"
#guard fnArms fnG fnG == "(function root g) 2"
#guard fnArms fnG fnG 1 == "S015 1:1"
#guard fnArms fnG (.function 1 "h" #[] .bool) == "S011 1:1"
#guard fnArms fnG (.function 1 "h" #[] .bool) 1 == "S015 1:1"
#guard fnArms fnG (.bool true) == "S010 1:1"

/-!
A function name that is not a callee gives a function value. The name charges its node, then
the signature evaluates as type expressions, then the function type checks its depth and
charges its size. `g` charges 1, 1 for `Bool`, and the size 2. `k` charges 1, 1 for `Bool`, 1
for `Bool`, and the size 4. `h` charges 1, 4 for `fn () -> Bool`, 1 for `Bool`, and the size 4.
Each use evaluates the signature again.
-/
def fns : String :=
  "fn g() -> Bool { return true; }\n" ++
  "fn g2() -> Bool { return false; }\n" ++
  "fn k(mut b: Bool) -> Bool { return b; }\n" ++
  "fn h(x: fn () -> Bool) -> Bool { return true; }\n" ++
  "comptime fn c() -> Bool { return true; }\n" ++
  "fn gen(comptime n: Nat) -> Bool { return true; }\n" ++
  "const N: Nat = 2;\n" ++
  "fn a(x: [Bool; N]) -> Bool { return true; }\n"
#guard out fns "g" == "(function root g)"
#guard out fns "k" == "(function root k)"
#guard exact fns "g" 4
#guard exact fns "k" 7
#guard exact fns "h" 10
#guard exact fns "(g, g)" (1 + 4 + 4 + 3)
#guard cost fns "(g, g)" == cost fns "(true, true)" + 4

/-! The signature evaluates in the scope of the function, so it reads the items there. -/
#guard out fns "a" == "(function root a)"
#guard out fns "[a]" == "(array (fn ((array bool 2)) bool) ((function root a)))"

/-! A `comptime fn` gives a function value of the same function type. -/
#guard out fns "c" == "(function root c)"
#guard out fns "[g, c]" == "(array (fn () bool) ((function root g) (function root c)))"

/-!
A generic function and a builtin are `S010` at the name, after the charge of its node. The
signature does not evaluate.
-/
#guard out fns "gen" 1 == "S010 1:1"
#guard out fns "gen" 0 == "S015 1:1"
#guard out fns "len" 1 == "S010 1:1"
#guard out fns "len" 0 == "S015 1:1"
#guard out fns "(1, push)" == "S010 1:5"

/-!
A function whose parameter type or result type names one of its parameters is generic too. It
is `S010` at the name, also when the type of `T` would be wrong (`d3`), because the signature
does not evaluate. A name of an item in the signature does not make a function generic.
-/
def gens : String :=
  "fn d(T: Type, x: T) -> T { return x; }\n" ++
  "fn d2(n: Nat) -> UInt[n] { return 0; }\n" ++
  "fn d3(T: Bool, x: [Bool; 1]) -> fn (T) -> Bool { return x; }\n" ++
  "fn d4(n: Nat, x: [Bool; n + 1]) -> Bool { return true; }\n" ++
  "const N: Nat = 2;\n" ++
  "fn a(x: UInt[N]) -> Bool { return true; }\n"
#guard out gens "d" 1 == "S010 1:1"
#guard out gens "d" 0 == "S015 1:1"
#guard out gens "d2" 1 == "S010 1:1"
#guard out gens "d3" 1 == "S010 1:1"
#guard out gens "(1, d4)" == "S010 1:5"
#guard out gens "a" == "(function root a)"
#guard out gens "d(Bool, true)" == "(bool true)"

/-!
The function type checks its depth at the name: `h` is 3 deep. The parameter type
`fn () -> Bool` is 2 deep, so it passes the depth 2, and the name fails.
-/
#guard out fns "h" (depth := 3) == "(function root h)"
#guard out fns "h" (depth := 2) == "S015 1:1"
#guard out fns "(1, h)" (depth := 2) == "S015 1:5"

/-!
Each depth check of the signature reports at the name: a parameter type of `p` and the result
type of `r` are 3 deep. A constant in the signature nests, so the type of `D`, 3 deep, reports
at its own node.
-/
def deepSig : String :=
  "fn p(x: fn () -> fn () -> Bool) -> Bool { return true; }\n" ++
  "fn r() -> fn () -> fn () -> Bool { return r; }\n" ++
  "const D: [[Bool; 1]; 1] = [[true]];\n" ++
  "fn q(x: [Bool; len(D)]) -> Bool { return true; }\n"
#guard out deepSig "p" (depth := 4) == "(function root p)"
#guard out deepSig "p" (depth := 2) == "S015 1:1"
#guard out deepSig "(1, r)" (depth := 2) == "S015 1:5"
#guard out deepSig "q" (depth := 3) == "(function root q)"
#guard out deepSig "q" (depth := 2) == "S015 3:10"

/-!
A signature can name its own function, here as an argument of a call in a parameter type. Each
evaluation of a signature takes a nesting level. Thus the cycle ends with `S015` at a name in
the cycle. The cycle is direct (`r`) or goes through a second function (`a` and `b`).
-/
def selfSig : String :=
  "fn k(h: fn (UInt[1]) -> Bool) -> Nat { return 1; }\n" ++
  "fn r(x: UInt[k(r)]) -> Bool { return true; }\n" ++
  fnBody "let v = r; return true;"
#guard out selfSig "f()" == "S015 2:16"
#guard out selfSig "f()" (depth := 3) == "S015 2:16"
def mutualSig : String :=
  "fn k(h: fn (UInt[1]) -> Bool) -> Nat { return 1; }\n" ++
  "fn a(x: UInt[k(b)]) -> Bool { return true; }\n" ++
  "fn b(x: UInt[k(a)]) -> Bool { return true; }\n" ++
  fnBody "let v = a; return true;"
#guard out mutualSig "f()" == "S015 2:16"
#guard out mutualSig "f()" (depth := 3) == "S015 3:16"

/-!
A binding of a function name is not a copy: `let x = g;` charges as `let x = true;` with the
charges of `g` in place of 2 for `true`. A binding of a local that holds a function copies it:
the size 1. A typed use at the exact function type charges nothing more than its type.
-/
def fnLet (s : String) : String := fns ++ fnBody s
#guard out (fnLet "let x = g; return true;") "f()" == "(bool true)"
#guard cost (fnLet "let x = g; return true;") "f()" ==
  cost (fnLet "let x = true; return true;") "f()" + 2
#guard cost (fnLet "let x = g; let y = x; return true;") "f()" ==
  cost (fnLet "let x = g; return true;") "f()" + 3
#guard cost (fnLet "let x: fn () -> Bool = g; return true;") "f()" ==
  cost (fnLet "let x = g; return true;") "f()" + 4
#guard cost (fnLet "let x: fn (mut Bool) -> Bool = k; return true;") "f()" ==
  cost (fnLet "let x = k; return true;") "f()" + 7

/-!
A typed use needs the exact function type, also in the `mut` marks, else `S010` at the typed
use: a `let`, an assignment, an argument, and a return.
-/
#guard out (fnLet "let x: fn (Bool) -> Bool = k; return true;") "f()" == "S010 9:18"
#guard out (fnLet "let x: fn (mut Bool) -> Bool = g; return true;") "f()" == "S010 9:18"
#guard out (fnLet "let x: fn () -> Bool = c; return true;") "f()" == "(bool true)"
#guard out (fnLet "let x: Bool = g; return true;") "f()" == "S010 9:18"
#guard out (fnLet "let mut x = g; x = g2; return true;") "f()" == "(bool true)"
#guard out (fnLet "let mut x = g; x = k; return true;") "f()" == "S010 9:33"
#guard out fns "h(g)" == "(bool true)"
#guard out fns "h(c)" == "(bool true)"
#guard out fns "h(k)" == "S010 1:1"
#guard out (fns ++ "fn r() -> fn () -> Bool { return g2; }") "r()" == "(function root g2)"
#guard out (fns ++ "fn r() -> fn () -> Bool { return k; }") "r()" == "S010 9:27"
#guard out (fns ++ "fn r(x: fn () -> Bool) -> fn () -> Bool { return x; }") "r(g)" ==
  "(function root g)"

/-!
A function value is an element of an array, a tuple, and a list. The elements of an array join
their function types as a type equality: `[g, g2]` charges 2 + 2 for the join.
-/
#guard out fns "[g, g2]" == "(array (fn () bool) ((function root g) (function root g2)))"
#guard cost fns "[g, g2]" == cost fns "(g, g2)" + 4
#guard out fns "[g, k]" == "S010 1:1"
#guard out fns "(g, k)" == "(tuple ((function root g) (function root k)))"
#guard out (fnLet "let mut xs = list(fn () -> Bool); push(xs, g); push(xs, c); return true;")
  "f()" == "(bool true)"
#guard out (fns ++ "fn r() -> fn () -> Bool { let mut xs = list(fn () -> Bool); " ++
  "xs.push(g2); return xs.pop(); }") "r()" == "(function root g2)"
#guard out (fnLet "let mut xs = list(fn () -> Bool); push(xs, k); return true;") "f()" ==
  "S010 9:52"

/-!
`==` and `!=` are `S010` at the operator after both operands, before the charge: here the
operator charges 1 and each `g` charges 4.
-/
#guard out fns "g == g" 9 == "S010 1:1"
#guard out fns "g == g" 8 == "S015 1:6"
#guard out fns "[g] != [g]" == "S010 1:1"
#guard out fns "(1, g) == (1, g)" == "S010 1:1"

/-!
A call through a function value evaluates its callee once, then runs as a call of its item. It
charges as a named call: the callee charges as an expression, and no function name charges.
Thus `f(5, 2)` and `two(5, 2)` charge the same units.
-/
#guard out (fnLet "let x = g; return x();") "f()" == "(bool true)"
def viaFns : String :=
  "fn id(x: Bool) -> Bool { return x; }\n" ++
  "fn two(a: Int, b: Int) -> Int { return a - b; }\n" ++
  "fn inc(mut x: Int) -> Int { x = x + 1; return x; }\n" ++
  "comptime fn c(x: Int) -> Int { return x + 1; }\n" ++
  "fn sf(mut h: fn (Bool) -> Bool) -> Bool { h = id; return true; }\n" ++
  "fn st(mut t: Type) -> Nat { t = Bool; return 0; }\n" ++
  "fn ap(h: fn (Bool) -> Bool, x: Bool) -> Bool { return h(x); }\n"
def callIn (s : String) : String := viaFns ++ s!"fn f() -> Int \{ {s} }"
#guard out (callIn "let f = two; return f(5, 2);") "f()" == "(int 3)"
#guard cost (callIn "let f = two; return f(5, 2);") "f()" ==
  cost (callIn "let f = two; return two(5, 2);") "f()"
#guard out viaFns "ap(id, false)" == "(bool false)"
#guard out (callIn "let fs = [two, two]; return fs[1](7, 1);") "f()" == "(int 6)"
#guard out viaFns "(two)(1, 1)" == "(int 0)"

/-!
The number of arguments is `S007` at the call, after the charge of the callee and before the
arguments: `error` does not run. The fuel 15 stops at the callee.
-/
#guard out (callIn "let f = two; return f(5);") "f()" == "S007 8:37"
#guard out (callIn "let f = two; return f(5, 2, error(\"x\"));") "f()" == "S007 8:37"
#guard out (callIn "let f = two; return f(5);") "f()" 16 == "S007 8:37"
#guard out (callIn "let f = two; return f(5);") "f()" 15 == "S015 8:37"

/-! A callee that is neither a function nor a type is `S010` at the call. -/
#guard out (callIn "let f = 3; return f(5);") "f()" == "S010 8:35"
#guard out (callIn "return (1)(5);") "f()" == "S010 8:24"

/-! The type rule of the arguments holds as at a named call. -/
#guard out (callIn "let f = two; return f(true, 1);") "f()" == "S010 8:37"

/-! A `comptime fn` runs through its value. -/
#guard out (callIn "let f = c; return f(5);") "f()" == "(int 6)"

/-!
The `mut` marks of the function type select the `mut` actuals. The write-back runs as at a named
call, with the same charges. A `mut` actual that is not a place is `S008` at the argument.
-/
#guard out (callIn "let f = inc; let mut a = 1; let r = f(a); return a * 10 + r;") "f()" ==
  "(int 22)"
#guard cost (callIn "let f = inc; let mut a = 1; let r = f(a); return a;") "f()" ==
  cost (callIn "let f = inc; let mut a = 1; let r = inc(a); return a;") "f()"
#guard out (callIn "let f = inc; return f(3);") "f()" == "S008 8:39"

/-!
The callee waits while the arguments evaluate. A write-back to the local of the callee thus
charges the size of the local: 1 for a function, 2 for `UInt[8]`. Another callee local `e`
or `S` is not held, so its call charges 1 or 2 less.
-/
#guard cost (callIn "let mut f = id; let b = f(sf(f)); return 0;") "f()" -
    cost (callIn "let mut f = id; let b = sf(f); return 0;") "f()" ==
  cost (callIn "let mut f = id; let mut e = id; let b = e(sf(f)); return 0;") "f()" -
    cost (callIn "let mut f = id; let mut e = id; let b = sf(f); return 0;") "f()" + 1
#guard cost (callIn "let mut T = UInt[8]; let v = T(st(T)); return 0;") "f()" -
    cost (callIn "let mut T = UInt[8]; let v = st(T); return 0;") "f()" ==
  cost (callIn "let mut T = UInt[8]; let mut S = UInt[8]; let v = S(st(T)); return 0;") "f()" -
    cost (callIn "let mut T = UInt[8]; let mut S = UInt[8]; let v = st(T); return 0;") "f()" + 2

/-!
`S008` at run time (section 9.1). The `mut` marks of a call through a function value are known
only in pass 5. A `mut` actual whose root is pending in a window of the same frame is `S008` at
the start of the actual. Pass 4 accepts each of these programs, so pass 5 gives the error.
Each call opens windows: `push`, `pop`, a receiver call, a named call, and a call through a
value. An assignment opens a window too. Each value `vX` has a name as long as its function
`mX`. A named call and a call through its value thus have the same positions.
-/
def windows (s : String) : String :=
  "fn mo(mut a: List[Int]) -> Int { return a.len(); }\n" ++
  "fn mt(mut a: List[Int], mut b: List[Int]) -> Int { return 0; }\n" ++
  "fn mp(mut a: List[Int], b: Int) -> Int { return b; }\n" ++
  "fn mu(mut a: List[Int], b: ()) -> Int { return 0; }\n" ++
  "fn mq(b: Int, mut a: List[Int]) -> Int { return b; }\n" ++
  "fn mr(mut a: List[Int]) -> Int { let h = mo; a.push(7); return h(a); }\n" ++
  "fn f() -> Int {\nlet mut xs = list(Int); xs.push(1); xs.push(2); let mut ys = list(Int);\n" ++
  "let vo = mo; let vt = mt; let vp = mp; let vu = mu; let vq = mq; let vr = mr;\n" ++
  s ++ "\nreturn xs.len() * 10 + ys.len();\n}"

/-! The value of `f()` without pass 4. Pass 5 alone then decides `S008`. -/
def late (src : String) : String :=
  let r : Except Error (Value × Nat) := do
    let items ← Parse.parseSource Lex.maxSyntaxDepth src
    let e ← Resolve.resolveExpr items (← Parse.parseExpr Lex.maxSyntaxDepth "f()")
    Eval.evalExpr {} (← Resolve.resolve items) e #[] #[]
  match r with
  | .ok (v, _) => v.serialize #[]
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col}"

/-! `g(xs, xs.pop())` with `g` a value: the receiver of `pop` is the second `mut` actual. -/
#guard out (windows "vp(xs, xs.pop());") "f()" == "S008 10:8"
#guard out (windows "vp(xs, pop(xs));") "f()" == "S008 10:12"
#guard out (windows "vu(xs, xs.push(1));") "f()" == "S008 10:8"
#guard out (windows "vu(xs, push(xs, 1));") "f()" == "S008 10:13"
#guard out (windows "vt(xs, xs);") "f()" == "S008 10:8"

/-! A `push` or a named call opens a window, and a call through a value in it conflicts. -/
#guard out (windows "xs.push(vo(xs));") "f()" == "S008 10:12"
#guard out (windows "push(xs, vo(xs));") "f()" == "S008 10:13"
#guard out (windows "mp(xs, vo(xs));") "f()" == "S008 10:11"
#guard out (windows "mp(xs, mp(ys, vo(xs)));") "f()" == "S008 10:18"

/-! A call through a value opens a window, and a named call or `pop` in it conflicts. -/
#guard out (windows "vp(xs, mo(xs));") "f()" == "S008 10:11"
#guard out (windows "vp(xs, vp(ys, xs.pop()));") "f()" == "S008 10:15"

/-! An assignment opens a window for the indices of its place and its right side. -/
#guard out (windows "xs[vo(xs) - 1] = 5;") "f()" == "S008 10:7"
#guard out (windows "xs[0] = vo(xs);") "f()" == "S008 10:12"

/-!
A root is pending only in its window, and only in its frame. An argument before the `mut`
actual, a call that ends before it, a read, and another root do not conflict. The callee `mr`
changes its own `mut` formal while the root `xs` of the caller is pending.
-/
#guard out (windows "vp(xs, ys.pop());") "f()" == "S013 10:8"
#guard out (windows "ys.push(3); vp(xs, ys.pop());") "f()" == "(int 20)"
#guard out (windows "vq(xs.pop(), xs);") "f()" == "(int 10)"
#guard out (windows "let a = mo(ys) + vo(xs) + vp(xs, xs.len());") "f()" == "(int 20)"
#guard out (windows "vt(xs, ys); vt(ys, xs);") "f()" == "(int 20)"
#guard out (windows "let a = vp(xs, vr(ys));") "f()" == "(int 21)"
#guard out (windows "ys.push(vo(xs)); xs[vo(ys) - 1] = 5;") "f()" == "(int 21)"

/-! The counters have no charge: a call through a value charges as the named call. -/
#guard cost (windows "let a = vp(xs, 1);") "f()" == cost (windows "let a = mp(xs, 1);") "f()"

/-!
Pass 4 and pass 5 agree on the calls of function items. A program that pass 4 rejects gives the
same error in pass 5 alone (`late`). The call through the value of the function then gives it
too. A program that pass 4 accepts runs the same in pass 5 alone.
-/
def agree (named value : String) (want : String) : Bool :=
  out (windows named) "f()" == want && late (windows named) == want &&
    out (windows value) "f()" == want
#guard agree "mp(xs, xs.pop());" "vp(xs, xs.pop());" "S008 10:8"
#guard agree "mt(xs, xs);" "vt(xs, xs);" "S008 10:8"
#guard agree "mu(xs, push(xs, 1));" "vu(xs, push(xs, 1));" "S008 10:13"
#guard agree "mp(xs, mo(xs));" "vp(xs, vo(xs));" "S008 10:11"
#guard agree "mq(xs.pop(), xs);" "vq(xs.pop(), xs);" "(int 10)"
#guard agree "mt(xs, ys); mt(ys, xs);" "vt(xs, ys); vt(ys, xs);" "(int 20)"
#guard out (windows "xs.push(xs.pop());") "f()" == "S008 10:9"
#guard late (windows "xs.push(xs.pop());") == "S008 10:9"
#guard out (windows "xs[0] = xs.pop();") "f()" == "S008 10:9"
#guard late (windows "xs[0] = xs.pop();") == "S008 10:9"
#guard out (windows "xs[xs.pop()] = 1;") "f()" == "S008 10:4"
#guard late (windows "xs[xs.pop()] = 1;") == "S008 10:4"

/-!
A field and a function item are found by number, not by name. Names with a long common prefix
still select their own field and call their own function. A field selection works in a
constant, an alias, a result type, and the top expression. A struct with a function argument
specializes once for each function.
-/
def prefixed : String :=
  let x := String.ofList (List.replicate 200 'a')
  s!"struct R \{ {x}1: UInt[8], {x}2: Bool }
struct H(comptime F: fn () -> Bool) \{ }
fn {x}y() -> Bool \{ return true; }
fn {x}z() -> Bool \{ return false; }
struct N \{ {x}3: Nat }
const C: R = R(7, true);
const D: N = N(5);
const W: UInt[8] = C.{x}1;
type A = UInt[D.{x}3];
fn g() -> UInt[D.{x}3] \{ return 3; }
fn f() -> Bool \{ let h = {x}z; return h(); }
"
def pre : String := String.ofList (List.replicate 200 'a')
#guard out prefixed s!"C.{pre}2" == "(bool true)"
#guard out prefixed "W" == "(uint 8 7)"
#guard out prefixed "A" == "(type (uint 5))"
#guard out prefixed "g()" == "(uint 5 3)"
#guard out prefixed "f()" == "(bool false)"
#guard out prefixed s!"H[{pre}y] == H[{pre}z]" == "(bool false)"
#guard out prefixed s!"H[{pre}y] == H[{pre}y]" == "(bool true)"

/-!
The form of a hardware aggregate (section 5.1). A name or a child output has the size of a
finite value of its type: 4 for `UInt[256]` and 1 for `Bool`. A node adds the sizes of its
operands. A reference has the zero size of its type and the depth of its zero, from the
metadata.
-/
def at1 : Pos := Pos.root 1 1
def wideRef : Eval.Hw := Eval.Hw.mk at1 (.uint 256) (.ref ⟨"p", []⟩) []
#guard wideRef.size == 4
#guard (Eval.Hw.mk at1 .bool (.out ⟨"u", []⟩ ⟨"q", []⟩) []).size == 1
#guard (Eval.Hw.mk at1 (.uint 256) (.un .inv) [wideRef]).size == 5
def boolLeaf : Eval.Agg := .hw (Eval.Hw.mk at1 .bool (.ref ⟨"b", []⟩) [])
def arrayRef : Eval.Agg := .ref (.name ⟨"r", []⟩) (.array (.uint 8) 4)
#guard arrayRef.size == 5 && arrayRef.depth == 2

/-!
A container node stores its type, its size, and its depth. A record counts the depth of its
struct type, here 5. A container without a hardware leaf is a static value.
-/
def mixed : Eval.Agg :=
  .mkTuple #[.bool, .int, .array (.uint 8) 4] #[boolLeaf, .static (.int 3), arrayRef]
#guard mixed.size == 8 && mixed.depth == 3
#guard (Eval.Val.agg mixed).text == "hardware (Bool, Int, [UInt[8]; 4])"
#guard (Eval.Agg.mkRecord (.struct 0 "P" #[] ⟨8, 1, 2, 5, true, false, false, false⟩ .user)
  #[boolLeaf]).depth == 6
#guard match Eval.Agg.mkArray .int #[.static (.int 1), .static (.int 2)] with
  | .static v => v.serialize #[] == "(array int ((int 1) (int 2)))"
  | _ => false

/-!
A handle leaf has the size 1 and the depth 1, and it is not a hardware leaf (section 5.1). A
container of a type with the handle flag stays a node, also when it is empty. Its type and the
type of its leaf come from the stored types.
-/
def regLeaf : Eval.Agg := .handle (.res .reg 0 .bool ⟨"r", []⟩)
def regs : Eval.Agg := .mkArray (.reg .bool) #[regLeaf, regLeaf]
#guard regLeaf.size == 1 && regLeaf.depth == 1 && regLeaf.leaves == 0
#guard regLeaf.ty? == some (.reg .bool) && (Eval.Val.handle (.res .reg 0 .bool ⟨"r", []⟩)).ty? ==
  some (.reg .bool)
#guard regs.size == 3 && regs.depth == 3 && regs.leaves == 0
#guard regs.ty? == some (.array (.reg .bool) 2)
#guard (Eval.Val.agg regs).text == "[Reg[Bool]; 2]" && !(Eval.Val.agg regs).hasHw
#guard match Eval.Agg.mkArray (.reg .bool) #[] with
  | .array n _ => n.size == 1 && n.depth == 3
  | _ => false
#guard match Eval.Agg.mkTuple #[.reg .bool, .bool] #[regLeaf, boolLeaf] with
  | t@(.tuple n _) => n.leaves == 1 && (Eval.Val.agg t).hasHw
  | _ => false
#guard match Eval.Agg.mkList (.reg .bool) #[regLeaf] with
  | .list n e _ => n.size == 2 && n.depth == 3 && e == .reg .bool
  | _ => false
#guard match Eval.Agg.mkList .bool #[.static (.bool true)] with
  | .static v => v.serialize #[] == "(list bool ((bool true)))"
  | _ => false

/-!
The normal form. A reference without a hardware leaf charges the zero size of its type, then it
is the static zero. The charge comes first, so a huge empty part fails before any work. A
reference of a scalar type is a hardware value, and another reference stays lazy with no charge.
-/
def normal (a : Eval.Agg) (fuel : Nat := 100) : String :=
  match Eval.run { fuel } #[] (fun _ => Eval.normalize at1 a) with
  | .ok (.static v, used) => s!"{v.serialize #[]} {used}"
  | .ok (.hw h, used) => s!"hardware {h.ty.text} {h.size} {used}"
  | .ok (v, used) => s!"{v.text} {v.size} {used}"
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col}"
#guard normal (.ref (.name ⟨"r", []⟩) (.array .unit 3)) == "(array unit ((unit) (unit) (unit))) 4"
#guard normal (.ref (.name ⟨"r", []⟩) (.array .unit 3)) 3 == "S015 1:1"
#guard normal (.ref (.name ⟨"r", []⟩) (.array .unit (2 ^ 40))) == "S015 1:1"
#guard normal (.ref (.name ⟨"r", []⟩) (.tuple #[.unit, .array .bool 0])) ==
  "(tuple ((unit) (array bool ()))) 3"
#guard normal (.ref (.out ⟨"u", []⟩ "q" []) (.uint 256)) == "hardware UInt[256] 4 0"
#guard normal arrayRef == "hardware [UInt[8]; 4] 5 0"

/-!
The selection on a hardware aggregate (section 5.4, "References"). A chain of steps runs on the
local `x`. Step `k` has its node at `9:(k + 2)`, and its literal, field name, or index name at
`10:(k + 2)`. The local `h` is a hardware `UInt[2]`, the index of `hix`. The result shows the
part, whether it refers, and the units of the chain alone.
-/
inductive Step where
  | idx (k : Nat)
  | hix
  | dot (k : Nat)
  | fld (f : String)

def stepNode (k : Nat) : Pos := Pos.root 9 (k + 2)
def stepArg (k : Nat) : Pos := Pos.root 10 (k + 2)

def chainOf (steps : List Step) : Resolve.Expr :=
  steps.zipIdx.foldl (init := .name (Pos.root 9 1) "x" (.local 0)) fun b (s, k) =>
    match s with
    | .idx i => .index (stepNode k) b [.num (stepArg k) i]
    | .hix => .index (stepNode k) b [.name (stepArg k) "h" (.local 1)]
    | .dot i => .select (stepNode k) b (stepArg k) i
    | .fld f => .field (stepNode k) b ⟨stepArg k, f⟩

def fieldsOf (steps : List Step) : List (Pos × String) :=
  steps.zipIdx.filterMap fun | (.fld f, k) => some (stepArg k, f) | _ => none

def opText : Eval.Op → String
  | .ref p => Names.encode p.name
  | .out i q => s!"{Names.encode i.name}.{Names.encode q}"
  | .word m o => s!"{Names.encode (m.push (.role .rdata)).name}@{o}"
  | _ => ""

/-!
A child output base keeps its fields in reverse order, and its leaf puts them in order once. Thus
the leaf of `u.q[1].a[0]` has the core name `u.q$1e$a$0e`.
-/
#guard opText ([Names.Field.elem 1, .user "a", .elem 0].foldl
  (fun b f => Eval.Base.sub (fun _ => none) .unit 0 f b) (.out ⟨"u", []⟩ "q" [])).op ==
  "u.q$1e$a$0e"

def describe : Eval.Val → String
  | .static v => v.serialize #[]
  | .hw (.node _ t s op []) => s!"hw {t.text} {opText op} {s}"
  | .agg a@(.ref b t) => s!"ref {t.text} {opText b.op} {a.size}"
  | v => v.text

/-!
The result of the chain `steps` on `x`. `ty` is a type expression after the items of `src`.
`base` makes the value of `x` from the context and that type.
-/
def sel (src ty : String) (base : Eval.Ctx → Ty → Eval.Val) (steps : List Step)
    (fuel : Nat := 1000000) : String :=
  let e := chainOf steps
  let r : Except Error (String × Nat) := do
    let (items, checked) ← Cli.load 4096 src
    let te ← Resolve.resolveExpr items (← Parse.parseExpr 4096 ty)
    let ((d, used), _) ← Eval.run { fuel } checked (top := { fields := fieldsOf steps }) fun n =>
      withReader (fun c => { c with item := checked.size }) do
        let t ← match ← Eval.eval n te with
          | some ⟨.static (.type t), _, _⟩ => pure t
          | _ => Eval.fail .S010 (Pos.root 0 0) "a type"
        Eval.bindLocal 0 ⟨none, false, base (← read) t, true⟩
        Eval.bindLocal 1 ⟨none, false, .hw (.mk (Pos.root 0 0) (.uint 2) (.ref ⟨"h", []⟩) []), true⟩
        let f0 := (← get).fuel
        let o ← Eval.need e (← Eval.eval n e)
        return (s!"{describe o.value} {o.ref}", f0 - (← get).fuel)
    return (d, used)
  match r with
  | .ok (d, used) => s!"{d} {used}"
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col}"

def shapes : String :=
  "struct P { a: UInt[8], z: [Unit; 1099511627776], t: (Bool, [UInt[4]; 3]), e: [Unit; 3] }\n" ++
  "struct Q { a: UInt[8], b: Int }\ntype T2 = (Bool, UInt[8]);\n" ++
  "type E = [([Unit; 2], Bool); 1099511627776];\n"

/-! A register `r` of the type `t`. -/
def regOf (t : Ty) : Eval.Val := .handle (.res .reg 0 t ⟨"r", []⟩)
def reg (_ : Eval.Ctx) (t : Ty) : Eval.Val := regOf t

/-!
An implicit read of an aggregate register gives a lazy reference with no charge. A scalar read
stays a hardware name. A name of a register without a step is the handle. Each step on a
reference gives a reference to the part with its leaf field: `.f` adds `f`, and an index or a
selector adds `<k>e`. The chain charges only its nodes and its literals: a name 1, a step 1,
and a literal 2. A reference has the zero size of its type.
-/
#guard sel shapes "P" reg [.fld "a"] == "hw UInt[8] r$a 1 true 2"
#guard sel shapes "P" reg [.fld "t"] == "ref (Bool, [UInt[4]; 3]) r$t 6 true 2"
#guard sel shapes "P" reg [.fld "t", .dot 1, .idx 2] == "hw UInt[4] r$t$1e$2e 1 true 6"
#guard sel shapes "P" reg [.fld "t", .idx 0] == "hw Bool r$t$0e 1 true 5"
#guard sel shapes "UInt[8]" reg [] == "a register true 1"
#guard sel shapes "UInt[8]" reg [.idx 0] == "hardware Bool false 6"

/-!
A reference keeps its work in proportion to its steps. An index of a reference to a huge array
takes the units of an index of a small array, and it never expands the array. The length check
reads the type.
-/
#guard sel "" "[UInt[8]; 1099511627776]" reg [.idx 1099511627775] ==
  "hw UInt[8] r$1099511627775e 1 true 4"
#guard sel "" "[[UInt[8]; 1099511627776]; 1099511627776]" reg [.idx 7, .idx 9] ==
  "hw UInt[8] r$7e$9e 1 true 7"
#guard sel "" "[UInt[8]; 4]" reg [.idx 3] == "hw UInt[8] r$3e 1 true 4"
#guard sel "" "[UInt[8]; 1099511627776]" reg [.idx 1099511627776] == "S013 10:2"
#guard sel shapes "T2" reg [.dot 2] == "S013 10:2"
#guard sel shapes "T2" reg [.idx 1] == "hw UInt[8] r$1e 1 true 4"

/-!
A hardware index of a reference is `S011` at the index, before the container check. A field of
a reference to an array, or a selector of a reference to an array, is `S010`.
-/
#guard sel "" "[UInt[8]; 4]" reg [.hix] == "S011 10:2"
#guard sel "" "UInt[8]" reg [.hix] == "S011 10:2"
#guard sel "" "[UInt[8]; 4]" reg [.dot 0] == "S010 9:2"
#guard sel shapes "[UInt[8]; 4]" reg [.fld "a"] == "S010 9:2"
#guard sel shapes "P" reg [.fld "y"] == "S010 9:2"

/-!
A part without a hardware leaf is a new static value. It charges its zero size from the metadata
before it exists, so a huge empty part fails with `S015` at the step before any work. It does not
refer, so a binding of it is not a copy. A whole read of a register without a hardware leaf is
a static value too, so a huge empty register fails at its read.
-/
#guard sel shapes "P" reg [.fld "e"] == "(array unit ((unit) (unit) (unit))) false 6"
#guard sel shapes "P" reg [.fld "z"] == "S015 9:2"
#guard sel shapes "E" reg [.idx 5, .dot 0] == "(array unit ((unit) (unit))) false 8"
#guard sel "" "[[Unit; 2]; 1099511627776]" reg [.idx 5] == "S015 9:2"

/-!
A child output of an aggregate type is a reference to the output. Its parts append their leaf
fields to the port name.
-/
def child (c : Eval.Ctx) (t : Ty) : Eval.Val :=
  let k := (c.field (stepArg 0)).getD 0
  let q : Eval.Port := ⟨"q", k, none, false, t, Pos.root 1 1, 0, none⟩
  let ports := ({} : Std.HashMap Eval.PortId Eval.Port).insert (k, none) q
  .handle (.inst 0 ⟨"u", []⟩ ⟨⟨"C", []⟩, ports, #[q], 0, [], {}, none⟩ (.inst 0 "C" #[]))
#guard sel shapes "P" child [.fld "q"] == "ref P u.q 1099511627789 true 2"
#guard sel shapes "P" child [.fld "q", .fld "t", .dot 1, .idx 2] ==
  "hw UInt[4] u.q$t$1e$2e 1 true 7"
#guard sel shapes "[Unit; 3]" child [.fld "q"] == "(array unit ((unit) (unit) (unit))) false 6"
#guard sel shapes "Bool" child [.fld "q"] == "hw Bool u.q 1 true 2"

/-!
A container node of an aggregate refers to its element, which keeps its normal form. A static
element stays static and refers.
-/
def node (_ : Eval.Ctx) (t : Ty) : Eval.Val :=
  match t with
  | .struct .. => .agg (.mkRecord t #[boolLeaf, .static (.int 3)])
  | _ => .agg (.mkTuple #[.bool, .int, .array (.uint 8) 4] #[boolLeaf, .static (.int 3), arrayRef])
#guard sel shapes "Q" node [.fld "a"] == "hw Bool b 1 true 2"
#guard sel shapes "Q" node [.fld "b"] == "(int 3) true 2"
#guard sel shapes "Q" node [.fld "c"] == "S010 9:2"
#guard sel "" "Bool" node [.dot 1] == "(int 3) true 2"
#guard sel "" "Bool" node [.idx 2, .idx 1] == "hw UInt[8] r$1e 1 true 7"
#guard sel "" "Bool" node [.dot 2] == "ref [UInt[8]; 4] r 5 true 2"
#guard sel "" "Bool" node [.dot 3] == "S013 10:2"
#guard sel "" "Bool" node [.idx 3] == "S013 10:2"

/-! `len` of a reference reads its type, so a huge array charges nothing. -/
def lenText (v : Eval.Val) : String :=
  match Eval.run {} #[] (fun _ => Eval.lenOf at1 [v]) with
  | .ok (v, used) => s!"{v.serialize #[]} {used}"
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col}"
#guard lenText (regOf (.array (.uint 8) (2 ^ 40))) == "(int 1099511627776) 0"
#guard lenText (.agg (.mkArray .bool #[boolLeaf, .static (.bool true)])) == "(int 2) 0"
#guard lenText (regOf (.tuple #[.bool, .bool])) == "S010 1:1"

/-!
The typed use of a hardware aggregate (section 5.4). A name of a leaf prints as its core name. A
part of a node prints in brackets.
-/
def nameText : Eval.Hw → String
  | .node _ _ _ (.ref p) [] => Names.encode p.name
  | .node _ t _ (.word m o) [] => s!"{opText (.word m o)}:{t.info.width}"
  | .node _ _ _ (.lit v) [] => v.serialize #[]
  | .node _ t _ _ _ => s!"hardware {t.text}"

mutual
  def aggText : Eval.Agg → String
    | .static v => v.serialize #[]
    | .hw h => nameText h
    | .ref b _ => s!"ref {opText b.op}"
    | .handle h => Eval.Handle.render #[] h
    | .array _ ⟨xs⟩ | .tuple _ ⟨xs⟩ | .record _ ⟨xs⟩ | .list _ _ ⟨xs⟩ => s!"[{aggTexts xs}]"

  def aggTexts : List Eval.Agg → String
    | [] => ""
    | [x] => aggText x
    | x :: xs => s!"{aggText x}, {aggTexts xs}"
end

def valText : Eval.Val → String
  | .agg a => aggText a
  | .hw h => nameText h
  | v => v.text

/-! The core `let` statements of the named bindings: each core name with its value. -/
def letsText (ls : Array Eval.Let) (shown : Eval.Hw → String := nameText) : String :=
  " ".intercalate (ls.toList.map fun l => s!"{Names.encode l.path.name}={shown l.value}")

def tupleAliases : String :=
  "type A = (Bool, UInt[4]);\ntype B = (Bool, Nat);\ntype C = (UInt[1], Nat);\n" ++
  "type D = (Nat, UInt[1]);\ntype E = (Bool, UInt[8]);\n" ++
  "type F = (Bool, [UInt[8]; 4], UInt[4]);\n" ++
  "struct Q { a: Bool }\n"

/-!
The typed use of `v` at the type expression `ty` after the items of `src`. The result shows the
value and the units of the typed use alone, with the fuel `fuel` for it.
-/
def typedUse (src ty : String) (v : Ty → Eval.Val) (fuel : Nat := 1000) : String :=
  let r : Except Error String := do
    let (items, checked) ← Cli.load 4096 src
    let te ← Resolve.resolveExpr items (← Parse.parseExpr 4096 ty)
    let ((d, used), _) ← Eval.run { fuel := fuel + 100 } checked fun n =>
      withReader (fun c => { c with item := checked.size }) do
        let t ← match ← Eval.eval n te with
          | some ⟨.static (.type t), _, _⟩ => pure t
          | _ => Eval.fail .S010 (Pos.root 0 0) "a type"
        modify fun s => { s with fuel }
        let x ← Eval.conformVal at1 t (v t)
        return (valText x, fuel - (← get).fuel)
    return s!"{d} {used}"
  match r with
  | .ok s => s
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col}"

def refR (t : Ty) : Eval.Val := .agg (.ref (.name ⟨"r", []⟩) t)
def pair (t : Ty) (x : Value) : Eval.Val := .agg (.mkTuple #[.bool, t] #[boolLeaf, .static x])

/-!
A reference checks by its type in one step and never expands. Thus a typed use of a reference to
a huge array at its own type takes no unit, and another type is `S010` before any charge.
-/
#guard typedUse "" "[UInt[8]; 1099511627776]" refR 0 == "ref r 0"
#guard typedUse "" "[UInt[4]; 4]" (fun _ => refR (.array (.uint 8) 4)) 0 == "S010 1:1"

/-!
Another aggregate checks each part first: a hardware leaf needs the type of its position
(`S010`), and a static leaf its sign (`S012`). The first failing part in the walk order reports,
before the charge. Then the conversion charges the size of the value plus the size of the result,
here 3 + 3. Then a static leaf converts and checks its fit (`S012`), after the charge. A
reference part keeps its form and counts its zero size, here 5, in both sizes.
-/
#guard typedUse tupleAliases "A" (fun _ => pair .int (.int 3)) == "[b, (uint 4 3)] 6"
#guard typedUse tupleAliases "B" (fun _ => pair .int (.int (-1))) 0 == "S012 1:1"
#guard typedUse tupleAliases "C" (fun _ => pair .int (.int (-1))) 0 == "S010 1:1"
#guard typedUse tupleAliases "D"
  (fun _ => .agg (.mkTuple #[.int, .bool] #[.static (.int (-1)), boolLeaf])) 0 == "S012 1:1"
#guard typedUse tupleAliases "E" (fun _ => pair .int (.int 300)) == "S012 1:1"
#guard typedUse tupleAliases "E" (fun _ => pair .int (.int 300)) 5 == "S015 1:1"
#guard typedUse tupleAliases "F" (fun _ => .agg (.mkTuple #[.bool, .array (.uint 8) 4, .int]
  #[boolLeaf, .ref (.name ⟨"r", []⟩) (.array (.uint 8) 4), .static (.int 3)])) ==
  "[b, ref r, (uint 4 3)] 16"

/-! A record needs its own struct type, and it converts nothing. -/
#guard typedUse tupleAliases "Q" (fun t => .agg (.mkRecord t #[boolLeaf])) 0 == "[b] 0"
#guard typedUse tupleAliases "Q"
  (fun _ =>
    .agg (.mkRecord (.struct 5 "R" #[] ⟨1, 1, 2, 2, true, false, false, false⟩ .user)
      #[boolLeaf])) 0 ==
  "S010 1:1"

/-!
The copy of a register charges 1 for the handle. A read of an aggregate register is a reference,
so its copy also charges the zero size of its type. A huge one thus fails before any leaf exists.
A scalar read charges only the handle, as in slice 1. A read without a hardware leaf makes a new
static value with the charge of its zero size.
-/
def copyRead (t : Ty) (fuel : Nat := 100) : String :=
  match Eval.run { fuel } #[] (fun _ => Source.Eval.typedUse at1 t true (regOf t) .value) with
  | .ok (v, used) => s!"{valText v} {used}"
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col}"
#guard copyRead (.array (.uint 8) 4) == "ref r 6"
#guard copyRead (.array (.uint 8) (2 ^ 40)) == "S015 1:1"
#guard copyRead (.uint 256) == "r 1"
#guard copyRead (.array .unit 3) == "[Unit; 3] 5"

/-!
The body of the function `f` of `src`. Its first parameter `x` is a mutable local with the value
`base`, and it took its first core name, as a copy-in does. The result shows the core `let`
statements, the final value of `x`, and the units of the body alone.
-/
def runF (src : String) (base : Ty → Eval.Val) (fuel : Nat := 1000000)
    (shown : Eval.Hw → String := nameText) : String :=
  let r : Except Error String := do
    let (_, checked) ← Cli.load 4096 src
    let some i := checked.findIdx? fun | .fn _ _ u .. => u.name == "f" | _ => false
      | .error ⟨.S010, at1, "no function f"⟩
    let some (.fn _ _ _ (q :: _) _ ss) := checked[i]? | .error ⟨.S010, at1, "no parameter"⟩
    let ((d, used), _) ← Eval.run { fuel := fuel + 1000 } checked fun n =>
      withReader (fun c => { c with item := i, ret := some .bool }) do
        let t ← Eval.typeExpr n q.ty
        Eval.bindLocal q.name.id ⟨some t, true, base t, true⟩
        let _ ← Eval.fresh q.name.id q.name.name.name
        modify fun s => { s with fuel }
        for s in ss do
          if let some _ ← Eval.stmt n s then break
        let st ← get
        let x := (st.frame[q.name.id]?).map (valText ·.value)
        return (s!"{letsText st.naming.lets shown} | {x.getD "-"}", fuel - st.fuel)
    return s!"{d} | {used}"
  match r with
  | .ok s => s
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col}"

def refX (t : Ty) : Eval.Val := .agg (.ref (.name ⟨"x", []⟩) t)
def leafX (k : Nat) : Eval.Agg := .hw (.mk at1 (.uint 8) (.ref ⟨"x", [.elem k]⟩) [])
def assignIn (t : String) (s : String) : String :=
  s!"fn f(mut x: {t}) -> Bool \{\n  {s}\n  return true;\n}\n"

/-!
A place update binds only the hardware leaves of its new part (section 7.3). The static leaf `7`
gets no core name, so the root takes no version, and each other leaf keeps its name. The
assignment charges 1, its step 1, the index 2, the value 2, and its conversion 2. The rebind
charges 5: the new part 1, plus the part count 4 of the reference that expands (cost spec,
**Path charge**). `return true;` charges 4.
-/
#guard runF (assignIn "[UInt[8]; 4]" "x[1] = 7;") refX ==
  " | [x$0e, (uint 8 7), x$2e, x$3e] | 17"
#guard runF (assignIn "[UInt[8]; 4]" "x[1] = 7;") refX 12 == "S015 2:3"
#guard runF (assignIn "[UInt[8]; 4]" "x[1] = 7;") refX 13 == "S015 3:3"

/-!
The rebind charges from the stored sizes before the path copies and before the reference root
expands. Thus a huge root fails at the assignment before any work on its elements.
-/
#guard runF (assignIn "[UInt[8]; 1 << 40]" "x[5] = 7;") refX == "S015 2:3"

/-!
Only the references on the path expand, one level for each step. The part `x[0]` stays a
reference to its old name, and only the new leaf binds, at the name of its place. The rebind
charges the new part 1 and the part counts 2 and 2 of the two references that expand.
-/
#guard runF (assignIn "[[UInt[8]; 2]; 2]" "x[1][0] = x[0][1];") refX ==
  "x$1v$1e$0e=x$0e$1e | [ref x$0e, [x$1v$1e$0e, x$1e$1e]] | 24"

/-!
A new root without a hardware leaf is a static value with no rebind charge. A static part of an
aggregate root takes a static value and keeps the other leaves. No leaf binds, and the rebind
charges only the new part 1. A static part that takes a hardware value opens one level, and it
charges its part count 2. Only the new leaf binds.
-/
#guard runF (assignIn "(UInt[8], Int)" "x.0 = 5;")
  (fun _ => .agg (.mkTuple #[.uint 8, .int] #[leafX 0, .static (.int 3)])) ==
  " | (UInt[8], Int) | 10"
def staticPart (t : Ty) : Eval.Val :=
  .agg (.mkTuple #[.uint 8, t] #[leafX 0, .static (.array (.uint 8) #[.uint 8 1, .uint 8 2])])
#guard runF (assignIn "(UInt[8], [UInt[8]; 2])" "x.1[0] = 9;") staticPart ==
  " | [x$0e, (array (uint 8) ((uint 8 9) (uint 8 2)))] | 14"
#guard runF (assignIn "(UInt[8], [UInt[8]; 2])" "x.1[0] = x.0;") staticPart ==
  "x$1v$1e$0e=x$0e | [x$0e, [x$1v$1e$0e, (uint 8 2)]] | 15"

/-!
A new root without a hardware leaf makes the empty parts of each reference on the path static
values. The update charges the zero size of each such part from the type metadata, at the place
of the rebind charge, before the part exists. On `(UInt[8], [(); 3])`, `x.0 = 5;` charges 10, and
4 of it is the zero size of `[(); 3]`. `return true;` charges 4. On `(UInt[8], ())` the empty part
has the zero size 1, so the total is 11.
With 9 units the assignment fails, and with 10 the `return` fails. Each reference on a path of two
steps charges its own empty parts: 3 for `[(); 2]` and 4 for `[(); 3]`. A huge empty part fails
at the charge before any work on its elements.
-/
#guard runF (assignIn "(UInt[8], ())" "x.0 = 5;") refX == " | (UInt[8], Unit) | 11"
#guard runF (assignIn "(UInt[8], [(); 3])" "x.0 = 5;") refX == " | (UInt[8], [Unit; 3]) | 14"
#guard runF (assignIn "(UInt[8], [(); 3])" "x.0 = 5;") refX 9 == "S015 2:3"
#guard runF (assignIn "(UInt[8], [(); 3])" "x.0 = 5;") refX 10 == "S015 3:3"
#guard runF (assignIn "((UInt[8], [(); 3]), [(); 2])" "x.0.0 = 5;") refX ==
  " | ((UInt[8], [Unit; 3]), [Unit; 2]) | 18"
#guard runF (assignIn "(UInt[8], [(); 1 << 40])" "x.0 = 5;") refX == "S015 2:3"

/-!
A root that keeps a hardware leaf has the rebind charge (cost spec, **Path charge**). In the
normal case, it is the new part 1, the part count 3 of the reference, and the zero size 4 of
`[(); 3]`. The new part is static, so no leaf binds and the root takes no version.
-/
#guard runF (assignIn "(UInt[8], [(); 3], UInt[8])" "x.0 = 5;") refX ==
  " | [(uint 8 5), (array unit ((unit) (unit) (unit))), x$2e] | 18"

/-!
A binding takes one version, and each hardware leaf gets one core `let`. A typed binding and an
assignment without a step read a reference by its leaves.
-/
#guard runF (assignIn "[UInt[8]; 2]" "let y: [UInt[8]; 2] = x;\n  x = y;") refX ==
  "y$0e=x$0e y$1e=x$1e x$1v$0e=y$0e x$1v$1e=y$1e | ref x$1v | 30"

/-!
An argument, a call result, and a `mut` write-back bind by leaf (section 7.3). The result puts
its role `0ret` in the place of a name, with no version, and the leaves follow it. A loop adds
its frame, so no two names are equal.
-/
def aggCalls : String :=
  "struct S { a: UInt[8], b: Bool }\nfn g(a: S) -> S {\n  return a;\n}\n" ++
  "fn f(mut x: S) -> Bool {\n  let y = g(x);\n  comptime for i in 0..2 {\n" ++
  "    let z = g(y);\n  }\n  return true;\n}\n"
#guard runF aggCalls refX ==
  "g$0c$a$a=x$a g$0c$a$b=x$b g$0c$0ret$a=g$0c$a$a g$0c$0ret$b=g$0c$a$b y$a=g$0c$0ret$a " ++
  "y$b=g$0c$0ret$b i$0$g$1c$a$a=y$a i$0$g$1c$a$b=y$b i$0$g$1c$0ret$a=i$0$g$1c$a$a " ++
  "i$0$g$1c$0ret$b=i$0$g$1c$a$b i$0$z$a=i$0$g$1c$0ret$a i$0$z$b=i$0$g$1c$0ret$b " ++
  "i$1$g$1c$a$a=y$a i$1$g$1c$a$b=y$b i$1$g$1c$0ret$a=i$1$g$1c$a$a " ++
  "i$1$g$1c$0ret$b=i$1$g$1c$a$b i$1$z$a=i$1$g$1c$0ret$a i$1$z$b=i$1$g$1c$0ret$b | ref x | 60"

/-! The `results` guard of `Test.Elab` for aggregate results: no version, and no two equal. -/
def callNames : List Names.Name :=
  ((runF aggCalls refX).splitOn " ").filterMap fun w => Names.decode ((w.splitOn "=").head!)
def retLeaves : List Names.Name := callNames.filter (·.rest.contains (.role .ret))
#guard retLeaves.length == 6
#guard retLeaves.all fun p => !p.rest.any fun | .version _ => true | _ => false
#guard retLeaves.all fun p => (p.rest.dropWhile (· != .role .ret)).length == 2
#guard callNames.eraseDups.length == callNames.length

/-!
A `mut` write-back binds the final value of the formal to the next version of the caller root.
The update of the formal in the frame of the call gives a static part, so it binds nothing.
-/
#guard runF ("fn g(mut a: [UInt[8]; 2]) -> Bool {\n  a[0] = 1;\n  return true;\n}\n" ++
  "fn f(mut x: [UInt[8]; 2]) -> Bool {\n  let b = g(x);\n  return b;\n}\n") refX ==
  "g$0c$a$0e=x$0e g$0c$a$1e=x$1e x$1v$1e=g$0c$a$1e | [(uint 8 1), x$1v$1e] | 45"

/-! A list holds no value with a hardware leaf: `push` of an aggregate is `S011` at the element. -/
#guard runF (assignIn "[UInt[8]; 2]" "let mut l = list([UInt[8]; 2]);\n  l.push(x);") refX ==
  "S011 3:10"
def listPart (_ : Ty) : Eval.Val :=
  .agg (.mkTuple #[.uint 8, .list (.uint 8)] #[leafX 0, .static (.list (.uint 8) #[])])
/-!
`push` into a static list part of an aggregate root keeps the names of its leaves. The change
refreshes each container node on the path. Thus `push` and `pop` charge the part count of each
node, after the element and before a held root (section 5.4). `x.1.push(5);` charges 11, and 2 of it
is the part count of the root. The root of width 3 charges 3 instead. A nested root charges 2 for
its root and 2 for its part, and its extra step charges 1. `return true;` charges 4.
-/
#guard runF (assignIn "(UInt[8], List[UInt[8]])" "x.1.push(5);") listPart ==
  " | [x$0e, (list (uint 8) ((uint 8 5)))] | 15"
def wideList (_ : Ty) : Eval.Val :=
  .agg (.mkTuple #[.uint 8, .bool, .list (.uint 8)]
    #[leafX 0, .static (.bool true), .static (.list (.uint 8) #[.uint 8 7])])
def nested (_ : Ty) : Eval.Val :=
  .agg (.mkTuple #[.tuple #[.uint 8, .list (.uint 8)], .bool]
    #[.mkTuple #[.uint 8, .list (.uint 8)] #[leafX 0, .static (.list (.uint 8) #[])],
      .static (.bool true)])
#guard runF (assignIn "(UInt[8], List[UInt[8]])" "x.1.push(5);") listPart 11 == "S015 3:3"
#guard runF (assignIn "(UInt[8], List[UInt[8]])" "x.1.push(5);") listPart 10 == "S015 2:3"
#guard runF (assignIn "(UInt[8], Bool, List[UInt[8]])" "x.2.push(5);") wideList ==
  " | [x$0e, (bool true), (list (uint 8) ((uint 8 7) (uint 8 5)))] | 16"
#guard runF (assignIn "(UInt[8], Bool, List[UInt[8]])" "x.2.push(5);") wideList 12 == "S015 3:3"
#guard runF (assignIn "(UInt[8], Bool, List[UInt[8]])" "x.2.push(5);") wideList 11 == "S015 2:3"
#guard runF (assignIn "(UInt[8], Bool, List[UInt[8]])" "let y = x.2.pop();") wideList ==
  " | [x$0e, (bool true), (list (uint 8) ())] | 12"
#guard runF (assignIn "((UInt[8], List[UInt[8]]), Bool)" "x.0.1.push(5);") nested ==
  " | [[x$0e, (list (uint 8) ((uint 8 5)))], (bool true)] | 18"
#guard runF (assignIn "((UInt[8], List[UInt[8]]), Bool)" "x.0.1.push(5);") nested 14 == "S015 3:3"
#guard runF (assignIn "((UInt[8], List[UInt[8]]), Bool)" "x.0.1.push(5);") nested 13 == "S015 2:3"
/-!
A `pop` of an element deeper than the element type of the list can lower the depth of the list. Then
the refresh finds each depth on the path again. Thus the `pop` also charges the size 11 of the root,
after the part count 2 (section 5.4). The first `pop` charges 4 for its statement, 6 for the
element, 2, and 11. The second element `UInt[8]` is not deeper than `Type`, so its `pop` charges
only 4, 2, and 2. After the deep `pop`, the stored depth of the root is exact, so `(t,)` runs at the
nesting depth 5. Without the `pop`, it goes above it.
-/
def typeList (_ : Ty) : Eval.Val :=
  .agg (.mkTuple #[.uint 8, .list .type]
    #[leafX 0, .static (.list .type #[.type (.uint 8), .type (.array (.array (.uint 8) 1) 1)])])
#guard runF (assignIn "(UInt[8], List[Type])" "let y = x.1.pop();") typeList ==
  " | [x$0e, (list type ((type (uint 8))))] | 27"
#guard runF (assignIn "(UInt[8], List[Type])" "let y = x.1.pop();") typeList 23 == "S015 3:3"
#guard runF (assignIn "(UInt[8], List[Type])" "let y = x.1.pop();") typeList 22 == "S015 2:11"
#guard runF (assignIn "(UInt[8], List[Type])" "let y = x.1.pop(); let z = x.1.pop();") typeList ==
  " | [x$0e, (list type ())] | 35"
def popDeep (pop : String) : String := s!"module M() domains() \{
    input a: UInt[8];
    output y: UInt[8];
    let mut t = (a, list(Type));
    t.1.push([[UInt[8]; 1]; 1]);
    {pop}
    let u = (t,);
    y := a;
}"
#guard top (popDeep "let k = t.1.pop();") "M()" (depth := 5) == "total 147\nM 119\n"
#guard top (popDeep "") "M()" (depth := 5) == "S015 7:13"
#guard top (popDeep "") "M()" (depth := 6) == "total 132\nM 104\n"

/-!
`==` and `!=` on a hardware aggregate (section 5.4). A hardware value prints as its tree: a name,
a constant, or an operator with its operands. `runEq` binds `y` to the expression `e` in the
body of `f` with the formal `x`. Its units count the statement and the operands too.
-/
mutual
  def hwTree : Eval.Hw → String
    | .node _ _ _ (.bin op) xs => s!"({op.text} {hwTrees xs})"
    | h => nameText h

  def hwTrees : List Eval.Hw → String
    | [] => ""
    | [x] => hwTree x
    | x :: xs => s!"{hwTree x} {hwTrees xs}"
end

def runEq (t e : String) (base : Ty → Eval.Val := refX) (fuel : Nat := 1000000) : String :=
  runF (assignIn t s!"let y = {e};") base fuel hwTree

/-!
The exact charges of `x == x`. The statement and the operands charge 4, the join 1, and the
root pair 1. Each leaf pair charges 1 plus 3 for its `icmp` node. The `and` node charges 3 after
the walk. `return true;` charges 4. `!=` adds the `xor` node last, 3 more. The chain charges
after the walk, so at the fuel 16 it fails at the operator, and at 17 only the `return` fails.
-/
#guard runEq "(UInt[8], Bool)" "x == x" ==
  "y=(& (== x$0e x$0e) (== x$1e x$1e)) | ref x | 21"
#guard runEq "(UInt[8], Bool)" "x != x" ==
  "y=(^ (& (== x$0e x$0e) (== x$1e x$1e)) (bool true)) | ref x | 24"
#guard runEq "(UInt[8], Bool)" "x == x" (fuel := 16) == "S015 2:11"
#guard runEq "(UInt[8], Bool)" "x == x" (fuel := 17) == "S015 3:3"

/-!
A reference pairs leaf by leaf through its type, also in nested containers and records. `()`
adds no pair to the chain. A reference against a literal: each static leaf converts to the type
of its pair with its conversion charge, here 2 for `3`, before its `icmp`. A `Bool` needs no
conversion.
-/
#guard runEq "[[UInt[8]; 2]; 2]" "x == x" ==
  "y=(& (& (& (== x$0e$0e x$0e$0e) (== x$0e$1e x$0e$1e)) (== x$1e$0e x$1e$0e)) " ++
  "(== x$1e$1e x$1e$1e)) | ref x | 38"
#guard runEq "(Bool, ())" "x == (true, ())" == "y=(== x$0e (bool true)) | ref x | 22"
#guard runEq "[UInt[8]; 2]" "x == [1, 2]" ==
  "y=(& (== x$0e (uint 8 1)) (== x$1e (uint 8 2))) | ref x | 32"
#guard runEq "(UInt[8], Bool)" "x == (3, true)" ==
  "y=(& (== x$0e (uint 8 3)) (== x$1e (bool true))) | ref x | 30"
#guard runF ("struct S { a: UInt[8], b: Bool }\n" ++ assignIn "S" "let y = x == S(1, true);")
  refX 1000000 hwTree == "y=(& (== x$a (uint 8 1)) (== x$b (bool true))) | ref x | 34"

/-!
Static and hardware parts mix. A static pair charges as a static equality, and its result goes
into `s`. Thus `E_0` is `(const 1 s)`. `s` is 0 when a static pair differs, also by the length of
a list. The operands can take either side.
-/
def mixedX (_ : Ty) : Eval.Val := .agg (.mkTuple #[.uint 8, .int, .list .int]
  #[leafX 0, .static (.int 3), .static (.list .int #[.int 1])])
#guard runEq "(UInt[8], Int, List[Int])" "x == (5, 3, x.2)" mixedX ==
  "y=(& (bool true) (== x$0e (uint 8 5))) | [x$0e, (int 3), (list int ((int 1)))] | 39"
#guard runEq "(UInt[8], Int, List[Int])" "x == (5, 4, x.2)" mixedX ==
  "y=(& (bool false) (== x$0e (uint 8 5))) | [x$0e, (int 3), (list int ((int 1)))] | 39"
#guard runEq "(UInt[8], Int, List[Int])" "x != (5, 3, list(Int))" mixedX ==
  "y=(^ (& (bool false) (== x$0e (uint 8 5))) (bool true)) | " ++
  "[x$0e, (int 3), (list int ((int 1)))] | 43"
#guard runEq "(UInt[8], Int, List[Int])" "(5, 3, list(Int)) == x" mixedX ==
  "y=(& (bool false) (== (uint 8 5) x$0e)) | [x$0e, (int 3), (list int ((int 1)))] | 40"

/-!
The order of the errors. The function flag comes first: with the fuel 42 the operands are done,
and the flag fails with no charge of the operator. The join comes next: it charges 1 for the
pair of arrays and fails, before any walk unit. The walk then visits the pairs in order: the
second pair fails its fit after its conversion charge, at the fuel 22.
-/
#guard runEq "(UInt[8], Bool)" "x == (1, f)" (fuel := 41) == "S015 2:16"
#guard runEq "(UInt[8], Bool)" "x == (1, f)" (fuel := 42) == "S010 2:11"
#guard runEq "[UInt[8]; 2]" "x == [1, 2, 3]" (fuel := 14) == "S015 2:11"
#guard runEq "[UInt[8]; 2]" "x == [1, 2, 3]" (fuel := 15) == "S010 2:11"
#guard runEq "(UInt[8], UInt[8])" "x == (3, 300)" (fuel := 21) == "S015 2:11"
#guard runEq "(UInt[8], UInt[8])" "x == (3, 300)" (fuel := 22) == "S012 2:11"
#guard runEq "(UInt[8], Bool)" "x == 3" == "S010 2:11"
#guard runEq "(UInt[8], Bool)" "x < x" == "S010 2:11"

/-!
The walk charges each pair before it visits it, and a reference never expands. Thus `==` of two
references to a huge array fails on the budget in the walk, before the chain exists.
-/
#guard runEq "[UInt[8]; 1 << 40]" "x == x" == "S015 2:11"

/-!
A hardware `if` by leaf (sections 5.4 and 7.4). `ifTree` prints a `mux` node and the mark
`share k` of a shared condition too. `runIf` binds `y` to the expression `e` in the body of `f`
with the formal `x`.
-/
mutual
  def ifTree : Eval.Hw → String
    | .node _ _ _ .mux xs => s!"(mux {ifTrees xs})"
    | .node _ _ _ (.share k) xs => s!"(share {k} {ifTrees xs})"
    | .node _ _ _ (.un op) xs => s!"({op.text} {ifTrees xs})"
    | .node _ _ _ (.bin op) xs => s!"({op.text} {ifTrees xs})"
    | h => nameText h

  def ifTrees : List Eval.Hw → String
    | [] => ""
    | [x] => ifTree x
    | x :: xs => s!"{ifTree x} {ifTrees xs}"
end

def runIf (t s : String) (base : Ty → Eval.Val := refX) (fuel : Nat := 1000000) : String :=
  runF (assignIn t s) base fuel ifTree

/-!
The exact charges of an `if` with array arms. The statement charges 1, the `if` node 1, and each
operand 2. The join charges 1 for the pair of arrays. The walk charges 1 for the root pair, and
each leaf pair charges 1 plus 4 for its `mux` node. `return true;` charges 4. The condition `x.0`
is a core name, so it gets no mark. `!x.0` gets the mark `share 0`, because the walk makes two
`mux` nodes. The mark charges the size 2 of `!x.0` once, before the walk. One `mux` node and a
`()` pair give no mark.
-/
def armsT : String := "(Bool, [UInt[8]; 2], [UInt[8]; 2])"
#guard runIf armsT "let y = if (x.0) { x.1 } else { x.2 };" ==
  "y$0e=(mux x$0e x$1e$0e x$2e$0e) y$1e=(mux x$0e x$1e$1e x$2e$1e) | ref x | 24"
#guard runIf armsT "let y = if (!x.0) { x.1 } else { x.2 };" ==
  "y$0e=(mux (share 0 (! x$0e)) x$1e$0e x$2e$0e) " ++
  "y$1e=(mux (share 0 (! x$0e)) x$1e$1e x$2e$1e) | ref x | 29"
#guard runIf armsT "let y = if (!x.0) { x.1 } else { x.2 };" (fuel := 22) == "S015 2:11"
#guard runIf armsT "let y = if (!x.0) { x.1 } else { x.2 };" (fuel := 24) == "S015 2:11"
#guard runIf armsT "let y = if (!x.0) { x.1 } else { x.2 };" (fuel := 25) == "S015 3:3"
#guard runIf "(Bool, (UInt[8], ()), (UInt[8], ()))" "let y = if (!x.0) { x.1 } else { x.2 };" ==
  "y$0e=(mux (! x$0e) x$1e$0e x$2e$0e) | ref x | 23"

/-!
Two static leaves of a data type are a leaf pair: they make a `mux` of constants, and each such
`mux` counts for the mark. A static list pair compares by the static equality of `==`, so `[1]`
equals the typed list `xs`, and the result has the joined type.
-/
#guard runIf armsT ("let a: [UInt[8]; 2] = [1, 2];\n  let y = if (!x.0) { a } else { [3, 4] };") ==
  "y$0e=(mux (share 0 (! x$0e)) (uint 8 1) (uint 8 3)) " ++
  "y$1e=(mux (share 0 (! x$0e)) (uint 8 2) (uint 8 4)) | ref x | 69"
def listArms (k : Nat) : String :=
  s!"let mut xs = list(UInt[8]);\n  push(xs, 1);\n  let mut ys = list(Int);\n  push(ys, {k});\n" ++
  "  let y = if (x.0) { ys } else { xs };"
#guard runIf armsT (listArms 1 ++ "\n  let z: List[UInt[8]] = y;") == " | ref x | 62"
#guard runIf armsT (listArms 2) == "S011 6:11"

/-!
Equal static sides without the joined type are `S011` at the `if`, in each arm order. Here the
lists of `(Int, UInt[8])` and `(UInt[8], Int)` join to a list of `(UInt[8], UInt[8])`, so no
side has the joined type. A list of `(UInt[8], UInt[8])` has the joined type, so it is the
result in each arm order.
-/
def crossArms (a b : String) : String :=
  "type A = (Int, UInt[8]);\ntype B = (UInt[8], Int);\ntype C = (UInt[8], UInt[8]);\n" ++
  assignIn armsT ("let mut xs = list(A);\n  xs.push((1, 2));\n  let mut ys = list(B);\n" ++
    "  ys.push((1, 2));\n  let mut zs = list(C);\n  zs.push((1, 2));\n" ++
    s!"  let y = if (x.0) \{ ({a}, x.0) } else \{ ({b}, x.0) };\n" ++
    "  let z: (List[C], Bool) = y;")
#guard runF (crossArms "xs" "ys") refX 1000000 ifTree == "S011 11:11"
#guard runF (crossArms "ys" "xs") refX 1000000 ifTree == "S011 11:11"
#guard runF (crossArms "xs" "zs") refX 1000000 ifTree ==
  "y$1e=(mux x$0e x$0e x$0e) z$1e=y$1e | ref x | 251"
#guard runF (crossArms "zs" "xs") refX 1000000 ifTree ==
  runF (crossArms "xs" "zs") refX 1000000 ifTree

/-! Each mark of one instantiation takes the next number. -/
#guard runIf armsT ("let y = if (!x.0) { x.1 } else { x.2 };\n" ++
  "  let z = if (!x.0) { x.2 } else { x.1 };") ==
  "y$0e=(mux (share 0 (! x$0e)) x$1e$0e x$2e$0e) " ++
  "y$1e=(mux (share 0 (! x$0e)) x$1e$1e x$2e$1e) " ++
  "z$0e=(mux (share 1 (! x$0e)) x$2e$0e x$1e$0e) " ++
  "z$1e=(mux (share 1 (! x$0e)) x$2e$1e x$1e$1e) | ref x | 54"

/-!
A record descends by its named fields. The join of two struct types charges as a type
equality, the sum of the two sizes 1 + 1, instead of 1.
-/
#guard runF ("struct S { a: UInt[8], b: Bool }\n" ++
  assignIn "(Bool, S, S)" "let y = if (!x.0) { x.1 } else { x.2 };") refX 1000000 ifTree ==
  "y$a=(mux (share 0 (! x$0e)) x$1e$a x$2e$a) y$b=(mux (share 0 (! x$0e)) x$1e$b x$2e$b) | " ++
  "ref x | 30"

/-!
Scalar arms keep the rule of slice 1: no join charge and no walk unit. Two arms of type `()`
give `()`. Two static arms of a type that is not hardware data are a static pair (F19). It
charges the sum of the sizes, here 1 + 1. Equal arms give the static value, and different arms
are `S011` at the `if`. An `Int` arm and a `Bool` arm have no join, so they are `S010`. The
assignment `x.1 = ...` gives a static part, so it binds nothing, and `x.0` keeps its name.
-/
def bitX : Eval.Agg := .hw (.mk at1 .bool (.ref ⟨"x", [.elem 0]⟩) [])
def intPart (_ : Ty) : Eval.Val := .agg (.mkTuple #[.bool, .int] #[bitX, .static (.int 0)])
#guard runIf "(Bool, UInt[8])" "let y = if (!x.0) { () } else { () };" == " | ref x | 15"
#guard runIf "(Bool, Int)" "x.1 = if (x.0) { 3 } else { 3 };" intPart ==
  " | [x$0e, (int 3)] | 18"
#guard runIf "(Bool, Int)" "x.1 = if (x.0) { 3 } else { 3 };" intPart (fuel := 11) == "S015 2:3"
#guard runIf "(Bool, Int)" "x.1 = if (x.0) { 3 } else { 4 };" intPart (fuel := 10) == "S015 2:9"
#guard runIf "(Bool, Int)" "x.1 = if (x.0) { 3 } else { 4 };" intPart (fuel := 11) == "S011 2:9"
#guard runIf "(Bool, Int)" "let y = if (x.0) { \"a\" } else { \"a\" };" intPart ==
  " | [x$0e, (int 0)] | 18"
#guard runIf "(Bool, Int)" "let y = if (x.0) { \"a\" } else { \"b\" };" intPart == "S011 2:11"
#guard runIf "(Bool, Int)" "let y = if (x.0) { 3 } else { true };" intPart == "S010 2:11"
#guard runIf "(Bool, Int)" "let y = if (x.0) { () } else { 3 };" intPart == "S010 2:11"

/-!
A static pair in an aggregate. Equal sides give the value, and a hardware pair beside them makes
a `mux`. The first static pair whose sides differ is `S011` at the `if`, and the walk stops
there. The units up to that pair are 16. The statement, the `if`, and the three operands charge
8. The join of the tuples and the root pair charge 1 each. Each static pair charges 1 + 2. Thus
the fuel 16 gives `S011`, and the `mux` of the third pair never charges.
-/
def staticArms (u : Int) (_ : Ty) : Eval.Val :=
  let leaf (k : Nat) : Eval.Agg := .hw (.mk at1 (.uint 8) (.ref ⟨"x", [.elem 2, .elem k]⟩) [])
  let ts := #[Ty.int, .int, .uint 8]
  .agg (.mkTuple #[.bool, .tuple ts, .tuple ts] #[bitX,
    .mkTuple ts #[.static (.int 5), .static (.int 6), leaf 1],
    .mkTuple ts #[.static (.int 5), .static (.int u), leaf 2]])
def armsS : String := "(Bool, (Int, Int, UInt[8]), (Int, Int, UInt[8]))"
#guard runIf armsS "let y = if (!x.0) { x.1 } else { x.2 };" (staticArms 6) ==
  "y$2e=(mux (! x$0e) x$1e$2e x$2e$2e) | [x$0e, [(int 5), (int 6), x$1e$2e], " ++
  "[(int 5), (int 6), x$2e$2e]] | 28"
#guard runIf armsS "let y = if (x.0) { x.1 } else { x.2 };" (staticArms 7) == "S011 2:11"
#guard runIf armsS "let y = if (x.0) { x.1 } else { x.2 };" (staticArms 7) (fuel := 15) ==
  "S015 2:11"
#guard runIf armsS "let y = if (x.0) { x.1 } else { x.2 };" (staticArms 7) (fuel := 16) ==
  "S011 2:11"

/-!
The walk charges each pair before it visits it, and a reference never expands. Thus an `if`
with two references to a huge array fails on the budget in the walk.
-/
#guard runIf "(Bool, [UInt[8]; 1 << 40], [UInt[8]; 1 << 40])"
  "let y = if (x.0) { x.1 } else { x.2 };" == "S015 2:11"

/-!
A literal and a record constructor with a hardware part make an aggregate node. They charge as a
static literal: the elements, the conversions to the common type, then the size of the result.
`(x.0, 3)` charges the statement 1, the literal 1, `x.0` 2, `3` 2, and its size 3. A binding of
the new node is not a copy, and each hardware leaf gets a core `let`. A literal that waits takes
its type at a typed use, also with a hardware part.
-/
def sx : String := "struct S { a: UInt[8], b: Bool }\n"
#guard runF (assignIn "(UInt[8], Bool)" "let y = (x.0, 3);") refX == "y$0e=x$0e | ref x | 13"
#guard runF (assignIn "(UInt[8], Bool)" "let y = (x.0, 3);") refX 8 == "S015 2:11"
#guard runF (assignIn "(UInt[8], Bool)" "let y = [x.0, 1];") refX == "y$0e=x$0e | ref x | 15"
#guard runF (sx ++ assignIn "(UInt[8], Bool)" "let y = S(x.0, true);") refX ==
  "y$a=x$0e | ref x | 36"
#guard runF (assignIn "(UInt[8], Bool)" "let y: ([Bool; 0], UInt[8]) = ([], x.0);") refX ==
  "y$1e=x$0e | ref x | 48"
#guard runF (assignIn "(UInt[8], Bool)" "let y = [(x.0, 1), (2, 3)];") refX ==
  "y$0e$0e=x$0e | ref x | 36"
#guard runF (assignIn "(UInt[8], Bool)" "let y = [x, (2, true)];") refX ==
  "y$0e$0e=x$0e y$0e$1e=x$1e | ref x | 29"

/-! The elements need a common type, and each field its type. A static leaf checks its fit. -/
#guard runF (assignIn "(UInt[8], Bool)" "let y = [x.0, x.1];") refX == "S010 2:11"
#guard runF (assignIn "(UInt[8], Bool)" "let y = [x.0, 300];") refX == "S012 2:11"
#guard runF (sx ++ assignIn "(UInt[8], Bool)" "let y = S(x.1, true);") refX == "S010 3:11"

/-!
A list holds no value with a hardware leaf: `S011` at the value, also through a place with a
step after the list. A static root of a type with a hardware part takes a hardware value and
binds its leaves. A later update of a static part binds nothing, and a root without a hardware
leaf is static.
-/
def listIn (s : String) : String :=
  assignIn "(UInt[8], Bool)" ("let mut l = list([UInt[8]; 1]);\n  " ++ s)
#guard runF (listIn "l.push([5]);\n  l[0][0] = x.0;") refX == "S011 4:13"
#guard runF (listIn "l.push([5]);\n  l[0] = [x.0];") refX == "S011 4:10"
#guard runF (listIn "l.push([x.0]);") refX == "S011 3:10"
#guard runF (assignIn "(UInt[8], Bool)" "let mut t = (1, 2);\n  t.0 = x.0;") refX == "S010 3:3"
#guard runF (assignIn "(UInt[8], Bool)"
  "let mut t: (UInt[8], Int) = (1, 2);\n  t.0 = x.0;\n  t.1 = 4;") refX ==
  "t$0e=x$0e | ref x | 58"
#guard runF (assignIn "(UInt[8], Bool)"
  "let mut t: (UInt[8], Int) = (1, 2);\n  t.0 = x.0;\n  t.0 = 7;") refX ==
  "t$0e=x$0e | ref x | 57"

/-!
A held aggregate root charges its size 3 at the write-back, the last step before the change. The
waiting `x.1` costs as much as `0`, so the difference is the held charge. A `mut` actual that is
a part of an aggregate root writes back into that part. Only a new part with a hardware leaf
binds, at the next version of the root. The rebind of `g(x.0)` charges the new part 1, so it
charges 2 less than the size 3 of the root.
-/
def gx : String := "fn g(mut a: (Bool, Int)) -> Int {\n  a.1 = 5;\n  return 0;\n}\n"
def gb : String := "fn g(mut a: Bool) -> Int {\n  a = !a;\n  return 0;\n}\n"
#guard runF (gx ++ assignIn "(Bool, Int)" "let y = x.1 + g(x);") intPart ==
  "g$0c$a$0e=x$0e x$1v$0e=g$0c$a$0e | [x$1v$0e, (int 5)] | 52"
#guard runF (gx ++ assignIn "(Bool, Int)" "let y = 0 + g(x);") intPart ==
  "g$0c$a$0e=x$0e x$1v$0e=g$0c$a$0e | [x$1v$0e, (int 5)] | 49"
#guard runF (gb ++ assignIn "(Bool, Int)" "let y = g(x.0);") intPart ==
  "g$0c$a=x$0e g$0c$a$1v=hardware Bool x$1v$0e=g$0c$a$1v | [x$1v$0e, (int 0)] | 23"
#guard runF (gb ++ assignIn "(Bool, Int)" "let y = x.1 + g(x.0);") intPart ==
  "g$0c$a=x$0e g$0c$a$1v=hardware Bool x$1v$0e=g$0c$a$1v | [x$1v$0e, (int 0)] | 31"

/-! Each new aggregate node checks its depth at its node (`S015`). -/
#guard top (hw "  let t = [[x]];") "M(1)" (depth := 2) == "S015 5:11"
#guard top (hw "  let t = [[x]];") "M(1)" (depth := 3) == "total 148\nM$1 105\n"
#guard top (hw "  let t = ((x,),);") "M(1)" (depth := 2) == "S015 5:11"
#guard top (hw "  let t = ((x,),);") "M(1)" (depth := 3) == "total 148\nM$1 105\n"

/-!
The prelude struct `ReadResponse` acts as `struct ReadResponse(comptime T: Type) { data: T,
valid: Bool }`. A user `struct Bool` or `type Type` does not change it. A user struct
`ReadResponse` shadows the name and serializes with `root`.
-/
def userTypes : String := "struct Bool { x: UInt[2] }\ntype Type = UInt[3];"
def userResponse : String := "struct ReadResponse(comptime T: Type) { data: T, valid: Bool }"
#guard out "" "ReadResponse[UInt[8]]" ==
  "(type (struct std ReadResponse ((type (uint 8)))))"
#guard out userTypes "ReadResponse[UInt[8]]()" ==
  "(record (struct std ReadResponse ((type (uint 8)))) ((uint 8 0) (bool false)))"
#guard out userTypes "data_bits(ReadResponse[UInt[8]])" == "(int 9)"
#guard out "" "ReadResponse[UInt[8]](3, true).valid" == "(bool true)"
#guard out "" "ReadResponse[UInt[8]](3, true).data" == "(uint 8 3)"
#guard out userResponse "ReadResponse[UInt[8]]" ==
  "(type (struct root ReadResponse ((type (uint 8)))))"
#guard out userResponse "ReadResponse[UInt[8]](3, true)" ==
  "(record (struct root ReadResponse ((type (uint 8)))) ((uint 8 3) (bool true)))"
#guard out "" "ReadResponse[3]" == "S010 1:1"
#guard out "" "ReadResponse[Int]()" == "S010 1:1"

/-!
Each error in the work of the prelude struct reports at its use, also an `S015` in its field
types. No run gives the position `0:0` of the item.
-/
def useResponse : String := "module M() {\n  input a: UInt[8];\n  let t = ReadResponse[UInt[8]];\n}"
#guard top useResponse "M" (depth := 1) == "S015 3:11"
#guard (List.range 63).all fun f =>
  let r := top useResponse "M" (fuel := f)
  r.startsWith "S015 " && !r.startsWith "S015 0:"
#guard (List.range 13).all fun f => top useResponse "M" (fuel := 50 + f) == "S015 3:11"

/-!
The prelude structs of slice 4 act as their declarations of section 5.6. A program constructs
them, selects their fields, and serializes them with `prelude`. A user `struct String` or
`struct FieldInfo` does not change them, and a user struct of one of their names shadows it. The
first use of `TypeInfo` completes `FieldInfo` and `VariantInfo`, and each error of this work
reports at the use.
-/
def key : String := "PortKey(\"a\", true, 2)"
#guard out "" key == "(record (struct std PortKey ()) ((string \"a\") (bool true) (int 2)))"
#guard out "" (key ++ ".index") == "(int 2)"
#guard out "" "FieldInfo(\"x\", UInt[8]).ty" == "(type (uint 8))"
#guard out "" "VariantInfo(\"v\", 1, list(Type)).payload" == "(list type ())"
#guard out "" ("PortInfo(" ++ key ++ ", Bool, false, \"clock\").key.name") == "(string \"a\")"
#guard out "" "TypeInfo(\"uint\", list(FieldInfo), Unit, 0, 8, list(VariantInfo))" ==
  "(record (struct std TypeInfo ()) ((string \"uint\") " ++
    "(list (struct std FieldInfo ()) ()) (type unit) (int 0) (int 8) " ++
    "(list (struct std VariantInfo ()) ())))"
#guard out "struct String {}\nstruct FieldInfo { a: Bool }" key == out "" key
#guard out "struct String {}\nstruct FieldInfo { a: Bool }" "TypeInfo" ==
  "(type (struct std TypeInfo ()))"
#guard out "struct PortKey { a: UInt[8] }" "PortKey(3)" ==
  "(record (struct root PortKey ()) ((uint 8 3)))"
#guard out "" "TypeInfo(1)" == "S007 1:1"
#guard out "" "PortKey()" == "S010 1:1"
#guard out "" "TypeInfo" (depth := 1) == "S015 1:1"
#guard (List.range (cost "" "TypeInfo")).all fun f => out "" "TypeInfo" (fuel := f) == "S015 1:1"

/-! A user function `read_port` or `write_port` shadows the prelude function and runs as usual. -/
#guard out "comptime fn read_port(a: Nat, b: Nat) -> Nat { return a + b; }" "read_port(1, 2)" ==
  "(int 3)"
#guard out "const X: Int = 5;\nfn write_port(a: Int) -> Int { return a; }" "X.write_port()" ==
  "(int 5)"

/-!
The word reference of a memory response (section 7.6). The base `word` holds the memory `m` and
a bit offset. A leaf of a word is `Op.word`, shown as `m$0rdata@o` and with its width `:w`. It
has the size of a finite value of its type, as a name has.
-/
def memM : Names.Path := ⟨"m", []⟩
def word (_ : Eval.Ctx) (t : Ty) : Eval.Val := .agg (.ref (.word memM 0) t)
def wordX (t : Ty) : Eval.Val := .agg (.ref (.word memM 0) t)
#guard (Eval.Op.word memM 3).size (.uint 200) == 4
#guard (Eval.Hw.mk at1 (.uint 200) (.word memM 3) []).size == 4

/-!
The offset of a part: `k` times the element width for an array, and the widths of the earlier
parts for a tuple or a record. A table of fields can leave out a field without a leaf.
-/
#guard Eval.Ty.offset (fun _ => none) (.array (.uint 4) 8) 3 == 12
#guard Eval.Ty.offset (fun _ => none) (.tuple #[.bool, .uint 8, .uint 3]) 2 == 9
#guard Eval.Ty.offset (fun _ => some #[(0, .uint 8), (2, .uint 4)]) .unit 2 == 8
#guard Eval.Ty.offset (fun _ => some #[(0, .uint 8), (2, .uint 4)]) .unit 3 == 12

/-!
A word base takes each step that a name base takes, with the same charges. In `P`, `a` is at 0,
`z` has no bit, `t.0` is at 8, and `t.1[k]` is at `9 + 4k`. A scalar part is a leaf `Op.word`,
and an aggregate part is a reference with its offset. A part without a hardware leaf is a
static value, and a huge one is `S015` at the step, as for a name base.
-/
#guard sel shapes "P" word [.fld "a"] == "hw UInt[8] m$0rdata@0 1 true 2"
#guard sel shapes "P" word [.fld "t", .dot 1, .idx 2] == "hw UInt[4] m$0rdata@17 1 true 6"
#guard sel shapes "P" word [.fld "t"] == "ref (Bool, [UInt[4]; 3]) m$0rdata@8 6 true 2"
#guard sel shapes "P" word [.fld "t", .idx 0] == "hw Bool m$0rdata@8 1 true 5"
#guard sel shapes "P" word [.fld "e"] == "(array unit ((unit) (unit) (unit))) false 6"
#guard sel shapes "P" word [.fld "z"] == "S015 9:2"
#guard sel shapes "T2" word [.idx 1] == "hw UInt[8] m$0rdata@1 1 true 4"
#guard sel shapes "E" word [.idx 5, .dot 1] == "hw Bool m$0rdata@5 1 true 5"

/-! The offset of an index of a huge array is a product of the metadata, with no walk. -/
#guard sel "" "[UInt[8]; 1099511627776]" word [.idx 1099511627775] ==
  "hw UInt[8] m$0rdata@8796093022200 1 true 4"
#guard sel "" "[[UInt[8]; 1099511627776]; 1099511627776]" word [.idx 7, .idx 9] ==
  "hw UInt[8] m$0rdata@61572651155528 1 true 7"

/-!
The normal form of a word: a scalar word is a leaf at the offset 0, and an aggregate word stays a
reference. Neither charges.
-/
def wordNormal (t : Ty) : String :=
  match Eval.run {} #[] (fun _ => Eval.normalize at1 (.ref (.word memM 0) t)) with
  | .ok (v, used) => s!"{valText v} {used}"
  | .error e => s!"{e.code}"
#guard wordNormal (.uint 8) == "m$0rdata@0:8 0"
#guard wordNormal (.tuple #[.uint 8, .bool]) == "ref m$0rdata@0 0"

/-!
A binding of a word expands it into its leaves in packing order, each with its offset. Its
charges equal those of a name base. A place update expands one level on its path, and a static
new part binds no leaf. `()` has no bit, so `b` is at 8. The rebind of `x.a = 1` charges the new
part 1, the part count 3 of `S`, and the zero size 1 of `u`. The rebind of `x.b.1[1] = 1` also
charges the part counts 2 of `b` and 2 of `b.1`.
-/
def wordS : String := "struct S { a: UInt[8], u: (), b: (Bool, [UInt[4]; 2]) }\n"
#guard runF (wordS ++ assignIn "S" "let y = x;") wordX ==
  "y$a=m$0rdata@0:8 y$b$0e=m$0rdata@8:1 y$b$1e$0e=m$0rdata@9:4 y$b$1e$1e=m$0rdata@13:4 | " ++
  "ref m$0rdata@0 | 14"
#guard runF (wordS ++ assignIn "S" "let y = x;") refX ==
  "y$a=x$a y$b$0e=x$b$0e y$b$1e$0e=x$b$1e$0e y$b$1e$1e=x$b$1e$1e | ref x | 14"
#guard runF (wordS ++ assignIn "S" "x.a = 1;") wordX ==
  " | [(uint 8 1), (unit), ref m$0rdata@8] | 15"
#guard runF (wordS ++ assignIn "S" "x.b.1[1] = 1;") wordX ==
  " | [m$0rdata@0:8, (unit), [m$0rdata@8:1, [m$0rdata@9:4, (uint 4 1)]]] | 23"

/-! The equality walk takes the leaves of a word by their offsets, with the charges of a name. -/
#guard runEq "(UInt[8], Bool)" "x == x" wordX ==
  "y=(& (== m$0rdata@0:8 m$0rdata@0:8) (== m$0rdata@8:1 m$0rdata@8:1)) | ref m$0rdata@0 | 21"
#guard runF ("struct S { a: UInt[8], b: Bool }\n" ++ assignIn "S" "let y = x == S(1, true);")
  wordX 1000000 hwTree ==
  "y=(& (== m$0rdata@0:8 (uint 8 1)) (== m$0rdata@8:1 (bool true))) | ref m$0rdata@0 | 34"

/-! The records of the static expression `expr` in the file scope of `src`. -/
def records (src expr : String) : List String :=
  match (do
      let (items, checked) ← Cli.load 4096 src
      let e ← Resolve.resolveExpr items (← Parse.parseExpr 4096 expr)
      Check.checkExpr checked e
      return (checked, e) : Except Error _) with
  | .ok (checked, e) => (Eval.observeExpr {} checked e #[] #[]).1.toList
  | .error _ => []

/-!
`diagnostic` under `eval` (section 8.2) charges as in a module, and its emitted name is `-`. The
call charges 10 units for its node, its name, its arguments, and their copies. Then it charges
1 for the measure of `1` and the 38 bytes of the record.
-/
#guard records "" "diagnostic(\"x\", 1)" == ["(record 1 1 - () (string \"x\") (int 1))"]
#guard exact "" "diagnostic(\"x\", 1)" (10 + 1 + 38)

/-!
The enums of slice 3. The first use of an enum charges as the first use of a struct specialization:
`Op` charges 69 units. They are the node 1, the size of the enum type 1, and the tag type `UInt[2]`
6. Then the variants `Add` 8, `Load` 18, and `Pair` 23 follow. Each variant charges its tag value
with its typed use at `UInt[2]` 4, and its payload types as type expressions. Then the sums of the
tuple of its payload types charge. The metadata of the enum then charges 12, the sums of the record
of `UInt[2]` and `UInt[8]`. A later use charges only its node.
-/
def ops : String :=
  "enum Op: UInt[2] { Add = 0, Load(UInt[8]) = 1, Pair(Bool, UInt[4]) = 2 }\n"

#guard out ops "1" == "(int 1)"
#guard out ops "Op" == "(type (enum root Op ()))"
#guard exact ops "Op" 69
#guard exact ops "[Op, Op]" (1 + 69 + 1 + 3)

/-!
`T()` of an enum gives the tag 0 and the payload 0, and it charges the zero size 3 from the
metadata. `data_bits(Op)` is `W + P`. An enum without payload has no payload part, and its tag can
have no variant.
-/
#guard out ops "Op()" == "(enum (enum root Op ()) 0 (uint 8 0))"
#guard exact ops "Op()" (1 + 69 + 3)
#guard out ops "data_bits(Op)" == "(int 10)"
#guard exact ops "data_bits(Op)" (2 + 69 + 1)
#guard out "enum E: UInt[3] { A = 5 }\n" "E()" == "(enum (enum root E ()) 0)"
#guard out "enum E: UInt[1] {}\n" "data_bits(E)" == "(int 1)"
#guard out ops "[Op(), Op()]" ==
  "(array (enum root Op ()) ((enum (enum root Op ()) 0 (uint 8 0)) " ++
    "(enum (enum root Op ()) 0 (uint 8 0))))"

/-!
The checks of section 5.6 run in their order, each error at its node. The tag type comes first
(`S010`). Then each variant checks its tag value at `UInt[W]` (`S010`, `S012`) and its payload types
(`S010`). The payload width `P` is at most 65536, `S012` at the `enum` keyword after all variants.
-/
#guard out "enum E: Bool { A = 0 }\n" "E" == "S010 1:9"
#guard out "enum E: UInt[1] { A = 2 }\n" "E" == "S012 1:23"
#guard out "enum E: UInt[1] { A = true }\n" "E" == "S010 1:23"
#guard out "enum E: UInt[1] { A = SInt[1](0) }\n" "E" == "S010 1:23"
#guard out "enum E: UInt[1] { A(Int) = 0 }\n" "E" == "S010 1:21"
#guard out "enum E: UInt[1] { A(Int) = 2 }\n" "E" == "S012 1:28"
#guard out "enum E: UInt[1] { A(UInt[65536], Bool) = 0, B(Int) = 1 }\n" "E" == "S010 1:47"
#guard out "enum E: UInt[1] { A(UInt[65536], Bool) = 0 }\n" "E" == "S012 1:1"
#guard msg "enum E: UInt[1] { A(UInt[65536], Bool) = 0 }\n" "E" ==
  "the payload of `E` has 65537 bits, above 65536; use smaller payloads"
#guard out "enum E: UInt[1] { A(UInt[65536]) = 0 }\n" "data_bits(E)" == "(int 65537)"

/-!
A tag value of an earlier variant is `S021` at the tag value of the second variant. The check runs
right after the typed use of the tag, before the payload types of its variant. It has no charge,
so the fuel of the typed use of the second tag reaches it. `{b}` is the position of the name of
the earlier variant with that tag.
-/
#guard out "enum E: UInt[2] { A = 1, B = 1 }\n" "E" == "S021 1:30"
#guard msg "enum E: UInt[2] { A = 1, B = 1 }\n" "E" ==
  "the variant `B` has the tag `1` of the variant at 1:19; give each variant its own tag value"
#guard msg "enum E: UInt[2] { A = 1, B = 2, C(Bool) = 1 + 0, D = 1 }\n" "E" ==
  "the variant `C` has the tag `1` of the variant at 1:19; give each variant its own tag value"
#guard msg "enum E: UInt[65536] { A = 1 << 65535, B = 1 << 65535 }\n" "E" ==
  "the variant `B` has the tag `an integer of 65536 bits` of the variant at 1:23; give each " ++
  "variant its own tag value"
#guard out "enum E: UInt[2] { A = 1, B(Int) = 1 }\n" "E" == "S021 1:35"
#guard out "enum E: UInt[2] { A = 1, B(Int) = 3 }\n" "E" == "S010 1:28"
#guard out "enum E: UInt[2] { A = 1, B = 5 }\n" "E" == "S012 1:30"
#guard out "enum E: UInt[2] { A = 1, B = 1 }\n" "E" (fuel := 20) == "S021 1:30"
#guard out "enum E: UInt[2] { A = 1, B = 1 }\n" "E" (fuel := 19) == "S015 1:30"

/-!
An enum whose payload names the enum, directly or through a struct, is `S019` at the use of the
enum in progress. The first use of an enum counts toward the nesting depth.
-/
#guard out "enum E: UInt[1] { A(E) = 0 }\n" "E" == "S019 1:21"
#guard msg "enum E: UInt[1] { A(E) = 0 }\n" "E" == "the enum `E` depends on itself"
#guard out "enum E: UInt[1] { A(S) = 0 }\nstruct S { e: E }\n" "E" == "S019 2:15"
#guard out "enum E: UInt[1] { A(S) = 0 }\nstruct S { e: E }\n" "S" == "S019 1:21"
#guard out "enum E: UInt[1] { A(S) = 0 }\nstruct S { a: Bool }\n" "E" (depth := 2) ==
  "(type (enum root E ()))"
#guard out "enum E: UInt[1] { A(S) = 0 }\nstruct S { a: Bool }\n" "E" (depth := 1) ==
  "S015 1:21"

/-!
A tag value is a structural context (section 9.4). A call there nests deeper, so it can change
its own locals.
-/
#guard out ("fn f() -> UInt[1] { let mut xs = list(Int); push(xs, 1); return 0; }\n" ++
  "enum E: UInt[1] { A = f() }\n") "E" == "(type (enum root E ()))"

/-!
`==` and `!=` on a type that holds an enum are `S010` at the operator, with the text of section
6.2. The check reads the enum flag after the function flag, before each join and each charge.
The text names the type of the first operand with the flag.
-/
def enumEq : String := "`Op` has no `==`; compare with `match (x) { E::V => true, _ => false }`"
#guard out ops "Op() == Op()" == "S010 1:1"
#guard msg ops "Op() == Op()" == enumEq
#guard msg ops "Op() != 1" == enumEq
#guard msg ops "1 == Op()" == enumEq
#guard msg ops "[Op()] != [Op()]" ==
  "`[Op; 1]` has no `==`; compare with `match (x) { E::V => true, _ => false }`"
#guard msg ops "(1, Op()) == (1, Op())" ==
  "`(Int, Op)` has no `==`; compare with `match (x) { E::V => true, _ => false }`"
#guard msg ops "Op == Op" == "no error"
#guard msg ops "(fn (Op) -> Bool) == (fn (Op) -> Bool)" == "no error"

/-!
A typed use at an enum type needs a value of exactly this enum type. It converts nothing, so it
charges no conversion. Two enum types join as a type equality, 1 plus 1, and two different enums
have no join (`S010`).
-/
def flags : String := ops ++ "enum Flag: UInt[1] { On = 1 }\n"
#guard out (ops ++ "fn f(x: Op) -> Op { return x; }\n") "f(Op())" ==
  "(enum (enum root Op ()) 0 (uint 8 0))"
#guard out (ops ++ "fn f(x: Op) -> Op { return x; }\n") "f(1)" == "S010 1:1"
#guard out (flags ++ "fn f(x: Op) -> Op { return x; }\n") "f(Flag())" == "S010 1:1"
#guard out (flags ++ "const C: Op = Flag();\n") "C" == "S010 3:1"
#guard out flags "[Op(), Op()]" != "S010 1:1"
#guard out flags "[Op(), Flag()]" == "S010 1:1"
#guard out flags "[Op(), 1]" == "S010 1:1"
/-! The literal charges its node, both zeros, the join 2 of the two enum types, and its size 7. -/
#guard exact flags "[Op(), Op()]" (1 + (1 + 69 + 3) + (1 + 1 + 3) + 2 + 7)

/-!
A field `.f` or a selector `.N` of an enum is `S010` at the selection node, with the text of
section 6.2: `tag` and `payload` are leaves, not fields. The text names `data_bits` of the enum.
-/
#guard out ops "Op().tag" == "S010 1:1"
#guard msg ops "Op().tag" == "`Op` is an enum and has no field `tag`; read a payload with " ++
  "`match`, or the bits with `reinterpret(UInt[10], e)`"
#guard msg ops "Op().0" == "`Op` is an enum and has no field `0`; read a payload with " ++
  "`match`, or the bits with `reinterpret(UInt[10], e)`"
#guard out (ops ++ "fn f() -> Int { let mut e = Op(); e.payload = 1; return 0; }\n") "f()" ==
  "S010 2:35"

/-!
A call of an enum type with arguments is `S010` at the call, with the text of section 6.2. The
check comes after the callee and before the arguments evaluate, so an argument with an error does
not run. `E()` stays the zero.
-/
#guard out ops "Op(1)" == "S010 1:1"
#guard msg ops "Op(1 / 0, 2)" == "`Op` is an enum, so `Op(...)` takes no arguments; construct " ++
  "a variant such as `Op::V(...)`, or write `Op()` for the zero"

/-!
A variant constructor (section 5.4) is one node, then a use of the enum. Then its payload values
evaluate, their copies charge, and each gets its typed use at its payload type. Then the size of
the result charges, 3 for a static `Op` value, and the static pack makes it. `Op::Add` charges
its node, the first use 68, and the size 3. `Op::Load(5)` adds the literal 2, its copy 1, and its
conversion to `UInt[8]` 2. `Op::Pair(true, 5)` adds two literals 4, two copies 2, and the
conversion of `5` 2; `true` converts nothing. A later use of the enum charges nothing more.
-/
#guard out ops "Op::Add" == "(enum (enum root Op ()) 0 (uint 8 0))"
#guard exact ops "Op::Add" (1 + 68 + 3)
#guard out ops "Op::Load(5)" == "(enum (enum root Op ()) 1 (uint 8 5))"
#guard exact ops "Op::Load(5)" (1 + 68 + 2 + 1 + 2 + 3)
#guard exact ops "Op::Pair(true, 5)" (1 + 68 + 4 + 2 + 2 + 3)
#guard exact ops "[Op::Add, Op::Add]" (1 + (1 + 68 + 3) + (1 + 3) + 2 + 7)

/-!
The payload packs its leaves in packing order, the first leaf in the low bits, with zero high
bits up to `P` (ADR 0025). `Pair(true, 5)` thus has the payload `1 + 5 * 2`. A nested enum packs
its tag, then its payload, and `()` adds no bit. A payload across several words of 64 bits packs
each leaf at its offset.
-/
#guard out ops "Op::Pair(true, 5)" == "(enum (enum root Op ()) 2 (uint 8 11))"
#guard out ops "Op::Pair(false, 15)" == "(enum (enum root Op ()) 2 (uint 8 30))"
def nestedEnums : String :=
  "enum F: UInt[1] { A = 0, B = 1 }\nenum E: UInt[2] { X(F, [UInt[3]; 2], ()) = 3 }\n"
#guard out nestedEnums "E::X(F::B, [5, 2], ())" == "(enum (enum root E ()) 3 (uint 7 43))"
def wideEnum : String := "enum E: UInt[1] { A(UInt[63], UInt[70], Bool) = 1, B = 0 }\n"
#guard out wideEnum "E::A(UInt[63](0) -% 1, UInt[70](0) -% 3, true)" ==
  s!"(enum (enum root E ()) 1 (uint 134 {(2 ^ 63 - 1) + (2 ^ 70 - 3) * 2 ^ 63 + 2 ^ 133}))"
#guard out "enum E: UInt[1] { A(SInt[4], Bool) = 1 }\n" "E::A(-1, true)" ==
  "(enum (enum root E ()) 1 (uint 5 31))"
#guard out "enum E: UInt[1] { A(UInt[64], UInt[64], Bool) = 1 }\n"
  "E::A(UInt[64](0) -% 1, 2, true)" ==
  s!"(enum (enum root E ()) 1 (uint 129 {2 ^ 64 - 1 + 2 * 2 ^ 64 + 2 ^ 128}))"
#guard out wideEnum "E::B" == "(enum (enum root E ()) 0 (uint 134 0))"
#guard out "enum E: UInt[1] { A(UInt[65536]) = 1 }\n" "E::A(UInt[65536](0) -% 1)" ==
  s!"(enum (enum root E ()) 1 (uint 65536 {2 ^ 65536 - 1}))"

/-!
The errors of a constructor come in its order. An error of a payload value comes first. Then
each typed use runs in order. A value of another type is `S010`, and a value that does not fit
is `S012`, each at the start of the path. The copies charge before the typed uses. Thus the fuel
of the node, the use, the values, and the copies reaches the conversion charge.
-/
#guard out ops "Op::Pair(1 / 0, 16)" == "S013 1:10"
#guard out ops "Op::Pair(1, 16)" == "S010 1:1"
#guard out ops "Op::Pair(true, 16)" == "S012 1:1"
#guard msg ops "Op::Pair(true, 16)" ==
  "16 does not fit UInt[4]; use a value in the range of UInt[4]"
#guard out ops "Op::Load(5)" (1 + 68 + 2 + 1) == "S015 1:1"
#guard msg ops "Op::Load(256)" (1 + 68 + 2 + 1 + 2) ==
  "256 does not fit UInt[8]; use a value in the range of UInt[8]"
#guard out (ops ++ "fn f(x: UInt[8]) -> Op { return Op::Load(x); }\n") "f(7)" ==
  "(enum (enum root Op ()) 1 (uint 8 7))"

/-!
`reinterpret` converts between an enum and exactly `UInt[W + P]` (F26): the tag in the low `W`
bits, then the payload. A static conversion charges the copies of its arguments, then the size
of its result. `reinterpret(UInt[10], Op::Pair(true, 5))` charges its node and name 2, the type
6, the constructor 80, the copies 5, and the result 1. `reinterpret(Op, UInt[10](45))` charges
its node and name 2, the use of `Op` 69, the constructor 12, the copies 2, and the result 3. The
result can have a tag without a variant. Another type on the other side is `S010` at the call.
-/
#guard out ops "reinterpret(UInt[10], Op::Pair(true, 5))" == "(uint 10 46)"
#guard exact ops "reinterpret(UInt[10], Op::Pair(true, 5))" (2 + 6 + 80 + 5 + 1)
#guard out ops "reinterpret(Op, UInt[10](45))" == "(enum (enum root Op ()) 1 (uint 8 11))"
#guard exact ops "reinterpret(Op, UInt[10](45))" (2 + 69 + 12 + 2 + 3)
#guard out ops "reinterpret(Op, UInt[10](1023))" == "(enum (enum root Op ()) 3 (uint 8 255))"
#guard out ops "reinterpret(Op, reinterpret(UInt[10], Op::Pair(true, 5)))" ==
  "(enum (enum root Op ()) 2 (uint 8 11))"
#guard out "enum E: UInt[3] { A = 5 }\n" "reinterpret(UInt[3], E::A)" == "(uint 3 5)"
#guard out "enum E: UInt[3] { A = 5 }\n" "reinterpret(E, UInt[3](2))" == "(enum (enum root E ()) 2)"
#guard out ops "reinterpret(Op, UInt[9](45))" == "S010 1:1"
#guard msg ops "reinterpret(Op, UInt[9](45))" ==
  "`reinterpret` makes Op only from UInt[10], not UInt[9]; convert the value to UInt[10] first"
#guard out ops "reinterpret(Op, SInt[10](45))" == "S010 1:1"
#guard out ops "reinterpret(Op, 45)" == "S010 1:1"
#guard out ops "reinterpret(Op, true)" == "S010 1:1"
#guard out ops "reinterpret(UInt[9], Op::Add)" == "S010 1:1"
#guard msg ops "reinterpret(SInt[10], Op::Add)" ==
  "`reinterpret` gives the bits of Op only as UInt[10], not SInt[10]; convert to UInt[10], " ++
    "then convert that value to SInt[10]"
#guard out ops "reinterpret(Bool, Op::Add)" == "S010 1:1"
#guard out (ops ++ "enum F: UInt[10] { A = 0 }\n") "reinterpret(F, Op::Add)" == "S010 1:1"
#guard out ops "reinterpret(UInt[10], Op)" == "S010 1:1"

/-!
`reinterpret` converts each hardware data type to and from exactly its bits type
`UInt[data_bits(T)]` (ADR 0042, section 5.6). The first leaf takes the low bits, also inside an
aggregate, and an `SInt` leaf gives its two's complement form. A static pack charges the copies,
then the size of its result. A static unpack charges the zero size of its type.
-/
def bitsTy : String :=
  ops ++ "struct S { a: Bool, b: SInt[4], c: UInt[3] }\nstruct One { s: SInt[8], u: () }\n" ++
  "struct Mix { e: Op, s: SInt[2], f: Bool }\nstruct IType { opcode: UInt[7], rd: UInt[5], " ++
  "funct3: UInt[3], rs1: UInt[5], imm: UInt[12] }\n" ++
  "struct Big { f: Bool, z: [(); 1099511627776] }\n" ++
  "fn tu(x: UInt[12]) -> (UInt[4], UInt[8]) {\n  type T = (UInt[4], UInt[8]);\n" ++
  "  return reinterpret(T, x);\n}\n" ++
  "fn tp(x: S) -> (UInt[4], UInt[4]) {\n  type T = (UInt[4], UInt[4]);\n" ++
  "  return reinterpret(T, x);\n}\n"
#guard out bitsTy "reinterpret(UInt[1], true)" == "(uint 1 1)"
#guard exact bitsTy "reinterpret(UInt[1], true)" 14
#guard out bitsTy "reinterpret(Bool, UInt[1](1))" == "(bool true)"
#guard out bitsTy "reinterpret(Bool, UInt[1](0))" == "(bool false)"
#guard exact bitsTy "reinterpret(Bool, UInt[1](1))" 18
#guard out bitsTy "reinterpret(UInt[4], [true, false, false, true])" == "(uint 4 9)"
#guard exact bitsTy "reinterpret(UInt[4], [true, false, false, true])" 30
#guard out bitsTy "reinterpret([Bool; 4], UInt[4](9))" ==
  "(array bool ((bool true) (bool false) (bool false) (bool true)))"
#guard exact bitsTy "reinterpret([Bool; 4], UInt[4](9))" 33
#guard out bitsTy "reinterpret(UInt[8], [UInt[4](1), UInt[4](2)])" == "(uint 8 33)"
#guard out bitsTy "reinterpret([UInt[4]; 2], UInt[8](33))" ==
  "(array (uint 4) ((uint 4 1) (uint 4 2)))"
#guard exact bitsTy "reinterpret([UInt[4]; 2], UInt[8](33))" 38
#guard out bitsTy "reinterpret(UInt[8], S(true, SInt[4](-1), UInt[3](5)))" == "(uint 8 191)"
#guard exact bitsTy "reinterpret(UInt[8], S(true, SInt[4](-1), UInt[3](5)))" 82
#guard out bitsTy "reinterpret(S, UInt[8](191))" ==
  "(record (struct root S ()) ((bool true) (sint 4 -1) (uint 3 5)))"
#guard exact bitsTy "reinterpret(S, UInt[8](191))" 51
#guard out bitsTy "reinterpret(UInt[12], (UInt[4](1), UInt[8](2)))" == "(uint 12 33)"
#guard out bitsTy "tu(UInt[12](33))" == "(tuple ((uint 4 1) (uint 8 2)))"
#guard out bitsTy "reinterpret(UInt[8], ((true, false), [UInt[3](7), UInt[3](0)]))" ==
  "(uint 8 29)"
#guard out bitsTy "reinterpret(UInt[13], Mix(Op::Load(3), SInt[2](-1), true))" ==
  "(uint 13 7181)"
#guard exact bitsTy "reinterpret(UInt[13], Mix(Op::Load(3), SInt[2](-1), true))" 148
#guard out bitsTy "reinterpret(Mix, UInt[13](8191))" ==
  "(record (struct root Mix ()) ((enum (enum root Op ()) 3 (uint 8 255)) (sint 2 -1) " ++
    "(bool true)))"
#guard exact bitsTy "reinterpret(Mix, UInt[13](8191))" 116
#guard out bitsTy "reinterpret(One, UInt[8](255))" ==
  "(record (struct root One ()) ((sint 8 -1) (unit)))"
#guard out bitsTy "reinterpret(UInt[8], One(SInt[8](-2), ()))" == "(uint 8 254)"
#guard out bitsTy "reinterpret(UInt[65536], [UInt[64]; 1024]())" == "(uint 65536 0)"

/-!
Each other pair is `S010` at the call, with the first of the six rows of section 6.2 that applies.
-/
#guard msg bitsTy "reinterpret(UInt[4], SInt[8](1))" ==
  "`reinterpret` gives a type of the same width, so it does not convert SInt[8] to UInt[4]; " ++
    "change the width with `resize`"
#guard msg bitsTy "reinterpret(UInt[8], 5)" ==
  "`reinterpret` converts only hardware data, not Int; use hardware data, for example a `UInt`, " ++
    "on both sides"
#guard msg bitsTy "reinterpret(Op, 5)" ==
  "`reinterpret` converts only hardware data, not Int; use hardware data, for example a `UInt`, " ++
    "on both sides"
#guard msg bitsTy "reinterpret(UInt[8], [1, 2])" ==
  "`reinterpret` converts only hardware data, not [Int; 2]; use hardware data, for example a " ++
    "`UInt`, on both sides"
#guard msg bitsTy "reinterpret(List[Bool], UInt[8](0))" ==
  "`reinterpret` converts only hardware data, not List[Bool]; use hardware data, for example a " ++
    "`UInt`, on both sides"
#guard msg bitsTy "reinterpret(UInt[8], ())" ==
  "`reinterpret` has no bits type for Unit, because Unit has 0 bits, and a `UInt` has 1 to " ++
    "65536 bits; convert its parts one at a time, or remove the conversion"
#guard msg bitsTy "reinterpret([Bool; 0], UInt[1](0))" ==
  "`reinterpret` has no bits type for [Bool; 0], because [Bool; 0] has 0 bits, and a `UInt` has " ++
    "1 to 65536 bits; convert its parts one at a time, or remove the conversion"
#guard msg bitsTy "reinterpret(UInt[8], [UInt[64]; 1025]())" ==
  "`reinterpret` has no bits type for [UInt[64]; 1025], because [UInt[64]; 1025] has 65600 " ++
    "bits, and a `UInt` has 1 to 65536 bits; convert its parts one at a time, or remove the " ++
    "conversion"
#guard msg bitsTy "reinterpret(S, S())" ==
  "`reinterpret` converts S to S only through UInt[8]; convert the value to UInt[8] first"
#guard msg bitsTy "reinterpret(Op, true)" ==
  "`reinterpret` converts Bool to Op only through UInt[1]; convert the value to UInt[1] first"
#guard out bitsTy "tp(S())" == "S010 13:10"
#guard msg bitsTy "tp(S())" ==
  "`reinterpret` converts S to (UInt[4], UInt[4]) only through UInt[8]; convert the value to " ++
    "UInt[8] first"
#guard msg bitsTy "reinterpret(IType, UInt[4](1))" ==
  "`reinterpret` makes IType only from UInt[32], not UInt[4]; convert the value to UInt[32] first"
#guard msg bitsTy "reinterpret(S, SInt[8](0))" ==
  "`reinterpret` makes S only from UInt[8], not SInt[8]; convert the value to UInt[8] first"
#guard msg bitsTy "reinterpret(UInt[16], IType())" ==
  "`reinterpret` gives the bits of IType only as UInt[32], not UInt[16]; convert to UInt[32], " ++
    "then convert that value to UInt[16]"
#guard msg bitsTy "reinterpret(SInt[8], S())" ==
  "`reinterpret` gives the bits of S only as UInt[8], not SInt[8]; convert to UInt[8], then " ++
    "convert that value to SInt[8]"
#guard out bitsTy "reinterpret(UInt[8], 5)" == "S010 1:1"

/-!
The order of section 5.6: the type expression gives `S012` before the pair check. The copies
charge before the pair check, so a run without the fuel for them is `S015`. The depth check and
the size limit of an unpack come after the pair check.
-/
#guard out bitsTy "reinterpret(UInt[0], 5)" == "S012 1:13"
#guard out bitsTy "reinterpret(UInt[8], 5)" (fuel := 12) == "S015 1:1"
#guard out bitsTy "reinterpret(UInt[8], 5)" (fuel := 13) == "S010 1:1"
#guard out bitsTy "reinterpret(S, UInt[8](0))" (depth := 2) == "S015 1:1"
#guard msg bitsTy "reinterpret(S, UInt[8](0))" (depth := 2) ==
  "the depth 3 goes above the nesting depth 2; raise --depth to at least 3"
#guard out bitsTy "reinterpret(S, UInt[4](0))" (depth := 2) == "S010 1:1"
#guard out bitsTy "reinterpret(Big, UInt[1](0))" == "S015 1:1"
#guard msg bitsTy "reinterpret(Big, UInt[1](0))" == Eval.zeroLimitText

/-!
A new enum value has the depth 3 of section 5.5: 1 more than its type `Op` of the depth 2. Thus
a variant constructor and `reinterpret` to an enum check it before the value exists, as `T()`
does. Above the nesting depth, the result is `S015` at the node that makes the value. The check
comes after the typed uses of the payload values and after the type check of `reinterpret`.
-/
#guard out ops "Op::Add" (depth := 3) == "(enum (enum root Op ()) 0 (uint 8 0))"
#guard out ops "Op::Load(5)" (depth := 3) == "(enum (enum root Op ()) 1 (uint 8 5))"
#guard out ops "reinterpret(Op, UInt[10](0))" (depth := 3) ==
  "(enum (enum root Op ()) 0 (uint 8 0))"
#guard out ops "Op()" (depth := 2) == "S015 1:1"
#guard out ops "Op::Add" (depth := 2) == "S015 1:1"
#guard out ops "Op::Load(5)" (depth := 2) == "S015 1:1"
#guard out ops "reinterpret(Op, UInt[10](0))" (depth := 2) == "S015 1:1"
#guard out ops "[Op::Add][0]" (depth := 2) == "S015 1:2"
#guard msg ops "Op::Add" (depth := 2) ==
  "the depth 3 goes above the nesting depth 2; raise --depth to at least 3"
#guard msg ops "reinterpret(Op, UInt[10](0))" (depth := 2) ==
  "the depth 3 goes above the nesting depth 2; raise --depth to at least 3"
#guard out ops "Op::Load(true)" (depth := 2) == "S010 1:1"
#guard out ops "reinterpret(Op, UInt[9](0))" (depth := 2) == "S010 1:1"

/-!
A binder of a static `match` arm makes a value from the payload bits (section 5.5). Its depth can
be above the depth of the enum value: the payload `T` has the depth 3, and its value the depth 4.
The binder checks it before the size limit, at the binder.
-/
def deepPay : String :=
  "struct S { a: UInt[8] }\nstruct T { s: S }\nenum E: UInt[1] { A = 0, B(T) = 1 }\n"
#guard out deepPay "match (reinterpret(E, UInt[9](1))) { E::B(x) => x.s.a, _ => 0 }"
  (depth := 4) == "(uint 8 0)"
#guard out deepPay "match (reinterpret(E, UInt[9](1))) { E::B(x) => x.s.a, _ => 0 }"
  (depth := 3) == "S015 1:43"
#guard msg deepPay "match (reinterpret(E, UInt[9](1))) { E::B(x) => x.s.a, _ => 0 }"
  (depth := 3) == "the depth 4 goes above the nesting depth 3; raise --depth to at least 4"

/-!
A `match` (section 5.4) charges its node 1, then its scrutinee. Each arm charges its pattern.
`_` charges 1, and a literal `1 + s`, with the size `s` of its value. A variant charges `1 + s`
and 1 for each binder and `_`, with `s` the size of a value of the tag type. Each arm
that is not `_` then charges its coverage share `1 + floor(log2 n) + s`, with `n` such arms.
A static scrutinee then evaluates only the selected arm. `match (1) { _ => 2 }` charges the node
1, the scrutinee 2, `_` 1, and the arm 2. Two `Bool` arms each charge 2 and the share 3.
-/
#guard out "" "match (1) { _ => 2 }" == "(int 2)"
#guard exact "" "match (1) { _ => 2 }" (1 + 2 + 1 + 2)
#guard out "" "match (true) { true => 1, false => 2 }" == "(int 1)"
#guard out "" "match (false) { true => 1, false => 2 }" == "(int 2)"
#guard exact "" "match (true) { true => 1, false => 2 }" (1 + 2 + 2 * (2 + 3) + 2)
#guard out "" "match (true) { false => 2, _ => 3 }" == "(int 3)"
#guard exact "" "match (true) { false => 2, _ => 3 }" (1 + 2 + (2 + 2) + 1 + 2)
#guard out "" "match (UInt[2](3)) { 0 => 0, 1 => 1, 2 => 2, 3 => 3 }" == "(int 3)"
#guard exact "" "match (UInt[2](3)) { 0 => 0, 1 => 1, 2 => 2, 3 => 3 }"
  (1 + 12 + 4 * (2 + 4) + 2)
#guard out "" "match (SInt[4](-1)) { -1 => 10, _ => 0 }" == "(int 10)"
#guard out "" "match (-5) { 5 => 1, -5 => 3, _ => 2 }" == "(int 3)"
#guard exact "" "match (-5) { 5 => 1, -5 => 3, _ => 2 }" (1 + 4 + 2 * (2 + 3) + 1 + 2)

/-!
The pattern charge is the first step of an arm, so the fuel stops at the pattern. The share
comes after the checks of the arm, at the pattern too.
-/
#guard out "" "match (true) { true => 1, false => 2 }" 14 == "S015 1:24"
#guard out "" "match (true) { true => 1, false => 2 }" 8 == "S015 1:27"
#guard out "" "match (true) { true => 1, false => 2 }" 5 == "S015 1:16"
#guard out "" "match (true) { true => 1, false => 2 }" 3 == "S015 1:16"

/-!
The scrutinee is `Bool`, `UInt[W]`, `SInt[W]`, `Int`, `Nat`, or an enum, else `S010` at the
scrutinee, after it evaluates. An error of the scrutinee comes first.
-/
#guard out "" "match (\"a\") { _ => 3 }" == "S010 1:8"
#guard msg "" "match (\"a\") { _ => 3 }" == "a `match` takes `Bool`, `UInt`, `SInt`, `Int`, " ++
  "`Nat`, or an enum, not `String`; match on a part of the value"
#guard msg "" "match ((1, 2)) { _ => 3 }" == "a `match` takes `Bool`, `UInt`, `SInt`, `Int`, " ++
  "`Nat`, or an enum, not `(Int, Int)`; match on a part of the value"
#guard out "" "match (1 / 0) { _ => 3 }" == "S013 1:8"

/-!
A pattern has the kind of the scrutinee type (`S010` at the pattern), and a literal fits it
(`S012`). The kind check of a variant compares the enum items. Thus a variant of another enum is
`S010`, also when that enum has an error of its own (`E` has two tags 0).
-/
#guard out "" "match (true) { 1 => 2, _ => 3 }" == "S010 1:16"
#guard msg "" "match (true) { 1 => 2, _ => 3 }" ==
  "a pattern of `Bool` is `true` or `false`, not `1`; write `true` or `false`, or `_`"
#guard msg "" "match (1) { true => 2, _ => 3 }" ==
  "a pattern of `Int` is an integer, not `true`; write an integer, or `_`"
#guard msg "" "match (-1) { -3 => 2, true => 3, _ => 3 }" ==
  "a pattern of `Int` is an integer, not `true`; write an integer, or `_`"
#guard out ops "match (Op::Add) { 1 => 1, _ => 2 }" == "S010 1:19"
#guard msg ops "match (Op::Add) { 1 => 1, _ => 2 }" ==
  "a pattern of `Op` is a variant of `Op`, not `1`; write a variant of `Op`, or `_`"
#guard msg ops "match (1) { Op::Pair(a, _) => 1, _ => 2 }" ==
  "a pattern of `Int` is an integer, not `Op::Pair(a, _)`; write an integer, or `_`"
#guard out (ops ++ "enum E: UInt[1] { A = 0, B = 0 }\n") "match (Op::Add) { E::A => 1, _ => 2 }" ==
  "S010 1:19"
#guard msg (ops ++ "enum E: UInt[1] { A = 0, B = 0 }\n") "match (Op::Add) { E::A => 1, _ => 2 }" ==
  "a pattern of `Op` is a variant of `Op`, not `E::A`; write a variant of `Op`, or `_`"
#guard out "" "match (UInt[2](0)) { 4 => 2, _ => 3 }" == "S012 1:22"
#guard msg "" "match (UInt[2](0)) { 4 => 2, _ => 3 }" ==
  "4 does not fit UInt[2]; use a value in the range of UInt[2]"
#guard msg "" "match (UInt[2](0)) { -1 => 2, _ => 3 }" ==
  "-1 does not fit UInt[2]; use a value in the range of UInt[2]"
#guard msg "" "match (SInt[2](0)) { 2 => 2, _ => 3 }" ==
  "2 does not fit SInt[2]; use a value in the range of SInt[2]"
#guard out "" "match (SInt[2](0)) { -2 => 2, _ => 3 }" == "(int 3)"

/-!
Coverage (`S021`). An arm after `_`, also a second `_`, is `S021` at its pattern, before a second
match. A second match of a value names the first arm. After the last arm, a `_` without values
comes first, then the smallest uncovered value at the `match`, written in source syntax. Each
scrutinee kind has its uncovered value: `false`, a decimal, a negative `SInt`, a variant with one
`_` for each payload value, and a tag without a variant. `Int` and `Nat` need `_`.
-/
#guard out "" "match (5) { _ => 1, 5 => 2 }" == "S021 1:21"
#guard msg "" "match (5) { _ => 1, 5 => 2 }" == "this arm comes after `_`, so it matches no " ++
  "value; move `_` to the end, or remove this arm"
#guard out "" "match (5) { _ => 1, _ => 2 }" == "S021 1:21"
#guard out "" "match (5) { _ => 1, true => 2 }" == "S010 1:21"
-- The share of an arm after `_` charges before its `S021`.
#guard out "" "match (5) { _ => 1, 5 => 2 }" (1 + 2 + 1 + 2 + 1) == "S015 1:21"
#guard out "" "match (5) { _ => 1, 5 => 2 }" (1 + 2 + 1 + 2 + 2) == "S021 1:21"
#guard out "" "match (5) { 5 => 1, _ => 3, 5 => 2 }" == "S021 1:29"
#guard out "" "match (5) { 5 => 1, 5 => 2, _ => 3 }" == "S021 1:21"
#guard msg "" "match (5) { 5 => 1, 5 => 2, _ => 3 }" == "this arm matches `5`, and the arm at " ++
  "1:13 matches it too; remove one of the two patterns"
#guard msg ops "match (Op::Add) { Op::Load(x) => 1, Op::Load(_) => 3, _ => 2 }" ==
  "this arm matches `Op::Load(_)`, and the arm at 1:19 matches it too; remove one of the two " ++
  "patterns"
#guard out "" "match (UInt[2](3)) { 0 => 0, 1 => 1, 2 => 2, 3 => 3, _ => 4 }" == "S021 1:54"
#guard msg "" "match (UInt[2](3)) { 0 => 0, 1 => 1, 2 => 2, 3 => 3, _ => 4 }" ==
  "the arms before `_` cover each value of `UInt[2]`; remove the `_` arm"
#guard out "" "match (true) { true => 1 }" == "S021 1:1"
#guard msg "" "match (true) { true => 1 }" == "the `match` does not cover `false` of `Bool`; " ++
  "add an arm for it, or add `_ => ...` as the last arm"
#guard msg "" "match (false) { false => 1 }" == "the `match` does not cover `true` of `Bool`; " ++
  "add an arm for it, or add `_ => ...` as the last arm"
#guard msg "" "match (UInt[2](3)) { 0 => 0, 1 => 1, 3 => 3 }" == "the `match` does not cover " ++
  "`2` of `UInt[2]`; add an arm for it, or add `_ => ...` as the last arm"
#guard msg "" "match (SInt[4](-1)) { 0 => 10, 1 => 0 }" == "the `match` does not cover `-8` of " ++
  "`SInt[4]`; add an arm for it, or add `_ => ...` as the last arm"
#guard msg "" "match (SInt[65536](0)) { 0 => 0 }" == "the `match` does not cover " ++
  "`a negative integer of 65536 bits` of `SInt[65536]`; add an arm for it, or add `_ => ...` " ++
  "as the last arm"
#guard msg "" s!"match (true) \{ {2 ^ 300} => 1, _ => 0 }" == "a pattern of `Bool` is " ++
  "`true` or `false`, not `an integer of 301 bits`; write `true` or `false`, or `_`"
#guard msg "" s!"match (0) \{ {2 ^ 300} => 1, {2 ^ 300} => 2, _ => 0 }" == "this arm matches " ++
  "`an integer of 301 bits`, and the arm at 1:13 matches it too; remove one of the two patterns"
#guard msg "" "match (SInt[4](-1)) { -8 => 10, 1 => 0 }" == "the `match` does not cover `-7` of " ++
  "`SInt[4]`; add an arm for it, or add `_ => ...` as the last arm"
#guard msg ops "match (Op::Add) { Op::Add => 1, Op::Pair(a, b) => 3 }" ==
  "the `match` does not cover `Op::Load(_)` of `Op`; add an arm for it, or add `_ => ...` as " ++
  "the last arm"
#guard msg ops "match (Op::Add) { Op::Load(x) => 1, Op::Pair(a, b) => 3 }" ==
  "the `match` does not cover `Op::Add` of `Op`; add an arm for it, or add `_ => ...` as " ++
  "the last arm"
#guard out ops "match (Op::Add) { Op::Add => 1, Op::Load(x) => 2, Op::Pair(a, b) => 3 }" ==
  "S021 1:1"
#guard msg ops "match (Op::Add) { Op::Add => 1, Op::Load(x) => 2, Op::Pair(a, b) => 3 }" ==
  "the tag `3` of `Op` has no variant, but a port or a memory can hold it; add `_ => ...` as " ++
  "the last arm"
#guard out "" "match (5) { 5 => 1 }" == "S021 1:1"
#guard msg "" "match (5) { 5 => 1 }" == "a `match` on `Int` has no finite set of values; add " ++
  "`_ => ...` as the last arm"
#guard out "" "match (5) { }" == "S021 1:1"
#guard out "" "match (true) { }" == "S021 1:1"

/-!
The checks of all arms and the coverage check come before an arm evaluates. Thus an error does
not depend on the value of the scrutinee. The arms that are not selected never evaluate.
-/
#guard out "" "match (true) { true => 1, false => 1 / 0 }" == "(int 1)"
#guard out "" "match (true) { true => 1 / 0, false => 1, true => 2 }" == "S021 1:43"

/-!
A wide scrutinee needs no walk over its `2^W` values. The count of the keys compares with `2^W`
by `W`. The smallest uncovered value comes from one pass over the keys.
-/
#guard out "" "match (UInt[1024](5)) { 0 => 1, 5 => 2, _ => 3 }" == "(int 2)"
#guard msg "" "match (UInt[1024](5)) { 0 => 1, 1 => 3, 5 => 2 }" == "the `match` does not " ++
  "cover `2` of `UInt[1024]`; add an arm for it, or add `_ => ...` as the last arm"
#guard msg "" "match (UInt[65536](5)) { 0 => 1, 1 => 3, 5 => 2 }" == "the `match` does not " ++
  "cover `2` of `UInt[65536]`; add an arm for it, or add `_ => ...` as the last arm"
#guard msg "" "match (SInt[1024](5)) { 0 => 1 }" == "the `match` does not cover " ++
  "`a negative integer of 1024 bits` of `SInt[1024]`; add an arm for it, or add `_ => ...` as " ++
  "the last arm"
#guard msg "" "match (SInt[257](5)) { 0 => 1 }" == "the `match` does not cover " ++
  "`a negative integer of 257 bits` of `SInt[257]`; add an arm for it, or add `_ => ...` as " ++
  "the last arm"
#guard msg "" "match (SInt[256](5)) { 0 => 1 }" == s!"the `match` does not cover " ++
  s!"`{-(2 ^ 255 : Int)}` of `SInt[256]`; add an arm for it, or add `_ => ...` as the last arm"
#guard out "" "match (UInt[64](5)) { 0 => 1, 5 => 2, _ => 3 }" == "(int 2)"
#guard exact "" "match (UInt[1024](5)) { 0 => 1, 5 => 2, _ => 3 }"
  (1 + 27 + 2 * (2 + 3) + 1 + 2)

/-!
A variant pattern charges `1 + s` with `s` the size 1 of a `UInt[2]` tag, and 1 for each binder
and `_`. Three arms that are not `_` give the share `3 + s`. A binder of the selected arm then
charges the zero size of its type. It binds the static unpack of its payload value, at the
offset of the value in the pack. `Op::Load(7)` binds `x` for the zero size 1 of `UInt[8]`.
-/
#guard out ops "match (Op::Add) { Op::Add => 1, Op::Load(x) => 2, Op::Pair(a, b) => 3, _ => 4 }"
  == "(int 1)"
#guard exact ops "match (Op::Add) { Op::Add => 1, Op::Load(x) => 2, Op::Pair(a, b) => 3, _ => 4 }"
  (1 + 72 + (2 + 3) + (3 + 3) + (4 + 3) + 1 + 2)
#guard out ops "match (Op::Load(7)) { Op::Add => 1, Op::Load(x) => x, _ => 4 }" == "(uint 8 7)"
#guard exact ops "match (Op::Load(7)) { Op::Add => 1, Op::Load(x) => x, _ => 4 }"
  (1 + 77 + (2 + 3) + (3 + 3) + 1 + 1 + 1)
#guard out ops "match (Op::Pair(true, 9)) { Op::Pair(a, b) => (a, b), _ => (false, 4) }" ==
  "(tuple ((bool true) (uint 4 9)))"
#guard out ops "match (Op::Pair(true, 9)) { Op::Pair(_, b) => b, _ => 4 }" == "(uint 4 9)"
#guard out (ops ++ "fn f(o: Op) -> UInt[8] { return match (o) { Op::Load(v) => v, _ => 0 }; }\n")
  "f(Op::Load(3)) +% f(Op::Add)" == "(uint 8 3)"
def nestedPayload : String :=
  "enum F: UInt[1] { A = 0, B = 1 }\nstruct S { a: UInt[3], f: F }\n" ++
  "enum E: UInt[2] { X(F, [UInt[3]; 2], (), S, SInt[4]) = 3, Y = 0 }\n"
#guard out nestedPayload ("match (E::X(F::B, [5, 2], (), S(6, F::B), -3)) { " ++
  "E::X(f, a, u, s, i) => (f, a, u, s, i), _ => (F::A, [0, 0], (), S(0, F::A), 0) }") ==
  "(tuple ((enum (enum root F ()) 1) (array (uint 3) ((uint 3 5) (uint 3 2))) (unit) " ++
  "(record (struct root S ()) ((uint 3 6) (enum (enum root F ()) 1))) (sint 4 -3)))"
#guard out wideEnum ("match (E::A(UInt[63](0) -% 1, UInt[70](0) -% 3, true)) { " ++
  "E::A(a, b, c) => (a, b, c), E::B => (0, 0, false) }") ==
  s!"(tuple ((uint 63 {2 ^ 63 - 1}) (uint 70 {2 ^ 70 - 3}) (bool true)))"

/-!
A binder checks the size limit at the zero size of its type, then charges the zero size. Thus a
payload of no bits with a large zero size pays for its value. `A(x)` pays `1 + 4096 * 4097`.
A zero size above 2^32 is `S015` at the binder, and `_` makes no value.
-/
def bigPayload : String :=
  "enum E: UInt[1] { A([[(); 4096]; 4096]) = 0, B([[[(); 65536]; 65536]; 2]) = 1 }\n"
#guard exact bigPayload "match (reinterpret(E, UInt[1](0))) { E::A(_) => 1, _ => 2 }" 124
#guard exact bigPayload "match (reinterpret(E, UInt[1](0))) { E::A(x) => 1, _ => 2 }"
  (124 + 1 + 4096 * 4097)
#guard out bigPayload "match (reinterpret(E, UInt[1](1))) { E::A(x) => 1, E::B(y) => 2 }" ==
  "S015 1:57"
#guard msg bigPayload "match (reinterpret(E, UInt[1](1))) { E::A(x) => 1, E::B(y) => 2 }" ==
  Eval.zeroLimitText
#guard out bigPayload "match (reinterpret(E, UInt[1](1))) { E::A(x) => 1, E::B(_) => 2 }" ==
  "(int 2)"

/-!
A hardware scrutinee runs the same checks first. A hardware enum with a static tag is a hardware
scrutinee.
-/
#guard top (hw "  let u = match (x) { 0 => 1 };") "M(1)" == "S021 5:11"
#guard top (hw "  let u = match (x) { true => 1, _ => 2 };") "M(1)" == "S010 5:23"
#guard top (ops ++ hw ("  let o = reinterpret(Op, resize(UInt[10], x));\n" ++
  "  let u = match (o) { Op::Add => 1 };")) "M(1)" == "S021 7:11"

/-!
A hardware `match` (section 5.4). `matchTree` prints the nodes `onehot`, `rest`, `extract`, and
the mark `share k` too. `runMatch` binds `y` in the body of `f` with the formal `x`.
-/
mutual
  def matchTree : Eval.Hw → String
    | .node _ _ _ .onehot xs => s!"(onehot {matchTrees xs})"
    | .node _ _ _ .rest xs => s!"(rest {matchTrees xs})"
    | .node _ _ _ (.extract o w) xs => s!"(extract {o} {w} {matchTrees xs})"
    | .node _ _ _ (.share k) xs => s!"(share {k} {matchTrees xs})"
    | .node _ _ _ (.un op) xs => s!"({op.text} {matchTrees xs})"
    | .node _ _ _ (.bin op) xs => s!"({op.text} {matchTrees xs})"
    | .node _ _ _ (.pack w) xs => s!"(pack {w} {matchTrees xs})"
    | .node _ _ _ .resize xs => s!"(resize {matchTrees xs})"
    | h => nameText h

  def matchTrees : List Eval.Hw → String
    | [] => ""
    | [x] => matchTree x
    | x :: xs => s!"{matchTree x} {matchTrees xs}"
end

def runMatch (t s : String) (src : String := "") (fuel : Nat := 1000000) : String :=
  runF (src ++ assignIn t s) refX fuel matchTree

def tri : String := "(Bool, UInt[8], UInt[8])"

/-!
The exact charges of a `match` with one leaf, one arm that is not `_`, and `_`. The statement
charges 1, the `match` node 1, and the scrutinee 2. The pattern `true` charges 2 and its share
`1 + 0 + 1`, and `_` charges 1. Each arm charges 2. The select `s_0` charges 1 for its key
constant. It has `L + 1 = 2` uses, so its mark charges the size 3 of `(== x$0e true)`. The
scrutinee is a core name, and `n` is 1, so it gets no mark. The node `rest` charges `1 + 1`, and
with `L = 1` it gets no mark. The node `onehot` charges `1 + 2 * 2`. `return true;` charges 4.
-/
def oneLeaf : String := "let y = match (x.0) { true => x.1, _ => x.2 };"
#guard runMatch tri oneLeaf ==
  "y=(onehot (share 0 (== x$0e (bool true))) (rest (share 0 (== x$0e (bool true)))) x$1e x$2e) " ++
  "| ref x | " ++ toString (1 + 1 + 2 + 2 + 2 + 1 + 2 + 2 + 1 + 3 + 2 + 5 + 4)
#guard runMatch tri oneLeaf (fuel := 23) == "S015 2:11"
#guard runMatch tri oneLeaf (fuel := 24) == "S015 3:3"

/-!
Without `_`, a select has `L = 1` use and gets no mark, and no `rest` node exists. With two
arms that are not `_`, the scrutinee `x.1 +% 1` gets the mark `share 0`, for the size 3 of its
node. Each select has two uses and gets a mark, in arm order. `rest` reads both selects and
charges `1 + 2`. The node `onehot` charges `1 + 2 * 3`.
-/
#guard runMatch tri "let y = match (x.0) { true => x.1, false => x.2 };" ==
  "y=(onehot (== x$0e (bool true)) (== x$0e (bool false)) x$1e x$2e) | ref x | 29"
#guard runMatch tri "let y = match (x.1 +% 1) { 0 => x.1, 1 => x.2, _ => x.1 };" ==
  "y=(onehot (share 1 (== (share 0 (+% x$1e (uint 8 1))) (uint 8 0))) " ++
  "(share 2 (== (share 0 (+% x$1e (uint 8 1))) (uint 8 1))) " ++
  "(rest (share 1 (== (share 0 (+% x$1e (uint 8 1))) (uint 8 0))) " ++
  "(share 2 (== (share 0 (+% x$1e (uint 8 1))) (uint 8 1)))) x$1e x$2e x$1e) | ref x | 54"

/-!
A joined type with two leaves walks the arms by position, one `onehot` node for each leaf. The
select `rest` has two uses, so it gets a mark. One arm `_` gives its value with no node. The
static part of each arm must be equal (F19): the arms `(1, x.1)` and `(2, x.2)` are `S011` at
the `match`, and equal static parts give the static value.
-/
#guard runMatch tri "let y = match (x.0) { true => (x.1, x.2), _ => (x.2, x.1) };" ==
  "y$0e=(onehot (share 0 (== x$0e (bool true))) " ++
  "(share 1 (rest (share 0 (== x$0e (bool true))))) x$1e x$2e) " ++
  "y$1e=(onehot (share 0 (== x$0e (bool true))) " ++
  "(share 1 (rest (share 0 (== x$0e (bool true))))) x$2e x$1e) | ref x | 51"
#guard runMatch tri "let y = match (x.0) { _ => x.2 };" == "y=x$2e | ref x | 12"
#guard runMatch tri "let y = match (x.0) { true => (1, x.1), _ => (2, x.2) };" == "S011 2:11"
#guard runMatch tri "let y = match (x.0) { true => (1, x.1), _ => (1, x.2) };" ==
  "y$1e=(onehot (share 0 (== x$0e (bool true))) (rest (share 0 (== x$0e (bool true)))) " ++
  "x$1e x$2e) | ref x | 46"

/-!
An arm without a pattern (ADR 0054). The parser never makes one, so `matchArms` rejects it as a
defect, `S010` at the `match`, before any pattern of a later arm. It never acts as `_`.
-/
def emptyArm (as : List Resolve.Arm) : String :=
  let p : Pos := Pos.root 1 1
  match Eval.run { fuel := 1000 } #[] (fun _ => Eval.matchArms p .bool as) with
  | .ok (c, _) => s!"ok {c.arms.size}"
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col} {e.msg}"
#guard emptyArm [.mk [] (.num (Pos.root 2 1) 1),
  .mk [.wild (Pos.root 3 1)] (.num (Pos.root 3 6) 2)] == "S010 1:1 an arm has no select"
#guard emptyArm [.mk [.bool (Pos.root 2 1) true] (.num (Pos.root 2 9) 1),
  .mk [] (.num (Pos.root 3 1) 2)] == "S010 1:1 an arm has no select"
#guard emptyArm [.mk [.bool (Pos.root 2 1) true, .bool (Pos.root 2 8) false]
  (.num (Pos.root 2 17) 1)] == "ok 1"

/-!
The walk of `matchHw` with two tuple arms of a static `Int` and a hardware leaf. The join charges 1,
the key constant of the select 1, the select mark 3, and `rest` 2. The root charges 1, the static
position 1 and its equality `1 + 1`, and the leaf position 1 and its `onehot` node 5. Different
static parts are `S011` with the text of section 6.2.
-/
def partArms (a b : Value) : String :=
  let p : Pos := Pos.root 1 1
  let sel := Eval.Hw.mk p .bool (.ref ⟨"c", []⟩) []
  let h := Eval.Hw.mk p (.uint 8) (.ref ⟨"h", []⟩) []
  let arm (v : Value) : Eval.Val := .agg (.mkTuple #[.int, .uint 8] #[.static v, .hw h])
  match Eval.run { fuel := 1000 } #[]
    (fun _ => Eval.matchHw p sel [[1], []] [arm a, arm b] [p, p]) with
  | .ok (v, used) => s!"{v.text} {used}"
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col} {e.msg}"
#guard partArms (.int 1) (.int 1) == s!"hardware (Int, UInt[8]) {1 + 1 + 3 + 2 + 1 + 1 + 2 + 1 + 5}"
#guard partArms (.int 1) (.int 2) ==
  "S011 1:1 the arms of a hardware `match` differ in a static part: 1 and 2; give each number " ++
  "a width, for example `1.u(8)`, or move the part out of the `match`"

#guard
  let p : Pos := Pos.root 1 1
  let sel := Eval.Hw.mk p .bool (.ref ⟨"c", []⟩) []
  let h := Eval.Hw.mk p (.uint 8) (.ref ⟨"h", []⟩) []
  match Eval.run { fuel := 1000 } #[]
    (fun _ => Eval.matchHw p sel [[1], []] [.hw h, .static (.bool true)] [p, p]) with
  | .ok _ => false
  | .error e => e.msg == "the arms of a hardware `match` have no common type; convert each " ++
    "arm to one type"

/-!
The sides of the `S011` text of the arms (section 6.2). An integer is bounded as `{v}`. A finite
value has its type, and another value is its text. A hardware `if` prints the same sides.
-/
def sides (kw : String) (x y : Value) : String :=
  match Eval.run { fuel := 1000 } #[] (fun _ => Eval.armStatic kw (Pos.root 1 1) .int x [y]) with
  | .ok (v, _) => v.text
  | .error e => e.msg
#guard sides "if" (.int 3) (.int 4) == "the arms of a hardware `if` differ in a static part: " ++
  "3 and 4; give each number a width, for example `1.u(8)`, or move the part out of the `if`"
#guard sides "match" (.int (-(2 ^ 300))) (.int 2) == "the arms of a hardware `match` " ++
  "differ in a static part: a negative integer of 301 bits and 2; give each number a width, " ++
  "for example `1.u(8)`, or move the part out of the `match`"
#guard sides "match" (.bool true) (.bool false) == "the arms of a hardware `match` differ in " ++
  "a static part: true and false; give the part one value and type in each arm, or move it " ++
  "out of the `match`"
#guard sides "if" (.uint 8 3) (.uint 8 4) == "the arms of a hardware `if` differ in a " ++
  "static part: UInt[8](3) and UInt[8](4); give the part one value and type in each arm, or " ++
  "move it out of the `if`"
#guard sides "if" (.sint 4 (-2)) (.sint 4 1) == "the arms of a hardware `if` differ in a " ++
  "static part: SInt[4](-2) and SInt[4](1); give the part one value and type in each arm, or " ++
  "move it out of the `if`"
#guard sides "if" (.str "a") (.str "b") == "the arms of a hardware `if` differ in a static " ++
  "part: a string and a string; give the part one value and type in each arm, or move it out " ++
  "of the `if`"

/-!
An enum with a static tag is a hardware scrutinee (G7): its selects compare two constants. The
binder `v` is one `extract` of the payload, bound as a `let`. The arm `0` converts to the
joined type `UInt[8]`. When the binders of all arms have two or more leaves, the payload gets a
mark: here `v`, `a`, and `b` read the `pack` node of the constructor. The tag is a constant, so
it gets no mark.
-/
#guard runMatch tri "let o = Op::Load(x.1);\n  let y = match (o) { Op::Load(v) => v, _ => 0 };"
  ops == "o$payload=(pack 8 x$1e) v=(extract 0 8 o$payload) " ++
  "y=(onehot (share 0 (== (uint 2 1) (uint 2 1))) (rest (share 0 (== (uint 2 1) (uint 2 1)))) " ++
  "v (uint 8 0)) | ref x | 109"
#guard runMatch tri ("let y = match (Op::Load(x.1)) { Op::Load(v) => v, " ++
  "Op::Pair(a, b) => resize(UInt[8], b), _ => 0 };") ops ==
  "v=(extract 0 8 (share 0 (pack 8 x$1e))) a=(extract 0 1 (share 0 (pack 8 x$1e))) " ++
  "b=(extract 1 4 (share 0 (pack 8 x$1e))) y=(onehot (share 1 (== (uint 2 1) (uint 2 1))) " ++
  "(share 2 (== (uint 2 1) (uint 2 2))) (rest (share 1 (== (uint 2 1) (uint 2 1))) " ++
  "(share 2 (== (uint 2 1) (uint 2 2)))) v (resize b) (uint 8 0)) | ref x | 144"

/-!
A hardware binder charges the zero size of its type first (G5). A payload part
`[[(); 4096]; 4096]` has no leaf, so it binds a static value with no node, and the binder pays
`1 + 4096 * 4097`, as in a static `match`. A part with a leaf is an `extract`.
-/
def bigHw : String :=
  "enum E: UInt[1] { A([[(); 4096]; 4096]) = 0, B([[(); 4096]; 4096], UInt[8]) = 1 }\n"
def bigT : String := "(Bool, UInt[1], UInt[9])"
def bigTree : String :=
  "(onehot (share 0 (== (extract 0 1 x$2e) (uint 1 0))) " ++
  "(rest (share 0 (== (extract 0 1 x$2e) (uint 1 0)))) x$0e (bool false)) | ref x | "
#guard runMatch bigT "let y = match (reinterpret(E, x.2)) { E::A(_) => x.0, _ => false };"
  bigHw 100000000 == "y=" ++ bigTree ++ "132"
#guard runMatch bigT "let y = match (reinterpret(E, x.2)) { E::A(z) => x.0, _ => false };"
  bigHw 100000000 == "y=" ++ bigTree ++ toString (132 + 1 + 4096 * 4097)
#guard runMatch bigT "let y = match (reinterpret(E, x.2)) { E::B(z, b) => b, _ => 2 };"
  bigHw 100000000 ==
  "b=(extract 0 8 (extract 1 8 x$2e)) y=(onehot (share 0 (== (extract 0 1 x$2e) (uint 1 1))) " ++
  "(rest (share 0 (== (extract 0 1 x$2e) (uint 1 1)))) b (uint 8 2)) | ref x | " ++
  toString (137 + 1 + 4096 * 4097)

/-!
`k` nested `match (match (c) { true => p, _ => q }) { true => p, _ => q }` grow linearly (D7):
each level adds 8 nodes and charges 26, because the `+ 1` use of each select marks it.
`countNodes` counts each mark and its operand once.
-/
def countNodes : Nat → List Eval.Hw → List Nat → Nat → Nat
  | 0, _, _, acc | _, [], _, acc => acc
  | f + 1, .node _ _ _ op xs :: rest, seen, acc =>
    match op with
    | .share k =>
      if seen.contains k then countNodes f rest seen (acc + 1)
      else countNodes f (xs ++ rest) (k :: seen) (acc + 1)
    | _ => countNodes f (xs ++ rest) seen (acc + 1)

def nestMatch : Nat → String
  | 0 => "x.0"
  | k + 1 => s!"match ({nestMatch k}) \{ true => x.1, _ => x.2 }"
def nestedMatch (k : Nat) : String :=
  runF (assignIn "(Bool, Bool, Bool)" s!"let y = {nestMatch k};") refX 100000000
    fun h => toString (countNodes 1000000 [h] [] 0)
#guard (List.range 5).map (nestedMatch ·.succ) ==
  (List.range 5).map fun k => s!"y={1 + 8 * (k + 1)} | ref x | {2 + 26 * (k + 1)}"
#guard nestedMatch 40 == s!"y={1 + 8 * 40} | ref x | {2 + 26 * 40}"

/-!
A hardware tag with two arms that are not `_` gets the mark `share 0`, then the payload gets
`share 1`. Two arms with the binder `v` give the core names `v` and `v$1v`.
-/
def hwTag (a : String) : String :=
  runMatch "(Bool, UInt[8], UInt[10])" ("let y = match (reinterpret(Op, x.2)) { " ++
    s!"Op::Load(v) => v, Op::Pair({a}, b) => resize(UInt[8], b), _ => 0 };") ops
def hwTagTree : String :=
  "y=(onehot (share 2 (== (share 0 (extract 0 2 x$2e)) (uint 2 1))) " ++
  "(share 3 (== (share 0 (extract 0 2 x$2e)) (uint 2 2))) " ++
  "(rest (share 2 (== (share 0 (extract 0 2 x$2e)) (uint 2 1))) " ++
  "(share 3 (== (share 0 (extract 0 2 x$2e)) (uint 2 2)))) v (resize b) (uint 8 0)) | ref x | 145"
#guard hwTag "a" == "v=(extract 0 8 (share 1 (extract 2 8 x$2e))) " ++
  "a=(extract 0 1 (share 1 (extract 2 8 x$2e))) b=(extract 1 4 (share 1 (extract 2 8 x$2e))) " ++
  hwTagTree
#guard hwTag "v" == "v=(extract 0 8 (share 1 (extract 2 8 x$2e))) " ++
  "v$1v=(extract 0 1 (share 1 (extract 2 8 x$2e))) b=(extract 1 4 (share 1 (extract 2 8 x$2e))) " ++
  hwTagTree

/-!
Arms without a common type are `S010` at the `match`. A binder with a zero size above 2^32 is
`S015` at the binder, before its charge. An arm runs under the guard `arm`, so a `push` to a
list from before the `match` is `S016`. One arm `_` charges the node 1, the scrutinee 2, and
the pattern 1 on top of its value: `let y = x.2;` charges 8.
-/
#guard runMatch tri "let y = match (x.0) { true => x.1, _ => (x.1, x.2) };" == "S010 2:11"
#guard runMatch bigT "let y = match (reinterpret(E, x.2)) { E::B(z, b) => b, _ => 2 };"
  ("enum E: UInt[1] { A = 0, B([[[(); 65536]; 65536]; 2], UInt[8]) = 1 }\n") == "S015 3:46"
#guard runMatch tri
  "let mut xs = list(Int);\n  let y = match (x.0) { true => xs.push(1), _ => () };" == "S016 3:33"
#guard runMatch tri "let y = x.2;" == "y=x$2e | ref x | 8"

/-!
The handle types of slice 3b (section 5.4). `Reg[T]`, `Wire[T]`, `Input[T]`, and `Mem[T, N]`
evaluate their arguments, check them, check the depth, then charge the size of the type. Each
error is at the start of the use. `Reg[UInt[8]]` charges its node 1, `Reg` 1, `UInt[8]` 6, and
the size 3 of the type.
-/
def handles : String := "module C(comptime W: Nat, comptime E: Bool) {\n}\nmodule D() {\n}\n"
#guard out "" "Reg[UInt[8]]" == "(type (reg (uint 8)))"
#guard out "" "Wire[[Bool; 0]]" == "(type (wire (array bool 0)))"
#guard out "" "Input[Unit]" == "(type (input unit))"
#guard out "" "Mem[UInt[8], 16]" == "(type (mem (uint 8) 16))"
#guard exact "" "Reg[UInt[8]]" 11
#guard exact "" "Wire[UInt[8]]" 11
#guard exact "" "Input[UInt[8]]" 11
#guard exact "" "Mem[UInt[8], 16]" 14
#guard out "" "List[Reg[Bool]]" == "(type (list (reg bool)))"
#guard out "" "[Reg[Bool]; 0]" == "(type (array (reg bool) 0))"
/-! The depth of `Reg[UInt[8]]` is 2, and the depth of `Mem[UInt[8], 4]` is 2. -/
#guard out "" "Reg[UInt[8]]" (depth := 2) == "(type (reg (uint 8)))"
#guard out "" "Reg[UInt[8]]" (depth := 1) == "S015 1:1"
#guard out "" "Mem[UInt[8], 4]" (depth := 2) == "(type (mem (uint 8) 4))"
#guard out "" "Mem[UInt[8], 4]" (depth := 1) == "S015 1:1"

/-! The first argument is a type. A value and `[]` are `S010`, and the text names the value. -/
#guard out "" "Reg[1]" == "S010 1:1"
#guard msg "" "Reg[1]" ==
  "the first argument of `Reg` is a type, not a value of `Int`; write a type, for example " ++
    "`Reg[UInt[8]]`"
#guard msg "" "Reg[[]]" ==
  "the first argument of `Reg` is a type, not `[]`; write a type, for example `Reg[UInt[8]]`"
#guard msg "" "Mem[(), 1]" ==
  "the first argument of `Mem` is a type, not a value of `Unit`; write a type, for example " ++
    "`Mem[UInt[8], 16]`"

/-! `T` of `Reg`, `Wire`, and `Input` is hardware data, and it can be empty. -/
#guard out "" "Wire[Unit]" == "(type (wire unit))"
#guard out "" "Wire[String]" == "S010 1:1"
#guard msg "" "Wire[String]" ==
  "`Wire` takes a hardware data type, not `String`; use a fixed-width type, for example " ++
    "`UInt[8]`"
#guard msg "" "Reg[Int]" ==
  "`Reg` takes a hardware data type, not `Int`; use a fixed-width type, for example " ++
    "`UInt[8]`"
#guard out "" "Input[fn () -> Bool]" == "S010 1:1"
#guard msg "" "Input[List[Bool]]" ==
  "`Input` takes a hardware data type, not `List[Bool]`; use a fixed-width type, for example " ++
    "`UInt[8]`"

/-! A handle type is not hardware data: its text names the data type to use (section 6.2). -/
#guard msg "" "Reg[Reg[Bool]]" ==
  "`Reg[Bool]` is a handle type, not hardware data; use its data type `Bool`"
#guard msg "" "Input[Input[Bool]]" ==
  "`Input[Bool]` is a handle type, not hardware data; use its data type `Bool`"
#guard msg "" "Wire[Mem[Bool, 2]]" ==
  "`Mem[Bool, 2]` is a handle type, not hardware data; use its data type `Bool`"
#guard msg handles "Mem[Instance[D], 4]" ==
  "`Instance[D]` is a handle type, not hardware data; an instance has no data type, so read " ++
    "its outputs as `u.q`"
#guard msg "" "Reg[UInt[8]]()" ==
  "`Reg[UInt[8]]` is a handle type, not hardware data; use its data type `UInt[8]`"
#guard msg "" "data_bits(Wire[Bool])" ==
  "`Wire[Bool]` is a handle type, not hardware data; use its data type `Bool`"
#guard msg handles "Instance[D]()" ==
  "`Instance[D]` is a handle type, not hardware data; an instance has no data type, so read " ++
    "its outputs as `u.q`"
#guard out "" "data_bits(Bool)" == "(int 1)"
/-!
`T(x)` of a handle type has the text of `T()` at the call. The check comes after the callee and
before the argument, so `T()` and `T(x)` stop at the same fuel, and an argument that fails never
runs.
-/
def asData : String :=
  "S010 1:1 `Reg[Bool]` is a handle type, not hardware data; use its data type `Bool`"
#guard said "" "Reg[Bool](true)" 6 == asData
#guard said "" "Reg[Bool]()" 6 == asData
#guard out "" "Reg[Bool](true)" 5 == "S015 1:1"
#guard out "" "Reg[Bool]()" 5 == "S015 1:1"
#guard said "" "Reg[Bool](1 / 0)" 6 == asData
#guard msg handles "Instance[D](1)" ==
  "`Instance[D]` is a handle type, not hardware data; an instance has no data type, so read " ++
    "its outputs as `u.q`"

/-!
`Mem[T, N]` has the word and the depth checks of a `mem` statement (section 6.2). The word has
at least one bit and at most 65536 bits. The depth is a static integer of 1 to 16777216, and a
large integer prints by its bit length.
-/
#guard msg "" "Mem[Int, 4]" ==
  "a memory word is a nonempty hardware data type, not `Int`; use a type with at least one " ++
    "bit, for example `UInt[8]`"
#guard msg "" "Mem[Unit, 1]" ==
  "a memory word is a nonempty hardware data type, not `Unit`; use a type with at least one " ++
    "bit, for example `UInt[8]`"
#guard out "" "Mem[UInt[65536], 1]" == "(type (mem (uint 65536) 1))"
#guard out "" "Mem[[UInt[65536]; 2], 1]" == "S012 1:1"
#guard msg "" "Mem[[UInt[65536]; 2], 1]" ==
  "a memory word has at most 65536 bits, not 131072; split the word over more than one memory"
#guard out "" "Mem[UInt[8], 1]" == "(type (mem (uint 8) 1))"
#guard out "" "Mem[UInt[8], 0]" == "S012 1:1"
#guard msg "" "Mem[UInt[8], 0]" ==
  "a memory depth is 1 to 16777216, not 0; use a depth in this range"
#guard out "" "Mem[UInt[8], 16777216]" == "(type (mem (uint 8) 16777216))"
#guard out "" "Mem[UInt[8], 16777217]" == "S012 1:1"
#guard msg "" "Mem[UInt[8], 1 << 300]" ==
  "a memory depth is 1 to 16777216, not an integer of 301 bits; use a depth in this range"
#guard msg "" "Mem[UInt[8], true]" ==
  "a memory depth is a static integer, not a value of `Bool`; write an integer, for example `16`"
#guard msg "" "Mem[UInt[8], UInt[8](4)]" ==
  "a memory depth is a static integer, not a value of `UInt[8]`; write an integer, for " ++
    "example `16`"
#guard msg "" "Mem[UInt[8], []]" ==
  "a memory depth is a static integer, not `[]`; write an integer, for example `16`"

/-!
`Instance[M, args]` gives its arguments the typed uses of an `instance` statement, one level
deeper, then checks its depth and charges its size. It makes no instantiation. `M` in a
parameter type of `M` nests one level at each use, so it ends with `S015` at a use.
-/
#guard out handles "Instance[C, 8, true]" == "(type (instance root C ((int 8) (bool true))))"
#guard out handles "Instance[D]" == "(type (instance root D ()))"
#guard exact handles "Instance[C, 8, true]" 13
#guard exact handles "Instance[D]" 3
#guard out handles "Instance[C, 8, true]" (depth := 2) ==
  "(type (instance root C ((int 8) (bool true))))"
#guard out handles "Instance[C, 8, true]" (depth := 1) == "S015 1:1"
#guard out handles "Instance[C, 8, 1]" == "S010 1:1"
#guard out handles "Instance[C, -1, true]" == "S012 1:1"
#guard out handles "Instance[C, 8, UInt[1](1) == 1]" ==
  "(type (instance root C ((int 8) (bool true))))"
#guard out handles "Instance[C, 8, true] == Instance[C, 8, true]" == "(bool true)"
#guard out "module R(comptime t: Instance[R, 1]) {\n}\n" "Instance[R, 1]" == "S015 1:22"

/-!
A pair with a handle type in a join charges the sum of the two sizes, then needs one type
(section 5.4). `Reg[Bool]` has the size 2, so the join of two `List[Reg[Bool]]` charges 1 and
then 4. Each `list(Reg[Bool])` costs 5 more than `list(Bool)`. An array of a type with the handle
flag is not static (section 5.1), so `len` reads it, and `len` adds 2. A list of handles is not
static either, so `==` reads it in a `data` context: `S010` after the charge of its size 1
(section 9.2).
-/
#guard exact "" "[list(Bool), list(Bool)]" 15
#guard exact "" "len([list(Reg[Bool]), list(Reg[Bool])])" 31
#guard out "" "[list(Reg[Bool]), list(Reg[Bool])]" == "S011 1:1"
#guard out "" "[list(Reg[Bool]), list(Reg[Bool])]" 28 == "S015 1:1"
#guard msg "" "list(Reg[Bool]) == list(Reg[Bool])" ==
  "a `data` context does not read the list of handles `List[Reg[Bool]]`; read each element, " ++
    "for example `read(hs[0])`"
#guard out "" "list(Reg[Bool]) == list(Reg[Bool])" 12 == "S010 1:1"
#guard out "" "list(Reg[Bool]) == list(Reg[Bool])" 11 == "S015 1:1"
#guard out "" "[list(Reg[Bool]), list(Wire[Bool])]" == "S010 1:1"
#guard msg "" "[list(Reg[Bool]), list(Mem[Bool, 2])]" ==
  "`Reg[Bool]` and `Mem[Bool, 2]` have no common type; a handle type joins only with the same " ++
    "handle type, so give both sides one type"
#guard msg "" "[list(Reg[Bool]), list(Reg[UInt[1]])]" ==
  "`Reg[Bool]` and `Reg[UInt[1]]` have no common type; a handle type joins only with the same " ++
    "handle type, so give both sides one type"
#guard msg "" "[list(Reg[Bool]), list(Bool)]" ==
  "`Reg[Bool]` and `Bool` have no common type; a handle type joins only with the same handle " ++
    "type, so give both sides one type"
#guard exact handles "len([list(Instance[C, 8, true]), list(Instance[C, 8, true])])" 51
#guard msg handles "[list(Instance[C, 8, true]), list(Instance[C, 9, true])]" ==
  "`Instance[C, 8, true]` and `Instance[C, 9, true]` have no common type; a handle type joins " ++
    "only with the same handle type, so give both sides one type"

/-!
A typed `let` at a handle type needs a handle of exactly this type (section 5.4). A static value
is `S010` at the `let`, and the compare has no charge. A fresh value is not a copy, so one unit
less stops at its literal. A name is a copy, so one unit less stops at the copy of the `let`.
-/
def handleText (v : String) : String :=
  s!"expected `Reg[Bool]`, but the value is {v}; a handle type takes only a handle of exactly " ++
    "this type, so give such a handle or change the type; a `let` with no type keeps a " ++
    "handle, and `read` gives the data of a register or a wire"
#guard said "fn f() -> Int { let a: Reg[Bool] = true; return 0; }" "f()" 12 ==
  s!"S010 1:17 {handleText "a value of `Bool`"}"
#guard out "fn f() -> Int { let a: Reg[Bool] = true; return 0; }" "f()" 11 == "S015 1:36"
#guard said "fn f() -> Int { let a: Reg[Bool] = []; return 0; }" "f()" 12 ==
  s!"S010 1:17 {handleText "`[]`"}"
#guard out "fn f() -> Int { let a: Reg[Bool] = []; return 0; }" "f()" 11 == "S015 1:36"
#guard said "fn f() -> Int { let x = true; let a: Reg[Bool] = x; return 0; }" "f()" 15 ==
  s!"S010 1:31 {handleText "a value of `Bool`"}"
#guard out "fn f() -> Int { let x = true; let a: Reg[Bool] = x; return 0; }" "f()" 14 ==
  "S015 1:31"

/-!
Each other typed use at a handle type has the same check after the copy (section 5.4). A
`return` has it at the statement. An argument, a `mut` actual, and a `push` element have it at
the call. A `mut` actual gets no typed use, but its text is the same (section 5.6).
-/
#guard said "fn f() -> Reg[Bool] { return true; }" "f()" 12 ==
  s!"S010 1:23 {handleText "a value of `Bool`"}"
#guard out "fn f() -> Reg[Bool] { return true; }" "f()" 11 == "S015 1:23"
#guard said "fn g(x: Reg[Bool]) -> Int { return 0; }" "g(true)" 10 ==
  s!"S010 1:1 {handleText "a value of `Bool`"}"
#guard out "fn g(x: Reg[Bool]) -> Int { return 0; }" "g(true)" 9 == "S015 1:1"
def mutHandle : String :=
  "fn h(mut x: Reg[Bool]) -> Int { return 0; }\nfn f() -> Int { let mut a = true; return h(a); }"
#guard said mutHandle "f()" 16 == s!"S010 2:42 {handleText "a value of `Bool`"}"
#guard out mutHandle "f()" 15 == "S015 2:42"
def pushHandle : String :=
  "fn f() -> Int { let mut xs = list(Reg[Bool]); xs.push(true); return 0; }"
#guard said pushHandle "f()" 20 == s!"S010 1:47 {handleText "a value of `Bool`"}"
#guard out pushHandle "f()" 19 == "S015 1:55"

/-!
A field of a handle type is `raw` (section 9.2), so a value there gets the typed use at a handle
type, at the call. An empty array of a type with the handle flag is not static (section 5.1), so
`len` reads it, and a static position rejects it.
-/
#guard said "struct S { a: Reg[Bool] }" "S(true)" 19 ==
  s!"S010 1:1 {handleText "a value of `Bool`"}"
#guard out "struct S { a: Reg[Bool] }" "S(true)" 18 == "S015 1:1"
#guard out "fn f() -> [Reg[Bool]; 0] { return []; }" "len(f())" == "(int 0)"
#guard out "fn f() -> [Reg[Bool]; 0] { return []; }" "f()" 22 == "S011 1:1"
#guard out "fn f() -> [Reg[Bool]; 0] { return []; }" "f()" 21 == "S015 1:28"
/-! A static value converted to a type with the handle flag is a node too, also in a tuple. -/
def emptyRegs : String := "fn f() -> [Reg[Bool]; 0] { let e: [Bool; 0] = []; return e; }"
#guard exact emptyRegs "len(f())" 38
#guard out emptyRegs "f()" == "S011 1:1"
#guard out "fn f() -> ([Reg[Bool]; 0], Int) { let e: [Bool; 0] = []; return (e, 1); }" "f().0" ==
  "S011 1:1"
#guard out "fn f() -> [Bool; 0] { return []; }" "f()" == "(array bool ())"

/-!
A static position takes no handle, so a handle type there is `S011` after the copy (section 5.1).
The text names the position. A `comptime` parameter and an argument of a `comptime fn` have it at
the call. A constant has it at its item, and a module or a struct argument at the start of the use.
-/
def staticText (s : String) (t : String := "Reg[Bool]") : String :=
  s!"{s} takes only static values, so its type cannot be `{t}`, a type that holds a handle " ++
    "type; use a data type, for example `UInt[8]`"
#guard said "fn g(comptime x: Reg[Bool]) -> Int { return 0; }" "g(true)" 10 ==
  s!"S011 1:1 {staticText "a comptime parameter"}"
#guard out "fn g(comptime x: Reg[Bool]) -> Int { return 0; }" "g(true)" 9 == "S015 1:1"
#guard said "comptime fn g(x: Reg[Bool]) -> Int { return 0; }" "g(true)" 10 ==
  s!"S011 1:1 {staticText "an argument of a comptime fn"}"
#guard out "comptime fn g(x: Reg[Bool]) -> Int { return 0; }" "g(true)" 9 == "S015 1:1"
#guard said "const K: Reg[Bool] = true;" "K" 8 == s!"S011 1:1 {staticText "a const"}"
#guard out "const K: Reg[Bool] = true;" "K" 7 == "S015 1:22"
#guard said "module C(comptime t: Reg[Bool]) {\n}" "Instance[C, true]" 9 ==
  s!"S011 1:1 {staticText "a module argument"}"
#guard out "module C(comptime t: Reg[Bool]) {\n}" "Instance[C, true]" 8 == "S015 1:22"
#guard msg "struct P(comptime t: Reg[Bool]) { a: Bool }" "P[true]" ==
  staticText "a comptime parameter"

/-!
The flag decides "Static handle type". Thus a container type that holds a handle type is
`S011` too (section 6.2). A function type does not take the flag, so a constant can hold a
function of a handle parameter. The value comes before its typed use. A value of a type with
the flag is `S011` with the text "Handles at a static position", which names its type.
The check walks no value, so it adds no charge, and one unit less stops at the copy before it.
-/
def arr2 : String := "fn g(comptime x: [Reg[Bool]; 2]) -> Int { return 0; }"
#guard said arr2 "g([true, true])" 28 ==
  s!"S011 1:1 {staticText "a comptime parameter" "[Reg[Bool]; 2]"}"
#guard out arr2 "g([true, true])" 27 == "S015 1:1"
#guard out "const K: List[Reg[Bool]] = list(Bool);" "K" 16 == "S011 1:1"
#guard out "const K: List[Reg[Bool]] = list(Bool);" "K" 15 == "S015 1:28"
#guard msg "const K: List[Reg[Bool]] = list(Bool);" "K" ==
  staticText "a const" "List[Reg[Bool]]"
#guard out "fn f(r: Reg[Bool]) -> Int { return 0; }\nconst G: fn (Reg[Bool]) -> Int = f;" "G" ==
  "(function root f)"
def noRegs : String := "fn f() -> [Reg[Bool]; 0] { return []; }\n"
def handlesText (s : String) : String :=
  s!"{s} takes only static values, but a value of `[Reg[Bool]; 0]` can hold handles; pass the " ++
    "data through a port, or use the handles in the module that declares them"
#guard msg (noRegs ++ "fn g(comptime x: Int) -> Int { return 0; }") "g(f())" ==
  handlesText "a comptime parameter"
#guard out (noRegs ++ "fn g(comptime x: Int) -> Int { return 0; }") "g(f())" 26 == "S011 1:1"
#guard out (noRegs ++ "fn g(comptime x: Int) -> Int { return 0; }") "g(f())" 25 == "S015 1:1"
#guard msg (noRegs ++ "comptime fn g(x: Int) -> Int { return 0; }") "g(f())" ==
  handlesText "an argument of a comptime fn"
#guard msg (noRegs ++ "const K: Int = f();") "K" == handlesText "a const"
#guard out (noRegs ++ "const K: Int = f();") "K" 24 == "S011 2:1"
#guard out (noRegs ++ "const K: Int = f();") "K" 23 == "S015 1:28"
#guard msg (noRegs ++ "struct P(comptime t: Int) { a: Bool }") "P[f()]" ==
  handlesText "a comptime parameter"
#guard msg (noRegs ++ "module C(comptime t: Int) {\n}") "Instance[C, f()]" ==
  handlesText "a module argument"

/-!
`read` takes a register or a wire (section 5.4). A value that is not a handle is `S010` at the
call. It comes after the node, the name, the argument, and its copy, so one unit less stops at
the copy.
The receiver form binds the receiver. A user function `read` and a local `read` shadow the
prelude function, and their uses get no rule of `read`.
-/
def readText (a : String) : String :=
  s!"S010 1:1 `read` takes a register or a wire, not {a}; use the value directly, without `read`"
#guard said "" "read(1)" 5 == readText "a value of `Int`"
#guard out "" "read(1)" 4 == "S015 1:1"
#guard said "" "read([])" 5 == readText "`[]`"
#guard out "" "read([])" 4 == "S015 1:1"
#guard said "" "(1).read()" 5 == readText "a value of `Int`"
#guard out "" "(1).read()" 4 == "S015 1:1"
#guard said "" "read(1, 2)" 100 ==
  "S007 1:1 `read` takes 1 argument(s), but it has 2; write `read(h)` with one register or wire"
#guard out "fn read(x: Int) -> Int { return x + 1; }" "read(1)" == "(int 2)"
#guard out "fn read(x: Int) -> Int { return x + 1; }" "(1).read()" == "(int 2)"
#guard out "fn f() -> Int { let read = 3; return read; }" "f()" == "(int 3)"
#guard out "fn f(read: Int) -> Int { return read; }" "f(4)" == "(int 4)"

/-!
`@field` (section 9.3). After its base and its key, it is the ordinary selection. A `String`
selects a field of a record, and a `Nat` an element of an array, a list, or a tuple. The key can
be any static expression, also a call.
-/
def fieldDefs : String :=
  "struct P { a: UInt[8], b: Bool }\nenum E: UInt[2] { X = 0, Y = 1 }\n" ++
  "const R: P = P(3, true);\nconst A: [Nat; 3] = [5, 6, 7];\n" ++
  "const T: (Nat, Bool) = (1, false);\n" ++
  "const S: String = \"s\";\nfn one() -> Nat { return 1; }\n"
def fieldFnOf (b : String) : String := fieldDefs ++ "fn f() -> Nat {\n" ++ b ++ "  return 0;\n}\n"
#guard out "const C: (Nat,) = (1,);" "1 + @field(C, 0)" == "(int 2)"
#guard out fieldDefs "@field(R, \"a\")" == "(uint 8 3)"
#guard out fieldDefs "@field(R, \"b\")" == "(bool true)"
#guard out fieldDefs "@field(A, 2)" == "(int 7)"
#guard out fieldDefs "@field(T, 1)" == "(bool false)"
#guard out fieldDefs "@field(A, one())" == "(int 6)"
#guard out fieldDefs "@field(R, \"a\" + \"\")" == "(uint 8 3)"
#guard out "fn f() -> Nat { let mut l = list(Nat); push(l, 9); return @field(l, 0); }" "f()" ==
  "(int 9)"
#guard out "fn f() -> Type { let t = (1,); return @TypeOf(@field(t, 0)); }" "f()" == "(type int)"
#guard out (fieldDefs ++ "fn f() -> Type {\n  let p = P(1, false);\n" ++
    "  return @TypeOf(@field(p, \"b\"));\n}\n") "f()" == "(type bool)"
#guard out "fn f() -> Type { let t: (Nat,) = (1,); return @TypeOf(@field(t, 0)); }" "f()" ==
  "(type nat)"

/-!
An `@field` selection of a place is a place (section 9.3): an assignment target and the base of
a longer place.
-/
#guard out (fieldDefs ++ "fn f() -> P { let mut p = P(1, false); @field(p, \"a\") = 7; return p; }")
    "f()" == "(record (struct root P ()) ((uint 8 7) (bool false)))"
#guard out "fn f() -> [Nat; 2] { let mut x = [1, 2]; @field(x, 1) = 5; return x; }" "f()" ==
  "(array nat ((int 1) (int 5)))"
#guard out (fieldDefs ++ "fn f() -> UInt[8] {\n  let mut xs = [P(1, false), P(2, true)];\n" ++
    "  @field(xs, 1).a = 9;\n  return @field(@field(xs, 1), \"a\");\n}\n") "f()" == "(uint 8 9)"

/-!
The checks of `@field` (section 6.2, **`@field` order**). Another base is "Base of `@field`" at
the base. A key of another kind is "Key of `@field`", also a static `UInt` for an array. A
negative `Nat` key is `S012`, and a key out of range is `S013` with the texts of an index. A
`String` key on an enum is "Field of an enum". A record without the field is "No field", and its
key has the limit of a string. Each error of the key is at the key.
-/
#guard out fieldDefs "@field(S, 0)" == "S010 1:8"
#guard msg fieldDefs "@field(S, 0)" == "`@field` selects in a record, an array, a list, a " ++
  "tuple, or an instance, not a value of `String`; select from such a value"
#guard out fieldDefs "@field(A, \"a\")" == "S010 1:11"
#guard msg fieldDefs "@field(A, \"a\")" ==
  "`@field` on a value of `[Nat; 3]` takes `Nat`, not a value of `String`; give a static `Nat`"
#guard out fieldDefs "@field(A, UInt[4](1))" == "S010 1:11"
#guard out fieldDefs "@field(R, 0)" == "S010 1:11"
#guard out fieldDefs "@field(A, -1)" == "S012 1:11"
#guard out fieldDefs "@field(A, 3)" == "S013 1:11"
#guard msg fieldDefs "@field(A, 3)" == "the index 3 is out of range for 3 element(s)"
#guard out fieldDefs "@field(E::X, \"a\")" == "S010 1:14"
#guard msg fieldDefs "@field(E::X, \"a\")" == "`E` is an enum and has no field `a`; read a " ++
  "payload with `match`, or the bits with `reinterpret(UInt[2], e)`"
#guard msg fieldDefs "@field(E::X, 0)" ==
  "`@field` on a value of `E` takes `String`, not a value of `Int`; give a static `String`"
#guard out fieldDefs "@field(R, \"zz\")" == "S010 1:11"
#guard msg fieldDefs "@field(R, \"zz\")" ==
  "`P` has no field `zz`; select a field that `P` declares"
#guard msg fieldDefs ("@field(R, \"" ++ String.ofList (List.replicate 70 'z') ++ "\")") ==
  s!"`P` has no field `{String.ofList (List.replicate 64 'z')}... (70 characters)`; select a " ++
    "field that `P` declares"
-- A field selection `x.f` on a record has the same text.
#guard msg fieldDefs "R.zz" == "`P` has no field `zz`; select a field that `P` declares"

/-!
The charges (section 5.4): the node 1, then the base and the key. A `String` key charges its size
again for the look-up, before the look-up reads it. The selection refers to the part, so it
charges no size. Thus `@field(p, "a")` costs 5 more than `p.a`: the key node 1, its size 2, and
the look-up 2. A `Nat` key costs as an index.
-/
#guard cost (fieldFnOf "  let p = P(1, false);\n  let y = p.a;\n") "f()" == 46
#guard exact (fieldFnOf "  let p = P(1, false);\n  let y = @field(p, \"a\");\n") "f()" (46 + 5)
#guard cost (fieldFnOf "  let t = (1, 2);\n  let y = t[1];\n") "f()" == 23
#guard exact (fieldFnOf "  let t = (1, 2);\n  let y = @field(t, 1);\n") "f()" 23

/-!
`@TypeOf` (sections 5.4 and 9.3). A root that names no binding evaluates the whole operand as an
ordinary expression. A type gives `Type`, and a function its function type.
-/
#guard out "" "@TypeOf(UInt[8])" == "(type type)"
#guard out "fn f(x: Nat) -> Nat { return x; }" "@TypeOf(f)" == "(type (fn (nat) nat))"

/-!
A `const` item is a root with its annotation as the declared type (section 9.3). It resolves with
no charge beyond its first use, and a tuple constant builds no type. `C` costs 51: its name node
1 and its first use 50. `@TypeOf(C)` costs its node 1 and the first use, and `@TypeOf(C.1)` one
more for its step.
-/
#guard out "const C: Nat = 1;" "@TypeOf(C)" == "(type nat)"
def constTuple : String := "const C: (Nat, (Int,)) = (1, (2,));"
#guard cost constTuple "C" == 51
#guard exact constTuple "@TypeOf(C)" (1 + 50)
#guard out constTuple "@TypeOf(C)" == "(type (tuple (nat (tuple (int)))))"
#guard exact constTuple "@TypeOf(C.1)" (1 + 50 + 1)
#guard out constTuple "@TypeOf(C.0)" == "(type nat)"
#guard out (constTuple ++ "\nconst D: Type = @TypeOf(C.1);") "D" == "(type (tuple (int)))"
#guard out "" "@TypeOf(len)" == "S010 1:9"

/-!
A root with a declared type gives that type, and each step its part: a parameter `comptime n:
Nat` gives `Nat`, not `Int`. A local without a type gives the type of its value.
-/
def typeOfFn (b : String) : String := "fn f() -> Nat {\n" ++ b ++ "  return 0;\n}\n"
#guard out "comptime fn f(comptime n: Nat) -> Type { return @TypeOf(n); }" "f(3)" == "(type nat)"
#guard out "fn f(n: Nat) -> Type { let m = n; return @TypeOf(m); }" "f(3)" == "(type int)"
#guard out "fn f() -> Type { let t: (Nat,) = (1,); return @TypeOf(t); }" "f()" ==
  "(type (tuple (nat)))"
#guard out "fn f() -> Type { let t: (Nat,) = (1,); return @TypeOf(t.0); }" "f()" == "(type nat)"

/-!
The charges (section 5.4): the node 1 and each step 1, the root nothing. A declared type and a
part of a container type refer to their type, so they charge nothing more. The statement `let y`
charges 1 more.
-/
#guard cost (typeOfFn "  let t: (Nat,) = (1,);\n") "f()" == 30
#guard exact (typeOfFn "  let t: (Nat,) = (1,);\n  let y = @TypeOf(t);\n") "f()" 32
#guard exact (typeOfFn "  let t: (Nat,) = (1,);\n  let y = @TypeOf(t.0);\n") "f()" 33
#guard cost (typeOfFn "  let t = [(1, 2)];\n") "f()" == 22
-- The index `0` charges its node and its size.
#guard exact (typeOfFn "  let t = [(1, 2)];\n  let y = @TypeOf(t[0]);\n") "f()" 27

/-!
A static tuple without a declared type builds its type. Each tuple node of the selected part
charges 1, then the size of the type term charges. `(Int,)` has the size 2, and
`((Int, Int), Int)` 5.
-/
#guard cost (typeOfFn "  let t = (1,);\n") "f()" == 14
#guard exact (typeOfFn "  let t = (1,);\n  let y = @TypeOf(t);\n") "f()" (14 + 2 + 1 + 2)
#guard exact (typeOfFn "  let t = (1,);\n  let y = @TypeOf(t.0);\n") "f()" (14 + 3)
#guard cost (typeOfFn "  let t = ((1, 2), 3);\n") "f()" == 25
#guard exact (typeOfFn "  let t = ((1, 2), 3);\n  let y = @TypeOf(t);\n") "f()" (25 + 2 + 2 + 5)
#guard exact (typeOfFn "  let t = ((1, 2), 3);\n  let y = @TypeOf(t.0);\n") "f()" (25 + 3 + 1 + 3)
#guard out "fn f() -> Type { let t = ((1, 2), 3); return @TypeOf(t); }" "f()" ==
  "(type (tuple ((tuple (int int)) int)))"
-- Each of the three tuple nodes charges 1 before the walk visits its element. `(((Int,),),)` has
-- the size 4.
#guard exact (typeOfFn "  let t = (((1,),),);\n  let y = @TypeOf(t);\n") "f()"
  (cost (typeOfFn "  let t = (((1,),),);\n") "f()" + 2 + 3 + 4)


/-!
The steps check as the steps of a place: the range of an index (`S013`) at the index, and the
kind of a base (`S010`). A list in a value checks the index against its own length.
-/
#guard out "fn f() -> Type { let t = [1, 2]; return @TypeOf(t[5]); }" "f()" == "S013 1:51"
#guard out "fn f() -> Type { let mut t = list(Nat); push(t, 4); return @TypeOf(t[0]); }" "f()" ==
  "(type nat)"
#guard out "fn f() -> Type { let mut t = list(Nat); push(t, 4); return @TypeOf(t[1]); }" "f()" ==
  "S013 1:70"
#guard out "fn f() -> Type { let t = 1; return @TypeOf(t.a); }" "f()" == "S010 1:44"

/-!
A key of a query operand evaluates under the guard `query` (section 9.4). A mutation of an
earlier binding there is `S016`, and so is a graph effect. Their texts name the builtin.
-/
#guard msg ("fn f() -> Nat { let mut t = [1, 2]; let y = @TypeOf(t[g(t)]); return 0; }\n" ++
    "fn g(mut x: [Int; 2]) -> Nat { return 0; }") "f()" ==
  "a key of `@TypeOf` cannot change `t`; change `t` before `@TypeOf`, keep the result in a " ++
    "`let`, and use that name in the key"
#guard msg "fn f() -> Nat { let t = [1, 2]; let y = @TypeOf(t[diagnostic(\"a\", 0)]); return 0; }"
    "f()" ==
  "a key of `@TypeOf` has no graph effect such as `diagnostic`; call `diagnostic` before " ++
    "`@TypeOf`, keep the result in a `let`, and use that name in the key"

/-!
`@typeInfo(T)` (section 9.3). Each of the 19 kind tags sets the fields of its kind. Each other
field keeps its default: no fields, `Unit`, 0, 0, and no variants. `tiOut` is the serialization
of the `TypeInfo` record, `fiOut` of a `FieldInfo`, and `viOut` of a `VariantInfo`.
-/
def tiOut (k : String) (fs : List String := []) (e : String := "unit") (l w : Nat := 0)
    (vs : List String := []) : String :=
  s!"(record (struct std TypeInfo ()) ((string \"{k}\") (list (struct std FieldInfo ()) " ++
    s!"({" ".intercalate fs})) (type {e}) (int {l}) (int {w}) " ++
    s!"(list (struct std VariantInfo ()) ({" ".intercalate vs}))))"
def fiOut (x t : String) : String :=
  s!"(record (struct std FieldInfo ()) ((string \"{x}\") (type {t})))"
def viOut (x : String) (tag : Nat) (ps : List String) : String :=
  s!"(record (struct std VariantInfo ()) ((string \"{x}\") (int {tag}) (list type " ++
    s!"({" ".intercalate (ps.map (s!"(type {·})"))}))))"
def tiSrc : String :=
  "module C() {}\ntype T2 = (Bool, UInt[4]);\ntype U = ();\n" ++
  "struct P { a: UInt[8], b: (Bool, UInt[4]) }\n" ++
  "enum E: UInt[2] { A(UInt[3], Bool, Bool) = 0, B = 2 }\nenum F: UInt[1] { X = 0, Y = 1 }\n"

-- The scalars: `Bool`, `UInt[W]`, and `SInt[W]` set `width`. The others keep each default.
#guard out tiSrc "@typeInfo(Bool)" == tiOut "bool" (w := 1)
#guard out tiSrc "@typeInfo(UInt[8])" == tiOut "uint" (w := 8)
#guard out tiSrc "@typeInfo(SInt[5])" == tiOut "sint" (w := 5)
#guard out tiSrc "@typeInfo(U)" == tiOut "unit"
#guard out tiSrc "@typeInfo(Int)" == tiOut "int"
#guard out tiSrc "@typeInfo(Nat)" == tiOut "nat"
#guard out tiSrc "@typeInfo(String)" == tiOut "string"
#guard out tiSrc "@typeInfo(Type)" == tiOut "type"
#guard out tiSrc "@typeInfo(fn (mut Nat) -> Bool)" == tiOut "function"
#guard out tiSrc "@typeInfo(Instance[C])" == tiOut "instance"
-- An array sets `element` and `length`, and it has the `width` 0 as hardware data too.
#guard out tiSrc "@typeInfo([Bool; 3])" == tiOut "array" (e := "bool") (l := 3)
-- A tuple names its fields `0`, `1`, and so on. A record has its declared names.
#guard out tiSrc "@typeInfo(T2)" ==
  tiOut "tuple" [fiOut "0" "bool", fiOut "1" "(uint 4)"] (l := 2)
#guard out tiSrc "@typeInfo(P)" ==
  tiOut "record" [fiOut "a" "(uint 8)", fiOut "b" "(tuple (bool (uint 4)))"] (l := 2)
-- A struct with parameters gives the field types of its specialization. A prelude struct is a
-- `record` too.
#guard out tiSrc "@typeInfo(ReadResponse[UInt[8]])" ==
  tiOut "record" [fiOut "data" "(uint 8)", fiOut "valid" "bool"] (l := 2)
-- `List[T]` and the handle types set `element`. A list has no length, and `Mem` has its depth.
#guard out tiSrc "@typeInfo(List[Nat])" == tiOut "list" (e := "nat")
#guard out tiSrc "@typeInfo(Reg[P])" == tiOut "reg" (e := "(struct root P ())")
#guard out tiSrc "@typeInfo(Wire[Bool])" == tiOut "wire" (e := "bool")
#guard out tiSrc "@typeInfo(Input[Bool])" == tiOut "input" (e := "bool")
#guard out tiSrc "@typeInfo(Mem[UInt[8], 4])" == tiOut "mem" (e := "(uint 8)") (l := 4)
-- An enum sets its tag type, its `data_bits`, and a `VariantInfo` for each variant in order,
-- with and without payloads.
#guard out tiSrc "@typeInfo(E)" == tiOut "enum" (e := "(uint 2)") (w := 7)
  (vs := [viOut "A" 0 ["(uint 3)", "bool", "bool"], viOut "B" 2 []])
#guard out tiSrc "@typeInfo(F)" ==
  tiOut "enum" (e := "(uint 1)") (w := 1) (vs := [viOut "X" 0 [], viOut "Y" 1 []])

/-!
A value that is not a `Type` is `S010` "`@typeInfo` of a value" at the argument. The text tells
the user to bind it and use `@TypeOf`. A tuple or an array with only type leaves gets the fix to
name its type, also when it nests. A tuple with another leaf keeps the fix of a value.
-/
#guard out "" "@typeInfo(3)" == "S010 1:11"
#guard msg "" "@typeInfo(3)" == "`@typeInfo` takes a type, not a value of `Int`; bind the " ++
  "value with `let x = ...;` and use `@typeInfo(@TypeOf(x))`"
#guard out "" "@typeInfo((Bool, UInt[8]))" == "S010 1:11"
#guard msg "" "@typeInfo((Bool, UInt[8]))" == "`@typeInfo` takes a type, not a value of " ++
  "`(Type, Type)`; name the tuple type with `type T = (A, B);` and use `@typeInfo(T)`"
#guard msg "" "@typeInfo((Bool, 3))" == "`@typeInfo` takes a type, not a value of " ++
  "`(Type, Int)`; bind the value with `let x = ...;` and use `@typeInfo(@TypeOf(x))`"
#guard msg "" "@typeInfo(((Bool, Bool), UInt[8]))" == "`@typeInfo` takes a type, not a " ++
  "value of `((Type, Type), Type)`; name the tuple type with `type T = (A, B);` and use " ++
  "`@typeInfo(T)`"
#guard msg "" "@typeInfo(((Bool, 3), UInt[8]))" == "`@typeInfo` takes a type, not a value " ++
  "of `((Type, Int), Type)`; bind the value with `let x = ...;` and use `@typeInfo(@TypeOf(x))`"
#guard msg "" "@typeInfo([Bool, Bool])" == "`@typeInfo` takes a type, not a value of " ++
  "`[Type; 2]`; name the array type with `type T = [A; N];` and use `@typeInfo(T)`"
#guard msg "" "@typeInfo([(Bool, Bool), (Bool, Bool)])" == "`@typeInfo` takes a type, not a " ++
  "value of `[(Type, Type); 2]`; name the array type with `type T = [A; N];` and use " ++
  "`@typeInfo(T)`"

/-!
The argument has the guard kind `arg`: a mutation of an earlier binding and a graph effect are
`S016` with their own texts. A `diagnostic` keeps its own name, also in a callee. A key of a
query operand in the argument keeps the kind `query`.
-/
def tiFns : String :=
  "fn mu(mut x: Nat) -> Type { x = 1; return Bool; }\n" ++
  "fn g() -> Type { diagnostic(\"a\", 0); return Bool; }\n"
#guard msg (tiFns ++ "fn f() -> Nat { let mut n: Nat = 0; let t = @typeInfo(mu(n)); return 0; }")
    "f()" ==
  "an argument of `@typeInfo` cannot change `n`; change `n` before `@typeInfo`, keep the " ++
    "result in a `let`, and use that name in the argument"
#guard msg (tiFns ++ "fn f() -> Nat { let t = @typeInfo(g()); return 0; }") "f()" ==
  "an argument of `@typeInfo` has no graph effect such as `diagnostic`; call `diagnostic` " ++
    "before `@typeInfo`, keep the result in a `let`, and use that name in the argument"
#guard msg ("fn f() -> Nat { let t = [1, 2]; " ++
    "let y = @typeInfo(@TypeOf(t[diagnostic(\"a\", 0)])); return 0; }") "f()" ==
  "a key of `@TypeOf` has no graph effect such as `diagnostic`; call `diagnostic` before " ++
    "`@TypeOf`, keep the result in a `let`, and use that name in the key"

/-!
The charges (section 6.2, **`@typeInfo` order**). The node charges 1, then the argument, and
then the first use of `TypeInfo` (82 units here). Then 1 for each field and variant charges, and
then 1 for each payload type. The depth check comes next. Last, the size of the result charges:
11 for `Bool`, 25 for `P`, and 26 for `E`.
-/
#guard exact tiSrc "@typeInfo(Bool)" (1 + cost tiSrc "Bool" + 82 + 11)
#guard exact tiSrc "@typeInfo(P)" (1 + cost tiSrc "P" + 82 + 2 + 25)
#guard exact tiSrc "@typeInfo(E)" (1 + cost tiSrc "E" + 82 + 2 + 3 + 26)
-- `@typeInfo(E)` costs 170 units: the fields and variants at 139 to 141, the payload types at
-- 141 to 144, the depth check, and the size at 144 to 170. Each charge fails on its own, in this
-- order.
#guard msg tiSrc "@typeInfo(E)" 140 5 == "the fuel cannot pay 2 unit(s); 1 remain; raise --fuel"
#guard msg tiSrc "@typeInfo(E)" 143 5 == "the fuel cannot pay 3 unit(s); 2 remain; raise --fuel"
#guard msg tiSrc "@typeInfo(E)" 144 5 ==
  "the depth 6 goes above the nesting depth 5; raise --depth to at least 6"
#guard msg tiSrc "@typeInfo(E)" 169 == "the fuel cannot pay 26 unit(s); 25 remain; raise --fuel"
-- The depth of the result above the nesting depth is `S015` at the `@`.
#guard out tiSrc "@typeInfo(Bool)" (depth := 5) == "S015 1:1"
#guard (out tiSrc "@typeInfo(Bool)" (depth := 6)).startsWith "(record"

/-!
The first use of `TypeInfo` can run inside the specialization of another struct. A struct in
progress as the argument is `S019` at the argument, before the use of `TypeInfo`.
-/
#guard out "struct S { a: [Bool; @typeInfo(Bool).width] }\n" "@typeInfo(S).fields" ==
  s!"(list (struct std FieldInfo ()) ({fiOut "a" "(array bool 1)"}))"
#guard out "struct S { a: [Bool; @typeInfo(S).length] }\n" "S()" == "S019 1:32"
#guard msg "struct S { a: [Bool; @typeInfo(S).length] }\n" "S()" ==
  "the specialization S is in progress"

/-!
`@Struct` and a builtin in a type position evaluate in pass 5. A value that is not a list of
`FieldInfo` is `S010` at the argument.
-/
#guard out "const X: Nat = 1;" "@Struct(X)" == "S010 1:9"
#guard out "const X: Nat = 1;" "[@TypeOf(X); 2]" == "(type (array nat 2))"
#guard out "const T: (Bool, @TypeOf(X)) = (true, 1);\nconst X: Nat = 1;" "T" ==
  "(tuple ((bool true) (int 1)))"

/-!
`@Struct(fs)` (section 9.3). `[]` takes the type `[FieldInfo; 0]` and gives the record type
without fields. A builtin in an array type evaluates as a type.
-/
#guard out "" "@Struct([])" == "(type (gstruct ()))"
#guard out "" "[@TypeOf(Bool); 2]" == "(type (array type 2))"

/-!
A generated record type has the uses of a record type: the constructor, a field, `@field`,
`@TypeOf` of a field, `T()`, and `data_bits`. Its constructor takes 0 or 2 arguments, and the
arity is `S007` in pass 5.
-/
def gsSrc : String :=
  "type G = @Struct([FieldInfo(\"a\", UInt[8]), FieldInfo(\"b\", Bool)]);\n" ++
  "fn rd() -> UInt[8] { let x = G(3, true); return x.a; }\n" ++
  "fn ty() -> Type { let x = G(3, true); return @TypeOf(x.a); }\n" ++
  "struct P { a: UInt[8], b: Bool }\ntype T = (Bool, Bool);\n" ++
  "struct H(comptime U: Type) { x: U }\nenum E: UInt[1] { A(G) = 0, B = 1 }\n" ++
  "const FS: [FieldInfo; 2] = [FieldInfo(\"a\", UInt[8]), FieldInfo(\"b\", Bool)];\n"
def gsTy : String := "(gstruct ((\"a\" (uint 8)) (\"b\" bool)))"
#guard out gsSrc "G" == s!"(type {gsTy})"
#guard out gsSrc "rd()" == "(uint 8 3)"
#guard out gsSrc "@field(G(3, true), \"b\")" == "(bool true)"
#guard out gsSrc "ty()" == "(type (uint 8))"
#guard out gsSrc "G(3, true)" == s!"(record {gsTy} ((uint 8 3) (bool true)))"
#guard out gsSrc "G()" == s!"(record {gsTy} ((uint 8 0) (bool false)))"
#guard out gsSrc "data_bits(G)" == "(int 9)"
#guard out gsSrc "G(3)" == "S007 1:1"
#guard msg gsSrc "G(3)" == "a struct constructor takes 0 or 2 argument(s), but it has 1; pass " ++
  "one value for each field, or none for the zero"

/-!
The identity is the entry of the field list (F38). Two equal lists give one type, and a declared
struct stays nominal. The fields of `@typeInfo` give the generated type back.
-/
#guard out gsSrc "@Struct(FS) == G" == "(bool true)"
#guard out gsSrc "@Struct(@typeInfo(P).fields) == P" == "(bool false)"
#guard out gsSrc "@Struct(@typeInfo(G).fields) == G" == "(bool true)"

/-! A generated record type is a struct argument and an enum payload type. -/
#guard out gsSrc "H[G](G(3, true)).x.a" == "(uint 8 3)"
#guard out gsSrc "E::A(G(5, false))" == "(enum (enum root E ()) 0 (uint 9 5))"

/-!
The name rule of each field name (`S022` at the `@`, `{kind}` = `field`). A tuple has the names
`0` and `1`, so its fields give no generated type. A second name gives its two indices from 0.
-/
#guard out gsSrc "@Struct(@typeInfo(T).fields)" == "S022 1:1"
#guard msg gsSrc "@Struct(@typeInfo(T).fields)" ==
  "`0` is not a valid field name; use an ASCII letter or `_`, then letters, digits, or `_`"
#guard msg "" "@Struct([FieldInfo(\"fn\", Bool)])" ==
  "`fn` is a keyword, so it cannot be a field name; choose another name"
#guard out "" "@Struct([FieldInfo(\"a\", Bool), FieldInfo(\"b\", Bool), FieldInfo(\"a\", Bool)])" ==
  "S022 1:1"
#guard msg "" "@Struct([FieldInfo(\"a\", Bool), FieldInfo(\"b\", Bool), FieldInfo(\"a\", Bool)])" ==
  "the field `a` occurs at the indices 0 and 2 of `@Struct`; give each field its own name"

/-!
The kind check is at the argument. A user struct `FieldInfo` hides the prelude one, also as the
element type of a list.
-/
#guard out "" "@Struct(1)" == "S010 1:9"
#guard msg "" "@Struct(1)" == "`@Struct` takes a `List[FieldInfo]` or a `[FieldInfo; N]`, not a " ++
  "value of `Int`; build each field with the prelude `FieldInfo(name, ty)`"
def userFi : String := "struct FieldInfo { name: String, ty: Type }\n"
#guard out userFi "@Struct([FieldInfo(\"a\", Bool)])" == "S010 1:9"
#guard msg userFi "@Struct(list(FieldInfo))" == "`@Struct` takes the prelude `FieldInfo`, not " ++
  "a value of `List[crate::FieldInfo]`; a user struct `FieldInfo` hides the prelude one, so " ++
  "rename it, take the fields from `@typeInfo(T).fields`, or write `std::prelude::FieldInfo`"

/-! The fix: `std::prelude::FieldInfo` names the prelude struct past the user struct. -/
#guard (out userFi "@Struct([std::prelude::FieldInfo(\"a\", Bool)])").startsWith "(type"
#guard out userFi "@Struct(list(std::prelude::FieldInfo))" ==
  out "" "@Struct(list(FieldInfo))"

/-! A generated type that names itself is `S019` at the use in progress. -/
#guard out "type R = @Struct([FieldInfo(\"a\", R)]);\n" "R" == "S019 1:34"
#guard out "const R: Type = @Struct([FieldInfo(\"a\", R)]);\n" "R" == "S019 1:41"

/-!
The charges (section 6.2, **`@Struct` order**). After the node and the argument, the copy of
`FS` charges 10. Each name charges 2, the type term 8, and the sums 12. `@Struct([])` is the
first use of `FieldInfo` here: 15 units, after the node, the `[]`, and its copy. Its errors are at
the `@`, also the depth of `[FieldInfo; 0]`.
-/
#guard exact gsSrc "@Struct(FS)" (1 + cost gsSrc "FS" + 10 + 2 + 2 + 8 + 12)
#guard exact "" "@Struct([])" (1 + 2 + 1 + 15 + 1 + 4)
#guard cost "" "FieldInfo" == 1 + 15
#guard out "" "@Struct([])" (depth := 2) == "S015 1:1"
#guard out "" "  @Struct([])" (depth := 1) == "S015 1:3"
#guard (out "" "@Struct([])" (depth := 3)).startsWith "(type"
-- A hit in the table charges as a miss: the second call of `b` makes a new entry, and the
-- second call of `a` finds the entry of the first. Both lists have the same sizes.
def flSrc : String := "fn fl(x: String) -> [FieldInfo; 1] { return [FieldInfo(x, Bool)]; }\n"
#guard cost flSrc "@Struct(fl(\"a\")) == @Struct(fl(\"a\"))" ==
  cost flSrc "@Struct(fl(\"a\")) == @Struct(fl(\"b\"))"
#guard out flSrc "@Struct(fl(\"a\")) == @Struct(fl(\"a\"))" == "(bool true)"
#guard out flSrc "@Struct(fl(\"a\")) == @Struct(fl(\"b\"))" == "(bool false)"
-- A name charges its characters, not its bytes: `é` and `$` stop at one fuel.
#guard out "" "@Struct([FieldInfo(\"é\", Bool)])" 42 == "S022 1:1"
#guard msg "" "@Struct([FieldInfo(\"é\", Bool)])" 41 ==
  "the fuel cannot pay 2 unit(s); 1 remain; raise --fuel"
#guard out "" "@Struct([FieldInfo(\"$\", Bool)])" 42 == "S022 1:1"
#guard out "" "@Struct([FieldInfo(\"$\", Bool)])" 41 == "S015 1:1"

/-!
The copy of the argument charges before its kind check. `[1, 2]` costs 8, and its copy costs 3.
Thus `@Struct([1, 2])` is "Argument of `@Struct`" at 12 units. At 11 units, the copy stops at
the `@`.
-/
#guard cost "" "[1, 2]" == 8
#guard out "" "@Struct([1, 2])" 12 == "S010 1:9"
#guard out "" "@Struct([1, 2])" 11 == "S015 1:1"

/-! A bare record of a user struct `FieldInfo` is "User `FieldInfo` in `@Struct`" too. -/
#guard out userFi "@Struct(FieldInfo(\"a\", Bool))" == "S010 1:9"
#guard msg userFi "@Struct(FieldInfo(\"a\", Bool))" ==
  "`@Struct` takes the prelude `FieldInfo`, not a value of `crate::FieldInfo`; a user struct " ++
    "`FieldInfo` hides the prelude one, so rename it, take the fields from " ++
    "`@typeInfo(T).fields`, or write `std::prelude::FieldInfo`"

/-!
A builtin in a type position costs 1 more than its expression form: the type node charges 1,
then the builtin runs as an expression. Here `Bool` costs 1 as a type and as an expression.
-/
def tyPos : String := "struct S { f: Bool }\n" ++
  "fn g() -> Bool { let x = S(true); let y: @TypeOf(x.f) = x.f; return y; }\n" ++
  "fn h() -> Bool { let x = S(true); let y: Bool = x.f; return y; }\n" ++
  "fn k() -> Type { let x = S(true); return @TypeOf(x.f); }\n" ++
  "fn k2() -> Type { let x = S(true); return Bool; }\n"
#guard exact tyPos "g()" 32
#guard cost tyPos "g()" == cost tyPos "h()" + (cost tyPos "k()" - cost tyPos "k2()") + 1

/-!
The bit index `x[i]` and the bit range `x[hi:lo]` of a static `UInt` (ADR 0049, F82). The result
is a new value: a `Bool` and a `UInt[hi - lo + 1]`. Its size charges after check 4.
-/
def bits (e : String) : String := said "" e 100000000
#guard bits "UInt[8](5)[0]" == "(bool true)"
#guard bits "UInt[8](5)[1]" == "(bool false)"
#guard bits "UInt[8](165)[7:4]" == "(uint 4 10)"
#guard bits "UInt[8](165)[3:3]" == "(uint 1 0)"
#guard bits "UInt[8](165)[7:0]" == "(uint 8 165)"
#guard cost "" "UInt[8](5)" == 12
#guard exact "" "UInt[8](5)[0]" 16
#guard exact "" "UInt[8](165)[7:4]" 18
/-! Check 4: an index or a bound outside, then the order of a range, at the bound that fails. -/
#guard bits "UInt[8](5)[8]" ==
  "S013 1:12 the bit 8 is out of range for UInt[8]; use a bit from 7 down to 0"
#guard bits "UInt[8](5)[-1]" ==
  "S013 1:12 the bit -1 is out of range for UInt[8]; use a bit from 7 down to 0"
#guard bits "UInt[8](5)[8:0]" ==
  "S013 1:12 the bit range [8:0] is out of range for UInt[8]; use bounds from 7 down to 0"
#guard bits "UInt[8](5)[3:-1]" ==
  "S013 1:14 the bit range [3:-1] is out of range for UInt[8]; use bounds from 7 down to 0"
#guard bits "UInt[8](5)[1:3]" ==
  "S013 1:12 the bit range [1:3] has its high bound below its low bound; write [3:1]"
#guard bits "UInt[8](5)[1:2]" == "S013 1:12 the bit range [1:2] has no bits; a range has at " ++
  "least one bit, so guard the case with `comptime if`"
/-! Check 2: the operand by its kind, at the node. -/
#guard bits "SInt[8](5)[0]" ==
  "S010 1:1 an index of SInt[8] needs a UInt; write `reinterpret(UInt[8], x)[i]`"
#guard bits "true[0]" ==
  "S010 1:1 an index of Bool needs a UInt; write `reinterpret(UInt[1], x)[i]`"
#guard bits "SInt[8](5)[3:0]" == "S010 1:1 a bit range `[hi:lo]` needs a UInt, not SInt[8]; " ++
  "write `reinterpret(UInt[8], x)[hi:lo]`"
#guard bits "true[0:0]" == "S010 1:1 a bit range `[hi:lo]` needs a UInt, not Bool; " ++
  "write `reinterpret(UInt[1], x)[hi:lo]`"
#guard bits "[1, 2][1:0]" == "S010 1:1 a bit range `[hi:lo]` needs a UInt, not [Int; 2]; " ++
  "select each element with a static index"
#guard bits "(1, 2)[1:0]" == "S010 1:1 a bit range `[hi:lo]` needs a UInt, not (Int, Int); " ++
  "select each element with a static index"
#guard bits "5[1:0]" == "S010 1:1 a bit range `[hi:lo]` needs a UInt, not Int; give the value " ++
  "a width first, for example `n.u(8)[3:0]`"
#guard bits "\"ab\"[1:0]" == "S010 1:1 a bit range `[hi:lo]` needs a UInt, not a string; give " ++
  "the value a width first, for example `n.u(8)[3:0]`"
#guard bits "UInt[7:0]" ==
  "S010 1:1 a type takes its arguments as `[a, b]`, not as a bit range `[hi:lo]`"
#guard bits "Bool[0:0]" ==
  "S010 1:1 a type takes its arguments as `[a, b]`, not as a bit range `[hi:lo]`"
#guard bits "5[0]" ==
  "S010 1:1 an index needs an array, a list, a tuple, or a UInt, not Int; remove the index"
/-! Check 3 after check 2: a bound is a static `Int` or `UInt`, `hi` first. -/
#guard bits "UInt[8](5)[SInt[2](1)]" == "S010 1:12 an index is a static integer, not SInt[2]"
#guard bits "UInt[8](5)[SInt[2](1):0]" == "S010 1:12 an index is a static integer, not SInt[2]"
#guard bits "UInt[8](5)[1:SInt[2](1)]" == "S010 1:14 an index is a static integer, not SInt[2]"
#guard bits "SInt[8](5)[SInt[2](1):0]" == "S010 1:1 a bit range `[hi:lo]` needs a UInt, not " ++
  "SInt[8]; write `reinterpret(UInt[8], x)[hi:lo]`"

/-!
The concatenation `a ## b` of two static operands (ADR 0049, F86): a new `UInt[A + B]` with `a`
high. A `Bool` gives 1 bit. Each other operand is `S010` at that operand, the left one first. A
width above 65536 is `S012` at the node.
-/
#guard bits "UInt[4](10) ## UInt[4](5)" == "(uint 8 165)"
#guard bits "true ## UInt[2](1)" == "(uint 3 5)"
#guard bits "true ## false" == "(uint 2 2)"
#guard bits "UInt[1](1) ## UInt[2](0) ## true" == "(uint 4 9)"
#guard bits "UInt[8](165)[7:4] ## UInt[8](165)[3:0]" == "(uint 8 165)"
#guard bits "(UInt[4](1) ## UInt[4](2)) == UInt[8](18)" == "(bool true)"
#guard bits "(UInt[4](1) ## UInt[4](2))[4]" == "(bool true)"
#guard bits "UInt[4](1) ## 0" == "S010 1:15 an operand of `##` needs a UInt or a Bool, not Int; " ++
  "give the value a width first, for example `n.u(8)`"
#guard bits "0 ## UInt[4](1)" == "S010 1:1 an operand of `##` needs a UInt or a Bool, not Int; " ++
  "give the value a width first, for example `n.u(8)`"
#guard bits "SInt[4](1) ## UInt[4](1)" == "S010 1:1 an operand of `##` needs a UInt or a Bool, " ++
  "not SInt[4]; write `reinterpret(UInt[4], x)`"
#guard bits "SInt[4](1) ## 0" == "S010 1:1 an operand of `##` needs a UInt or a Bool, " ++
  "not SInt[4]; write `reinterpret(UInt[4], x)`"
#guard bits "[UInt[4](1), UInt[4](2)] ## true" == "S010 1:1 an operand of `##` needs a UInt or " ++
  "a Bool, not [UInt[4]; 2]; write `reinterpret(UInt[8], x)`"
#guard bits "[1, 2] ## true" == "S010 1:1 an operand of `##` needs a UInt or a Bool, " ++
  "not [Int; 2]; give the value a width first, for example `n.u(8)`"
#guard bits "true ## \"ab\"" == "S010 1:9 an operand of `##` needs a UInt or a Bool, " ++
  "not a string; give the value a width first, for example `n.u(8)`"
#guard bits "[] ## true" == "S010 1:1 `[]` needs the type [T; 0] from its context"
#guard bits "UInt[65536](0) ## true" == "S012 1:1 the width 65537 is not 1 to 65536"
#guard bits "UInt[65535](0) ## true" == "(uint 65536 1)"
/-! The node and both operands charge, then the size of the result: one word here. -/
#guard cost "" "UInt[4](10)" == 12
#guard bits "() ## true" == "S010 1:1 an operand of `##` needs a UInt or a Bool, not Unit; " ++
  "give the value a width first, for example `n.u(8)`"
#guard exact "" "UInt[4](10) ## UInt[4](5)" 26

/-!
A select of integers (section 5.1, F84): a hardware `if` or `match` whose arms are static integers
that differ waits for its type. A typed use at `UInt[W]` or `SInt[W]` builds it, and its core
equals the core of the same `if` or `match` with typed arms. `selMod` is a module with the
hardware inputs `c`, `d`, `k`, and `x`, and the output `y: UInt[4]`.
-/
def selMod (body : String) (decls : String := "") : String :=
  "module M() {\n  input c: Bool;\n  input d: Bool;\n  input k: UInt[2];\n  input x: UInt[4];\n" ++
  "  output y: UInt[4];\n" ++ decls ++ body ++ "\n}\n"

/-! The core text of the top `M`, or the code, the position, and the text of the error. -/
def coreOf (src : String) (t : String := "M") : String :=
  match Cli.elabText {} src t with
  | .ok text => text
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col} {e.msg}"
  | _ => "other"

/-! The last core line of the top `M`, without its indent and its closing parentheses. -/
def lastCore (src : String) (t : String := "M") : String :=
  let l := (((coreOf src t).splitOn "\n").filter (· != "")).getLastD ""
  String.ofList ((l.toList.dropWhile (· == ' ')).reverse.dropWhile (· == ')')).reverse

/-! The core text of the top `M` holds the line `line`. -/
def coreHas (src line : String) (t : String := "M") : Bool :=
  ((coreOf src t).splitOn line).length > 1

/-! The text of the `S011` "Select of integers without a type" (section 6.2). -/
def noTypeText (kw : String) (x y : Nat) : String :=
  s!"the arms of a hardware `{kw}` are the integers {x} and {y}, and no use gives them a type; " ++
    "give the `let` a type, or give one arm a width, for example `1.u(8)`"

-- A `:=`, a typed `let`, a register, a `match`, and a nested select build at the typed use.
#guard lastCore (selMod "  y := if (c) { 3 } else { 5 };") ==
  "(assign y (mux c (const 4 3) (const 4 5"
#guard coreOf (selMod "  y := if (c) { 3 } else { 5 };") ==
  coreOf (selMod "  y := if (c) { UInt[4](3) } else { UInt[4](5) };")
#guard top (selMod "  y := if (c) { 3 } else { 5 };") "M" == "total 110\nM 82\n"
#guard top (selMod "  let v: UInt[4] = if (c) { 3 } else { 5 };\n  y := v;") "M" ==
  "total 123\nM 95\n"
#guard coreOf (selMod "  y := match (k) { 1 => 4, 2 => 6, _ => 0 };") ==
  coreOf (selMod "  y := match (k) { 1 => UInt[4](4), 2 => UInt[4](6), _ => UInt[4](0) };")
#guard top (selMod "  y := match (k) { 1 => 4, 2 => 6, _ => 0 };") "M" == "total 174\nM 146\n"
#guard coreOf (selMod "  y := if (c) { if (d) { 1 } else { 2 } } else { x };") ==
  coreOf (selMod "  y := if (c) { if (d) { UInt[4](1) } else { UInt[4](2) } } else { x };")
#guard lastCore (selMod "  y := if (c) { if (d) { 1 } else { 2 } } else { 0 };") ==
  "(assign y (mux c (mux d (const 4 1) (const 4 2)) (const 4 0"
def regSel : String :=
  "module R() {\n  input c: Bool;\n  output y: UInt[4];\n  reg r: UInt[4] = 0;\n" ++
  "  r := if (c) { 1 } else { 2 };\n  y := r;\n}\n"
#guard coreHas regSel "(next r (mux c (const 4 1) (const 4 2)))" "R"

-- An argument, a return, a field of a constructor, an element, and a tuple at a typed use.
#guard coreHas ("fn f(a: UInt[4]) -> UInt[4] { return a; }\n" ++
  selMod "  y := f(if (c) { 1 } else { 2 });")
  "(let f$0c$a (bits 4) (mux c (const 4 1) (const 4 2)))"
#guard coreHas ("fn g(c: Bool) -> UInt[4] { return if (c) { 1 } else { 2 }; }\n" ++
  selMod "  y := g(c);") "(let g$0c$0ret (bits 4) (mux g$0c$c (const 4 1) (const 4 2)))"
#guard coreHas ("struct P { a: UInt[4], b: UInt[4] }\n" ++
  selMod "  let p = P(1, if (c) { 1 } else { 2 });\n  y := p.b;")
  "(let p$b (bits 4) (mux c (const 4 1) (const 4 2)))"
#guard coreHas (selMod "  let b: [UInt[4]; 2] = [if (c) { 1 } else { 2 }, 3];\n  y := b[1];")
  "(let b$0e (bits 4) (mux c (const 4 1) (const 4 2)))"
#guard coreHas (selMod "  let t: (UInt[4], Bool) = (if (c) { 1 } else { 2 }, d);\n  y := t.0;")
  "(let t$0e (bits 4) (mux c (const 4 1) (const 4 2)))"

-- The operand rule: an element, an operand, and an arm next to a value of a finite type.
#guard coreHas (selMod "  let b = [x, if (c) { 1 } else { 2 }];\n  y := b[1];")
  "(let b$1e (bits 4) (mux c (const 4 1) (const 4 2)))"
#guard lastCore (selMod "  y := x +% (if (c) { 1 } else { 2 });") ==
  "(assign y (add x (mux c (const 4 1) (const 4 2"
#guard lastCore (selMod "  z := x == (if (c) { 1 } else { 2 });\n  y := x;" "  output z: Bool;\n")
  == "(assign z (icmp eq x (mux c (const 4 1) (const 4 2"
#guard coreHas (selMod "  y := match (k) { 0 => if (c) { 1 } else { 2 }, 1 => 3, _ => x };")
  "(and (replicate y$0t 4) (mux c (const 4 1) (const 4 2)))"

-- A short call: the other argument fixes `W`, in each order of the arguments.
def hSel : String :=
  "fn h(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] { return a +% b; }\n"
#guard coreHas (hSel ++ selMod "  y := h(x, if (c) { 1 } else { 2 });")
  "(let h$0c$b (bits 4) (mux c (const 4 1) (const 4 2)))"
#guard coreHas (hSel ++ selMod "  y := h(if (c) { 1 } else { 2 }, x);")
  "(let h$0c$a (bits 4) (mux c (const 4 1) (const 4 2)))"

-- Equal integer arms keep the static value. A part of a container keeps `S011` with the width fix.
#guard top (selMod "  let v = if (c) { 1 } else { 1 };\n  y := x;") "M" == "total 102\nM 74\n"
#guard coreOf (selMod "  let p = if (c) { (d, 1) } else { (d, 2) };\n  y := x;") ==
  "S011 7:11 the arms of a hardware `if` differ in a static part: 1 and 2; give each number a " ++
  "width, for example `1.u(8)`, or move the part out of the `if`"

-- Positions without a type: `S011` at the `if` or `match` keyword of the outermost select.
#guard coreOf (selMod "  let v = if (c) { 3 } else { 5 };\n  y := x;") ==
  s!"S011 7:11 {noTypeText "if" 3 5}"
#guard coreOf (selMod "  let v = match (k) { 1 => 4, 2 => 6, _ => 0 };\n  y := x;") ==
  s!"S011 7:11 {noTypeText "match" 4 6}"
#guard coreOf (selMod "  let v: Int = if (c) { 1 } else { 4 };\n  y := x;") ==
  s!"S011 7:16 {noTypeText "if" 1 4}"
#guard coreOf (selMod "  let b = [if (c) { 1 } else { 2 }, 3];\n  y := x;") ==
  s!"S011 7:12 {noTypeText "if" 1 2}"
#guard coreOf (selMod "  y := (if (c) { 1 } else { 2 }) +% 3;") ==
  s!"S011 7:9 {noTypeText "if" 1 2}"
#guard coreOf (selMod "  y := ~(if (c) { 1 } else { 2 });") == s!"S011 7:10 {noTypeText "if" 1 2}"
#guard coreOf (selMod "  y := x << (if (c) { 1 } else { 2 });") ==
  s!"S011 7:14 {noTypeText "if" 1 2}"
-- The concatenation `##` of ADR 0049 gives its operands no type.
#guard coreOf (selMod "  y := x ## (if (c) { 1 } else { 2 });") ==
  s!"S011 7:14 {noTypeText "if" 1 2}"
#guard coreOf (selMod "  y := if (if (c) { 0 } else { 1 }) { x } else { x };") ==
  s!"S011 7:12 {noTypeText "if" 0 1}"
#guard coreOf (selMod "  if (c) { 1 } else { 2 };\n  y := x;") == s!"S011 7:3 {noTypeText "if" 1 2}"
#guard coreOf (selMod "  let t = (if (c) { 1 } else { 2 }, []);\n  y := x;") ==
  s!"S011 7:12 {noTypeText "if" 1 2}"
#guard coreOf (selMod "  let t = ([], if (c) { 1 } else { 2 });\n  y := x;") ==
  "S010 7:12 `[]` needs the type [T; 0] from its context"

-- An arm that does not fit is `S012` at the arm. Another type is `S010` as for a static integer.
#guard coreOf (selMod "  let v: UInt[2] = if (c) { 1 } else { 4 };\n  y := x;") ==
  "S012 7:40 4 does not fit UInt[2]; use a value in the range of UInt[2]"
#guard coreOf (selMod "  y := match (k) { 0 => 1, 1 => 16, _ => 2 };") ==
  "S012 7:33 16 does not fit UInt[4]; use a value in the range of UInt[4]"
#guard coreOf (selMod "  let v: Bool = if (c) { 1 } else { 4 };\n  y := x;") ==
  "S010 7:3 expected Bool, but the value is Int"
#guard coreOf (selMod "  let v = if (c) { if (d) { 1 } else { 2 } } else { true };\n  y := x;") ==
  "S010 7:11 the arms of an `if` have one type, not Int and Bool"
#guard coreOf (selMod "  let b = [true, if (c) { 1 } else { 2 }];\n  y := x;") ==
  "S010 7:11 the elements of an array have no common type"

-- A select in a literal that waits builds in source order, before the type checks of the later
-- elements: the arm `4` is `S012`, not the `S010` of `true`.
def fitFirst : String := "  let t: (UInt[2], UInt[2]) = (if (c) { 1 } else { 4 }, true);"
#guard coreOf (selMod (fitFirst ++ "\n  y := x;")) ==
  "S012 7:52 4 does not fit UInt[2]; use a value in the range of UInt[2]"


/-!
The width calls `u` and `s` of the prelude (section 5.6, F84). `x.u(W)` is the static value
`UInt[W](x)`, and `x.s(W)` is `SInt[W](x)`. The plain call and the path form are the same call.
-/
#guard out "" "0x13.u(7)" == "(uint 7 19)"
#guard out "" "0b101.u(3)" == "(uint 3 5)"
#guard out "" "0.u(32)" == "(uint 32 0)"
#guard out "" "(-5).s(8)" == "(sint 8 -5)"
#guard out "" "u(5, 8)" == "(uint 8 5)"
#guard out "" "5.std::prelude::u(8)" == "(uint 8 5)"
#guard out "" "255.u(8)" == "(uint 8 255)"
#guard out "" "(-1).s(1)" == "(sint 1 -1)"
#guard out "" "0.s(1)" == "(sint 1 0)"
#guard out "" "127.s(8)" == "(sint 8 127)"
#guard out "" "(-128).s(8)" == "(sint 8 -128)"
#guard out "" "1.u(65536)" == "(uint 65536 1)"
-- A minus before a call of `u` applies after the call: `-(1.u(8))` wraps, as `-UInt[8](1)` does.
#guard out "" "-(1.u(8))" == "(uint 8 255)"
#guard out "const X: Int = 1;" "-X.u(8)" == "(uint 8 255)"

-- The charges: the node, the name, the arguments, their copies, and the conversion.
#guard exact "" "5.u(8)" 10
#guard exact "" "u(5, 8)" 10
#guard exact "" "(-5).s(8)" 12
#guard exact "" "1.u(65536)" 1033

-- The fit check is at the call, with the text of `UInt[W](v)`.
#guard msg "" "0xFF.u(4)" == "255 does not fit UInt[4]; use a value in the range of UInt[4]"
#guard out "" "0xFF.u(4)" == "S012 1:1"
#guard msg "" "256.u(8)" == "256 does not fit UInt[8]; use a value in the range of UInt[8]"
#guard msg "" "(-1).u(8)" == "-1 does not fit UInt[8]; use a value in the range of UInt[8]"
#guard msg "" "128.s(8)" == "128 does not fit SInt[8]; use a value in the range of SInt[8]"
#guard msg "" "(-129).s(8)" == "-129 does not fit SInt[8]; use a value in the range of SInt[8]"
#guard msg "" "1.s(1)" == "1 does not fit SInt[1]; use a value in the range of SInt[1]"
#guard msg "" "(1 << 300).u(8)" == "an integer of 301 bits does not fit UInt[8]; " ++
  "use a value in the range of UInt[8]"
#guard exact "" "0xFF.u(4)" 0 == false
#guard cost "" "0xFF.u(4)" == 0

-- `W` comes first: a static `Nat`, then a width of 1 to 65536.
#guard msg "" "1.u(0)" == "the width 0 is not 1 to 65536"
#guard msg "" "1.u(65537)" == "the width 65537 is not 1 to 65536"
#guard msg "" "1.u(true)" == "expected Nat, but the value is Bool"
#guard msg "" "1.u(-2)" == "-2 is not a Nat; use an integer that is 0 or more"
#guard msg "" "true.u(0)" == "the width 0 is not 1 to 65536"

-- The receiver is a static integer. A literal that waits gives its own error.
#guard msg "" "true.u(8)" == "`u` gives a width only to a static integer, not to a value of " ++
  "`Bool`; change the width of a finite value with `resize`"
#guard msg "" "\"a\".s(8)" == "`s` gives a width only to a static integer, not to a value of " ++
  "`String`; change the width of a finite value with `resize`"
#guard msg "" "UInt[4](3).u(8)" == "`u` gives a width only to a static integer, not to a " ++
  "value of `UInt[4]`; change the width of a finite value with `resize`"
#guard msg "" "(1, 2).u(8)" == "`u` gives a width only to a static integer, not to a value of " ++
  "`(Int, Int)`; change the width of a finite value with `resize`"
#guard out "" "true.u(8)" == "S010 1:1"
#guard msg "" "[].u(8)" == "`[]` needs the type [T; 0] from its context"
#guard msg "" "5.u(8, 1)" == "`u` takes 2 argument(s), but it has 3"

-- In a module: the core text equals the text of the typed form, and the call makes no node.
#guard coreOf (selMod "  y := 3.u(4);") == coreOf (selMod "  y := UInt[4](3);")
#guard coreHas (selMod "  z := x ## 0.u(2);\n  y := x;" "  output z: UInt[6];\n")
  "(assign z (concat x (const 2 0)))"
#guard top (selMod "  y := 3.u(4);") "M" == "total 100\nM 72\n"
#guard coreOf (selMod "  y := if (c) { 1.u(4) } else { 2.u(4) };") ==
  coreOf (selMod "  y := if (c) { 1 } else { 2 };")
#guard coreOf (selMod "  y := x.u(4);") == "S010 7:8 `u` gives a width only to a static " ++
  "integer, not to a value of `UInt[4]`; change the width of a finite value with `resize`"
#guard coreOf (selMod "  y := (if (c) { 1 } else { 2 }).u(4);") ==
  s!"S011 7:9 {noTypeText "if" 1 2}"
#guard coreOf (selMod "  let w = x;\n  y := 1.u(w);") == "S011 8:8 a static position needs a " ++
  "static value, not a value of `UInt[4]`; compute the value from static values, for example " ++
  "from constants and `comptime` parameters"
#guard coreOf (selMod "  y := 1.u(8);") == "S010 7:3 expected UInt[4], but the value is UInt[8]"
#guard coreOf ("fn z(comptime N: Nat) -> UInt[N] { return 0.u(N); }\n" ++
  selMod "  y := z(4);") == coreOf (selMod "  y := 0;")


/-!
A record literal (F85) gives the value and the charge of the positional constructor with the same
values. The checks of the entries run in written order.
-/
def rec2 : String := "struct P { a: UInt[8], b: Bool }"
#guard out rec2 "P { b: true, a: 3 }" == out rec2 "P(3, true)"
#guard out rec2 "P { a: 3, b: true }" == out rec2 "P(3, true)"
#guard cost rec2 "P { a: 3, b: true }" == cost rec2 "P(3, true)"
#guard out rec2 "P { a: 3, a: 4, b: true }" == "S007 1:11"
#guard msg rec2 "P { a: 3, a: 4, b: true }" ==
  "the field `a` has a value here and at 1:5; give each field one value"
#guard out rec2 "P { a: 3 }" == "S007 1:1"
#guard msg rec2 "P { a: 3 }" == "the record literal of `P` has no value for `b`; give it a " ++
  "value, or take the rest from a value with `..v`"
#guard out rec2 "P { c: 3, a: 1 }" == "S010 1:5"
#guard msg rec2 "P { c: 3, a: 1 }" == "`P` has no field `c`; select a field that `P` declares"
#guard out rec2 "P { a: 300, c: 1 }" == "S012 1:1"
#guard out rec2 "UInt[8] { a: 3 }" == "S010 1:1"
#guard msg rec2 "UInt[8] { a: 3 }" ==
  "`UInt[8]` is not a struct type; a record literal needs a struct before `{`"
#guard out "struct E {}" "E {}" == out "struct E {}" "E()"
#guard out "struct Q(comptime W: Nat) { a: UInt[W] }" "Q[4] { a: 3 }" ==
  out "struct Q(comptime W: Nat) { a: UInt[W] }" "Q[4](3)"
-- A head that is no value keeps the text of its name, and a long head has the limit of a string.
#guard msg "fn g(comptime T: Type, x: T) -> T { return x; }" "g { a: 1 }" ==
  "`g` is generic; a generic function is not a value"
#guard msg "" "read { a: 1 }" == "`read` is a builtin; a builtin is not a value"
def longHead : String := "".pushn 'A' 80
def longText : String := "".pushn 'A' 64
#guard msg s!"const {longHead}: Nat = 1;" s!"{longHead} \{ a: 1 }" ==
  s!"`{longText}... (80 characters)` is not a struct type; a record literal needs a " ++
    "struct before `{`"

/-!
The update form `..b` (F85): each field without an entry takes the field of the base. The base
evaluates after the entries, also when each field has an entry. Its typed use at the type of the
literal comes after the checks of the entries.
-/
def base2 : String := rec2 ++ "\nstruct Q { a: UInt[8], b: Bool }\nconst B: P = P(7, true);"
#guard out base2 "P { a: 3, ..B }" == out base2 "P(3, true)"
#guard out base2 "P { ..B }" == out base2 "P(7, true)"
#guard out base2 "P { b: false, ..P() }" == out base2 "P(0, false)"
#guard out base2 "P { ..P { a: 1, ..B } }" == out base2 "P(1, true)"
#guard out base2 "P { ..if (B.b) { B } else { P() } }" == out base2 "P(7, true)"
#guard out base2 "P { a: 3, b: false, ..B }" == out base2 "P(3, false)"
#guard msg base2 "P { a: 3, b: false, ..Q(1, true) }" == "expected P, but the value is Q"
#guard out base2 "P { a: 3, ..Q(1, true) }" == "S010 1:1"
#guard msg base2 "P { a: 3, ..5 }" == "expected P, but the value is Int"
#guard msg base2 "P { a: 3, ..[] }" == "expected P, but the value is `[]`"
#guard msg base2 "P { ..B.a }" == "expected P, but the value is UInt[8]"
#guard out base2 "P { c: 1, ..5 }" == "S010 1:5"
#guard out base2 "P { a: 1, a: 2, ..B }" == "S007 1:11"
#guard out base2 "P { a: 300, ..5 }" == "S012 1:1"
#guard out "struct E {}" "E { ..E() }" == out "struct E {}" "E()"

/-!
An array comprehension (F90) is the array literal of the values of its passes, in pass order. No
pass gives `[]`, also for a reversed range. A fault of the bounds has the text of a `comptime for`
statement. A fault of the join or of the typed use has the text of an array literal.
-/
#guard out "" "[comptime for i in 0..3 { i * i }]" == out "" "[0, 1, 4]"
#guard out "" "[comptime for i in -2..1 { i }]" == out "" "[-2, -1, 0]"
#guard out "" "[comptime for i in 0..2 { [comptime for j in 0..3 { i * 3 + j }] }]" ==
  out "" "[[0, 1, 2], [3, 4, 5]]"
#guard out "" "[comptime for i in 0..2 { if (i == 0) { 1.u(4) } else { 2 } }]" ==
  out "" "[1.u(4), 2]"
#guard out "" "[comptime for i in 0..2 { i }][1]" == "(int 1)"
#guard out "" "[comptime for i in 0..2 { if (i == 0) { 2 } else { 1.u(4) } }]" ==
  out "" "[2, 1.u(4)]"
#guard out "" "[comptime for i in 0..0 { i }]" == "S010 1:1"
#guard msg "" "[comptime for i in 0..0 { i }]" == msg "" "[]"
#guard msg "" "[comptime for i in 3..1 { i }]" == msg "" "[]"
#guard out "" "[comptime for i in 0..2 { if (i == 0) { true } else { 3 } }]" == "S010 1:1"
#guard msg "" "[comptime for i in 0..2 { if (i == 0) { true } else { 3 } }]" ==
  msg "" "[true, 3]"
#guard out "" "[comptime for i in 0..true { i }]" == "S010 1:1"
#guard msg "" "[comptime for i in 0..true { i }]" ==
  msg "fn f() -> Int { comptime for i in 0..true { } return 0; }" "f()"
def comprFn (n : Nat) (e : String) : String := s!"fn f() -> [UInt[8]; {n}] \{ return {e}; }"
#guard out (comprFn 2 "[comptime for i in 0..2 { i }]") "f()" == out (comprFn 2 "[0, 1]") "f()"
#guard out (comprFn 0 "[comptime for i in 0..0 { i }]") "f()" == out (comprFn 0 "[]") "f()"
#guard out (comprFn 0 "[comptime for i in 2..0 { i }]") "f()" == out (comprFn 0 "[]") "f()"
#guard out (comprFn 3 "[comptime for i in 0..2 { i }]") "f()" == "S010 1:26"
#guard msg (comprFn 3 "[comptime for i in 0..2 { i }]") "f()" == msg (comprFn 3 "[0, 1]") "f()"
-- The passes run in order, and the body of each pass runs once.
#guard out ("fn g(mut l: List[Int], x: Int) -> Int { push(l, x); return x; }\n" ++
  "fn f() -> List[Int] { let mut l = list(Int); " ++
  "let a = [comptime for i in 0..3 { g(l, 2 * i) }]; return l; }") "f()" ==
  "(list int ((int 0) (int 2) (int 4)))"
/-!
The charge: the node, the bounds, and the range as a `comptime for` charges them. Then each pass
charges the size of its loop value and 1 for its element, before its body. The join charges as the
literal of the same values.
-/
#guard exact "" "[comptime for i in 0..2 { 7 }]" 18
#guard exact "" "[comptime for i in 0..3 { 7 }]" 23
#guard cost "" "[comptime for i in 0..3 { 7 }]" == cost "" "[7, 7, 7]" + 6 + 3 * 2
#guard cost (comprFn 0 "[comptime for i in 0..0 { i }]") "f()" == cost (comprFn 0 "[]") "f()" + 6
-- The value of `lo` waits while `hi` evaluates, so the write-back of `inc` charges the held local.
def heldSrc : String :=
  "fn inc(mut n: Int) -> Int { n = n + 1; return n; }\nfn first() -> Int { let mut n = 2; " ++
    "let a = [comptime for i in n..inc(n) { i }]; return a[0] + n; }"
#guard out heldSrc "first()" == "(int 5)"
#guard exact heldSrc "first()" 45
-- A pass keeps the value of a `let mut` local at the end of the pass, also when a later pass
-- changes it through a `mut` argument, and the change of the held local charges its size.
def snapSrc : String :=
  "fn set_first(mut a: [Int; 2], k: Int) -> Int { a[0] = k; return k; }\n" ++
    "fn snapshots() -> Int { let mut a = [0, 0]; let s = [comptime for i in 0..3 { " ++
    "if (set_first(a, i + 1) == i + 1) { a } else { a } }]; " ++
    "return s[0][0] * 100 + s[1][0] * 10 + s[2][0]; }"
#guard out snapSrc "snapshots()" == "(int 123)"
#guard exact snapSrc "snapshots()" 226
-- The core IR is the core IR of the literal of the same values.
def comprMod (body : String) : String :=
  "struct R { f: UInt[4], g: Bool }\nfn keep(x: UInt[4]) -> UInt[4] {\n  reg r: UInt[4] = 0;\n" ++
  "  r := x;\n  return read(r);\n}\nmodule M() {\n  input xs: [R; 3];\n" ++
  "  output ys: [UInt[4]; 3];\n  output zs: [Bool; 3];\n  output w: [[Bool; 2]; 3];\n" ++
  "  output e: [Bool; 0];\n" ++ body ++ "\n}\n"
#guard coreOf (comprMod ("  ys := [comptime for i in 0..3 { xs[i].f }];\n" ++
    "  zs := [comptime for i in 0..3 { xs[i].g && xs[2 - i].g }];\n" ++
    "  w := [comptime for i in 0..3 { [comptime for j in 0..2 { xs[i + j - j].g }] }];\n" ++
    "  e := [comptime for i in 0..0 { xs[i].g }];")) ==
  coreOf (comprMod ("  ys := [xs[0].f, xs[1].f, xs[2].f];\n" ++
    "  zs := [xs[0].g && xs[2].g, xs[1].g && xs[1].g, xs[2].g && xs[0].g];\n" ++
    "  w := [[xs[0].g, xs[0].g], [xs[1].g, xs[1].g], [xs[2].g, xs[2].g]];\n" ++
    "  e := [];"))
/-!
Each pass runs in the frame of its loop value, as a pass of a `comptime for` does. Thus a register
of a helper has the name that the loop form gives it, when the call sites before it are the same.
-/
def keepRest : String :=
  "  zs := [false, false, false];\n  w := [[false, false], [false, false], [false, false]];\n" ++
  "  e := [];"
def regLines (src : String) : List String :=
  ((coreOf src).splitOn "\n").filter fun l => (l.dropWhile (· == ' ')).startsWith "(reg "
#guard regLines (comprMod ("  ys := [comptime for i in 0..3 { keep(xs[i].f) }];\n" ++ keepRest)) ==
  regLines (comprMod ("  let mut a: [UInt[4]; 3] = [0, 0, 0];\n" ++
    "  comptime for i in 0..3 { a[i] = keep(xs[i].f); }\n  ys := a;\n" ++ keepRest))
#guard (regLines (comprMod ("  ys := [comptime for i in 0..3 { keep(xs[i].f) }];\n" ++
  keepRest))).length == 3

/-!
A hole of a reset value (ADR 0056, F92) gives each leaf of its part no reset. Each other leaf keeps
the reset constant of its part. `= (_)`, and holes that cover each leaf, give the register of `= _`.
`.._` stands for each field without an entry, and a base gives only the fields without an entry.
A comprehension gives the core IR of the literal of the same values, and a hole over a part with no
leaf has no effect.
-/
def holeReg (ty v : String) : String :=
  "struct E { l: Bool, a: UInt[2] }\nstruct I { u: UInt[2], v: Bool }\n" ++
    "struct O { i: I, w: UInt[3], j: I }\nstruct Q { a: UInt[4], b: UInt[4], c: UInt[4] }\n" ++
    s!"module M() \{\n  input x: {ty};\n  reg r: {ty} = {v};\n  r := x;\n}\n"
def resetLine (leaf : String) (w v : Nat) : String :=
  s!"    (reg r{leaf} (bits {w}) clock$0clk (reset sync clock$0rst (const {w} {v})))"
def freeLine (leaf : String) (w : Nat) : String := s!"    (reg r{leaf} (bits {w}) clock$0clk)"
#guard regLines (holeReg "E" "E { l: false, a: _ }") == [freeLine "$a" 2, resetLine "$l" 1 0]
#guard regLines (holeReg "E" "E { l: _, a: 1 }") == [resetLine "$a" 2 1, freeLine "$l" 1]
#guard regLines (holeReg "O" "O { i: I { u: 1, v: _ }, w: _, j: I() }") ==
  [resetLine "$i$u" 2 1, freeLine "$i$v" 1, resetLine "$j$u" 2 0, resetLine "$j$v" 1 0,
    freeLine "$w" 3]
#guard regLines (holeReg "[(Bool, UInt[2]); 2]" "[(_, 1), _]") ==
  [freeLine "$0e$0e" 1, resetLine "$0e$1e" 2 1, freeLine "$1e$0e" 1, freeLine "$1e$1e" 2]
#guard coreOf (holeReg "UInt[8]" "(_)") == coreOf (holeReg "UInt[8]" "_")
#guard coreOf (holeReg "E" "E { l: _, a: _ }") == coreOf (holeReg "E" "_")
#guard coreOf (holeReg "E" "E { l: false, .._ }") == coreOf (holeReg "E" "E { l: false, a: _ }")
#guard coreOf (holeReg "Q" "Q { a: 7, ..Q { a: _, b: _, c: 2 } }") ==
  coreOf (holeReg "Q" "Q { a: 7, b: _, c: 2 }")
#guard coreOf (holeReg "Q" "Q { b: _, ..Q { a: 1, b: 2, c: _ } }") ==
  coreOf (holeReg "Q" "Q { a: 1, b: _, c: _ }")
#guard coreOf (holeReg "[E; 2]" "[comptime for i in 0..2 { E { l: false, .._ } }]") ==
  coreOf (holeReg "[E; 2]" "[E { l: false, a: _ }, E { l: false, a: _ }]")
#guard coreOf (holeReg "[E; 0]" "[comptime for i in 0..0 { E { l: false, .._ } }]") ==
  coreOf (holeReg "[E; 0]" "[]")
#guard coreOf (holeReg "(UInt[2], ())" "(1, _)") == coreOf (holeReg "(UInt[2], ())" "(1, ())")
-- A part that the register type does not have is `S010` at the `_`.
def holeErr (col : String) : String := s!"S010 7:{col} {Silicon.Source.Eval.holePartText}"
#guard coreOf (holeReg "UInt[8]" "[_, 1]") == holeErr "21"
#guard coreOf (holeReg "E" "E { l: false, b: _ }") ==
  "S010 7:28 `E` has no field `b`; select a field that `E` declares"
#guard coreOf (holeReg "(Bool, UInt[2])" "(false, 1, _)") == holeErr "39"
-- `let _ = e;` evaluates `e`, so the register of a helper exists, and it makes no core `let`.
def discardMod (body : String) : String :=
  "fn keep(v: UInt[8]) -> UInt[8] {\n  reg h: UInt[8] = 0;\n  h := v;\n  return h;\n}\n" ++
    "module M() {\n  input d: UInt[8];\n  output q: UInt[8];\n" ++ body ++ "\n  q := d;\n}\n"
#guard (regLines (discardMod "  let _ = keep(d);")).map (·.splitOn "c$h (bits 8)" |>.length) == [2]
#guard ((coreOf (discardMod "  let _ = d;\n  let _: UInt[8] = d +% 1;")).splitOn "(let _").length
  == 1
#guard coreOf (discardMod "  let _: Bool = d;") == coreOf (discardMod "  let x: Bool = d;")

/-!
A layout record (ADR 0057) puts each field at its bit range, from the high bit down, and its
reserved bits are 0. The pack equals the concatenation `##` of its parts in declaration order, and
a literal pins each bit. The unpack reads each field at its range, so `unpack(pack(s)) = s`, and
`pack(unpack(w))` is `w` with each reserved bit at 0. `data_bits` is the width of the word.
-/
def lay : String := "struct S: UInt[8] { a[7:4]: UInt[4], _[3:1], b[0]: Bool }\n"
#guard out lay "reinterpret(UInt[8], S { a: 5, b: true })" == "(uint 8 81)"
#guard out lay "reinterpret(UInt[8], S { a: 5, b: true })" ==
  out "" "UInt[4](5) ## UInt[3](0) ## true"
#guard out lay "reinterpret(S, UInt[8](255))" == out lay "S { a: 15, b: true }"
#guard out lay "reinterpret(UInt[8], reinterpret(S, UInt[8](255)))" == "(uint 8 241)"
#guard out lay "reinterpret(S, reinterpret(UInt[8], S { a: 9, b: false }))" ==
  out lay "S { a: 9, b: false }"
#guard out lay "data_bits(S)" == "(int 8)"
#guard out lay "S()" == "(record (struct root S ()) ((uint 4 0) (bool false)))"
#guard exact lay "reinterpret(UInt[8], S { a: 5, b: true })" 63
#guard exact lay "data_bits(S)" 40
/-! A word of a CSR: an enum field, one-bit fields, and reserved ranges. -/
def csr : String := "enum Priv: UInt[2] { U = 0, S = 1, M = 3 }\n" ++
  "struct MS: UInt[16] { sd[15]: Bool, _[14:13], mpp[12:11]: Priv, _[10:8], mpie[7]: Bool, " ++
  "_[6:4], mie[3]: Bool, _[2:0] }\n"
#guard out csr "reinterpret(UInt[16], MS { sd: true, mpp: Priv::M, mpie: true, mie: true })" ==
  "(uint 16 39048)"
#guard out csr "reinterpret(UInt[16], MS { sd: true, mpp: Priv::M, mpie: true, mie: true })" ==
  out "" ("true ## UInt[2](0) ## UInt[2](3) ## UInt[3](0) ## true ## UInt[3](0) ## true ## " ++
    "UInt[3](0)")
#guard out csr "reinterpret(MS, UInt[16](65535))" ==
  out csr "MS { sd: true, mpp: Priv::M, mpie: true, mie: true }"
#guard out csr "reinterpret(UInt[16], reinterpret(MS, UInt[16](65535)))" == "(uint 16 39048)"
-- A code that no variant declares reads as the enum value of that tag, as `reinterpret(Priv, b)`.
#guard out csr "reinterpret(MS, UInt[16](4096))" ==
  out csr "MS { sd: false, mpp: reinterpret(Priv, UInt[2](2)), mpie: false, mie: false }"
/-! An `SInt` field keeps its sign, and a nested layout and an array keep their positions. -/
def sgn : String := "struct T: UInt[8] { s[7:4]: SInt[4], u[3:0]: UInt[4] }\n"
#guard out sgn "reinterpret(T, UInt[8](243))" == out sgn "T { s: -1, u: 3 }"
#guard out sgn "reinterpret(UInt[8], T { s: -2, u: 1 })" == "(uint 8 225)"
def nestL : String := "struct In: UInt[4] { x[3:2]: UInt[2], _[1], y[0]: Bool }\n" ++
  "struct Out: UInt[8] { hi[7:4]: In, lo[3:0]: UInt[4] }\n"
#guard out nestL "reinterpret(UInt[8], Out { hi: In { x: 2, y: true }, lo: 5 })" ==
  "(uint 8 149)"
#guard out nestL "reinterpret(Out, UInt[8](255))" ==
  out nestL "Out { hi: In { x: 3, y: true }, lo: 15 }"
#guard out "struct P: UInt[8] { cfg[7:0]: [UInt[4]; 2] }\n"
  "reinterpret(UInt[8], P { cfg: [1, 2] })" == "(uint 8 33)"
#guard out "struct F: UInt[8] { v[7:0]: UInt[8] }\n" "reinterpret(UInt[8], F { v: 42 })" ==
  "(uint 8 42)"
/-!
A plain container puts a layout value in its `W` bits, the first part low: a plain record, an
array, and an enum payload. A layout of only reserved bits has no leaf, and its bits are 0.
-/
#guard out (lay ++ "struct W { l: S, t: Bool }\n")
  "reinterpret(UInt[9], W { l: S { a: 5, b: true }, t: true })" == "(uint 9 337)"
#guard out lay "reinterpret(UInt[16], [S { a: 5, b: true }, S { a: 1, b: false }])" ==
  "(uint 16 4177)"
#guard out (lay ++ "enum E: UInt[1] { A(S) = 1 }\n")
  "reinterpret(UInt[9], E::A(S { a: 5, b: true }))" == "(uint 9 163)"
def zero : String := "struct Z: UInt[4] { _[3:0] }\nstruct ZW { z: Z, f: Bool }\n"
#guard out zero "data_bits(Z)" == "(int 4)"
#guard out zero "reinterpret(UInt[4], Z {})" == "(uint 4 0)"
#guard out zero "reinterpret(Z, UInt[4](15))" == out zero "Z {}"
#guard out zero "reinterpret(UInt[5], ZW { z: Z {}, f: true })" == "(uint 5 16)"
/-! A generic layout takes its word and its bounds from its parameters; `N = 0` has no bits. -/
def req : String :=
  "struct Req(comptime N: Nat): UInt[N + 1] { valid[N]: Bool, id[N - 1:0]: UInt[N] }\n"
#guard out req "reinterpret(UInt[4], Req[3] { valid: true, id: 5 })" == "(uint 4 13)"
#guard out req "data_bits(Req[0])" == "S013 1:63"
/-! The checks of a layout, in pass 5: each at the node that fails it, with its text. -/
def lerr (body : String) : String := out s!"struct S: {body}\n" "data_bits(S)"
def lmsg (body : String) : String := msg s!"struct S: {body}\n" "data_bits(S)"
#guard lerr "SInt[8] { a[7:0]: UInt[8] }" == "S010 1:11"
#guard lmsg "SInt[8] { a[7:0]: UInt[8] }" ==
  "the word type of `S` is `SInt[8]`; a layout record has a word type `UInt[W]`"
#guard lerr "UInt[8] { a[7:4]: UInt[3], _[3:0] }" == "S012 1:29"
#guard lmsg "UInt[8] { a[7:4]: UInt[3], _[3:0] }" ==
  "the field `a` has `3` bits, and its range [7:4] has `4` bits; give the field a type of `4` bits"
#guard lerr "UInt[3] { vs[2]: UInt[2], _[1:0] }" == "S012 1:28"
#guard lerr "UInt[8] { a[3:5]: UInt[3], _[3:0] }" == "S013 1:23"
#guard lmsg "UInt[8] { a[3:5]: UInt[3], _[3:0] }" == Silicon.Source.Eval.reversedText 3 5
#guard lerr "UInt[8] { a[3:4]: UInt[3], _[3:0] }" == "S013 1:23"
#guard lmsg "UInt[8] { a[3:4]: UInt[3], _[3:0] }" == Silicon.Source.Eval.emptyRangeText 3 4
#guard lerr "UInt[8] { a[8:5]: UInt[4], _[4:0] }" == "S013 1:23"
#guard lmsg "UInt[8] { a[8:5]: UInt[4], _[4:0] }" ==
  "the range [8:5] of `a` is outside the word `UInt[8]`"
#guard lerr "UInt[8] { a[7:0]: UInt[8], b[0:-1]: UInt[2] }" == "S013 1:42"
#guard lerr "UInt[8] { b[3:0]: UInt[4], a[7:4]: UInt[4] }" == "S021 1:23"
#guard lmsg "UInt[8] { b[3:0]: UInt[4], a[7:4]: UInt[4] }" ==
  "the range of `b` starts at the bit 3, not at the bit 7 below `UInt[8]`; write the fields " ++
    "from the high bit down"
#guard lerr "UInt[8] { a[7:4]: UInt[4], b[4:0]: UInt[5] }" == "S021 1:40"
#guard lmsg "UInt[8] { a[7:4]: UInt[4], _[2:0] }" ==
  "the range of `_` starts at the bit 2, not at the bit 3 below `a`; write the fields from the " ++
    "high bit down"
#guard lerr "UInt[8] { a[7:0]: UInt[8], b[0]: Bool }" == "S021 1:40"
#guard lerr "UInt[8] { a[7:4]: UInt[4] }" == "S021 1:11"
#guard lmsg "UInt[8] { a[7:4]: UInt[4] }" ==
  "the bit 3 of `S` has no field; name it in a field, or write `_[3]` for a reserved bit"
#guard lmsg "UInt[8] {}" ==
  "the bit 7 of `S` has no field; name it in a field, or write `_[7]` for a reserved bit"
#guard lerr "UInt[8] { a[7:0]: Int }" == "S010 1:29"
#guard lmsg "UInt[8] { a[7:0]: Int }" ==
  "a field of a layout record needs a hardware data type, not `Int`; give the field a type of " ++
    "`8` bits"
#guard lerr "UInt[8] { a[true:0]: UInt[8] }" == "S010 1:23"
#guard lerr "UInt[8] { a[7:0]: S }" == "S019 1:29"
#guard lerr "UInt[0] { }" == "S012 1:11"
/-!
The word type and each bound resolve in the scope of the struct: a `const`, a static expression,
a record literal, and an `if` are bounds. An undeclared name is `S003` at the name. A bound can
make no hardware: a helper that declares a register is `S016` under the structural guard.
-/
#guard out ("const K: Nat = 7;\n" ++
  "struct S: UInt[K + 1] { a[K:K - 3]: UInt[4], b[K - 4:0]: UInt[4] }\n")
  "reinterpret(UInt[8], S { a: 1, b: 2 })" == "(uint 8 18)"
#guard out "struct S: UInt[8] { a[2 * 4 - 1:0]: UInt[8] }\n" "reinterpret(UInt[8], S { a: 9 })" ==
  "(uint 8 9)"
#guard out ("struct P { n: Nat }\n" ++
  "struct S: UInt[8] { a[P { n: 7 }.n:if (true) { 4 } else { 0 }]: UInt[4], _[3:0] }\n")
  "data_bits(S)" == "(int 8)"
#guard lerr "UInt[8] { a[Q:0]: UInt[8] }" == "S003 1:23"
#guard out ("fn h() -> UInt[3] {\n  reg r: UInt[3] = 0;\n  return r;\n}\n" ++
  "struct S: UInt[8] { a[h():0]: UInt[8] }\n") "data_bits(S)" == "S016 2:3"
/-! Reserved bits at the top, in the middle, and at the bit 0 read as 0 and pack as 0. -/
def topR : String := "struct T: UInt[8] { _[7:6], a[5:0]: UInt[6] }\n"
#guard out topR "reinterpret(UInt[8], reinterpret(T, UInt[8](255)))" == "(uint 8 63)"
#guard out topR "reinterpret(UInt[8], T { a: 63 })" == out "" "UInt[2](0) ## UInt[6](63)"
/-! The positional constructor takes the fields in declaration order, the high field first. -/
#guard out lay "S(5, true)" == out lay "S { a: 5, b: true }"
#guard out lay "reinterpret(S, UInt[8](81))" == out lay "S(5, true)"

/-!
A hardware pack is one `concat` chain of the parts in declaration order, with the constant 0 of
each reserved range. A hardware unpack is one `extract` of the range of each field. A memory word
of a layout record holds its `W` bits. Its write data is the pack, and a field of its read data
is the `extract` of its range.
-/
def coreLines (src : String) (head : String) : List String :=
  ((coreOf src).splitOn "\n").filterMap fun l =>
    let l := (l.dropWhile (· == ' ')).toString
    if l.startsWith head then some l else none
def layMod : String := lay ++ "module M() {\n  input x: UInt[4];\n  input y: Bool;\n" ++
  "  input z: UInt[8];\n  output w: UInt[8];\n  output v: S;\n" ++
  "  w := reinterpret(UInt[8], S { a: x, b: y });\n  v := reinterpret(S, z);\n}\n"
#guard coreLines layMod "(assign" == ["(assign v$a (extract z 4 4))",
  "(assign v$b (extract z 0 1))", "(assign w (concat x (concat (const 3 0) y)))))"]
def csrMod : String := csr ++ "module M() {\n  input s: MS;\n  input z: UInt[16];\n" ++
  "  output w: UInt[16];\n  output v: MS;\n  w := reinterpret(UInt[16], s);\n" ++
  "  v := reinterpret(MS, z);\n}\n"
#guard coreLines csrMod "(assign" == ["(assign v$mie (extract z 3 1))",
  "(assign v$mpie (extract z 7 1))", "(assign v$mpp$tag (extract z 11 2))",
  "(assign v$sd (extract z 15 1))",
  "(assign w (concat s$sd (concat (const 2 0) (concat s$mpp$tag (concat (const 3 0) " ++
    "(concat s$mpie (concat (const 3 0) (concat s$mie (const 3 0)))))))))))"]
def memMod : String := lay ++ "module M() {\n  input d: S;\n  input a: UInt[2];\n" ++
  "  input we: Bool;\n  output q: S;\n  mem m: [S; 4];\n  let r = m.read_port(a, true);\n" ++
  "  write_port(m, a, d, we);\n  q := r.data;\n}\n"
#guard coreLines memMod "(mem" == ["(mem m (bits 8) 4 clock$0clk)"]
#guard coreLines memMod "(let r" ==
  ["(let r$data$a (bits 4) (extract m$0rdata 4 4))",
    "(let r$data$b (bits 1) (extract m$0rdata 0 1))", "(let r$valid (bits 1) m$0rvalid)"]
#guard coreLines memMod "(write" ==
  ["(write m 0 a (concat d$a (concat (const 3 0) d$b)) (and we (xor clock$0rst (const 1 1))))"]

/-!
A nested layout packs inside the range of its field: the chain lists the inner parts in their
declaration order too. A generic layout runs the start check at each specialization, also for its
first member. A last range that ends at the bit 1 leaves the bit 0 with no field. The module
`layMod` costs exactly 180 units, and one unit less is `S015`. Its reserved range is one `const`
node of the pack, which charges 1 (cost spec, **`reinterpret` of hardware data**).
-/
def nestMod : String := nestL ++ "module M() {\n  input o: Out;\n  output w: UInt[8];\n" ++
  "  w := reinterpret(UInt[8], o);\n}\n"
#guard coreLines nestMod "(assign" ==
  ["(assign w (concat o$hi$x (concat (const 1 0) (concat o$hi$y o$lo))))))"]
def gen : String :=
  "struct G(comptime N: Nat): UInt[8] { a[7:N]: UInt[8 - N], b[N:0]: UInt[N + 1] }\n"
#guard out gen "data_bits(G[3])" == "S021 1:61"
#guard msg gen "data_bits(G[3])" ==
  "the range of `b` starts at the bit 3, not at the bit 2 below `a`; write the fields from the " ++
    "high bit down"
def gen1 : String := "struct G(comptime N: Nat): UInt[8] { a[N:0]: UInt[N + 1] }\n"
#guard out gen1 "data_bits(G[6])" == "S021 1:40"
#guard out gen1 "data_bits(G[7])" == "(int 8)"
#guard lerr "UInt[8] { a[7:1]: UInt[7] }" == "S021 1:11"
#guard lmsg "UInt[8] { a[7:1]: UInt[7] }" ==
  "the bit 0 of `S` has no field; name it in a field, or write `_[0]` for a reserved bit"
#guard (top layMod "M()" 180).startsWith "total 180"
#guard (top layMod "M()" 179).startsWith "S015"
/-!
A bound of reserved bits resolves as a bound of a field, so an undeclared name is `S003`. A generic
word runs the end check at its specialization. Each element of an array of layout records takes
the `W` bits of its layout, the element 0 low.
-/
#guard lerr "UInt[8] { a[7:4]: UInt[4], _[3:Q] }" == "S003 1:42"
def genW : String := "struct G(comptime N: Nat): UInt[N] { a[N - 1:1]: UInt[N - 1] }\n"
#guard out genW "data_bits(G[4])" == "S021 1:28"
#guard msg genW "data_bits(G[4])" ==
  "the bit 0 of `G` has no field; name it in a field, or write `_[0]` for a reserved bit"
#guard out nestL "reinterpret(UInt[8], [In { x: 1, y: true }, In { x: 2, y: false }])" ==
  "(uint 8 133)"

end Silicon.Source.Test.Eval
