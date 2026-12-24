-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Cli

/-!
These tests check the short form of a call (ADR 0043, section 5.6 of the front-end spec). They
check the inferable parameters of the resolver and the two forms of pass 4. They check the walk
of the evaluator with its values, its texts, and its order. They also check the fuel of the walk
(cost spec, **Walk of a short call**). Each example of the spec runs with its text byte for byte.
-/

namespace Silicon.Source.Test.Short

open Silicon.Source
open Silicon.Source.Lex (defaultSyntaxDepth)

/-! The names of the inferable parameters of the first item of `src`, a function. -/
def inferable (src : String) : List String :=
  match Parse.parseSource defaultSyntaxDepth src >>= fun items => Resolve.resolve items with
  | .ok items =>
    match (items[0]? : Option Resolve.Item) with
    | some (.fn _ _ _ ps _ _) =>
      let struct (i : Nat) := items[i]? matches some (.struct ..)
      (ps.zip (Resolve.inferable struct ps)).filterMap fun (q, e) => e.map fun _ => q.name.name.name
    | _ => ["no function"]
  | .error _ => ["error"]

/-! The index of the first source of each inferable parameter of the first item of `src`. -/
def sources (src : String) : List Nat :=
  match Parse.parseSource defaultSyntaxDepth src >>= fun items => Resolve.resolve items with
  | .ok items =>
    match (items[0]? : Option Resolve.Item) with
    | some (.fn _ _ _ ps _ _) =>
      let struct (i : Nat) := items[i]? matches some (.struct ..)
      (Resolve.inferable struct ps).filterMap (·.map (·.1))
    | _ => []
  | .error _ => []

/-! The first error of pass 4 on `src`, as its code, its position, and its text, or `ok`. -/
def check (src : String) : String :=
  match Parse.parseSource defaultSyntaxDepth src >>= fun items =>
      Resolve.resolve items >>= Check.check with
  | .ok _ => "ok"
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col} {e.msg}"

/-! The result of `eval`: the serialization, or the code, the position, and the text. -/
def out (src expr : String) (fuel : Nat := 100000000) : String :=
  match Cli.evalText { budget := { fuel, depth := 1000 } } src expr with
  | .ok (v, _) => v.serialize #[]
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col} {e.msg}"

/-! The text of the first error of `eval`, or `ok`. -/
def msg (src expr : String) : String :=
  match Cli.evalText {} src expr with
  | .ok _ => "ok"
  | .error e => e.msg

/-! The fuel that `eval` uses with the default budgets. -/
def cost (src expr : String) : Nat :=
  match Cli.evalText {} src expr with
  | .ok (_, used) => used
  | .error _ => 0

/-! The cost is `units`. This fuel passes, and one unit less gives `S015`. -/
def exact (src expr : String) (units : Nat) : Bool :=
  cost src expr == units && !(out src expr units).startsWith "S" &&
    (out src expr (units - 1)).startsWith "S015"

/-! The first error of the elaboration of `src` with the top `M`: its code, position, and text. -/
def said (src : String) : String :=
  match Cli.load 4096 src with
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col} {e.msg}"
  | .ok (items, checked) =>
    match Cli.topSelection 4096 items checked "M" with
    | .error _ => "usage"
    | .ok (p, i, _, xs) =>
      match Elab.elaborate {} checked Names.sha16 #[] #[] p i xs with
      | .ok _ => "ok"
      | .error e => s!"{e.code} {e.pos.line}:{e.pos.col} {e.msg}"

/-! Inferable parameters: a bare name in a deducible position of a source (section 5.6). -/
#guard inferable
  "fn select(comptime T: Type, comptime W: Nat, items: [T; 1 << W], index: UInt[W]) -> T {}" ==
  ["T", "W"]
#guard sources
  "fn select(comptime T: Type, comptime W: Nat, items: [T; 1 << W], index: UInt[W]) -> T {}" ==
  [2, 3]
#guard inferable ("fn select_or(comptime T: Type, comptime N: Nat, comptime W: Nat, " ++
  "items: [T; N], index: UInt[W], default: T) -> T {}") == ["T", "N", "W"]
#guard sources ("fn select_or(comptime T: Type, comptime N: Nat, comptime W: Nat, " ++
  "items: [T; N], index: UInt[W], default: T) -> T {}") == [3, 3, 4]
#guard inferable
  "fn index_to_onehot(comptime N: Nat, comptime W: Nat, index: UInt[W]) -> [Bool; N] {}" ==
  ["W"]
#guard inferable
  "fn bits(comptime W: Nat, comptime LO: Nat, comptime N: Nat, x: UInt[W]) -> UInt[N] {}" ==
  ["W"]
#guard inferable
  "fn cat(comptime A: Nat, comptime B: Nat, a: UInt[A], b: UInt[B]) -> UInt[A + B] {}" ==
  ["A", "B"]
#guard inferable "fn f(comptime W: Nat, x: UInt[W + 1]) -> Nat {}" == []
#guard inferable "fn f(comptime W: Nat, x: SInt[W]) -> Nat {}" == ["W"]
#guard inferable
  "fn f(comptime N: Nat, x: UInt[index_width(N)]) -> Nat {}\nfn index_width(n: Nat) -> Nat {}" ==
  []
#guard inferable "fn f(comptime T: Type, x: (T)) -> Nat {}" == ["T"]
#guard inferable "fn f(comptime A: Type, comptime B: Type, x: (A, Bool, (B,))) -> Nat {}" ==
  ["A", "B"]
#guard inferable "fn f(comptime T: Type, x: List[T]) -> Nat {}" == []
#guard inferable "fn f(comptime T: Type, x: Reg[T]) -> Nat {}" == []
#guard inferable "fn f(comptime T: Type, x: @TypeOf(T)) -> Nat {}" == []
#guard inferable "fn f(comptime T: Type, mut x: T) -> Nat {}" == ["T"]
#guard inferable "comptime fn f(comptime T: Type, x: T) -> Nat {}" == ["T"]
#guard inferable "comptime fn f(T: Type, x: T) -> Nat {}" == []
#guard inferable "fn f(n: Nat, x: UInt[n]) -> Nat {}" == []
#guard inferable
  "fn k(comptime W: Nat, x: P[W]) -> Nat {}\nstruct P(comptime W: UInt[4]) { a: UInt[W] }" ==
  ["W"]
#guard inferable ("fn k(comptime W: Nat, x: [P[[UInt[W]; 2]]; 3]) -> Nat {}\n" ++
  "struct P(comptime T: Type) { a: T }") == ["W"]
#guard inferable
  "fn k(comptime N: Nat, x: [Bool; C[N]]) -> Nat {}\nconst C: [Nat; 2] = [1, 2];" == []
#guard sources "fn f(comptime T: Type, x: Bool, y: [T; 2], z: T) -> Nat {}" == [2]

/-! Pass 4: the number of arguments selects the form, and the arguments map to its parameters. -/
def sel : String :=
  "fn h(comptime T: Type, comptime W: Nat, items: [T; 1 << W], index: UInt[W]) -> T {\n" ++
  "  return items[0];\n}\n"

#guard check (sel ++ "const C: Nat = h(1, 2, 3, 4);") == "ok"
#guard check (sel ++ "const C: Nat = h(1, 2);") == "ok"
#guard check (sel ++ "const C: Nat = h(1, 2, 3);") ==
  "S007 4:16 `h` takes 4 argument(s), or 2 without `T` and `W`, but it has 3; pass one " ++
    "argument for each parameter, or leave out exactly `T` and `W`"
#guard check (sel ++ "const C: Nat = h(1);") ==
  "S007 4:16 `h` takes 4 argument(s), or 2 without `T` and `W`, but it has 1; pass one " ++
    "argument for each parameter, or leave out exactly `T` and `W`"
#guard check ("fn e(comptime T: Type, x: T) -> Nat { return 0; }\nconst C: Nat = e(1, 2, 3);") ==
  "S007 2:16 `e` takes 2 argument(s), or 1 without `T`, but it has 3; pass one argument for " ++
    "each parameter, or leave out exactly `T`"
#guard check ("fn so(comptime T: Type, comptime N: Nat, comptime W: Nat, items: [T; N], " ++
  "index: UInt[W], default: T) -> T { return default; }\nconst C: Nat = so(1);") ==
  "S007 2:16 `so` takes 6 argument(s), or 3 without `T`, `N`, and `W`, but it has 1; pass one " ++
    "argument for each parameter, or leave out exactly `T`, `N`, and `W`"
-- A function without an inferable parameter keeps the text of today.
#guard check ("fn q(comptime W: Nat, x: UInt[W + 1]) -> Nat { return W; }\n" ++
  "const C: Nat = q(1);") == "S007 2:16 `q` takes 2 argument(s), but it has 1"
-- A receiver call counts its receiver, and its text names the method.
#guard check (sel ++ "fn w() -> Nat { let t = [1]; return t.h(); }") ==
  "S007 4:37 `h` takes 4 argument(s), or 2 without `T` and `W`, but it has 1; pass one " ++
    "argument for each parameter, or leave out exactly `T` and `W`"
#guard check (sel ++ "fn w() -> Nat { let t = [1]; return t.h(2); }") == "ok"
#guard check (sel ++ "fn w() -> Nat { let t = [1]; return t.h(Int, 0, 2); }") == "ok"

-- In the short form, the first argument of `oh` binds to `N`, a static position (`S005`).
def onehot : String :=
  "fn oh(comptime N: Nat, comptime W: Nat, index: UInt[W]) -> Nat { return N; }\n" ++
  "module M() {\n  input i: UInt[2];\n  reg r: UInt[2] = 0;\n  r := i;\n"

#guard check (onehot ++ "  let x = oh(r, i);\n}\n") ==
  "S005 6:14 `r` is a register; write a static value at a static position, for example a " ++
    "literal, a `const`, or a `comptime` parameter"
#guard check (onehot ++ "  let x = oh(4, r);\n}\n") == "ok"
#guard check (onehot ++ "  let x = oh(4, r, i);\n}\n") ==
  "S005 6:17 `r` is a register; write a static value at a static position, for example a " ++
    "literal, a `const`, or a `comptime` parameter"
-- In the short form, the one argument of `mu` binds to the `mut` parameter `x` (`S008`).
#guard check ("fn mu(comptime T: Type, mut x: T) -> T { return x; }\n" ++
  "fn w() -> Nat { return mu(1); }") == "S008 2:27 a `mut` actual is a place"
#guard check ("fn mu(comptime T: Type, mut x: T) -> T { return x; }\n" ++
  "fn w() -> Nat { return mu(Nat, 1); }") == "S008 2:32 a `mut` actual is a place"

/-! The declarations of the examples of section 5.6. -/
def decls : String :=
  "struct P(comptime W: UInt[4]) { a: Bool }\n" ++
  "fn f(comptime T: Type, x: T, y: T) -> T { return x; }\n" ++
  "fn g(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] { return a; }\n" ++
  "fn h(comptime T: Type, comptime W: Nat, items: [T; 1 << W], index: UInt[W]) -> T " ++
  "{ return items[0]; }\n" ++
  "fn k(comptime W: Nat, x: P[W]) -> Nat { return W; }\n"

-- `f(0, a)`: the part `Int` of `0` is not fixed, so `T` comes from `a`, and step 7 converts `0`.
#guard out decls "f(0, UInt[8](3))" == "(uint 8 0)"
#guard out decls "f(0, UInt[8](3))" == out decls "f(UInt[8], 0, UInt[8](3))"
-- `g(a, b)`: `W` comes from `a`, and step 7 checks `b`.
#guard out decls "g(UInt[8](1), UInt[16](2))" ==
  "S010 1:1 expected UInt[8] (`W` = 8 from `a`), but the value is UInt[16]; give a value of " ++
    "UInt[8], or give each static argument, as in `g(W, a, b)`"
-- `h(table, index)`: the walk does not solve `1 << W`, and step 7 checks the length.
#guard out decls "h([UInt[8](1), 2, 3, 4], UInt[2](1))" == "(uint 8 1)"
#guard out decls "h([UInt[8](1), 2, 3, 4], UInt[3](1))" ==
  "S010 1:1 expected [UInt[8]; 8] (`W` = 3 from `index`), but the value is [UInt[8]; 4]; give " ++
    "a value of [UInt[8]; 8], or give each static argument, as in `h(T, W, items, index)`"
-- `k(x)`: `W` = 3 from the key part `UInt[4](3)`, and step 7 converts it to `Nat`. The field of
-- `P` is `Bool` here: `UInt[W]` with `W: UInt[4]` is `S010` "a width is a static Int".
#guard out decls "k(P[3](true))" == "(int 3)"
#guard out decls "k(P[3](true))" == out decls "k(3, P[3](true))"
-- `h(5, index)`: no form matches above `T` (rule 1 of the texts).
#guard out decls "h(5, UInt[2](1))" ==
  "S007 1:1 `h` leaves out `T`, but `items` gets a value of `Int`, which does not have the form " ++
    "`[T; 1 << W]`; pass a value of the form `[T; 1 << W]` as `items`"
-- `f(0, 1)`: both parts at `T` have the integer flag (rule 3 of the texts).
#guard out decls "f(0, 1)" ==
  "S007 1:1 `f` leaves out `T`, but `x` has a static integer there, with no type; give each " ++
    "static argument, as in `f(T, x, y)`"

/-! The examples of the parts of a source `x: T` (section 5.6, **Fixed part**). -/
def parts : String :=
  "fn t1(comptime T: Type, x: T) -> T { return x; }\n" ++
  "fn z(comptime E: Type, comptime N: Nat, x: [E; N]) -> Nat { return N; }\n" ++
  "fn tp(comptime A: Type, comptime B: Type, x: (A, B)) -> B { return x.1; }\n" ++
  "fn n(comptime T: Type, x: T) -> Nat { return 0; }\n" ++
  "fn m(comptime T: Type, mut x: T) -> T { return x; }\n" ++
  "fn w() -> Nat { let mut a: Nat = 3; return m(a); }\n" ++
  "fn w2() -> Int { let mut a = 3; return m(a); }\n" ++
  "fn w3() -> Nat { let mut a: Nat = 3; let b: Nat = 2; return n(b); }\n" ++
  "struct V(comptime T: Type) { v: T }\n" ++
  "fn kv(comptime T: Type, x: V[T]) -> T { return x.v; }\n" ++
  "fn ks(comptime W: Nat, x: [V[UInt[W]]; 2]) -> Nat { return W; }\n" ++
  "fn c(comptime W: Nat, x: [UInt[W]; W]) -> Nat { return W; }\n"

#guard out parts "t1(true)" == "(bool true)"
#guard out parts "t1(\"text\")" == out parts "t1(String, \"text\")"
#guard out parts "n(0)" ==
  "S007 1:1 `n` leaves out `T`, but `x` has a static integer there, with no type; give each " ++
    "static argument, as in `n(T, x)`"
-- A `Nat` local gives a static integer of type `Int` (section 5.6).
#guard out parts "w3()" ==
  "S007 8:61 `n` leaves out `T`, but `x` has a static integer there, with no type; give each " ++
    "static argument, as in `n(T, x)`"
#guard out parts "n([1, 2])" ==
  "S007 1:1 `n` leaves out `T`, but `x` has a static integer there, with no type; give each " ++
    "static argument, as in `n(T, x)`"
#guard out parts "z([1, 2])" ==
  "S007 1:1 `z` leaves out `E`, but `x` has a static integer there, with no type; give each " ++
    "static argument, as in `z(E, N, x)`"
#guard out parts "z(Int, 2, [1, 2])" == "(int 2)"
#guard out parts "t1((1, true))" ==
  "S007 1:1 `t1` leaves out `T`, but `x` has a static integer there, with no type; give each " ++
    "static argument, as in `t1(T, x)`"
#guard out parts "tp((1, true))" ==
  "S007 1:1 `tp` leaves out `A`, but `x` has a static integer there, with no type; give each " ++
    "static argument, as in `tp(A, B, x)`"
#guard out parts "tp((UInt[2](1), true))" == "(bool true)"
#guard out parts "z([UInt[8](1), 2, 3])" == "(int 3)"
#guard out parts "t1([UInt[8](1), 2, 3])" == out parts "[UInt[8](1), 2, 3]"
-- `[]` gives `N = 0`, and no element type (rule 2 of the texts).
#guard out parts "n([])" ==
  "S007 1:1 `n` leaves out `T`, but `x` holds `[]` with no element type; give each static " ++
    "argument, as in `n(T, x)`"
#guard out parts "z([])" ==
  "S007 1:1 `z` leaves out `E`, but `x` holds `[]` with no element type; give each static " ++
    "argument, as in `z(E, N, x)`"
#guard out parts "z([[], [UInt[8](1)]])" ==
  "S007 1:1 `z` leaves out `E`, but `x` holds `[]` with no element type; give each static " ++
    "argument, as in `z(E, N, x)`"
#guard out parts "tp(([], true))" ==
  "S007 1:1 `tp` leaves out `A`, but `x` holds `[]` with no element type; give each static " ++
    "argument, as in `tp(A, B, x)`"
#guard out parts "z(UInt[8], 0, [])" == "(int 0)"
-- A tuple literal that waits gives the type of each element with a value: `B = Bool`.
#guard out parts "tp((UInt[2](1), []))" ==
  "S007 1:1 `tp` leaves out `B`, but `x` holds `[]` with no element type; give each static " ++
    "argument, as in `tp(A, B, x)`"
-- A `mut` actual is fixed, also at `Nat` and at `Int`.
#guard out parts "w()" == "(int 3)"
#guard out parts "w2()" == "(int 3)"
-- A key part that is a type binds as a type, and its parts are key parts.
#guard out parts "kv(V[Bool](true))" == "(bool true)"
#guard out parts "ks([V[UInt[5]](1), V[UInt[5]](2)])" == "(int 5)"
-- `W` comes from `x` itself, so the `S010` text names it with its own source.
#guard out parts "c([UInt[2](1), 2, 3])" ==
  "S010 1:1 expected [UInt[2]; 2] (`W` = 2 from `x`), but the value is [UInt[2]; 3]; give a " ++
    "value of [UInt[2]; 2], or give each static argument, as in `c(W, x)`"
#guard out parts "c([UInt[2](1), 2])" == "(int 2)"

/-!
The note is data: an expected type whose text holds `, but the value is ` keeps its text, and the
`S010` text names it whole.
-/
#guard out ("struct S(comptime N: String, comptime W: Nat) { a: UInt[W] }\n" ++
  "fn g(comptime W: Nat, x: UInt[W], y: S[\", but the value is \", W]) -> Nat { return W; }")
  "g(UInt[8](1), true)" ==
  "S010 1:1 expected S[\", but the value is \", 8] (`W` = 8 from `x`), but the value is Bool; " ++
    "give a value of S[\", but the value is \", 8], or give each static argument, as in " ++
    "`g(W, x, y)`"

-- A `mut` actual names the type of its place, `Nat` here.
#guard out ("fn mm(comptime T: Type, mut x: [T; 2]) -> Nat { return 0; }\n" ++
  "fn w() -> Nat { let mut a: Nat = 1; return mm(a); }") "w()" ==
  "S007 2:44 `mm` leaves out `T`, but `x` gets a value of `Nat`, which does not have the form " ++
    "`[T; 2]`; pass a value of the form `[T; 2]` as `x`"

-- A tuple in a static argument of a specialization is a value, not a type (section 5.6).
#guard inferable ("fn tv(comptime T: Type, x: V[(T, Bool)]) -> Nat {}\n" ++
  "struct V(comptime T: Type) { v: Bool }") == []
#guard out "struct V(comptime T: Type) { v: Bool }" "V[(UInt[8], Bool)]" ==
  "S010 1:1 expected Type, but the value is (Type, Type)"

/-! The order of the arguments in the short form, with a receiver and with explicit statics. -/
def order : String :=
  "fn bits(comptime W: Nat, comptime LO: Nat, comptime N: Nat, x: UInt[W]) -> Nat " ++
  "{ return 100 * W + 10 * LO + N; }\n" ++
  "fn r1() -> Nat { let x = UInt[3](0); return x.bits(7, 5); }\n" ++
  "fn sel(comptime T: Type, comptime N: Nat, items: [T; N], i: Nat) -> T " ++
  "{ return items[i]; }\n" ++
  "fn r2() -> UInt[8] { let t = [UInt[8](1), 2]; return t.sel(1); }\n" ++
  "fn r3() -> UInt[8] { let t = [UInt[8](1), 2]; return t.sel(UInt[8], 2, 1); }\n"

#guard out order "bits(7, 5, UInt[3](0))" == "(int 375)"
#guard out order "bits(3, 7, 5, UInt[3](0))" == "(int 375)"
#guard out order "r1()" == "(int 375)"
#guard out order "r2()" == "(uint 8 2)"
#guard out order "r3()" == "(uint 8 2)"

/-!
The fuel of the walk: 1 for each deducible position that it visits (cost spec, **Walk of a short
call**). The short call charges the walk, and the full form charges its static arguments. The
copy of each static argument charges in both forms.
-/
#guard cost "" "8" == 2
-- `g(a, b)`: `UInt[W]` and `W`, twice.
#guard cost decls "g(UInt[8](1), UInt[8](2))" + cost "" "8" ==
  cost decls "g(8, UInt[8](1), UInt[8](2))" + 4
-- `h(table, index)`: `[T; 1 << W]`, `T`, and `1 << W`, then `UInt[W]` and `W`.
#guard cost decls "h([UInt[8](1), 2, 3, 4], UInt[2](1))" + cost "" "UInt[8]" + cost "" "2" ==
  cost decls "h(UInt[8], 2, [UInt[8](1), 2, 3, 4], UInt[2](1))" + 5
#guard exact decls "h([UInt[8](1), 2, 3, 4], UInt[2](1))"
  (cost decls "h([UInt[8](1), 2, 3, 4], UInt[2](1))")
-- A source whose type names no inferable parameter charges its visit, `Bool` of `y` here.
def one : String := "fn s(comptime T: Type, x: T, y: Bool) -> T { return x; }"
#guard cost one "s(UInt[8](1), true)" + cost "" "UInt[8]" ==
  cost one "s(UInt[8], UInt[8](1), true)" + 2
-- The walk does not stop when each parameter has a value: `[T; 2]` and `T` of `y` charge too.
#guard cost "fn s(comptime T: Type, x: T, y: [T; 2]) -> T { return x; }"
    "s(UInt[8](1), [UInt[8](1), 2])" + cost "" "UInt[8]" ==
  cost "fn s(comptime T: Type, x: T, y: [T; 2]) -> T { return x; }"
    "s(UInt[8], UInt[8](1), [UInt[8](1), 2])" + 4

/-! Hardware sources in a module (section 5.6, **Part of an argument**, and section 6.2). -/
def hw (body : String) : String :=
  "fn g(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] { return a; }\n" ++
  "fn h(comptime T: Type, comptime W: Nat, items: [T; 1 << W], index: UInt[W]) -> T " ++
  "{ return items[0]; }\n" ++
  "fn t1(comptime T: Type, x: T) -> Nat { return 0; }\n" ++
  "fn z(comptime E: Type, comptime N: Nat, x: [E; N]) -> Nat { return N; }\n" ++
  "fn rn(comptime N: Nat, x: [Reg[UInt[8]]; N]) -> Nat { return N; }\n" ++
  "module M() {\n" ++
  "  input a: UInt[8];\n  input b: UInt[16];\n  input table: [UInt[8]; 16];\n" ++
  "  input i3: UInt[3];\n  input i4: UInt[4];\n  output y: UInt[8];\n" ++
  "  reg r: UInt[8] = 0;\n  reg s: UInt[8] = 0;\n  r := a;\n  s := a;\n" ++ body ++ "}\n"

#guard said (hw "  y := g(a, a);\n") == "ok"
#guard said (hw "  y := g(a, b);\n") ==
  "S010 17:8 expected UInt[8] (`W` = 8 from `a`), but the value is UInt[16]; give a value of " ++
    "UInt[8], or give each static argument, as in `g(W, a, b)`"
#guard said (hw "  y := h(table, i4);\n") == "ok"
#guard said (hw "  y := h(table, i3);\n") ==
  "S010 17:8 expected [UInt[8]; 8] (`W` = 3 from `index`), but the value is hardware " ++
    "[UInt[8]; 16]; give a value of [UInt[8]; 8], or give each static argument, as in " ++
    "`h(T, W, items, index)`"
-- A register gives its data type.
#guard said (hw "  y := g(r, a);\n") == "ok"
-- An array of registers gives only its length.
#guard said (hw "  let n = rn([r, s]);\n  y := a;\n") == "ok"
#guard said (hw "  let n = z([r, s]);\n  y := a;\n") ==
  "S007 17:11 `z` leaves out `E`, but `x` has the type Reg[UInt[8]], which fixes no `E`; give " ++
    "each static argument, as in `z(E, N, x)`"
#guard said (hw "  let n = t1([r, s]);\n  y := a;\n") ==
  "S007 17:11 `t1` leaves out `T`, but `x` has the type [Reg[UInt[8]]; 2], which fixes no " ++
    "`T`; give each static argument, as in `t1(T, x)`"
#guard said (hw "  mem m: [UInt[8]; 4];\n  let n = t1(m);\n  y := a;\n") ==
  "S007 18:11 `t1` leaves out `T`, but `x` has the type Mem[UInt[8], 4], which fixes no `T`; " ++
    "give each static argument, as in `t1(T, x)`"

end Silicon.Source.Test.Short
