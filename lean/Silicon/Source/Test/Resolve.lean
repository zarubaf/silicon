-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Parse
import Silicon.Source.Resolve

/-!
These tests check the resolver at its public boundary. They check the code and the position of
each `S002` and `S003` rule, the scopes and the shadowing, the prelude, and the pass order. They
also check the declaration of resolved names.
-/

namespace Silicon.Source.Test.Resolve

open Silicon.Source Resolve
open Silicon.Source.Lex (defaultSyntaxDepth)

def run (s : String) : Except Error (Array Resolve.Item) :=
  match Parse.parseSource defaultSyntaxDepth s with
  | .ok items => resolve items
  | .error e => .error e

def ok (s : String) : Bool := (run s).toBool

/-! The user items of a resolved file, without the prelude structs. -/
def users (s : String) : Option (Array Resolve.Item) :=
  (run s).toOption.map fun a => a.extract 0 (a.size - preludeCount)

def fails (s : String) (code : ErrorCode) (line col : Nat) : Bool :=
  match run s with
  | .error e => e.code == code && e.pos == Pos.root line col
  | .ok _ => false

def message (s : String) : String :=
  match run s with
  | .error e => e.msg
  | .ok _ => ""

/-! The body `s` of a function. The body starts on line 2. -/
def fnBody (s : String) : String := "fn f(p: Bool) -> Bool {\n" ++ s ++ "\n}"

/-! The body `s` of a module. The body starts on line 2. -/
def modBody (s : String) : String := "module M(comptime W: Nat) {\n" ++ s ++ "\n}"

/-! The declaration of the name in the last statement `return x;` of the first function. -/
def retRef (s : String) : Option Ref :=
  match run s with
  | .ok items =>
    match items[0]? with
    | some (Resolve.Item.fn _ _ _ _ _ b) =>
      match b.getLast? with
      | some (.ret _ (some (.name _ _ r))) => some r
      | _ => none
    | _ => none
  | .error _ => none

/-! A file without an error resolves. -/
#guard ok ""
#guard ok (fnBody "let x = p; return x;")
#guard ok (modBody "input a: UInt[W];\noutput b: UInt[W];\nb := resize(UInt[W], a);")
#guard ok ("module M(comptime W: Nat) domains(clk) {\nreg r: UInt[W] = 0;\n" ++
  "wire w: UInt[W];\nw := r;\nr := w;\n}")
#guard ok (fnBody "static_assert(p, \"a\"); error(\"b\"); return p;")
#guard ok "const N: Int = 3;\nconst K: Nat = N;\nconst T: SInt[K] = reinterpret(SInt[K], 0);"

/-! `S002`: two items with one name. The position is the name of the second item. -/
#guard fails "const A: Nat = 1;\nfn A() -> Nat { return 1; }" .S002 2 4
#guard fails "module A() {}\nmodule A() {}" .S002 2 8
#guard fails "const A: Nat = 1;\nconst B: Nat = 1;\ncomptime fn A() -> Nat { return 1; }" .S002 3 13

/-! `S002`: the parameters, the domain names, and the body share one scope. -/
#guard fails "fn f(a: Bool, a: Bool) -> Bool { return a; }" .S002 1 15
#guard fails (fnBody "let p = true;\nreturn p;") .S002 2 5
#guard fails (modBody "wire W: Bool;") .S002 2 6
#guard fails "module M(comptime clk: Nat) domains(clk) {}" .S002 1 37
#guard fails "module M() domains(clk) {\nreg clk: Bool = false;\n}" .S002 2 5
#guard fails (modBody "input a: Bool;\noutput a: Bool;") .S002 3 8
#guard fails (modBody "let u = 1;\ninstance u = M(1);") .S002 3 10
#guard fails (fnBody "let mut x = p;\nlet x = p;\nreturn x;") .S002 3 5

/-! `S002`: the loop variable and the top-level statements of the loop body share one scope. -/
#guard fails (fnBody "comptime for i in 0..2 {\nlet i = 1;\n}\nreturn p;") .S002 3 5
#guard ok (fnBody "comptime for i in 0..2 {\n{ let i = 1; }\n}\nreturn p;")

/-! A nested scope can shadow an outer local, a parameter, or an item. -/
#guard ok (fnBody "let x = 1;\n{ let x = 2; }\nreturn p;")
#guard ok (fnBody "{ let p = 1; }\nreturn p;")
#guard ok (fnBody "comptime if (p) { let x = 1; } else { let x = 2; }\nreturn p;")
#guard ok (fnBody "let x = 1;\ncomptime if (p) { let x = 2; }\nreturn p;")
#guard ok (fnBody "let x = 1;\ncomptime for x in 0..x { let y = x; }\nreturn p;")
#guard retRef "fn f() -> Nat { let x = 2; return x; }\nconst x: Nat = 1;" == some (.local 0)
#guard retRef "fn f() -> Nat { return x; }\nconst x: Nat = 1;" == some (.item 1)
#guard retRef "fn f(a: Nat, b: Nat) -> Nat { let c = a; { let c = b; } return c; }" ==
  some (.local 2)
#guard retRef "fn f(a: Nat) -> Nat { { let a = 1; } return a; }" == some (.local 0)

/-! A declaration can shadow a prelude name. The language reserves no name. -/
#guard ok "const Bool: Nat = 1;"
#guard ok "fn resize(x: Nat) -> Nat { return x; }"
#guard retRef "fn f() -> Nat { return resize; }\nfn resize(x: Nat) -> Nat { return x; }" ==
  some (.item 1)
#guard retRef "fn f() -> Nat { return resize; }" == some (.fn .resize)
#guard retRef "fn f() -> Nat { return UInt; }" == some (.type .uint)
#guard retRef "fn f(error: Nat) -> Nat { return error; }" == some (.local 0)
#guard ok (fnBody "let Int = 1;\nreturn p;")

/-!
A shadowed prelude type is not a prelude type in the scope of its shadow. A local in a type
position can hold a type, so only `Elab` checks it.
-/
#guard fails "const UInt: Nat = 8;\nconst A: UInt[8] = 0;" .S003 2 10
#guard ok "fn f(Bool: Nat, x: Bool) -> Nat { return x; }"
#guard ok (fnBody "{ let Bool = 1; }\nlet x: Bool = p;\nreturn x;")

/-! `S003`: a name without a declaration. The position is the name. -/
#guard fails (fnBody "return q;") .S003 2 8
#guard fails (fnBody "return p + f(p, q);") .S003 2 17
#guard fails "const A: Nat = B;" .S003 1 16
#guard fails "const A: Foo = 1;" .S003 1 10
#guard message "const A: Foo = 1;" == "`Foo` is not declared"

/-! `S003`: a local is visible only after its declaration, and only in its scope. -/
#guard fails (fnBody "let y = x;\nlet x = p;\nreturn y;") .S003 2 9
#guard fails (fnBody "let x = x;\nreturn x;") .S003 2 9
#guard fails (modBody "reg r: Bool = r;") .S003 2 15
#guard fails (fnBody "{ let a = 1; }\nreturn a;") .S003 3 8
#guard fails (fnBody "comptime if (p) { let a = 1; }\nreturn a;") .S003 3 8
#guard fails (fnBody "comptime for i in 0..2 {}\nreturn i;") .S003 3 8
#guard fails (fnBody "comptime for i in 0..i {}\nreturn p;") .S003 2 22
#guard fails (modBody "w := 1;\nwire w: Bool;") .S003 2 1
#guard fails (modBody "let y = v.a;\ninstance v = M(1);") .S003 2 9

/-! `S003`: a parameter is visible in the later types and the body, not in its own type. -/
#guard ok "fn f(comptime W: Nat, x: UInt[W]) -> UInt[W] { return x; }"
#guard fails "fn f(x: UInt[x]) -> Bool { return true; }" .S003 1 14
#guard fails "fn f(x: UInt[W], comptime W: Nat) -> Bool { return true; }" .S003 1 14
#guard fails "module M(comptime A: UInt[B], comptime B: Nat) {}" .S003 1 27

/-! An item is visible in the full file, also before its declaration. -/
#guard ok "fn f() -> Nat { return g(); }\nfn g() -> Nat { return N; }\nconst N: Nat = 1;"
#guard ok "module A() { instance b = B(); }\nmodule B() {}"
#guard ok "module A() { instance a = A(); }"

/-! The name after `.` is not resolved. -/
#guard ok "module A() { instance b = B(); let y = b.zzz; }\nmodule B() {}"

/-!
A module without a `domains` clause has the default domain `clock`. It comes before the
parameters, so a parameter `clock` is `S002` at the parameter. `domains()` declares no domain.
-/
#guard ok "module M() {\nlet c = clock;\n}"
#guard ok "module M() domains(clock) {\nlet c = clock;\n}"
#guard fails "module M() domains() {\nlet c = clock;\n}" .S003 2 9
#guard ok "module M() domains() {\nwire clock: Bool;\n}"
#guard fails "module M() {\nwire clock: Bool;\n}" .S002 2 6
#guard fails "module M() domains(clock) {\nwire clock: Bool;\n}" .S002 2 6
#guard fails "module M(comptime clock: Nat) {}" .S002 1 19
#guard ok "module M(comptime clock: Nat) domains() {}"
#guard fails "module M(comptime clock: Nat) domains(clock) {}" .S002 1 39
#guard ok "module M() {\n{ let clock = 1; }\n}"

/-! `S003`: a position that needs a fixed kind gets a name of that kind. -/
#guard fails "const N: Nat = 1;\nconst M: N = 1;" .S003 2 10
#guard fails "fn g() -> Nat { return 1; }\nconst M: g[1] = 1;" .S003 2 10
#guard fails "fn f(x: resize) -> Bool { return true; }" .S003 1 9
#guard message "const N: Nat = 1;\nconst M: N = 1;" == "`N` is not a type"
#guard fails "fn g() -> Nat { return 1; }\nmodule M() {\ninstance u = g();\n}" .S003 3 14
#guard fails "module M() {\ninstance u = resize();\n}" .S003 2 14
#guard fails "module M() {\ninstance u = N();\n}" .S003 2 14
#guard fails "module M() {\nlet N = 1;\ninstance u = N();\n}" .S003 3 14
#guard fails "module A() {}\nmodule B() {\nlet x = A;\n}" .S003 3 9
#guard fails "module A() {}\nconst N: Nat = A();" .S003 2 16

/-!
The prelude structs of slice 4 are type names and names in an expression (section 5.6). They are
the items after `ReadResponse`, and a user item of one of their names shadows it.
-/
#guard ok "fn f(x: TypeInfo) -> Bool { return true; }"
#guard ok "module M() {\ninput k: PortKey;\nreg r: PortInfo = PortInfo();\n}"
#guard retRef "fn f() -> Bool { return FieldInfo; }" == some (.item 2)
#guard retRef "fn f() -> Bool { return TypeInfo; }" == some (.item 3)
#guard retRef "fn f() -> Bool { return VariantInfo; }" == some (.item 4)
#guard retRef "fn f() -> Bool { return PortKey; }" == some (.item 5)
#guard retRef "fn f() -> Bool { return PortInfo; }" == some (.item 6)
#guard retRef "fn f() -> Bool { return PortKey; }\nstruct PortKey {}" == some (.item 1)
#guard ok "const TypeInfo: Nat = 1;\nconst N: Nat = TypeInfo;"

/-!
The handle types and `read` of slice 3 are prelude names (section 5.6), and so are `Domain` and
`reset` of slice 6b. A user item or a local shadows each prelude name.
-/
#guard ok (fnBody "let xs = read(p);\nreturn p.read();")
#guard ok (modBody ("reg r: Reg[Bool] = 0;\nwire w: Wire[Bool];\ninput i: Input[Bool];\n" ++
  "let m: Type = Mem[Bool, 2];"))
#guard ok "const Wire: Nat = 1;\nconst N: Nat = Wire;"
#guard ok "fn f(x: Domain) -> Bool { return reset(x); }"
#guard ok (modBody "let d = Domain;\nlet r = reset();")
#guard ok "const Domain: Nat = 1;\nconst N: Nat = Domain;"
#guard ok "fn reset() -> Bool { return true; }\nconst N: Bool = reset();"
#guard retRef (fnBody "return reset;") == some (.fn .reset)
#guard retRef (fnBody "return read;") == some (.fn .read)
#guard retRef (fnBody "return read;" ++ "\nfn read(x: Bool) -> Bool { return x; }") ==
  some (.item 1)
#guard retRef (fnBody "let read = p;\nreturn read;") == some (.local 1)
#guard ok ("fn read(x: Bool, y: Bool) -> Bool { return x; }\n" ++ fnBody "return read(p, p);")
#guard ok "module read() {}\nmodule M() {\ninstance read = read();\nlet x = read.q;\n}"

/-!
The first argument of `Instance` resolves by the ordinary scoping to a module item, in a type and
in an expression. Another first argument is `S003` at its start, with the text of section 6.2.
That error replaces each `S003` in the argument. A module name in another argument is `S003`.
-/
def counter : String := "module C(comptime W: Nat) {}\n"
#guard ok (counter ++ "module M() {\nlet t = Instance[C, 8];\nlet x: Instance[C, 8] = t;\n}")
#guard ok (counter ++ "fn f(x: Instance[C, 8]) -> Bool { return true; }")
#guard fails (counter ++ "const N: Nat = 1;\nconst T: Type = Instance[N, 8];") .S003 3 26
#guard message (counter ++ "const N: Nat = 1;\nconst T: Type = Instance[N, 8];") ==
  "the first argument of `Instance` is not a module; write the module first, for example " ++
    "`Instance[Counter, 8]`"
#guard fails (counter ++ "fn f(x: Instance[Q, 8]) -> Bool { return true; }") .S003 2 18
#guard message (counter ++ "fn f(x: Instance[Q, 8]) -> Bool { return true; }") ==
  "the first argument of `Instance` is not a module; write the module first, for example " ++
    "`Instance[Counter, 8]`"
#guard fails (counter ++ "module M() {\nlet C = 1;\nlet t = Instance[C, 8];\n}") .S003 4 18
#guard fails (counter ++ "const T: Type = Instance[1 + 2];") .S003 2 26
#guard message (counter ++ "const T: Type = Instance[q::A];") ==
  "`q` is not an enum, an import, or a file of this package, so `q::A` names nothing; " ++
    "use the name of an enum, an import, or a file"
#guard fails (counter ++ "const T: Type = (z, Instance[N]);") .S003 2 18
#guard message (counter ++ "const T: Type = (z, Instance[N]);") == "`z` is not declared"
#guard fails (counter ++ "const T: Type = Instance[C, C];") .S003 2 29
#guard message (counter ++ "const T: Type = Instance[C, C];") ==
  "`C` is not a value; a module is used only in an `instance`"
#guard fails (counter ++ "const T: Type = Reg[C];") .S003 2 21

/-! The container forms of slice 2 resolve their parts. `Unit` and `len` are prelude names. -/
#guard ok (fnBody "let t = (p, [p, p], ());\nlet x: (Bool, [Bool; 2], ()) = t;\nreturn t.0;")
#guard ok (fnBody "let x: (Bool,) = (p,);\nlet n = len([x.0]);\nreturn x.0x0;")
#guard ok "const A: Unit = ();\nconst N: Nat = len([A, A]);"
#guard retRef "fn f() -> Nat { return len; }" == some (.fn .len)
#guard retRef "fn f() -> Nat { return Unit; }" == some (.type .unit)
#guard retRef "fn f(len: Nat) -> Nat { return len; }" == some (.local 0)
#guard fails "const Unit: Nat = 1;\nconst A: Unit = 1;" .S003 2 10

/-! `S003` in a part of a container form. The position is the name. -/
#guard fails (fnBody "return (p, q);") .S003 2 12
#guard fails (fnBody "return [p, q];") .S003 2 12
#guard fails (fnBody "return q.0;") .S003 2 8
#guard fails (fnBody "return [p][q];") .S003 2 12
#guard fails (fnBody "let x: [Bool; N] = [];\nreturn p;") .S003 2 15
#guard fails (fnBody "let x: [Foo; 2] = [];\nreturn p;") .S003 2 9
#guard fails (fnBody "let x: (Bool, Foo) = (p, p);\nreturn p;") .S003 2 15
#guard fails "const N: Nat = 1;\nconst A: (N,) = (1,);" .S003 2 11
#guard message "const N: Nat = 1;\nconst A: (N,) = (1,);" == "`N` is not a type"

/-! The declaration of the type name of the first `const` item. -/
def tyRef (s : String) : Option Ref :=
  match run s with
  | .ok items =>
    match items[0]? with
    | some (Resolve.Item.const _ _ (.name _ _ r) _) => some r
    | some (Resolve.Item.const _ _ (.index _ (.name _ _ r) _) _) => some r
    | _ => none
  | .error _ => none

/-!
A `struct` item and a `type` item are in the item scope. A type name refers to a prelude type,
one of these items, or a local. `Type` and `data_bits` are prelude names.
-/
#guard ok "struct P(comptime W: Nat) { a: UInt[W], b: Bool }\nconst A: P[8] = P[8](1, true);"
#guard ok "type A = UInt[8];\nconst B: A = A(3);"
#guard tyRef "const A: T = 1;\ntype T = Bool;" == some (.item 1)
#guard tyRef "const A: P[8] = 1;\nstruct P(comptime W: Nat) {}" == some (.item 1)
#guard tyRef "const A: Type = Bool;" == some (.type .type)
#guard retRef "fn f() -> Nat { return Type; }" == some (.type .type)
#guard retRef "fn f() -> Nat { return data_bits; }" == some (.fn .dataBits)
#guard retRef "fn f() -> Nat { return S; }\nstruct S {}" == some (.item 1)
#guard retRef "fn f() -> Nat { return A; }\ntype A = Bool;" == some (.item 1)
#guard ok "fn f(comptime T: Type, x: T) -> T { return x; }"
#guard ok "fn f(comptime T: Type) -> Nat { let x: T = T(); return data_bits(T); }"
#guard ok "type A = A;"
#guard fails "const A: Nat = 1;\ntype A = Bool;" .S002 2 6
#guard fails "struct A {}\nmodule A() {}" .S002 2 8

/-!
The parameters of a struct are visible in the later parameter types and in the field types.
They are not visible in their own type or outside the struct. A field name is not a local, so it
can be the name of a parameter.
-/
#guard ok "struct P(comptime T: Type, comptime x: T) { a: T, b: [T; 2] }"
#guard ok "struct P(comptime a: Nat) { a: UInt[a] }"
#guard fails "struct P(comptime W: UInt[W]) { a: Bool }" .S003 1 27
#guard fails "struct P(comptime A: UInt[B], comptime B: Nat) {}" .S003 1 27
#guard fails "struct P(comptime W: Nat) { a: Bool }\nconst N: Nat = W;" .S003 2 16
#guard fails "struct P { a: UInt[W] }" .S003 1 20
#guard fails "struct P(comptime a: Nat, comptime a: Nat) {}" .S002 1 36

/-! `S002`: two fields of a struct with one name. The position is the name of the later field. -/
#guard fails "struct S { a: Bool, a: Bool }" .S002 1 21
#guard fails "struct S {\na: Bool,\nb: Bool,\na: UInt[8],\n}" .S002 4 1
#guard message "struct S { a: Bool, a: Bool }" == "the field `a` is already declared"
#guard fails "const A: Foo = 1;\nstruct S { a: Bool, a: Bool }" .S002 2 21

/-!
A `type` statement declares a local. It is visible after its statement and only in its scope,
so its type reads an outer name.
-/
#guard ok (fnBody "type T = Bool;\nlet x: T = p;\nreturn x;")
#guard ok "type T = Bool;\nfn f() -> Nat { type T = T; let x: T = true; return 1; }"
#guard fails (fnBody "type T = T;\nreturn p;") .S003 2 10
#guard fails (fnBody "type T = Bool;\ntype T = Bool;\nreturn p;") .S002 3 6
#guard fails (fnBody "let T = 1;\ntype T = Bool;\nreturn p;") .S002 3 6
#guard fails (fnBody "{ type T = Bool; }\nlet x: T = p;\nreturn p;") .S003 3 8

/-! An array type `[T; N]` in an expression resolves its element type and its length. -/
#guard ok (fnBody "let t = [Bool; 2];\nlet u = [[UInt[8]; 2]; 3]();\nreturn p;")
#guard fails (fnBody "let t = [Foo; 2];\nreturn p;") .S003 2 10
#guard fails (fnBody "let t = [Bool; N];\nreturn p;") .S003 2 16
#guard fails "const N: Nat = 1;\nconst A: Type = [N; 2];" .S003 2 18

/-! `S003`: a module, a `const`, or a function is not a type, and a struct is not a module. -/
#guard fails "module M() {}\nconst A: M = 1;" .S003 2 10
#guard fails "fn g() -> Nat { return 1; }\nstruct S { a: g }" .S003 2 15
#guard fails "const N: Nat = 1;\ntype A = N;" .S003 2 10
#guard fails "struct S {}\nmodule M() {\ninstance u = S();\n}" .S003 3 14
#guard fails "type A = Bool;\nmodule M() {\ninstance u = A();\n}" .S003 3 14

/-!
The strings and the lists of slice 2 are prelude names: `String`, `List`, `list`, `push`, `pop`,
and `str`. A `mut` parameter is a local, and it keeps its mode.
-/
#guard tyRef "const S: String = \"a\";" == some (.type .string)
#guard tyRef "const L: List[Int] = list(Int);" == some (.type .list)
#guard retRef "fn f() -> Nat { return list; }" == some (.fn .list)
#guard retRef "fn f() -> Nat { return push; }" == some (.fn .push)
#guard retRef "fn f() -> Nat { return pop; }" == some (.fn .pop)
#guard retRef "fn f() -> Nat { return str; }" == some (.fn .str)
#guard retRef "fn f(mut xs: List[Int]) -> Nat { return xs; }" == some (.local 0)
#guard ok "fn f(mut xs: List[Int], x: Int) -> () { push(xs, x); let s = str(pop(xs)); }"
#guard (match run "fn f(mut xs: List[Int], comptime n: Nat, x: Bool) -> () {}" with
  | .ok items =>
    match items[0]? with
    | some (Resolve.Item.fn _ _ _ ps _ _) => ps.map (·.mode)
    | _ => []
  | .error _ => []) == [ParamMode.mut, .comptime, .none]
#guard ok "const List: Nat = 1;\nconst N: Nat = List;"

/-! The function and the call site of the receiver call `return x.m(...);` of the first item. -/
def retMethod (s : String) : Option (Ref × Nat) :=
  match run s with
  | .ok items =>
    match items[0]? with
    | some (Resolve.Item.fn _ _ _ _ _ b) =>
      match b.getLast? with
      | some (.ret _ (some (.method _ _ _ f _ _ k))) => some (f, k)
      | _ => none
    | _ => none
  | .error _ => none

/-! The parameter that the receiver of `return x.m(...);` of the first item binds to. -/
def retParam (s : String) : Option (Option Nat) :=
  match run s with
  | .ok items =>
    match items[0]? with
    | some (Resolve.Item.fn _ _ _ _ _ b) =>
      match b.getLast? with
      | some (.ret _ (some (.method _ _ _ _ q _ _))) => some q
      | _ => none
    | _ => none
  | .error _ => none

/-!
The name `m` of a receiver call `x.m(args)` is a function of the item scope, else of the
prelude. A local never hides it, and an item hides a prelude function.
-/
#guard retMethod "fn f(p: Bool) -> Bool { return p.g(); }\nfn g(x: Bool) -> Bool { return x; }" ==
  some (.item 1, 0)
#guard retMethod "fn f(g: Bool) -> Bool { return g.g(); }\nfn g(x: Bool) -> Bool { return x; }" ==
  some (.item 1, 0)
#guard retMethod "fn f(xs: List[Int]) -> () { return xs.push(1); }" == some (.fn .push, 0)
#guard retMethod "fn f(p: Bool) -> Nat { return p.len(); }" == some (.fn .len, 0)
#guard retMethod "fn f(p: Bool) -> Nat { return p.len(); }\nfn len(x: Bool) -> Nat { return 1; }"
  == some (.item 1, 0)
#guard retMethod "fn f(T: Type) -> Nat { return T.data_bits(); }" == some (.fn .dataBits, 0)
#guard ok (fnBody "let x = p.resize(UInt[8]);\nreturn p.static_assert(\"a\");")

/-! The receiver binds to the first parameter without a written `comptime` mark, if one exists. -/
#guard retParam "fn f(T: Type) -> Nat { return T.data_bits(); }" == some (some 0)
#guard retParam "fn f(p: Bool) -> Bool { return p.resize(Bool); }" == some (some 1)
#guard retParam "fn f(T: Type) -> Nat { return T.list(); }" == some none
#guard retParam ("fn f(p: Nat) -> Nat { return p.g(1); }\n" ++
  "comptime fn g(comptime a: Nat, b: Nat) -> Nat { return b; }") == some (some 1)

/-! `S003`: the name of a receiver call is not a function there. The position is the name. -/
#guard fails (fnBody "return p.foo();") .S003 2 10
#guard message (fnBody "return p.foo();") == "`foo` is not declared"
#guard fails (fnBody "let h = 1;\nreturn p.h();") .S003 3 10
#guard fails ("const g: Nat = 1;\n" ++ fnBody "return p.g();") .S003 3 10
#guard message ("const g: Nat = 1;\n" ++ fnBody "return p.g();") ==
  "`g` is a constant, not a function; a receiver call `a.f()` names only a function, so " ++
    "write `g(a)` if `g` holds a function value, or name a function after the dot"
#guard fails ("const len: Nat = 1;\n" ++ fnBody "return p.len();") .S003 3 10
#guard fails ("module M() {}\n" ++ fnBody "return p.M();") .S003 3 10
#guard fails ("struct S {}\n" ++ fnBody "return p.S();") .S003 3 10
#guard fails (fnBody "return p.Bool();") .S003 2 10
#guard message (fnBody "return p.Bool();") ==
  "`Bool` is a type, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"
#guard fails (fnBody "return p.Reg();") .S003 2 10
#guard message (fnBody "return p.Reg();") ==
  "`Reg` is a type, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"
#guard fails (fnBody "return p.PortKey();") .S003 2 10
#guard message (fnBody "return p.PortKey();") ==
  "`PortKey` is a struct, not a function; a receiver call `a.f()` names only a function, so " ++
    "build a `PortKey` with its constructor, or name a function after the dot"

/-! `S003` in the receiver or an argument of a receiver call. The first error by position wins. -/
#guard fails (fnBody "return q.len();") .S003 2 8
#guard fails (fnBody "return q.foo();") .S003 2 8
#guard fails (fnBody "return p.foo(q);") .S003 2 10
#guard fails (fnBody "return p.len(q);") .S003 2 14
#guard fails (fnBody "return p.len().foo();") .S003 2 16

/-! The statements of the body of the first item. -/
def body (s : String) : List Resolve.Stmt :=
  match run s with
  | .ok items =>
    match items[0]? with
    | some (Resolve.Item.fn _ _ _ _ _ b) | some (Resolve.Item.module _ _ _ _ b _ _) => b
    | _ => []
  | .error _ => []

/-!
The call sites of a body count the call nodes and the receiver-call nodes from 0 in pre-order. A
node comes before its callee, its receiver, and its arguments. A call outside the body does not
shift them, and each body starts at 0.
-/
#guard body (fnBody "let a = len(p);\nreturn p.len(len(p));") matches
  [.local _ _ _ _ (.call _ _ _ 0), .ret _ (some (.method _ _ _ _ _ [.call _ _ _ 2] 1))]
#guard body (fnBody "return len(p).len();") matches
  [.ret _ (some (.method _ (.call _ _ _ 1) _ _ _ [] 0))]
#guard body ("fn f(x: UInt[len([1])]) -> Bool {\nreturn x.f(len(x));\n}") matches
  [.ret _ (some (.method _ _ _ _ _ [.call _ _ _ 1] 0))]
#guard body (fnBody "return UInt[8](p)(p);") matches
  [.ret _ (some (.call _ (.call _ _ _ 1) _ 0))]
#guard body ("module M() {\nlet a = len([1]);\n}\nfn g() -> Nat { return len([1]); }") matches
  [.local _ _ _ _ (.call _ _ _ 0)]

/-! The type of the first `const` item. -/
def constTy (s : String) : Option Resolve.TypeExpr :=
  match run s with
  | .ok items =>
    match items[0]? with
    | some (Resolve.Item.const _ _ t _) => some t
    | _ => none
  | .error _ => none

/-!
A function type resolves its parameter types and its result type, in a type and in an
expression. It keeps the `mut` mark of each parameter type. A local and a later item are visible
in it.
-/
#guard ok "fn f(g: fn (Bool, mut UInt[8]) -> Bool) -> Bool { return g(true); }"
#guard ok "fn f(comptime T: Type) -> Type { return fn (T, mut [T; 2]) -> (T, T); }"
#guard ok "const A: fn (T) -> fn () -> T = 1;\ntype T = Bool;"
#guard constTy "const A: fn (mut Bool, T) -> () = 1;\ntype T = Bool;" matches
  some (.fn _ [.mk true (.name _ _ (.type .bool)), .mk false (.name _ _ (.item 1))] (.unit _))
#guard body (fnBody "let h = fn (mut Bool) -> fn () -> Bool;\nreturn p;") matches
  [.local _ _ _ _ (.fnType _ [.mk true (.name _ _ (.type .bool))]
    (.fn _ [] (.name _ _ (.type .bool)))), _]
#guard body (fnBody "let h = (fn () -> Bool)[1];\nreturn p;") matches
  [.local _ _ _ _ (.index _ (.fnType _ [] _) [.num _ 1]), _]

/-! `S003` in a function type. The position is the name. -/
#guard fails "const A: fn (Foo) -> Bool = 1;" .S003 1 14
#guard fails "const A: fn () -> Foo = 1;" .S003 1 19
#guard fails "const A: fn (mut fn () -> Foo) -> Bool = 1;" .S003 1 27
#guard fails (fnBody "let h = fn (Foo) -> Bool;\nreturn p;") .S003 2 13
#guard fails (fnBody "let h = fn () -> Foo;\nreturn p;") .S003 2 18
#guard fails (fnBody "let h = fn (Bool, mut Foo) -> Bool;\nreturn p;") .S003 2 23
#guard fails "fn g() -> Nat { return 1; }\nconst A: fn (g) -> Bool = 1;" .S003 2 14
#guard message "fn g() -> Nat { return 1; }\nconst A: fn (g) -> Bool = 1;" == "`g` is not a type"
#guard fails "module M() {}\nconst A: fn () -> M = 1;" .S003 2 19

/-!
A function name as a value resolves to its item, also a generic function. A builtin resolves to
its prelude function. `Elab` reports a generic function and a builtin as values (`S010`). A
module is not a value.
-/
#guard retRef "fn f() -> Nat { let h = g; return h; }\nfn g() -> Nat { return 1; }" ==
  some (.local 0)
#guard body "fn f() -> Nat { let h = g; return h(); }\nfn g() -> Nat { return 1; }" matches
  [.local _ _ _ _ (.name _ _ (.item 1)), .ret _ (some (.call _ (.name _ _ (.local 0)) [] 0))]
#guard retRef "fn f() -> Nat { return g; }\nfn g(comptime N: Nat) -> Nat { return N; }" ==
  some (.item 1)
#guard retRef "fn f() -> Nat { return g; }\ncomptime fn g() -> Nat { return 1; }" ==
  some (.item 1)
#guard retRef "fn f() -> Nat { return len; }" == some (.fn .len)
#guard fails "fn f() -> Nat { return (M); }\nmodule M() {}" .S003 1 25

/-! Each pass reports its first error by position. -/
#guard fails (fnBody "return a + b;") .S003 2 8
#guard fails "fn f() -> Bool { let x = true; let x = true; return x; }\nconst f: Nat = 1;"
  .S002 1 36
#guard fails "const f: Nat = 1;\nfn f() -> Bool { let x = true; let x = true; return x; }"
  .S002 2 4

/-! The first statement of the body of the first module. -/
def firstStmt (s : String) : Option Resolve.Stmt :=
  match run s with
  | .ok items =>
    match items[0]? with
    | some (Resolve.Item.module _ _ _ _ b _ _) => b.head?
    | _ => none
  | .error _ => none

/-!
A `mem` declares its name as a local after `clock` and the parameters. Its word type and its
depth see only the earlier declarations.
-/
#guard ok (modBody "mem m: [UInt[W]; W + 1];
let x = m;")
#guard match firstStmt (modBody "mem m: [UInt[W]; 4];") with
  | some (.mem _ b (.index _ (.name _ _ (.type .uint)) [.name _ _ (.local 1)]) (.num _ 4) _) =>
    b.name.name == "m" && b.id == 2
  | _ => false
#guard fails (modBody "mem m: [T; 4];") .S003 2 9
#guard fails (modBody "mem m: [Bool; n];") .S003 2 15
#guard fails (modBody "mem m: [Bool; m];") .S003 2 15
#guard fails (modBody "wire m: Bool;
mem m: [Bool; 4];") .S002 3 5
#guard fails (modBody "mem m: [Bool; 4];
let m = 1;") .S002 3 5
#guard fails (modBody "mem W: [Bool; 4];") .S002 2 5

/-!
The prelude structs are struct items after the user items, with the `prelude` flag, in the order
of section 5.6. They are built already resolved, so a user `struct Bool`, `type Type`,
`struct String`, or `struct FieldInfo` does not change them. A field type refers to a prelude
struct by its index. The user items keep their indices.
-/
#guard (run "").toOption == some (preludeStructs 0).toArray
#guard preludeCount == 6
#guard (preludeStructs 0).map (·.name.name) ==
  ["ReadResponse", "FieldInfo", "TypeInfo", "VariantInfo", "PortKey", "PortInfo"]
#guard (run "struct Bool { x: UInt[2] }\ntype Type = UInt[3];").toOption.map (·.extract 2) ==
  some (preludeStructs 2).toArray
#guard (run "struct String {}\nstruct FieldInfo {}\nstruct List {}").toOption.map (·.extract 3) ==
  some (preludeStructs 3).toArray
#guard responseIndex (2 + preludeCount) == 2
/-! `preludeTypeNames` is the list of the prelude types, then of the prelude structs. -/
#guard preludeTypeNames ==
  prelude.filterMap (fun | (x, .type _) => some x | _ => none) ++
    (preludeStructs 0).map (·.name.name)
def listOf (x : String) (k : Nat) : Resolve.TypeExpr :=
  .index (Pos.root 0 0) (.name (Pos.root 0 0) "List" (.type .list))
    [.name (Pos.root 0 0) x (.item k)]
#guard match ((preludeStructs 2)[2]? : Option Resolve.Item) with
  | some (.struct _ x [] [_, f, _, _, _, v] none true) =>
    x.name == "TypeInfo" && f.ty == listOf "FieldInfo" 3 && v.ty == listOf "VariantInfo" 5
  | _ => false
#guard match ((preludeStructs 2)[5]? : Option Resolve.Item) with
  | some (.struct _ x [] [k, _, _, d] none true) =>
    x.name == "PortInfo" && k.ty == .name (Pos.root 0 0) "PortKey" (.item 6) &&
      d.ty == .name (Pos.root 0 0) "String" (.type .string)
  | _ => false
#guard match (run "struct Bool { x: UInt[2] }\ntype Type = UInt[3];").toOption with
  | some #[.struct _ _ [] _ none false, .alias .., .struct _ x [q] [d, v] none true, _, _, _, _,
      _] =>
    x.name == "ReadResponse" && q.mode == .comptime && q.name.id == 0 &&
      q.ty == .name (Pos.root 0 0) "Type" (.type .type) &&
      d.ty == .name (Pos.root 0 0) "T" (.local 0) &&
      v.ty == .name (Pos.root 0 0) "Bool" (.type .bool)
  | _ => false

/-! The prelude name `ReadResponse` refers to the item after the user items. A user item shadows
it. -/
#guard retRef "fn f() -> Type { return ReadResponse; }" == some (.item 1)
#guard retRef "fn f() -> Type { return ReadResponse; }\nstruct A {}" == some (.item 2)
#guard retRef "fn f() -> Type { return ReadResponse; }\nstruct ReadResponse {}" == some (.item 1)
#guard ok (fnBody "let r: ReadResponse[Bool] = ReadResponse[Bool](p, p);\nreturn r.valid;")
#guard fails (fnBody "return p.ReadResponse();") .S003 2 10

/-!
`read_port` and `write_port` are prelude functions without a `comptime` or `mut` parameter, so
the receiver binds to the first parameter. A user function with the name shadows them, also in
the receiver form.
-/
#guard retRef "fn f() -> Bool { return read_port; }" == some (.fn .readPort)
#guard retRef "fn f() -> Bool { return write_port; }" == some (.fn .writePort)
#guard retRef "fn f() -> Bool { return read_port; }\ncomptime fn read_port() -> Bool {}" ==
  some (.item 1)
#guard match users "fn f(x: Nat) -> Nat { return x.write_port(1, 2, 3); }" with
  | some #[.fn _ _ _ _ _ [.ret _ (some (.method _ _ _ (.fn .writePort) (some 0) _ _))]] =>
    true
  | _ => false
#guard match users ("fn f(x: Nat) -> Nat { return x.write_port(); }\n" ++
    "fn write_port(a: Nat) -> Nat { return a; }") with
  | some #[.fn _ _ _ _ _ [.ret _ (some (.method _ _ _ (.item 1) (some 0) _ _))], _] => true
  | _ => false

/-! `diagnostic` is a prelude function of slice 2, and a user function with the name shadows it. -/
#guard retRef "fn f() -> Bool { return diagnostic; }" == some (.fn .diagnostic)
#guard retRef "fn f() -> Bool { return diagnostic; }\nfn diagnostic() -> Bool {}" ==
  some (.item 1)

/-!
Enums (slice 3, section 5.6). An enum item is a type name and a name in an expression. A variant
path resolves its first part by the ordinary scoping to an enum item, and its second part to a
variant. `E::V` and `E::V(args)` are one `variant` node with the item and the variant index.
-/
def ops : String := "enum Op: UInt[2] { Add = 0, Load(UInt[8]) = 1 }\n"

#guard ok (ops ++ "fn f(x: UInt[8]) -> Op { let a: Op = Op::Add; return Op::Load(x); }")
#guard ok "fn f() -> UInt[1] { return E::A; }\nenum E: UInt[1] { A = 0 }"
#guard ok "enum E: UInt[1] {}"
#guard retRef ("fn f() -> Bool { return Op; }\n" ++ ops) == some (.item 1)
#guard match users (ops ++ "fn f(x: UInt[8]) -> Op { return Op::Load(x); }") with
  | some #[_, .fn _ _ _ _ _ [.ret _ (some (.variant _ _ _ 0 1 [.name _ _ (.local 0)] true))]] =>
    true
  | _ => false
#guard match users (ops ++ "fn f() -> Op { return Op::Add; }") with
  | some #[_, .fn _ _ _ _ _ [.ret _ (some (.variant _ _ _ 0 0 [] false))]] => true
  | _ => false

/-! A call of a path keeps its call site, so a later call gets the next site. -/
#guard match users (ops ++ "fn f(x: UInt[8]) -> Op { return g(Op::Load(g(x))); }\n" ++
    "fn g(x: UInt[8]) -> UInt[8] { return x; }") with
  | some #[_, .fn _ _ _ _ _ [.ret _ (some (.call _ _ [.variant _ _ _ _ _ [.call _ _ _ 2] _] 0))],
      _] => true
  | _ => false

/-! `S002`: a second variant with one name in one enum, at its name. -/
#guard fails "enum E: UInt[1] { A = 0, B = 1, A = 1 }" .S002 1 33
#guard message "enum E: UInt[1] { A = 0, A = 1 }" ==
  "the variant `A` is already declared in this enum; rename one of the two variants"
#guard ok "enum E: UInt[1] { A = 0 }\nenum F: UInt[1] { A = 0 }"
#guard fails (ops ++ "fn Op() -> Bool {}") .S002 2 4

/-! `S003`: a second part that names no variant, at the second part. -/
#guard fails (ops ++ "fn f() -> Op { return Op::Mul; }") .S003 2 27
#guard message (ops ++ "fn f() -> Op { return Op::Mul; }") ==
  "`Op` has no variant `Mul`; use a variant that `Op` declares"

/-!
`S003`: a first part that is not an enum item or an import, at the start of the path, with the
text of section 6.2. This holds for a struct, a function, a module, a prelude name, and a name
with no declaration. A `type` alias of an enum is not an enum item (U2).
-/
#guard message (ops ++ "fn f() -> Op { return foo::x; }") ==
  "`foo` is not an enum, an import, or a file of this package, so `foo::x` names nothing; " ++
    "use the name of an enum, an import, or a file"
#guard fails (ops ++ "fn f() -> Op { return foo::x; }") .S003 2 23
#guard fails "struct S { a: Bool }\nfn f() -> S { return S::a; }" .S003 2 22
#guard fails "fn f() -> Bool { return f::a; }" .S003 1 25
#guard fails "module M() {}\nfn f() -> Bool { return M::a; }" .S003 2 25
#guard fails "fn f() -> Bool { return Bool::A; }" .S003 1 25
#guard fails (ops ++ "type A = Op;\nfn f() -> Op { return A::Add; }") .S003 3 23
#guard message (ops ++ "type A = Op;\nfn f() -> Op { return A::Add; }") ==
  "`A` is not an enum, an import, or a file of this package, so `A::Add` names nothing; " ++
    "use the name of an enum, an import, or a file"

/-!
The rule "Head of a path" (F83): a local or a parameter does not hide an enum item in a path.
-/
#guard ok (ops ++ "fn f(Op: Nat) -> Nat { return Op::Add; }")
#guard ok (ops ++ "fn f() -> Op { let Op = 1; return Op::Add; }")
#guard ok (ops ++ "fn f() -> Op { { let Op = 1; } return Op::Add; }")

/-! The tag type, the payload types, and the tag values resolve in the item scope. -/
#guard fails "enum E: T { A = 0 }" .S003 1 9
#guard fails "enum E: UInt[1] { A(Q) = 0 }" .S003 1 21
#guard fails "enum E: UInt[1] { A = N }" .S003 1 23
#guard ok "const N: Nat = 1;\nstruct S { a: Bool }\nenum E: UInt[N] { A(S, E) = N }"

/-! Pass 2 comes before pass 3: an `S002` wins over an earlier `S003`. -/
#guard fails "fn f() -> Bool { return q; }\nconst f: Nat = 1;" .S002 2 7
#guard fails (fnBody "let y = q;\nlet y = p;\nreturn y;") .S002 3 5
#guard fails "const A: Foo = 1;\nmodule M() {\nwire a: Bool;\nwire a: Bool;\n}" .S002 4 6

/-!
The walk is linear and its stack follows the syntax depth. These inputs are at the default
syntax depth or hold many statements in one scope.
-/
def lets (n : Nat) : String :=
  String.join ((List.range n).map fun i => s!"let x{i} = p;\n")
def blocks (n : Nat) : String := "".pushn '{' n ++ "let a = p;" ++ "".pushn '}' n
def chain (n : Nat) : String := " + ".intercalate (List.replicate n "p")

#guard ok (fnBody (lets 20000 ++ "return p;"))
#guard fails (fnBody (lets 20000 ++ "let x0 = p;\nreturn p;")) .S002 20002 5
#guard ok (fnBody (blocks 4094 ++ "\nreturn p;"))
#guard ok (fnBody ("return " ++ chain 4096 ++ ";"))
#guard ok (fnBody (String.join (List.replicate 20000 "{ let a = p; }\n") ++ "return p;"))

/-!
A `match` (slice 3, section 5.6) resolves its scrutinee, then each arm. The path of a variant
pattern resolves as a variant path in an expression. The binders of a pattern are locals in a new
scope that holds only the value of their arm. `arms s` puts the arms `s` on line 3, from
column 20.
-/
def pair : String := "enum Op: UInt[2] { Add = 0, Load(UInt[8]) = 1, Pair(Bool, UInt[4]) = 2 }\n"
def arms (s : String) : String :=
  pair ++ "fn f(x: Op, p: UInt[8]) -> UInt[8] {\nreturn match (x) { " ++ s ++ " };\n}"

/-! The arms of the `match` in the `return` of `f`. -/
def matchArms (s : String) : Option (List Resolve.Arm) :=
  match run s with
  | .ok items =>
    match items[1]? with
    | some (Resolve.Item.fn _ _ _ _ _ [.ret _ (some (.«match» _ _ as))]) => some as
    | _ => none
  | .error _ => none

#guard ok (arms "Op::Add => p, Op::Load(v) => v, Op::Pair(_, w) => p, -1 => 0, true => 0, _ => 0")
#guard ok (arms "Op::Pair(_, _) => p, Op::Add() => p, _ => 0")
#guard ok (arms "Op::Load(v) => v, Op::Pair(_, v) => p, _ => 0")

/-! A variant pattern holds its enum item, its variant, and a binder or `_` for each place. -/
#guard match matchArms (arms "Op::Pair(_, w) => w, _ => 0") with
  | some [.mk [.variant _ _ _ 0 2 [none, some ⟨_, 2⟩]] (.name _ _ (.local 2)), .mk [.wild _] _] =>
    true
  | _ => false

/-! A binder shadows a parameter, and its scope ends with its arm. -/
#guard match matchArms (arms "Op::Load(p) => p, _ => p") with
  | some [.mk _ (.name _ _ (.local 2)), .mk _ (.name _ _ (.local 1))] => true
  | _ => false
#guard fails (arms "Op::Load(v) => v, _ => v") .S003 3 43
#guard fails (pair ++ "fn f(x: Op) -> UInt[8] {\n" ++
  "let a = match (x) { Op::Load(v) => v, _ => 0 };\nreturn v;\n}") .S003 4 8

/-! A nested `match` opens its own scopes. An inner binder shadows an outer binder. -/
#guard ok (arms "Op::Load(v) => match (x) { Op::Load(v) => v, _ => v }, _ => 0")

/-! The path resolves before the binders, so a binder can have the name of the enum. -/
#guard ok (arms "Op::Load(Op) => Op, Op::Add => p, _ => 0")

/-! `S002`: two binders with one name in one pattern, at the second binder. -/
#guard fails (arms "Op::Pair(a, a) => p, _ => 0") .S002 3 32
#guard message (arms "Op::Pair(a, a) => p, _ => 0") == "`a` is already declared in this scope"

/-! `S003` of a pattern path, with the texts of a variant path in an expression. -/
#guard fails (arms "Op::Mul => p, _ => 0") .S003 3 24
#guard message (arms "Op::Mul => p, _ => 0") ==
  "`Op` has no variant `Mul`; use a variant that `Op` declares"
#guard fails (arms "p::Add => 0, _ => 0") .S003 3 20
#guard message (arms "p::Add => 0, _ => 0") ==
  "`p` is not an enum, an import, or a file of this package, so `p::Add` names nothing; " ++
    "use the name of an enum, an import, or a file"
#guard ok (pair ++ "fn f(x: Op) -> UInt[8] {\nlet Op = 1;\n" ++
  "return match (x) { Op::Add => 0 };\n}")
#guard fails (arms "_ => q") .S003 3 25
#guard fails (pair ++ "fn f(x: Op) -> UInt[8] {\nreturn match (q) { _ => 0 };\n}") .S003 3 15

/-! Pass 2 comes before pass 3 in a `match` too. -/
#guard fails (arms "Op::Mul => q, Op::Pair(a, a) => 0") .S002 3 46

/-!
A binder in a signature is no parameter, so it does not make a function generic. A parameter in
the same position does.
-/
def genericFn (s : String) : Option Bool :=
  match run s with
  | .ok items =>
    match items[1]? with
    | some (Resolve.Item.fn _ _ _ ps r _) => some (generic ps r)
    | _ => none
  | .error _ => none

#guard genericFn (pair ++ "fn g(y: UInt[match (Op::Load(8)) { Op::Load(v) => v, _ => 1 }]) " ++
  "-> Bool { return true; }") == some false
#guard genericFn (pair ++ "fn g(n: Nat, y: UInt[match (n) { _ => n }]) -> Bool { return true; }") ==
  some true

/-!
A name in the operands of a builtin in a type counts too (section 5.1). This holds in the result
type and in a parameter type, also inside another type form. A builtin in a type that names no
parameter does not make a function generic.
-/
#guard genericFn (pair ++ "fn g(x: UInt[8]) -> @TypeOf(x) { return x; }") == some true
#guard genericFn (pair ++ "fn g(x: UInt[8]) -> [@TypeOf(x); 2] { return [x, x]; }") == some true
#guard genericFn (pair ++ "fn g(x: UInt[8], y: @TypeOf(x)) -> Bool { return true; }") == some true
#guard genericFn (pair ++ "fn g(t: Type) -> @Struct([FieldInfo(\"a\", t)]) { return true; }") ==
  some true
#guard genericFn (pair ++ "fn g(x: UInt[8]) -> @Struct([FieldInfo(\"a\", Op)]) { return x; }") ==
  some false

/-!
Port families (section 5.6). The first indexed declaration of a name gives one family binder in
the scope of the body. A loop declares the entries, and a later loop selects them (F35). The
implicit `clock` is the local 0 and `W` the local 1, so the family takes the local 2 before the
loop value `i`.
-/
def familyLoops : String :=
  modBody ("comptime for i in 0..2 {\ninput req[i]: Bool;\n}\noutput o: Bool;\n" ++
    "comptime for j in 0..2 {\no := req[j];\n}")

#guard match users familyLoops with
  | some #[.module _ _ _ _
      [.ctFor _ ⟨_, 3⟩ _ _ [.input _ ⟨_, 2⟩ (.indexed (.name _ _ (.local 3))) _ _],
      .output _ ⟨_, 4⟩ .scalar _ _,
      .ctFor _ ⟨_, 5⟩ _ _ [.connect _ _ (.index _ (.name _ _ (.family 2 true)) _)]] _ _] => true
  | _ => false

/-! Each indexed declaration of a name, at each depth, takes the one family binder. -/
#guard match users (modBody "output g[0]: Bool;\n{\noutput g[1]: Bool;\n}\noutput g[2]: Bool;") with
  | some #[.module _ _ _ _ [.output _ ⟨_, 2⟩ _ _ _, .block _ [.output _ ⟨_, 2⟩ _ _ _],
      .output _ ⟨_, 2⟩ _ _ _] _ _] => true
  | _ => false

/-! A use before the first declaration resolves. Its key is `S013` at run time. -/
#guard match users (modBody "output o: Bool;\no := req[0];\ninput req[0]: Bool;") with
  | some #[.module _ _ _ _ [_, .connect _ _ (.index _ (.name _ _ (.family 2 true)) _), _] _ _] =>
    true
  | _ => false

/-! Two entries of one family in one block are no second declaration. -/
#guard ok (modBody "input req[0]: Bool;\ninput req[1]: Bool;")

/-! A `let` in a nested block without an indexed declaration of the name shadows the family. -/
#guard match users (modBody "input req[0]: Bool;\n{\nlet req = 1;\nlet y = req;\n}") with
  | some #[.module _ _ _ _ [_, .block _ [_, .local _ _ _ _ (.name _ _ (.local 3))]] _ _] => true
  | _ => false

/-!
In a `comptime fn`, an indexed port declares a local at its statement, and `Check` reports it
(`S006`).
-/
#guard match users "comptime fn f(p: Bool) -> Bool {\ninput req[0]: Bool;\nreturn p;\n}" with
  | some #[.fn _ _ _ _ _ [.input _ ⟨_, 1⟩ (.indexed _) _ _, _]] => true
  | _ => false

/-! `S002` "Family and scalar port", at the later name, at any depth, in each order. -/
#guard fails (modBody "input req: Bool;\n{\ninput req[0]: Bool;\n}") .S002 4 7
#guard message (modBody "input req: Bool;\n{\ninput req[0]: Bool;\n}") ==
  "`req` names a port family and a scalar port, here and at 2:7; use one form for the name"
#guard fails (modBody "{\ninput req[0]: Bool;\n}\noutput req: Bool;") .S002 5 8
#guard message (modBody "{\ninput req[0]: Bool;\n}\noutput req: Bool;") ==
  "`req` names a port family and a scalar port, here and at 3:7; use one form for the name"
#guard fails (modBody "comptime if (true) {\ninput req: Bool;\n}\noutput req[0]: Bool;") .S002 5 8

/-! `S002` "Family with two directions", at the first entry of the second direction. -/
#guard fails (modBody "input req[0]: Bool;\ncomptime if (true) {\noutput req[1]: Bool;\n}")
  .S002 4 8
#guard message (modBody "input req[0]: Bool;\ncomptime if (true) {\noutput req[1]: Bool;\n}") ==
  "the port family `req` has an input entry and an output entry, here and at 2:7; give the " ++
    "entries of one direction another name"

/-! A family and another name of the body scope: the ordinary `S002` at the later name. -/
#guard fails "module M(comptime req: Nat) {\ninput req[0]: Bool;\n}" .S002 2 7
#guard message "module M(comptime req: Nat) {\ninput req[0]: Bool;\n}" ==
  "`req` is already declared in this scope"
#guard fails (modBody "let req = 1;\n{\ninput req[0]: Bool;\n}") .S002 4 7
#guard fails (modBody "{\ninput req[0]: Bool;\n}\nlet req = 1;") .S002 5 5
#guard fails (modBody "let req = 1;\ninput req[0]: Bool;") .S002 3 7

/-!
An indexed declaration declares its name in its own block too, so another declaration of the
name in that block is `S002` in each order. The loop value and the loop body share one scope.
-/
#guard fails (modBody "{\nlet req = 1;\ninput req[0]: Bool;\n}") .S002 4 7
#guard message (modBody "{\nlet req = 1;\ninput req[0]: Bool;\n}") ==
  "`req` is already declared in this scope"
#guard fails (modBody "{\ninput req[0]: Bool;\nlet req = 1;\n}") .S002 4 5
#guard message (modBody "{\ninput req[0]: Bool;\nlet req = 1;\n}") ==
  "`req` is already declared in this scope"
#guard fails (modBody "comptime for req in 0..2 {\ninput req[req]: Bool;\n}") .S002 3 7

/-!
The walk also runs on the body of a `fn` without `comptime` (section 5.6). A family of a helper
has the scope of the helper body: a loop declares the entries, and a later statement selects one.
The parameter `p` is the local 0, so the family takes the local 1 before the loop value.
-/
#guard match users (fnBody "comptime for i in 0..2 {\ninput req[i]: Bool;\n}\nreturn req[0];") with
  | some #[.fn _ false _ _ _ [.ctFor _ ⟨_, 2⟩ _ _ [.input _ ⟨_, 1⟩ (.indexed _) _ _],
      .ret _ (some (.index _ (.name _ _ (.family 1 true)) _))]] => true
  | _ => false

/-! A use before the first declaration resolves in a helper too. -/
#guard match users (fnBody "let x = req[0];\ninput req[0]: Bool;\nreturn p;") with
  | some #[.fn _ _ _ _ _ [.local _ _ _ _ (.index _ (.name _ _ (.family 1 true)) _), _, _]] => true
  | _ => false

/-! A helper body has the collisions of a module body, at the later name. -/
#guard fails (fnBody "input req: Bool;\n{\ninput req[0]: Bool;\n}\nreturn p;") .S002 4 7
#guard message (fnBody "input req: Bool;\n{\ninput req[0]: Bool;\n}\nreturn p;") ==
  "`req` names a port family and a scalar port, here and at 2:7; use one form for the name"
#guard fails (fnBody "input req[0]: Bool;\noutput req[1]: Bool;\nreturn p;") .S002 3 8
#guard fails (fnBody "let req = 1;\ninput req[0]: Bool;\nreturn p;") .S002 3 7
#guard fails "fn f(req: Bool) -> Bool {\ninput req[0]: Bool;\nreturn req;\n}" .S002 2 7

/-!
The module body cannot select a family that only a helper declares. There, the name has no
declaration, so it is `S003`.
-/
#guard fails ("fn lane() -> Nat {\ninput req[0]: Bool;\nreturn 0;\n}\n" ++
  "module M() {\nlet x = lane();\nlet y = req[0];\n}") .S003 7 9

/-!
A port with an `as` key is no port name of the walk. Its binder is a name of the body only, so a
family with the name of the binder is the ordinary `S002`.
-/
#guard fails (modBody "input req: Bool as \"x\";\ninput req[0]: Bool;") .S002 3 7
#guard message (modBody "input req: Bool as \"x\";\ninput req[0]: Bool;") ==
  "`req` is already declared in this scope"
#guard fails (fnBody "input req[0]: Bool;\noutput req: Bool as \"x\";\nreturn p;") .S002 3 8

/-! The operands of a builtin resolve as expressions: an unknown name in one is `S003`. -/
#guard ok (fnBody "let x = 1;\nlet t = @TypeOf(x);\nlet y = @field(x, \"a\");\nreturn p;")
#guard fails (fnBody "let t = @TypeOf(q);\nreturn p;") .S003 2 17
#guard fails (fnBody "let y = @field(p, k);\nreturn p;") .S003 2 19
#guard match run "fn f(x: Nat) -> Nat { return @field(x, 0); }" with
  | .ok items => match items[0]? with
    | some (Resolve.Item.fn _ _ _ _ _
        [.ret _ (some (.builtin (.atField _ (.name _ "x" (.local _)) (.num _ 0))))]) => true
    | _ => false
  | .error _ => false

/-! The argument of `@typeInfo` resolves as an expression. -/
#guard ok (fnBody "let t = @typeInfo(UInt[8]);\nreturn p;")
#guard fails (fnBody "let t = @typeInfo(Q);\nreturn p;") .S003 2 19
#guard match run "fn f(x: Nat) -> Nat { return @typeInfo(Nat); }" with
  | .ok items => match items[0]? with
    | some (Resolve.Item.fn _ _ _ _ _
        [.ret _ (some (.builtin (.typeInfo _ (.name _ "Nat" _))))]) => true
    | _ => false
  | .error _ => false

/-!
The argument of `@Struct` resolves as an expression, and so does a builtin in a type position: the
type node holds the resolved builtin.
-/
#guard ok (fnBody "let t = @Struct([]);\nreturn p;")
#guard fails (fnBody "let t = @Struct(Q);\nreturn p;") .S003 2 17
#guard fails (fnBody "let t: @TypeOf(q) = 1;\nreturn p;") .S003 2 16
#guard match run "fn f(x: Nat) -> @TypeOf(x) { return @Struct(x); }" with
  | .ok items => match items[0]? with
    | some (Resolve.Item.fn _ _ _ _ (.builtin (.typeOf _ (.name _ "x" (.local _))))
        [.ret _ (some (.builtin (.atStruct _ (.name _ "x" (.local _)))))]) => true
    | _ => false
  | .error _ => false

/-! The operand of `@ports` resolves as an expression, also in a type position. -/
#guard ok (fnBody "let u = 1;\nlet t = @ports(u);\nreturn p;")
#guard fails (fnBody "let t = @ports(q);\nreturn p;") .S003 2 16
#guard fails (fnBody "let t: @ports(q) = 1;\nreturn p;") .S003 2 15
#guard match run "fn f(x: Nat) -> @ports(x) { return @ports(x); }" with
  | .ok items => match items[0]? with
    | some (Resolve.Item.fn _ _ _ _ (.builtin (.ports _ (.name _ "x" (.local _))))
        [.ret _ (some (.builtin (.ports _ (.name _ "x" (.local _)))))]) => true
    | _ => false
  | .error _ => false

/-!
Slice 5: imports, `pub`, and paths across packages (section 5.6). `ws` is a workspace of the root
text and the packages. The root has the alias `axi` of the package 0, the file 1, unless the test
gives other aliases.
-/
def pkg (n s : String) (aliases : List (String × Nat) := []) : Package.Pkg String :=
  ⟨⟨n, "1.0.0", "src", "0"⟩, n ++ ".si", aliases.foldl (fun m (k, v) => m.insert k v) {},
    #[{ file := s }]⟩

def ws (root : String) (pkgs : List (Package.Pkg String))
    (aliases : List (String × Nat) := [("axi", 0)]) : Package.Workspace String :=
  { root := #[{ file := root }], aliases := aliases.foldl (fun m (k, v) => m.insert k v) {},
    packages := pkgs.toArray }

def runW (w : Package.Workspace String) : Except Error (Array Resolve.Item) := do
  resolve (← w.mapM fun file s => Parse.parseSource defaultSyntaxDepth s file)

def okW (w : Package.Workspace String) : Bool := (runW w).toBool

def failsW (w : Package.Workspace String) (code : ErrorCode) (file line col : Nat) : Bool :=
  match runW w with
  | .error e => e.code == code && e.pos == ⟨file, line, col⟩
  | .ok _ => false

def messageW (w : Package.Workspace String) : String :=
  match runW w with
  | .error e => e.msg
  | .ok _ => ""

def axi : Package.Pkg String :=
  pkg "axi" ("pub fn g() -> Bool { return true; }\nfn h() -> Bool { return true; }\n" ++
    "pub enum E: UInt[1] { V = 0 }\npub struct S { a: Bool }\npub module M() {}\n" ++
    "pub type T = Bool;")

/-! A path names a `pub` item of a package: a value, a type, a variant, and a module. -/
#guard okW (ws "import axi as a;\nfn f() -> Bool { return a::g(); }" [axi])
#guard okW (ws "import axi as a;\nfn f(x: a::S) -> a::E { return a::E::V; }" [axi])
#guard okW (ws "import axi as a;\nfn f(x: a::T) -> a::E { return a::E::V(); }" [axi])
#guard okW (ws "import axi as a;\nmodule Top() {\ninstance u = a::M();\n}" [axi])
#guard okW (ws "import axi as a;\nfn f(x: a::E) -> Bool {\nreturn match (x) { a::E::V => true };\n}"
  [axi])
#guard okW (ws "pub fn f() -> Bool { return true; }" [])
#guard okW (ws "import axi as a;\nimport axi as b;" [axi])

/-! The item of a package resolves to its index in the one item array. -/
#guard match runW (ws "import axi as a;\nfn f() -> Bool { return a::g(); }" [axi]) with
  | .ok items => match items[1]? with
    | some (Resolve.Item.fn _ _ _ _ _ [.ret _ (some (.call _ (.name _ "a::g" (.item 2)) [] _))]) =>
      true
    | _ => false
  | .error _ => false

/-! `S003` "Unknown dependency" at the dependency of the import. -/
#guard failsW (ws "import foo as a;" [axi]) .S003 0 1 8
#guard messageW (ws "import foo as a;" [axi]) ==
  "`foo` is not a dependency of this package; add it to the aliases of the package in the " ++
    "dependency map"
#guard failsW (ws "fn f() -> Bool { return true; }" [pkg "axi" "import axi as a;"]) .S003 1 1 8

/-! `S003` "No item in the package" and "Private item" at the second part. -/
#guard failsW (ws "import axi as a;\nfn f() -> Bool { return a::k(); }" [axi]) .S003 0 2 28
#guard messageW (ws "import axi as a;\nfn f() -> Bool { return a::k(); }" [axi]) ==
  "the package `axi` has no item `k`; use an item that `axi` declares"
#guard failsW (ws "import axi as a;\nfn f() -> Bool { return a::h(); }" [axi]) .S003 0 2 28
#guard messageW (ws "import axi as a;\nfn f() -> Bool { return a::h(); }" [axi]) ==
  "`h` is private to the package `axi`; mark it `pub` in `axi`, or use a `pub` item"
#guard failsW (ws "import axi as a;\nfn f(x: a::k) -> Bool { return true; }" [axi]) .S003 0 2 12

/-! An import alias of a package is no item of a path: no re-export. -/
#guard failsW (ws "import axi as a;\nfn f() -> Bool { return a::c::g(); }"
  [pkg "axi" "import bus as c;" [("bus", 1)], pkg "bus" "pub fn g() -> Bool { return true; }"])
  .S003 0 2 28
#guard messageW (ws "import axi as a;\nfn f() -> Bool { return a::c::g(); }"
  [pkg "axi" "import bus as c;" [("bus", 1)], pkg "bus" "pub fn g() -> Bool { return true; }"]) ==
  "the package `axi` has no item `c`; use an item that `axi` declares"

/-! A path of three parts names a variant of an enum of a package. -/
#guard failsW (ws "import axi as a;\nfn f() -> a::E { return a::E::W; }" [axi]) .S003 0 2 31
#guard messageW (ws "import axi as a;\nfn f() -> a::E { return a::E::W; }" [axi]) ==
  "`a::E` has no variant `W`; use a variant that `a::E` declares"
#guard failsW (ws "import axi as a;\nfn f() -> Bool { return a::S::V; }" [axi]) .S003 0 2 25
#guard messageW (ws "import axi as a;\nfn f() -> Bool { return a::S::V; }" [axi]) ==
  "`a::S` is not an enum, an import, or a file of this package, so `a::S::V` names nothing; " ++
    "use the name of an enum, an import, or a file"

/-! `S002` "Second import alias" at the later name, with the position of the earlier one. -/
#guard failsW (ws "import axi as a;\nimport axi as a;" [axi]) .S002 0 2 15
#guard messageW (ws "import axi as a;\nimport axi as a;" [axi]) ==
  "`a` is declared here and at 1:15; rename the import alias or the item"
#guard failsW (ws "const a: Bool = true;\nimport axi as a;" [axi]) .S002 0 2 15
#guard failsW (ws "import axi as a;\nconst a: Bool = true;" [axi]) .S002 0 2 7

/-! An import alias is no value and no type. -/
#guard messageW (ws "import axi as a;\nfn f() -> Bool { return a; }" [axi]) ==
  "`a` is not a value; an import alias names a package, so use it in a path `a::x`"

/-!
`std::prelude` (section 5.6, #208). Without a declaration of `std`, the path `std::prelude::x`
gives the prelude declaration of `x` in an expression, a call, a type, and an `Instance`. The node
prints as the whole path.
-/

#guard retRef "fn f() -> Bool { return std::prelude::read; }" == some (.fn .read)

#guard ok "fn f() -> UInt[8] { return std::prelude::resize(std::prelude::UInt[8], 3); }"

#guard ok
  "fn f(x: std::prelude::ReadResponse[UInt[8]]) -> std::prelude::Bool { return true; }"

#guard ok "module C() {}\nfn f(x: std::prelude::Instance[C]) -> Bool { return true; }"

#guard match run "fn f(x: std::prelude::FieldInfo) -> Bool { return true; }" with
  | .ok items => match items[0]? with
    | some (Resolve.Item.fn _ _ _ [p] _ _) =>
      p.ty == .name (Pos.root 1 9) "std::prelude::FieldInfo" (.item 2)
    | _ => false
  | .error _ => false

#guard match run "fn f() -> Bool { return std::prelude::len([true]) == 1; }" with
  | .ok items => match items[0]? with
    | some (Resolve.Item.fn _ _ _ _ _
        [.ret _ (some (.binary _ _ (.call _ (.name _ "std::prelude::len" (.fn .len)) _ _) _))]) =>
      true
    | _ => false
  | .error _ => false

/-!
The rule "Head of a path" (F83): an import alias or an enum `std` shadows the package in a
path. A local, a parameter, or another item `std` does not. The path then gets the rules of the
alias or the enum. The prelude names without a path stay visible.
-/

#guard ok "fn f(std: Bool) -> Bool { return std::prelude::read; }"

#guard ok "struct std { a: Bool }\nfn f() -> Bool { return std::prelude::read; }"

#guard ok "enum std: UInt[1] { prelude = 0 }\nfn f() -> std { return std::prelude; }"

#guard ok "fn std() -> Bool { return true; }\nfn f() -> Bool { return len([std()]) == 1; }"

#guard okW (ws "import axi as std;\nfn f() -> Bool { return std::g(); }" [axi])
#guard failsW (ws "import axi as std;\nfn f() -> Bool { return std::prelude::read; }" [axi])
  .S003 0 2 30

/-!
`S003` "No item in the package" with `{p}` = `std` at the second part: `std::x`, `std::y::x` with
`y` not `prelude`, and `std::prelude`. A name that is no item of `std::prelude` has it at that
name. `std` is no item of it.
-/

#guard fails "fn f() -> Bool { return std::x; }" .S003 1 30

#guard message "fn f() -> Bool { return std::x; }" ==
  "the package `std` has no item `x`; use an item that `std` declares"

#guard fails "fn f() -> Bool { return std::foo::x; }" .S003 1 30

#guard message "fn f() -> Bool { return std::foo::x; }" ==
  "the package `std` has no item `foo`; use an item that `std` declares"

#guard fails "fn f() -> Bool { return std::prelude; }" .S003 1 30

#guard message "fn f() -> Bool { return std::prelude; }" ==
  "the package `std` has no item `prelude`; use an item that `std` declares"

#guard fails "fn f() -> Bool { return std::prelude::foo; }" .S003 1 39

#guard message "fn f() -> Bool { return std::prelude::foo; }" ==
  "the package `std` has no item `foo`; use an item that `std` declares"

#guard fails "fn f() -> Bool { return std::prelude::std; }" .S003 1 39

#guard message "fn f() -> Bool { return std::prelude::std; }" ==
  "the package `std` has no item `std`; use an item that `std` declares"

#guard fails "fn f() -> Bool { return std::ReadResponse(); }" .S003 1 30

#guard message "fn f() -> Bool { return std::ReadResponse(); }" ==
  "the package `std` has no item `ReadResponse`; use an item that `std` declares"

#guard ok "fn f(x: std::prelude::Domain) -> Bool { return std::prelude::reset(x); }"

#guard fails "fn f(x: std::Bool) -> Bool { return true; }" .S003 1 14

#guard fails "fn f(x: Bool) -> Bool {\nreturn match (x) { std::foo::V => true };\n}" .S003 2 25

#guard fails "module Top() {\ninstance u = std::foo::M();\n}" .S003 2 19

/-!
A prelude declaration through `std::prelude` keeps its kind. A function is no type, a type is no
module, and no path of `std` is a variant of a pattern.
-/

#guard fails "fn f(x: std::prelude::len) -> Bool { return true; }" .S003 1 9

#guard message "fn f(x: std::prelude::len) -> Bool { return true; }" ==
  "`std::prelude::len` is not a type"

#guard fails "module Top() {\ninstance u = std::prelude::Bool();\n}" .S003 2 14

#guard message "module Top() {\ninstance u = std::prelude::Bool();\n}" ==
  "`std::prelude::Bool` is not a module"

#guard fails "fn f(x: Bool) -> Bool {\nreturn match (x) { std::prelude::read => true };\n}"
  .S003 2 20

#guard message
    "fn f(x: Bool) -> Bool {\nreturn match (x) { std::prelude::read => true };\n}" ==
  "`std::prelude::read` is not a variant; a pattern names a variant, for example `E::V`"

/-! Outside a path, the name `std` gets the texts of an import alias. -/

#guard fails "fn f() -> Bool { return std; }" .S003 1 25

#guard message "fn f() -> Bool { return std; }" ==
  "`std` is not a value; an import alias names a package, so use it in a path `std::x`"

#guard fails "fn f(x: std) -> Bool { return true; }" .S003 1 9

#guard message "fn f(x: std) -> Bool { return true; }" == "`std` is not a type"

#guard fails "module Top() {\ninstance u = std();\n}" .S003 2 14

#guard message "module Top() {\ninstance u = std();\n}" == "`std` is not a module"

#guard fails "fn f(x: Bool) -> Bool { return x.std(); }" .S003 1 34

#guard message "fn f(x: Bool) -> Bool { return x.std(); }" ==
  "`std` names a package, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function of its package by a path, as in `a.std::prelude::f()`"

#guard ok "const std: Bool = true;\nfn f() -> Bool { return std; }"

/-!
An extern key needs an extern entry in the map (slice 5b): else `S003` "Unknown extern key" at the
string. A file without a map has no extern entry.
-/
def sram : String := "extern module Sram() domains(clk) = \"v::sram\" {\ninput a: Bool;\n}"
def withSram (root : String) : Package.Workspace String :=
  { root := #[{ file := root }], externs := ({} : Package.Externs).insert "v::sram"
      { key := "v::sram", keyPos := default, name := "sram", namePos := default, clock := none,
        reset := none, deps := #[] } }
#guard fails sram .S003 1 37
#guard message sram ==
  "the dependency map has no extern `\"v::sram\"`; add the key to the map, or use a key that " ++
  "the map lists"
#guard okW (withSram sram)
#guard failsW (withSram (sram ++ "\nextern module B() = \"v::b\" {}")) .S003 0 4 21
/-! The extern binds its domain as a module does, and its body resolves in its scope. -/
#guard failsW (withSram ("extern module S() domains(d) = \"v::sram\" {\ninput a: T;\n}"))
  .S003 0 2 10
#guard okW (withSram ("extern module S() = \"v::sram\" {\nlet w = 8;\n" ++
  "input a: UInt[w];\n}\nmodule M() {\ninstance u = S();\n}"))
/-!
ADR 0046: the function of a receiver call can be a path. The path resolves as the callee path of
a plain call, and its target must be a function. `rcv` has a `pub` item of each kind. The line 2
of the root starts with `fn g(p: Bool) -> Bool { return p.`. Thus the callee starts at column 34.
-/
def rcv : Package.Pkg String :=
  pkg "axi" ("pub fn f(x: Bool) -> Bool { return x; }\nfn h(x: Bool) -> Bool { return x; }\n" ++
    "pub enum E: UInt[1] { V = 0 }\npub struct S { a: Bool }\npub module M() {}\n" ++
    "pub type T = Bool;\npub const K: Bool = true;\npub comptime fn c(x: Bool) -> Bool " ++
    "{ return x; }")

/-! The root file with the import alias `a` and the line 2 `fn g(p: Bool) -> Bool { <s> }`. -/
def rcvRoot (s : String) : String := "import axi as a;\nfn g(p: Bool) -> Bool { " ++ s ++ " }"

/-! The function and the parameter of the receiver call `return x.m(...);` of the root item 1. -/
def rcvMethod (s : String) : Option (Ref × Option Nat × Nat) :=
  match runW (ws (rcvRoot s) [rcv]) with
  | .ok items =>
    match items[1]? with
    | some (Resolve.Item.fn _ _ _ _ _ b) =>
      match b.getLast? with
      | some (.ret _ (some (.method _ _ _ f q _ k))) => some (f, q, k)
      | _ => none
    | _ => none
  | .error _ => none

def rcvFails (s : String) (col : Nat) : Bool := failsW (ws (rcvRoot s) [rcv]) .S003 0 2 col
def rcvMessage (s : String) : String := messageW (ws (rcvRoot s) [rcv])

/-! A path names a function of a package, also a `comptime fn`, or a prelude function. -/
#guard rcvMethod "return p.a::f();" == some (.item 2, some 0, 0)
#guard rcvMethod "return p.a::c();" == some (.item 9, some 0, 0)
#guard rcvMethod "return p.a::f().a::f();" == some (.item 2, some 0, 0)
#guard rcvMethod "return a::f(p).a::f();" == some (.item 2, some 0, 0)
#guard rcvMethod "return p.std::prelude::resize(Bool);" == some (.fn .resize, some 1, 0)
#guard retMethod "fn f(xs: List[Int]) -> () { return xs.std::prelude::push(1); }" ==
  some (.fn .push, 0)
#guard rcvMethod "let f = p;\nreturn p.a::f();" == some (.item 2, some 0, 0)

/-! A target that is no function has the text of its kind, at the start of the path. -/
#guard rcvFails "return p.a::S();" 34
#guard rcvMessage "return p.a::S();" ==
  "`a::S` is a struct, not a function; a receiver call `a.f()` names only a function, so " ++
    "build a `a::S` with its constructor, or name a function after the dot"
#guard rcvFails "return p.a::K();" 34
#guard rcvMessage "return p.a::K();" ==
  "`a::K` is a constant, not a function; a receiver call `a.f()` names only a function, so " ++
    "write `a::K(a)` if `a::K` holds a function value, or name a function after the dot"
#guard rcvMessage "return p.a::T();" ==
  "`a::T` is a type, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"
#guard rcvMessage "return p.a::E();" ==
  "`a::E` is a type, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"
#guard rcvMessage "return p.std::prelude::Bool();" ==
  "`std::prelude::Bool` is a type, not a function; a receiver call `a.f()` names only a " ++
    "function, so name a function after the dot"
#guard rcvMessage "return p.std::prelude::PortKey();" ==
  "`std::prelude::PortKey` is a struct, not a function; a receiver call `a.f()` names only a " ++
    "function, so build a `std::prelude::PortKey` with its constructor, or name a function " ++
    "after the dot"
#guard rcvFails "return p.a::M();" 34
#guard rcvMessage "return p.a::M();" ==
  "`a::M` is a module, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"
#guard rcvFails "return p.a::E::V();" 34
#guard rcvMessage "return p.a::E::V();" ==
  "`a::E::V` is a variant, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"
#guard message "enum E: UInt[1] { B = 0 }\nfn g(p: Bool) -> Bool { return p.E::B(); }" ==
  "`E::B` is a variant, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"
#guard fails "enum E: UInt[1] { B = 0 }\nfn g(p: Bool) -> Bool { return p.E::B(); }" .S003 2 34

/-!
Step 4 runs only when the path resolves without an error. Thus the error of the path stays the
error of the call, with its text and its position.
-/
#guard rcvFails "return p.a::E::W();" 40
#guard rcvMessage "return p.a::E::W();" ==
  "`a::E` has no variant `W`; use a variant that `a::E` declares"
#guard fails "enum E: UInt[1] { B = 0 }\nfn g(p: Bool) -> Bool { return p.E::W(); }" .S003 2 37
#guard rcvFails "return p.a::bitz();" 37
#guard rcvMessage "return p.a::bitz();" ==
  "the package `axi` has no item `bitz`; use an item that `axi` declares"
#guard rcvFails "return p.a::h();" 37
#guard rcvMessage "return p.a::h();" ==
  "`h` is private to the package `axi`; mark it `pub` in `axi`, or use a `pub` item"
#guard rcvFails "return p.q::f();" 34
#guard rcvMessage "return p.q::f();" ==
  "`q` is not an enum, an import, or a file of this package, so `q::f` names nothing; " ++
    "use the name of an enum, an import, or a file"
#guard rcvFails "return p.std::foo();" 39
#guard rcvFails "return p.std::prelude::foo();" 48
#guard rcvMessage "return p.std::x::f();" ==
  "the package `std` has no item `x`; use an item that `std` declares"

/-! A local does not hide an import alias in a path after the dot, as in each path (F83). -/
#guard okW (ws (rcvRoot "let a = p;\nreturn p.a::f();") [rcv])
#guard okW (ws "import axi as a;\nfn g(a: Bool) -> Bool { return a.a::f(); }" [rcv])

/-!
A bare import alias gets "Receiver call of an import alias" when the ordinary scoping finds it.
The fix then has the path of the alias. Else the text is "Receiver call of a hidden import
alias". The name `std` without an item is the package `std::prelude`.
-/
#guard rcvFails "return p.a();" 34
#guard rcvMessage "return p.a();" ==
  "`a` names a package, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function of its package by a path, as in `a.a::f()`"
#guard messageW (ws "import axi as std;\nfn g(p: Bool) -> Bool { return p.std(); }" [rcv]) ==
  "`std` names a package, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function of its package by a path, as in `a.std::f()`"
#guard messageW (ws "import axi as a;\nfn g(a: Bool) -> Bool { return a.a(); }" [rcv]) ==
  "`a` names a package, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"
#guard message (fnBody "let std = p;\nreturn p.std();") ==
  "`std` names a package, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"
#guard fails (fnBody "let std = p;\nreturn p.std();") .S003 3 10

/-!
A bare name that the item scope and the prelude do not declare gets "Receiver call of a local"
when the ordinary scoping declares it. Else it gets the text of an undeclared name.
-/
#guard message (fnBody "let h = 1;\nreturn p.h();") ==
  "`h` is a local declaration, not a function item; a receiver call `a.f()` never names a " ++
    "local declaration, so write `h(a)` if `h` holds a function value, or name a function " ++
    "after the dot"
#guard message "fn f(p: Bool, q: Bool) -> Bool { return p.q(); }" ==
  "`q` is a local declaration, not a function item; a receiver call `a.f()` never names a " ++
    "local declaration, so write `q(a)` if `q` holds a function value, or name a function " ++
    "after the dot"
#guard message ("module M() {\ninput x: Bool;\noutput y: Bool;\ny := y.x();\n}") ==
  "`x` is a local declaration, not a function item; a receiver call `a.f()` never names a " ++
    "local declaration, so write `x(a)` if `x` holds a function value, or name a function " ++
    "after the dot"
#guard message (fnBody "return p.foo();") == "`foo` is not declared"

/-! A bare item name keeps its kind, also when a local of that name hides it in a path. -/
#guard message ("module Child() {}\n" ++ fnBody "return p.Child();") ==
  "`Child` is a module, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"
#guard message ("struct S { a: Bool }\n" ++ fnBody "let S = 1;\nreturn p.S();") ==
  "`S` is a struct, not a function; a receiver call `a.f()` names only a function, so " ++
    "build a `S` with its constructor, or name a function after the dot"
#guard message ("type T = Bool;\n" ++ fnBody "return p.T();") ==
  "`T` is a type, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function after the dot"


/-!
The width calls `u` and `s` are prelude functions (F84). A receiver call names them in the
prelude, so a local `u` does not hide them, and a function `u` of the file does.
-/
#guard rcvMethod "return 3.u(8);" == some (.fn .u, some 0, 0)
#guard rcvMethod "return 3.s(8);" == some (.fn .s, some 0, 0)
#guard rcvMethod "return 3.std::prelude::u(8);" == some (.fn .u, some 0, 0)
#guard rcvMethod "let u = 1;\nreturn 3.u(8);" == some (.fn .u, some 0, 0)
#guard retRef "fn f() -> Nat { return u; }" == some (.fn .u)
#guard rcvMethod ("return 3.u(8); }\nfn u(x: Int, comptime W: Nat) -> UInt[W] " ++
  "{ return UInt[W](x);") == some (.item 2, some 0, 0)
#guard messageW (ws "import axi as u;\nfn g(p: Bool) -> Bool { return p.u(8); }" [rcv]) ==
  "`u` names a package, not a function; a receiver call `a.f()` names only a function, so " ++
    "name a function of its package by a path, as in `a.u::f()`"

/-!
Slice 4b of #840: the members of a directory (section 5.6, F83). `dirPkg` is a package directory
`n/` with the members `ms`, each a name and a text. `rootDir` is a root directory with the members
`ms`. In `ws` with a one-file root, the members of the package 0 have the files 1, 2, and so on.
-/
def dirPkg (n : String) (ms : List (String × String)) : Package.Pkg String :=
  ⟨⟨n, "1.0.0", "src", "0"⟩, n ++ "/", {}, (ms.map fun (m, t) => ⟨some m, t⟩).toArray⟩

def rootDir (ms : List (String × String)) (pkgs : List (Package.Pkg String) := []) :
    Package.Workspace String :=
  { root := (ms.map fun (m, t) => ⟨some m, t⟩).toArray,
    aliases := ({} : Package.Aliases).insert "axi" 0, packages := pkgs.toArray }

def tru (f : String) : String := s!"fn {f}() -> Bool \{ return true; }"

/-!
A path `a::x` finds a `pub` item in each member of the package, also in the second member. The
item of `b.si` has the index 3: the root has the items 0 and 1, and `a.si` the item 2.
-/
def secondPub : Package.Pkg String := dirPkg "axi" [("a.si", tru "h"), ("b.si", "pub " ++ tru "g")]
#guard match runW (ws "import axi as a;\nfn f() -> Bool { return a::g(); }" [secondPub]) with
  | .ok items => match items[1]? with
    | some (Resolve.Item.fn _ _ _ _ _ [.ret _ (some (.call _ (.name _ "a::g" (.item 3)) [] _))]) =>
      true
    | _ => false
  | .error _ => false
#guard failsW (ws "import axi as a;\nfn f() -> Bool { return a::h(); }" [secondPub]) .S003 0 2 28
#guard messageW (ws "import axi as a;\nfn f() -> Bool { return a::h(); }" [secondPub]) ==
  "`h` is private to the package `axi`; mark it `pub` in `axi`, or use a `pub` item"

/-! A `pub` item wins over a private item of one name in another member. -/
#guard okW (ws "import axi as a;\nfn f() -> Bool { return a::g(); }"
  [dirPkg "axi" [("a.si", tru "g"), ("b.si", "pub " ++ tru "g")]])
#guard okW (ws "import axi as a;\nfn f() -> Bool { return a::g(); }"
  [dirPkg "axi" [("a.si", "pub " ++ tru "g"), ("b.si", tru "g")]])

/-!
A member names an item of another member as `stem::x`, with or without `pub`, in both
directions and in a cycle of calls. The own stem is valid too.
-/
#guard okW (ws "" [dirPkg "axi" [("a.si", "fn h() -> Bool { return b::g(); }"),
  ("b.si", "fn g() -> Bool { return a::h(); }")]])
#guard okW (ws "" [dirPkg "axi" [("a.si", "fn h() -> Bool { return a::h(); }")]])
#guard okW (ws "" [dirPkg "axi" [("a.si", "fn h() -> b::E { return b::E::V; }"),
  ("b.si", "enum E: UInt[1] { V = 0 }\nstruct S { x: c::T }"), ("c.si", "type T = Bool;")]])

/-! `S003` "No item in the file" at the second part, also for an import alias of the member. -/
def noK : Package.Pkg String :=
  dirPkg "axi" [("a.si", "fn h() -> Bool { return b::k(); }"), ("b.si", tru "g")]
#guard failsW (ws "" [noK]) .S003 1 1 28
#guard messageW (ws "" [noK]) ==
  "the file `axi/b.si` has no item `k`; use an item that `axi/b.si` declares"
#guard failsW (ws "" [dirPkg "axi" [("a.si", "fn h() -> Bool { return b::c(); }"),
  ("b.si", "import axi as c;")]]) .S003 1 1 28

/-!
An import alias of a member of a package is no item of a path `a::x` (#913). Thus it is "No item
in the package", never "Private item". A stem of the package is "File of a package", and an item
of the name comes first.
-/
def aliasPkg : Package.Pkg String :=
  ⟨⟨"axi", "1.0.0", "src", "0"⟩, "axi/", ({} : Package.Aliases).insert "axi" 0,
    #[⟨some "a.si", "import axi as c;"⟩, ⟨some "time.si", "pub const K: Bool = true;"⟩]⟩
#guard failsW (ws "import axi as a;\nfn f() -> Bool { return a::c::K; }" [aliasPkg]) .S003 0 2 28
#guard messageW (ws "import axi as a;\nfn f() -> Bool { return a::c::K; }" [aliasPkg]) ==
  "the package `axi` has no item `c`; use an item that `axi` declares"
#guard messageW (ws "import axi as a;\nfn f() -> Bool { return a::c; }" [aliasPkg]) ==
  "the package `axi` has no item `c`; use an item that `axi` declares"
#guard failsW (ws "import axi as t;\nfn f() -> Bool { return t::time::K; }" [aliasPkg])
  .S003 0 2 28
#guard messageW (ws "import axi as t;\nfn f() -> Bool { return t::time::K; }" [aliasPkg]) ==
  "`time` is a file of the package `axi`; an importer names a `pub` item without its file, " ++
    "as in `t::Name`"
#guard messageW (ws "import axi as a;\nfn f() -> Bool { return a::time(); }"
  [dirPkg "axi" [("a.si", tru "time"), ("time.si", tru "g")]]) ==
  "`time` is private to the package `axi`; mark it `pub` in `axi`, or use a `pub` item"

/-! A path of three parts through a member names a variant of an enum of that member. -/
def enumB : String := "enum E: UInt[1] { V = 0 }\nstruct S { x: Bool }"
#guard failsW (ws "" [dirPkg "axi" [("a.si", "fn h() -> b::E { return b::E::W; }"),
  ("b.si", enumB)]]) .S003 1 1 31
#guard messageW (ws "" [dirPkg "axi" [("a.si", "fn h() -> b::E { return b::E::W; }"),
  ("b.si", enumB)]]) == "`b::E` has no variant `W`; use a variant that `b::E` declares"
#guard messageW (ws "" [dirPkg "axi" [("a.si", "fn h() -> Bool { return b::k::V; }"),
  ("b.si", enumB)]]) == "the file `axi/b.si` has no item `k`; use an item that `axi/b.si` declares"
#guard messageW (ws "" [dirPkg "axi" [("a.si", "fn h() -> Bool { return b::S::V; }"),
  ("b.si", enumB)]]) ==
  "`b::S` is not an enum, an import, or a file of this package, so `b::S::V` names nothing; " ++
    "use the name of an enum, an import, or a file"

/-!
`S002` "Exported name twice" and "Module name twice" are at the name of the later item in member
order. The text names the path and the position of the first item.
-/
#guard failsW (ws "" [dirPkg "axi" [("a.si", "pub " ++ tru "g"), ("b.si", "pub " ++ tru "g")]])
  .S002 2 1 8
#guard messageW (ws "" [dirPkg "axi" [("a.si", "pub " ++ tru "g"), ("b.si", "pub " ++ tru "g")]]) ==
  "`g` is `pub` here and in `axi/a.si` at 1:8; a package exports each name once, so rename one " ++
    "of the two items"
#guard messageW (ws "" [dirPkg "axi" [("a.si", "module M() {}"), ("b.si", "pub module M() {}")]]) ==
  "the module `M` is declared here and in `axi/a.si` at 1:8; a package has one module of each " ++
    "name, so rename one module"
#guard failsW (ws "" [dirPkg "axi" [("a.si", "pub module M() {}"), ("b.si", "pub module M() {}")]])
  .S002 2 1 12
#guard (messageW (ws "" [dirPkg "axi" [("a.si", "pub module M() {}"),
  ("b.si", "pub module M() {}")]])).startsWith "the module `M`"
#guard (messageW (ws "" [dirPkg "axi" [("a.si", "pub module M() {}"),
  ("b.si", "pub " ++ tru "M")]])).startsWith "`M` is `pub` here"
#guard okW (ws "" [dirPkg "axi" [("a.si", "pub module M() {}"), ("b.si", tru "M")]])
#guard okW (ws "" [dirPkg "axi" [("a.si", tru "g"), ("b.si", tru "g")]])

/-! In a root directory, `pub` names need not be unique, and module names must be. -/
#guard okW (rootDir [("a.si", "pub " ++ tru "g"), ("b.si", "pub " ++ tru "g")])
#guard failsW (rootDir [("a.si", "module M() {}"), ("b.si", "module M() {}")]) .S002 1 1 8
#guard messageW (rootDir [("a.si", "module M() {}"), ("b.si", "module M() {}")]) ==
  "the module `M` is declared here and in `a.si` at 1:8; a package has one module of each " ++
    "name, so rename one module"

/-! `S002` "Namespace name taken" at an enum or an import alias with the name of a stem. -/
#guard failsW (ws "" [dirPkg "axi" [("a.si", "enum b: UInt[1] { V = 0 }"), ("b.si", "")]])
  .S002 1 1 6
#guard messageW (ws "" [dirPkg "axi" [("a.si", "enum b: UInt[1] { V = 0 }"), ("b.si", "")]]) ==
  "`b` is the name of the file `axi/b.si` of this package; rename the import alias or the enum"
#guard failsW (rootDir [("a.si", "import axi as a;")] [axi]) .S002 0 1 15
#guard okW (ws "" [dirPkg "axi" [("a.si", "struct b { x: Bool }"), ("b.si", "")]])

/-!
The rule "Head of a path" (F83). A local, a parameter, or an item that is no enum never names the
first part of a path. Thus the alias, the enum, or `std` resolves.
-/
#guard okW (ws "import axi as a;\nfn f(a: Bool) -> Bool { return a::g(); }" [axi])
#guard okW (ws "import axi as a;\nfn f() -> Bool { let a = 1; return a::g(); }" [axi])
#guard ok "enum E: UInt[1] { V = 0 }\nfn f() -> E { let E = 1; return E::V; }"
#guard ok "fn f() -> UInt[8] { let std = 0; return std::prelude::resize(UInt[8], 3); }"
#guard ok "struct std { a: Bool }\nfn f() -> UInt[8] { return std::prelude::resize(UInt[8], 3); }"
#guard okW (rootDir [("a.si", "fn f(b: Bool) -> Bool { return b::g(); }"), ("b.si", tru "g")])

/-!
The expression of `eval` on a root directory names an item of a member only as `stem::x`. A root
directory has no flat surface, and the expression sees no import alias of a member.
-/
def evalW (w : Package.Workspace String) (e : String) : Except Error Resolve.Expr := do
  let items ← w.mapM fun file s => Parse.parseSource defaultSyntaxDepth s file
  resolveExpr items (← Parse.parseExpr defaultSyntaxDepth e)
def bDir : Package.Workspace String :=
  rootDir [("a.si", "import axi as x;\npub " ++ tru "g"), ("b.si", tru "h")] [axi]
#guard (evalW bDir "a::g()").toBool && (evalW bDir "b::h()").toBool
#guard match evalW bDir "g()" with
  | .error e => e.code == .S003 && e.msg == "`g` is not declared"
  | .ok _ => false
#guard match evalW bDir "x::g()" with
  | .error e => e.code == .S003 && e.msg.startsWith "`x` is not an enum, an import, or a file"
  | .ok _ => false
#guard (evalW (ws "pub fn g() -> Bool { return true; }" []) "g()").toBool

/-!
`_` is never a name (ADR 0056, F91). A `let` with the binder `_` binds nothing, so a second one in
a scope is no `S002`, and a read of `_` is `S003` "`_` as a value", also after `let _ = e;`.
-/
#guard ok (fnBody "let _ = p; let _ = p; let mut _ = p; return p;")
#guard fails (fnBody "let _ = p;\nreturn _;") .S003 3 8
#guard message (fnBody "let _ = p;\nreturn _;") == Silicon.Source.Resolve.wildText
#guard fails (modBody "input x: UInt[W];\nreg _: UInt[W] = 0;\n_ := x;") .S003 4 1
/-!
A hole is the name `_` at a hole position of the reset value of a `reg` (F92). The value is a
hole position. So are an entry value, a base, an element, and the body of a comprehension, when
their form is at a hole position. Each other `_` is `S003`.
-/
def holeMod (v : String) : String :=
  "struct E { l: Bool, a: UInt[2] }\nfn g(e: E) -> E { return e; }\nmodule M() {\n" ++
    s!"reg r: E = {v};\n}"
#guard ok (holeMod "E { l: false, a: _ }")
#guard ok (holeMod "E { l: false, .._ }")
#guard ok (holeMod "E { l: false, a: (_) }")
#guard ok (holeMod "(_)")
#guard ok (holeMod "E { ..E { l: _, a: 0 } }")
#guard ok "module M() {\nreg r: [(Bool, UInt[2]); 2] = [(_, 1), _];\n}"
#guard ok "module M() {\nreg r: [Bool; 2] = [comptime for i in 0..2 { _ }];\n}"
#guard fails (holeMod "E(false, _)") .S003 4 21
#guard fails (holeMod "g(E { l: false, a: _ })") .S003 4 31
#guard fails (holeMod "if (true) { E { l: false, a: _ } } else { E() }") .S003 4 41
#guard fails "module M() {\nreg r: UInt[8] = _ +% 1;\n}" .S003 2 18
#guard fails "struct E { l: Bool, a: UInt[2] }\nconst C: E = E { l: false, a: _ };" .S003 2 31
#guard fails "struct E { l: Bool }\nfn f() -> E { return E { l: _ }; }" .S003 2 29
#guard fails "struct E { l: Bool }\nmodule M() {\nlet v = E { l: _ };\n}" .S003 3 16
-- The resolved value holds the node `hole` at its hole position.
def holeOf : Option (Array Resolve.Item) → Option Pos
  | some #[_, _, .module _ _ _ _ [.reg _ _ _ _ (some v)] _ _] =>
    match v with
    | .record _ _ [_, .mk _ (.hole p)] none => some p
    | _ => none
  | _ => none
#guard holeOf (users (holeMod "E { l: false, a: _ }")) == some (Pos.root 4 29)

end Silicon.Source.Test.Resolve
