# 50. A select of literals takes the type of its use, and a call `v.u(W)` gives a value its width

- Status: accepted
- Date: 2026-12-26

## Context

The owner said on 2026-12-26: "The U literals are very verbose and unreadable. We need better literals" (#836). The owner means forms such as `UInt[7](0x13)`. The standing direction of the owner applies: orthogonal concepts, few keywords, no silent mistake, and a language that serves more than one design.

Today a number literal has no width. It is a static `Int`, and a typed use gives it a finite type (front-end spec, sections 5.1 and 5.4). To give a literal a width without a typed use, a source writes the conversion `UInt[7](0x13)`.

Issue #836 asks two questions. Can the type of a use reach more literals? And which short form carries a width where no use gives one? This ADR answers both with a measurement of `lib/`.

49 of the 136 typed literals of `lib/` (36%) need no change of the language. For 44, the context already gives the type. The other 5 are start values of a `let mut`, which can take a type on the `let`. That rewrite goes in now as a `refactor(lib)`. It is not a slice of this ADR.

### What exists today

Each fact comes from `main` at `2c6075a8`.

| Layer                 | Fact                                                                                                                                                                                                                                                       |
| --------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Lexer                 | A number is decimal, `0x`, or `0b`, with no `_` and no suffix. `Lex.run` and `numberToken` in `Source/Lex.lean`, `number` in `crates/syntax/src/lexer.rs`. The lexer checks no rule between tokens, so `0x13u7` is a number and a name.                    |
| Free characters       | `'` and `?` start no token. Each is `S001` "invalid character" today.                                                                                                                                                                                      |
| AST                   | `Expr.num (pos) (value : Nat)` in Lean and `Expr::Num` in Rust keep no radix. The dump prints `(num 255)` for `0xff`, and the printer writes decimal.                                                                                                      |
| Static integer        | `.num` evaluates to `.int v` (`Source/Eval.lean`). Its typed uses are an annotation, an assignment, an argument, a return, a constant, `T(n)`, and an operand next to a finite operand (section 5.4).                                                      |
| Operand rule          | `hwPair` (`Eval/HwOps.lean`) and `hw_pair` (`eval/hwops.rs`) convert a static integer to the type of the other hardware operand.                                                                                                                           |
| A literal that waits  | `Val.pending` with a `Part` (`Eval/Basic.lean`; `Val::Pending` and `Part` in `crates/elab/src/hw.rs`) holds `[]` until a typed use. `settle` and `build` (`Eval/Container.lean`, `eval/container.rs`) give it its type.                                    |
| Hardware `if`         | `.cond` in `Eval.eval` and `Evaluator::cond` in `crates/elab/src/eval.rs` evaluate both arms, then call `mux` (`Eval/Arms.lean`, `eval/hwops.rs`). Two static integers that differ reach `armStatic` (`arm_static` in `eval/arms.rs`), which gives `S011`. |
| Hardware `match`      | `matchHw` (`Eval/Match.lean`) and `hw_match` (`eval/matching.rs`) join the arms by the same rule, so static integer arms that differ give `S011` too.                                                                                                      |
| The conversion `T(n)` | It is a call. Each call gets a number in its instantiation, and the number goes into the emitted names, for example `bits$94c$x`.                                                                                                                          |

### Measurement

LSF job 27500496 measured `lib/` on `main` at `2c6075a8`. The job replaced each typed literal `UInt[N](v)` or `SInt[N](v)` of `lib/base`, `lib/tilelink`, and `lib/rocket` with its plain value, one at a time. The new text had the same length, so no position moved. Then `silicon elab` ran each library test of the package without an expected error. A literal passed when each test gave the same core text. The compare sorted the lines and left out the call numbers and the digests of names. For `tilelink`, a diff by hand removed the digests of record names. A reading of each literal that failed and of each select then gave the classes.

`lib/util` and `lib/soc` have no typed literal.

| Class | Why the source writes the type                                                                                          | `base` | `tilelink` | `rocket`        | Fix                                                   |
| ----- | ----------------------------------------------------------------------------------------------------------------------- | ------ | ---------- | --------------- | ----------------------------------------------------- |
| a0    | The context gives the type today. Another arm, operand, or element has the type, or a typed use reads the value.        | 2      | 1          | 41              | Delete the type. No change of the language.           |
| a1    | All arms of a hardware `if` or `match` are integers, and a typed use, a typed operand, or a typed arm takes the result. | 0      | 0          | 6 (3 selects)   | Inference (section 1)                                 |
| a2    | All arms are integers, and a `let` without a type takes the result.                                                     | 0      | 0          | 39 (15 selects) | A type on the `let` and inference: 39 types become 15 |
| b1    | A bit field in a tuple of `reinterpret`                                                                                 | 0      | 0          | 30              | `v.u(W)` (section 2)                                  |
| b2    | An operand of `b::cat`                                                                                                  | 0      | 0          | 4               | `v.u(W)`                                              |
| b3    | The start value of a `let mut` without a type                                                                           | 2      | 1          | 2               | A type on the `let mut`. This works today.            |
| c     | A signed value                                                                                                          | 0      | 0          | 0               | None                                                  |
| d1    | The operand of `~`, or the left operand of `<<`                                                                         | 0      | 0          | 4               | `v.u(W)`                                              |
| d2    | The arms of an `if` under `~`                                                                                           | 0      | 0          | 4 (2 selects)   | `v.u(W)` on one arm                                   |
| All   |                                                                                                                         | 4      | 2          | 130             |                                                       |

The 44 literals of a0 passed alone. The 49 literals of a1, a2, and d2 passed alone too, but one arm of each select must keep its type today. The 43 literals of b1, b2, b3, and d1 failed alone. Their errors:

- b1: `S010` "`reinterpret` converts only hardware data, not (UInt[3], Int)".
- b2: `S007` "`b::cat` leaves out `B`, but `low` gets a value of `Int`".
- b3: `S010` "expected Int, but the value is UInt[8]" at the first update of the `let mut`. In `tilelink`, the core text changed.
- d1: `S012` "-2 does not fit UInt[32]" for `x & ~1`, and `S010` "hardware needs a Bool or a finite value, not Int" for `1 << n`.

`tests/` holds 148 typed literals. Nine are in comments and messages, and 18 are `let mut` start values (b3). Most of the others test the typed value itself, for example `C(UInt[8](1))` against `C(1)`, so they keep the form. This ADR does not classify each of them.

### The positions of class a today

LSF job 27495906 ran a minimal source for each position with `silicon elab` and `silicon-check elab`. The two front ends gave the same output for each source.

| Source                                                                | Today, both front ends                                                                                                                                                     |
| --------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `y := if (c) { 0x13 } else { 0x1F };`                                 | `S011`: `` the arms of a hardware `if` differ in a static part: 19 and 31; give each number a hardware type, for example `UInt[8](1)`, or move the part out of the `if` `` |
| `let v: UInt[7] = if (c) { 0x13 } else { 0x1F };`                     | `S011`, the same text                                                                                                                                                      |
| `let v = if (c) { 0x13 } else { 0x1F };`                              | `S011`, the same text                                                                                                                                                      |
| `y := match (k) { 1 => 4, 2 => 6, _ => 0 };`                          | `S011`, the text of a `match`                                                                                                                                              |
| `y := if (a) { if (b) { 1 } else { 2 } } else { x };`                 | `S011` at the inner `if`                                                                                                                                                   |
| `r := if (c) { 1 } else { 2 };` for a register                        | `S011`                                                                                                                                                                     |
| `z := f(if (c) { 1 } else { 2 });` with `f(x: UInt[4])`               | `S011`. `f(3)` is valid.                                                                                                                                                   |
| `P(1, if (c) { 1 } else { 2 })`                                       | `S011`                                                                                                                                                                     |
| `let b: [UInt[4]; 2] = [if (c) { 1 } else { 2 }, 3];`                 | `S011`. `[x, 1, 2]` is valid.                                                                                                                                              |
| `return if (c) { 1 } else { 2 };` in `-> UInt[2]`                     | `S011`                                                                                                                                                                     |
| `x +% (if (c) { 1 } else { 2 })` and `x == (if (c) { 1 } else { 2 })` | `S011`                                                                                                                                                                     |
| `if (c) { UInt[7](0x13) } else { 0x1F }`                              | Valid. One typed arm is enough.                                                                                                                                            |
| `g(3)` with `fn g(comptime W: Nat, x: UInt[W])`                       | `S007` "`g` leaves out `W`, but `x` gets a value of `Int`"                                                                                                                 |
| `b::cat(x, 0)`                                                        | `S007`, the same rule                                                                                                                                                      |
| `x & ~1`                                                              | `S012` "-2 does not fit UInt[8]"                                                                                                                                           |
| `1 << n` with `n: UInt[5]`                                            | `S010` "hardware needs a Bool or a finite value, not Int"                                                                                                                  |
| `reinterpret(UInt[5], (x, 1))`                                        | `S010` "`reinterpret` converts only hardware data, not (UInt[3], Int)"                                                                                                     |
| `let a = []; y := a;`                                                 | `S010` "`[]` needs the type [T; 0] from its context"                                                                                                                       |
| `type U7 = UInt[7];` and `U7(0x13)`                                   | Valid                                                                                                                                                                      |
| `0x13u7`, `0x12_34`                                                   | `S001` "expected `;`"                                                                                                                                                      |
| `7'h13`                                                               | `S001` "invalid character" at the `'`                                                                                                                                      |

The first eleven rows are class a: a typed use is present, but it does not reach the arms. The finding of #719 named the first two rows.

## Decision

### 1. Inference: a select of integers waits for its type

**The rule.** A hardware `if` or `match` whose arms are static integers that differ is a literal that waits for its type, as `[]` is. Each position that gives a static integer a type gives this select its type too. Then each arm converts to that type, and the select becomes a hardware value.

A select of integers is such an `if` or `match`. An arm is a static integer or another select of integers. Thus `if (a) { if (b) { 1 } else { 2 } } else { 0 }` is one select of integers. Arms that are all equal keep their rule of today: they give the value.

These positions give the type:

- Each typed use of section 5.4: a typed `let`, an assignment with `:=` or `=`, an argument, a return, and a constant. Also `T(n)`, a field of a constructor, and a `push` element.
- The operand rule: an operand, an arm, or an element of an array literal next to one with a finite type. A plain literal takes a type at these positions today.

A literal of an array or a tuple that holds a select of integers waits as a whole, as a literal with `[]` does.

**What stays an error.** A select of integers that reaches no such position is `S011` at the `if` or the `match`, with the new text of section 8. These positions give no type:

- A `let` without a type. A hardware `let` names one core value, and a value without a width has no core form. The fix writes the type once on the `let`.
- A static position, for example an index or a `comptime` argument.
- `~`, unary `-`, the left operand of `<<` and `>>`, and the operand of `resize` and `reinterpret`. Each of these takes its type from its operand, so the operand needs a type first. A static `~1` is -2 today, so a type from outside would change the meaning of a static operator. The form `v.u(W)` of section 2 covers these cases.
- A second operand that is a static integer or a select of integers. Thus `(if (c) { 1 } else { 2 }) +% 3` stays an error.
- An operand of the concatenation `##` of [ADR 0049](0049-a-uint-takes-a-bit-range-and-a-bit-index.md), which gives its operands no type. Thus `x ## (if (c) { 1 } else { 2 })` is `S011` "Select of integers without a type" at the `if`.
- A static argument that the deduction of [ADR 0043](0043-a-call-can-leave-out-the-static-arguments-that-argument-types-fix.md) must fix. A select of integers fixes nothing, as a literal fixes nothing today.

**Where it lives.** One new `Part` case holds the select: `Part.select` in `Eval/Basic.lean` and `Part::Select` in `crates/elab/src/hw.rs`. It holds the position, the condition or the selects of a `match`, and the arms as parts. These functions change:

| Lean                                                                  | Rust                                                              | Change                                                                                                                                                            |
| --------------------------------------------------------------------- | ----------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `mux`, `armPart`, `armStatic` (`Eval/Arms.lean`)                      | `Evaluator::mux` (`eval/hwops.rs`), `arm_static` (`eval/arms.rs`) | Static integers that differ give `Val.pending` with `Part.select`, not `S011`. A pending arm next to an arm with a finite type builds at that type.               |
| `matchHw` (`Eval/Match.lean`)                                         | `hw_match` (`eval/matching.rs`)                                   | The same rule for the arms. The selects and their marks build at once, as today. Only the constants and the select of each leaf wait.                             |
| `build`, `settle` (`Eval/Container.lean`)                             | `build`, `settle` (`eval/container.rs`)                           | `build` at a finite scalar type converts each arm and makes the `mux` node, or the select of the `match`. At another type it gives `S010` with the text of today. |
| `hwPair` (`Eval/HwOps.lean`)                                          | `hw_pair` (`eval/hwops.rs`)                                       | A pending select next to a hardware operand builds at its type.                                                                                                   |
| `static`, `test`, `int` (`Eval/Store.lean`), the `let` without a type | The same uses of `Seen::Pending` in `eval.rs` and `eval/data.rs`  | A pending select gives the `S011` text of section 8 at its `if` or `match`, not the text of `[]`.                                                                 |

**Call arguments.** An argument of a call is a typed use at its parameter type. The type of the parameter comes after the deduction of [ADR 0043](0043-a-call-can-leave-out-the-static-arguments-that-argument-types-fix.md), as for a plain literal today. A select of integers fixes no static parameter, so another argument must fix it. The order of the arguments does not matter. With `fn h(comptime W: Nat, a: UInt[W], b: UInt[W])`, both `h(x, 3)` and `h(3, x)` are valid today. Thus `h(x, if (c) { 1 } else { 2 })` and `h(if (c) { 1 } else { 2 }, x)` are both valid under this rule.

**Determinism.** The rule has no unification and no solver. The type comes from one place, which the language fixes today for a plain literal:

- A typed use: the target of the value, or the parameter of a call after the deduction of ADR 0043.
- A binary operator: the other operand.
- The arms of an `if` or `match` and the elements of an array literal: the join of the arms or elements, in source order.

The two front ends follow the same order, so they find the same place. The conversion of each arm is the conversion of a static integer, with the same charges and the same fit check.

**Fit.** Each arm gets the fit check of a typed use. An arm that does not fit is `S012`. The text of today names the value and the type: "256 does not fit UInt[8]". The error is at the arm, not at the typed use, because a select can span many lines. A plain literal keeps its position of today.

**Charges.** The `if` or `match` node and its arms charge at the evaluation, as today. At the typed use, each arm charges its conversion, and the `mux` node charges 1 plus 3, as `ifLeaf` does. The cost spec gets these sentences in section C2.

**The core text.** The `mux` of the built select equals the `mux` of the typed arms of today, because the constants and the `mux` node get no name. The marks of a `match` build at the evaluation, so their numbers stay. The source loses the `T(n)` call of each arm, so the call numbers after it shift (section 9).

### 2. A width on a value: `v.u(W)` and `v.s(W)`

The owner decided form R of section 5 on 2026-12-26. The prelude gets two builtins, `u` and `s`, as `resize` is a builtin. `x.u(W)` is `UInt[W](x)`, and `x.s(W)` is `SInt[W](x)`. They are ordinary prelude functions with these signatures, so the receiver `x` is the first parameter:

```text
fn u(x: Int, comptime W: Nat) -> UInt[W]
fn s(x: Int, comptime W: Nat) -> SInt[W]
```

Section 5.6 of the front-end spec makes the receiver call a sugar for each function. Thus the plain call `u(0x13, 7)` stays valid by the same rule, with no special ban. The house style writes the receiver form only. This rule was decided at the acceptance of this ADR, by the rule of orthogonal concepts. The table **Prelude signatures** of section 5.6 gets two rows. A source writes the receiver form:

```text
0x13.u(7)    0b101.u(3)    0.u(32)    (-5).s(8)    0.u(N)    ((1 << N) - 1).u(N)    (1 << i).u(M)
```

**The value.** `v.u(W)` is the static value `UInt[W](v)`, and `v.s(W)` is the static value `SInt[W](v)`. It is a finite value, so it needs no typed use. A typed use at `UInt[W]` takes `v.u(W)` with no conversion. A typed use at another type is `S010`, as for `UInt[W](v)` today.

**The width.** `W` is a static `Nat`, so it can be a constant, a parameter, or a static expression. Thus one form serves a constant width and a generic width: `0.u(2)` and `0.u(N)`. A width of 0 or above 65536 gets the width text of `UInt[0]`, `S012`.

**The fit rule.** A value that does not fit is `S012` in pass 5 at the call. The text is that of `UInt[W](v)` today: "255 does not fit UInt[4]". The probe of section 5 shows a user function `u` that reports this error at the line of its body. The builtin reports it at the call. SystemVerilog cuts the high bits of `4'hFF`, and Silicon refuses the value.

**The receiver.** The receiver is a static integer only. Each other receiver is `S010`, for example `true.u(8)` or a hardware `UInt[4]` port. Section 8 gives the row. A later ADR can permit a hardware receiver with no break, because each such source is an error now.

**No minus directly before a number with `.u` or `.s`.** A postfix call binds stronger than unary `-`. Thus `-1.u(8)` is `-(1.u(8))`, which wraps to 255, as `-UInt[8](1)` of today does. A reader who writes `-1.u(8)` most likely means -1, and the value 255 then comes in silence. `-1.s(8)` gives -1, but it reads as a call on -1, and the order of the two steps hides in the text. One rule for both forms is simpler. Thus a unary `-` directly before a number literal whose postfix is `.u(` or `.s(` is `S001` at the `-`. The text names the two fixes: the value, for example `255.u(8)`, or a signed value, for example `(-1).s(8)`. `-(1.u(8))` and `-x` keep the `-` of today. The printer writes the parentheses of `-(1.u(8))`, so the print of a valid tree parses again.

**A call is no pattern.** A pattern keeps the rules of [ADR 0027](0027-match-patterns-are-literals-and-variants.md): a literal, a variant, or `_`. A pattern writes a plain number, and the type of the scrutinee gives its width, as today.

**No new token and no new node.** `v.u(W)` is a receiver call of today. The lexer, the AST, the dump, and the printer of a call do not change. No node `Expr.sized` comes. The only change of the parser is the `S001` rule against a minus.

**The names `u` and `s`.** They are names of the prelude, as `resize` is. Section 5.6 of the front-end spec, **Receiver calls** and **Shadowing in a receiver call**, already gives their lookup. A name after the dot resolves in the item namespace, then in the prelude namespace, and never to a local. A local `u` thus gives `S003` "Receiver call of a local" at `u`, and a function `u` of the file hides the prelude function. The slice of the implementation only pins these two cases with tests.

**`?` stays free.** No form of this ADR takes `?`. A later ADR on pattern literals can take it.

**No clash with ADR 0049.** [ADR 0049](0049-a-uint-takes-a-bit-range-and-a-bit-index.md) reads `x[7:0]` with the tokens `[`, `:`, and `]`, and it adds the operator `##`. This ADR adds no token. `0x5A.u(8)[3:0]` and `0x5A.u(8) ## x` read one way, because a postfix form binds stronger than each binary operator.

### 3. Digit separators

Each number literal can have `_` between two digits: `0xFFFF_F000`, `0x0000_1000.u(32)`, `0b0110_0011`. A `_` that does not stand between two digits keeps its meaning of today, the start of a name. A number followed directly by a name is `S001` today, so no valid source changes its meaning. The decode table of `lib/rocket` has 32-bit masks such as `0xF9F0707F` that gain from it.

### 4. The candidates of a sized literal, not taken

| Candidate                                        | Example                             | Lexer and grammar cost                                                                                                                       | What a hardware engineer reads                                                                |
| ------------------------------------------------ | ----------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------- |
| A. `7'h13`, `3'b101`, `32'd0`                    | `(3'd0, st.mie, 19'd0)`             | One token after a decimal number. `'` is free today.                                                                                         | The form of each SystemVerilog source and data sheet. The width comes first, as in `UInt[7]`. |
| B. A suffix in the manner of Rust: `0x13u7`      | `(0u3, st.mie, 0u19)`               | One token. Only `u` and `i` are safe after hex digits, because `b`, `d`, `e`, and `f` are hex digits. Today `0x13u7` is a number and a name. | `0x1Fu7` mixes the digits and the width. The width comes last.                                |
| C. A width after the value: `0x13:7`             | `(0:3, st.mie, 0:19)`               | `:` is a type annotation today, and ADR 0049 takes it for `x[7:0]`. `x[0x13:7]` has two meanings.                                            | Rejected for the clash.                                                                       |
| D. A short function: `u7(0x13)`                  | `(u3(0), st.mie, u19(0))`           | The resolver reads each name `u1` to `u65536` as a type. Such a name can no longer name a value.                                             | Shorter, but still a call, and it reserves 65,536 names.                                      |
| E. An alias: `type U7 = UInt[7];` and `U7(0x13)` | `(U3(0), st.mie, U19(0))`           | None. A source can write it today. A prelude of aliases needs a cut, for example 1 to 64.                                                    | Still a call. Each width above the cut and each generic width keeps the long form.            |
| F. No short form                                 | `(UInt[3](0), st.mie, UInt[19](0))` | None                                                                                                                                         | The form that the owner rejects                                                               |

The 42 literals that need a width (b1, b2, d1, d2) have 443 characters today. Form A gives 185, and form B gives 149. The review first recommended A. It is 36 characters longer than B over the 42 literals, but it is the notation that the users of the language read each day. It keeps the base visible next to the width, and it puts the width first, as the type does. Section 5 compares A with forms that also take a generic width, and the owner took R.

**Leading zeros give no width.** A tempting rule reads `0b0010011` as 7 bits wide. Under that rule, a deleted leading zero changes the type with no error, and hex gives widths of 4, 8, or 12 only. The width of the literal hides in a count of digits. This ADR rejects the rule, because a mistake must not be silent.

**Don't-care digits are a separate ADR.** `7'b??1_0011` as a `match` pattern needs a new kind of pattern, and the coverage check then counts masks, not values. [ADR 0027](0027-match-patterns-are-literals-and-variants.md) allows only literals, variants, and `_`. The decode table of `lib/rocket` is a static array of mask and value pairs, not a `match`: 87 rows, of which 18 write a raw mask. A static value with don't-care digits would fit that table better than a pattern. `?` stays free for that ADR.

### 5. A form that also takes a generic width

The owner asked if a form better than that of SystemVerilog exists, one that also takes a generic width. Form A cannot: `N'd0` does not exist. This section compares the candidates on the same excerpts of the corpus:

- a constant field of a concatenation, `UInt[2](0)` (line 565);
- a mask, `~UInt[32](3)` (line 1631);
- the zero of a generic width, `UInt[N](0)` (`lib/base`, line 151);
- a mask of `N` ones;
- a computed value at a generic width, `UInt[M](1 << i)` (`lib/tilelink`, line 176).

**Probe.** LSF job 27533286 ran these sources in both front ends on `main` at `9a13ec15`. The two front ends gave the same output for each source.

| Source                                                                                                     | Result                                                                                |
| ---------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------- |
| A user function `fn u(comptime W: Nat, x: Int) -> UInt[W]`, then `if (c) { 0x13.u(7) } else { 0x1F.u(7) }` | Valid: `(mux c (const 7 19) (const 7 31))`                                            |
| `reinterpret(UInt[8], (0.u(2), x, 0b101.u(3)))`                                                            | Valid: `(concat (const 3 5) (concat x (const 2 0)))`                                  |
| `((1 << N) - 1).u(N)` in a generic function, at `N = 5`                                                    | Valid: `(const 5 31)`                                                                 |
| `0x1F.u(4)`                                                                                                | `S012` "31 does not fit UInt[4]", but at the line of the body of `u`, not at the call |
| `type U = UInt;`                                                                                           | `S007` "`UInt` takes 1 argument(s), but it has 0"                                     |
| `y := ~0;` at `UInt[8]`                                                                                    | `S012` "-1 does not fit UInt[8]"                                                      |
| `y := (1 << N) - 1;` at `UInt[N]`                                                                          | Valid                                                                                 |

Thus the receiver form works today as a function of a user. Only the position of its fit error is wrong.

**The candidates on the excerpts.**

| Candidate                                   | Field                  | Mask           | Generic zero | `N` ones                | `1 << i` at `M`   |
| ------------------------------------------- | ---------------------- | -------------- | ------------ | ----------------------- | ----------------- |
| A. Literal of SystemVerilog                 | `2'd0`                 | `~32'd3`       | `UInt[N](0)` | `UInt[N]((1 << N) - 1)` | `UInt[M](1 << i)` |
| 1. A and the size cast `N'(v)`              | `2'd0`                 | `~32'd3`       | `N'(0)`      | `N'((1 << N) - 1)`      | `M'(1 << i)`      |
| R. Receiver `v.u(W)` and `v.s(W)`           | `0.u(2)`               | `~3.u(32)`     | `0.u(N)`     | `((1 << N) - 1).u(N)`   | `(1 << i).u(M)`   |
| 2b. Width operator `v @ W`                  | `0 @ 2`                | `~(3 @ 32)`    | `0 @ N`      | `((1 << N) - 1) @ N`    | `(1 << i) @ M`    |
| 3. Function with the width first, `u(W, v)` | `u(2, 0)`              | `~u(32, 3)`    | `u(N, 0)`    | `u(N, (1 << N) - 1)`    | `u(M, 1 << i)`    |
| 4. Inference only, with `UInt[N](v)`        | `0` with a typed total | `~UInt[32](3)` | `UInt[N](0)` | `UInt[N]((1 << N) - 1)` | `UInt[M](1 << i)` |

A plain `0` or `(1 << N) - 1` at a typed use stays valid under each candidate.

**Judgment.**

| Candidate | In a concatenation    | One form for a constant and a generic width | A silent mistake                                                                                        | Lexer and grammar cost                           | Orthogonal                                                              |
| --------- | --------------------- | ------------------------------------------- | ------------------------------------------------------------------------------------------------------- | ------------------------------------------------ | ----------------------------------------------------------------------- |
| A         | Best: `2'd0`          | No. Generic code keeps `UInt[N](v)`.        | None, with the rule against `-8'd1`                                                                     | One token after a number                         | No. A sized literal is a second kind of literal.                        |
| 1         | Best for a constant   | Yes                                         | `N'(v)` cuts bits in SystemVerilog. A Silicon check of the fit gives the same spelling another meaning. | `'` after a number and after `)`                 | No. It adds a second spelling of the conversion `UInt[N](v)`.           |
| R         | Fair: `0.u(2)`        | Yes                                         | None. The fit check is that of `UInt[W](v)`. `-1.u(8)` needs the rule against a minus.                  | None. A function of the prelude, as `resize` is. | Yes. The literal stays one kind, and `u` is an operation on an integer. |
| 2b        | Fair                  | Yes                                         | None                                                                                                    | A new operator and a new level of precedence     | Yes, but a new operator for one use                                     |
| 3         | Fair                  | Yes                                         | None                                                                                                    | None                                             | Yes. It reads as a constructor call, not as a chain.                    |
| 4         | Good where it applies | Not a form                                  | Yes, see below                                                                                          | A rule in the operator of concatenation          | Yes                                                                     |

**Candidate 4 in detail.** The rule reads: a concatenation with a known total width can have one part with no width. That part gets the total minus the other widths. The rule is sound and deterministic. Its errors are clear: two parts with no width, a rest below 1, a value too large for the rest, and no known total. But it makes one mistake silent. A forgotten field or a field of a wrong width changes the width of the padding, and the layout moves with no error. Today `reinterpret(UInt[32], (..))` refuses a tuple with another number of bits. It also removes little. 14 of the 30 fields of b1 are the only literal of their tuple, and 16 are in 4 tuples with several literals. Of the 4 `cat` operands of b2, at most 2 have a typed total (lines 599 and 1370). The 8 operands of `~` and `<<` keep a form. Thus candidate 4 removes at most 16 of 42, and this ADR rejects it.

**Other languages.**

- Chisel `0x13.U(7.W)` is candidate R.
- Bluespec `7'h13`, Verilog-2005, and VHDL `7x"13"` are candidate A in other spellings.
- Clash `(0x13 :: Unsigned 7)` is an annotation of an expression. Silicon has none, and `:` belongs to `let` and to ADR 0049.
- Amaranth `Const(0x13, 7)` and SpinalHDL `U(0x13, 7 bits)` are candidate 3.
- Rust `0x13u8` is candidate B of section 4, and Zig `@as(u7, 0x13)` is the form of today with a builtin.

**Length.** Over the 42 literals that need a width, the form of today has 443 characters, R has 273, A has 185, and B has 149.

**Decision: R.** The owner decided it on 2026-12-26. R is the only candidate with one form for a constant and a generic width. It also adds no token and no second kind of literal. It works today as a function, so its risk is low. It is the form of Chisel, which most users of the reference designs know. Its cost: R is 88 characters longer than A over the 42 literals, and `0.u(2)` reads less well than `2'd0` in a concatenation. Two forms for one concept break the rule of orthogonal concepts, so A does not come next to R. Section 2 gives the rules of R.

### 6. Before and after

The excerpts use sections 1 to 3 and delete each type that the context already gives.

01. `lib/rocket`, line 383, class a2:

    ```text
    before: let spn_opcode = if (b::bits(5, 8, c) != 0) { UInt[7](0x13) } else { UInt[7](0x1F) };
    after:  let spn_opcode: UInt[7] = if (b::bits(5, 8, c) != 0) { 0x13 } else { 0x1F };
    ```

02. Lines 426 to 433, on one line here, class a2:

    ```text
    before: let op_funct3 = match (op_code) { 1 => UInt[3](4), 2 => UInt[3](6), 3 => UInt[3](7), 6 => UInt[3](2), 7 => UInt[3](3), _ => UInt[3](0) };
    after:  let op_funct3: UInt[3] = match (op_code) { 1 => 4, 2 => 6, 3 => 7, 6 => 2, 7 => 3, _ => 0 };
    ```

03. Line 683, class a2 with a nested select:

    ```text
    before: let taken = if (full) { if (rvc) { UInt[2](1) } else { UInt[2](2) } } else { UInt[2](0) };
    after:  let taken: UInt[2] = if (full) { if (rvc) { 1 } else { 2 } } else { 0 };
    ```

04. Line 1668, class b1:

    ```text
    before: let mstatus_value = reinterpret(UInt[32], (UInt[3](0), st.mie, UInt[3](0), st.mpie, UInt[3](0), st.mpp, UInt[19](0)));
    after:  let mstatus_value = reinterpret(UInt[32], (0.u(3), st.mie, 0.u(3), st.mpie, 0.u(3), st.mpp, 0.u(19)));
    ```

05. Line 1378, class b1:

    ```text
    before: return reinterpret(UInt[32], (r, w, x, UInt[4](8), tmatch, UInt[3](0), action, UInt[14](0x400), dmode, UInt[4](2)));
    after:  return reinterpret(UInt[32], (r, w, x, 8.u(4), tmatch, 0.u(3), action, 0x400.u(14), dmode, 2.u(4)));
    ```

06. Line 565, class b2, a `cat` with a literal operand:

    ```text
    before: let upper = b::cat(entry.addr, UInt[2](0));
    after:  let upper = b::cat(entry.addr, 0.u(2));
    ```

07. Lines 2630 to 2633, classes a1 and a0 in a hardware `match`:

    ```text
    before: 1 => if (ex_reg_rvc) { UInt[32](2) } else { UInt[32](4) },
            ...
            _ => UInt[32](0),
    after:  1 => if (ex_reg_rvc) { 2 } else { 4 },
            ...
            _ => 0,
    ```

08. Line 2603, class a0: the first element is hardware, so the rest takes its type today.

    ```text
    before: b::priority_select(UInt[32], 11, [csr.io_interrupt_cause, UInt[32](14), UInt[32](3), UInt[32](12), ...], ...)
    after:  b::priority_select(UInt[32], 11, [csr.io_interrupt_cause, 14, 3, 12, ...], ...)
    ```

09. Lines 1132, 1137, and 2923, classes d1 and d2:

    ```text
    before: return x & ~UInt[32](1);
            return x & ~(if (b::bit(2, misa)) { UInt[32](1) } else { UInt[32](3) });
            let clear_mask = if (ll_wen) { UInt[32](1) << ll_waddr } else { UInt[32](0) };
    after:  return x & ~1.u(32);
            return x & ~(if (b::bit(2, misa)) { 1.u(32) } else { 3 });
            let clear_mask = if (ll_wen) { 1.u(32) << ll_waddr } else { 0 };
    ```

10. `lib/tilelink`, lines 174 to 176, classes b3 and a0. `UInt[M](1 << i)` computes its value, so it is no literal and keeps its form.

    ```text
    before: let mut bytes = UInt[M](0);
            comptime for i in 0..M {
                bytes = bytes | (if (size > i) { UInt[M](1 << i) } else { UInt[M](0) });
            }
    after:  let mut bytes: UInt[M] = 0;
            comptime for i in 0..M {
                bytes = bytes | (if (size > i) { UInt[M](1 << i) } else { 0 });
            }
    ```

**What each part removes.** Of the 136 typed literals of `lib/`:

| Part                                                           | Typed literals that go | Types that come  |
| -------------------------------------------------------------- | ---------------------- | ---------------- |
| The deletion of a redundant type (a0), with no language change | 44                     | 0                |
| A type on a `let mut` (b3), with no language change            | 5                      | 5 on a `let mut` |
| Inference at a typed use or a typed operand (a1)               | 6                      | 0                |
| Inference with a type on the `let` (a2)                        | 39                     | 15 on a `let`    |
| The form `v.u(W)` (b1, b2, d1, d2)                             | 42 become `v.u(W)`     | 0                |

Inference and the two rewrites remove 94 of 136. Of these 94, 49 need no change of the language. The form `v.u(W)` shortens the other 42 from 443 to 273 characters. Inference alone thus leaves 42 long forms in the bit fields, so the language needs both parts.

### 7. With ADR 0049

[ADR 0049](0049-a-uint-takes-a-bit-range-and-a-bit-index.md) adds the bit range `x[hi:lo]`, the bit index `c[6]`, and the concatenation `a ## b`, with the most significant part first.

```text
line 382:  reinterpret(UInt[10], (UInt[2](0), b::bit(6, c), b::bit(5, c), b::bits(11, 2, c), b::bits(7, 4, c)))
       ->  c[10:7] ## c[12:11] ## c[5] ## c[6] ## 0.u(2)
line 384:  reinterpret(UInt[7], (UInt[2](0), b::bit(6, c), b::bits(10, 3, c), b::bit(5, c)))
       ->  c[5] ## c[12:10] ## c[6] ## 0.u(2)
line 412:  reinterpret(UInt[10], (UInt[4](0), b::bit(6, c), b::bit(2, c), b::bit(5, c), b::bits(3, 2, c), b::bit(12, c)))
       ->  c[12] ## c[4:3] ## c[5] ## c[2] ## c[6] ## 0.u(4)
line 1629: b::cat(b::bits(7, 25, tvec), b::cat(b::bits(0, 5, cause), UInt[2](0)))
       ->  tvec[31:7] ## cause[4:0] ## 0.u(2)
line 565:  b::cat(entry.addr, UInt[2](0))
       ->  entry.addr ## 0.u(2)
```

Exactly the concatenations need the form `v.u(W)`. Each of the 34 literals of b1 and b2 is a constant part of a concatenation. A concatenation has no typed use for its parts, because the width of each part is the information.

### 8. Error codes and texts

No code is new, and no code goes away. The rule `arch-codes` sees no change. The rows of section 6.2 of the front-end spec:

| Code   | Case                                                             | Text                                                                                                                                                                   |
| ------ | ---------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `S011` | Static integers in an `if` (changed: a part of a container only) | `` the arms of a hardware `if` differ in a static part: X and Y; give each number a width, for example `1.u(8)`, or move the part out of the `if` ``                   |
| `S011` | Static integers in a `match` (changed, the same rule)            | The text of the row above, with `match`                                                                                                                                |
| `S011` | Select of integers without a type (new)                          | `` the arms of a hardware `if` are the integers X and Y, and no use gives them a type; give the `let` a type, or give one arm a width, for example `1.u(8)` ``         |
| `S011` | Select of integers without a type in a `match` (new)             | The text of the row above, with `match`                                                                                                                                |
| `S001` | Minus before a width call (new)                                  | `` a `-` before `1.u(8)` or `1.s(8)` applies after the call, not to the number; write the value, for example `255.u(8)`, or a signed value, for example `(-1).s(8)` `` |
| `S010` | Width of a value that is no integer (new)                        | The spec slice writes the text. It names the type of the receiver and the builtin.                                                                                     |
| `S012` | Fit of a static integer                                          | No change of the text. A call of `u` or `s` uses it at the call, and a built select at the arm.                                                                        |

The new row names the `let` because a `let` without a type is the main position without a type in the measurement. At another position the fix "give one arm a width" still holds.

The rule `spec-texts` reads each row and the literals of both front ends in both directions. These pins change: `s011_if_static_arms_differ.si` gets the new row, and `s011_if_static_arms_wide.si` and `s011_match_static_part.si` get the changed example. The book file `ch02/if_literals.si` becomes valid, because its `:=` gives the type (section 9). Each new row gets a pin in `tests/source/check/` or `tests/source/parse/`.

### 9. Effect on the other parts

- **The emitted SystemVerilog.** A call of `u` or `s` and a built select give the core text of the typed form. Only names change, in two ways.
- **Call numbers.** A call number is the rank in pre-order of the call node in its own function or module body (`next_site` in `crates/resolve/src/walk.rs`). A removed `T(n)` call shifts only the later calls of the same body, for example `bit$95c$x` to `bit$94c$x`.
- **Package digests.** Each module name carries a digest of its package. Any change of a byte of a `lib.si` thus renames each module of that package.
- **Evidence.** The 93 single deletions that passed show both: the core text was equal after a sort, with the numbers and digests left out.
- **Pins.** No pin breaks today. No file under `tests/` names a package digest. The only pinned names with a call number are registers of `util`, in `tests/inventory/sec.txt` and the maps of `util`. `util` has no typed literal. The `sec` pairs of Rocket name registers by instance path.
- **Fuel.** Inference removes the `T(n)` call of each arm, so the fuel of those rewrites goes down. The charge of a call of `u` and `s` is open (section "Open"). A test that pins the fuel of a library design changes in a test commit.
- **The dump and `parse_print`.** A call of `u` or `s` is a receiver call of today, so the dump and the AST do not change. The printer writes the parentheses of `-(1.u(8))` (section 2). The separators of section 3 change the lexer, so the proof modules `Tokens.lean` and `Run.lean` of `Source/Proof/ParsePrint/` follow them.
- **The source generator.** `srcgen` writes each core constant as `UInt[w](v)` today (`crates/srcgen/src/expr.rs`). It changes to `v.u(w)`, so `diff-si` covers the form on each drawn program. The rule `srcgen-size` must still pass.
- **The fuzzers.** The property tests of `crates/syntax` and `crates/parse` get a generator case for `_` and for a `-` before a call of `u` or `s`.
- **The book.** Chapter 2, section **Literals**, gets the form `v.u(W)`, the separators, and the rule of section 1. The example `if_literals.si` changes: `step := if (fast) { 2 } else { 1 };` is valid now, so the `S011` example becomes a `let` without a type. `A-verilog.md` gets a row that maps `8'h1F` to `0x1F.u(8)`.
- **The library.** A mechanical rewrite moves `lib/` to the forms of section 6. After it, no typed literal is left in `lib/*/lib.si`.

### 10. The slices

Each slice stays below 1,500 changed lines. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit ([ADR 0047](0047-a-register-can-have-no-reset-value.md), `doc/guide/commits.md`). The estimates compare with ADR 0046 (2,238 lines with tests in one pull request) and ADR 0047 (1,066 lines in slice 3).

1. **The spec.** One pull request with prose only, about 250 lines. It changes these parts:

   - Front-end spec: a departure from the v0.1 grammar in section 1. Also the select that waits in section 5.1 and its charges in section 5.4.
   - Front-end spec: the rows of section 6.2, the builtins `u` and `s` of the prelude, and the `S001` rule against a minus.
   - Front-end spec: the two rows of `u` and `s` in the table **Prelude signatures** of section 5.6.
   - The cost spec, section C2, and row F82 of the history document.
   - The changed rows keep their old text until slice 3 or 4.
   - Done: `just ci` passes, and no file below `lean/`, `crates/`, or `tests/` changes.

2. **Acceptance.** The owner sets this ADR to `accepted`. Done: only the status line changes.

3. **Inference**, about 1,100 lines with tests. Commits in order:

   1. `feat(lean)`: `Part.select`, `mux`, `matchHw`, `build`, `hwPair`, and the uses of a pending value, with the fuel proofs that follow them. The same commit changes the `S011` rows of the spec. `lake build` passes with no `sorry`.
   2. `test(lean)`: the new cases of `lean/Silicon/Source/Test/`, and the changed text in `Test/Eval.lean`.
   3. `feat(elab)`: the same change in Rust.
   4. `test(elab)`: the Rust unit-test expectations alone.
   5. `test`: the three `S011` pins, and one source for each position of the table of the context, also `h(x, if…)` and `h(if…, x)`, in `tests/source/run/` and `tests/source/check/`. The book file `ch02/if_literals.si` gets a `let` without a type, because its `:=` now gives the type.
   6. `docs(doc)`: the paragraph of chapter 2 on two literal arms, so the rule `book-examples` passes.

   Done: `just ci` passes. Each row of class a of the table of the context elaborates in both front ends, with equal core text. Each other row keeps its result.

4. **The width form**, about 600 lines with tests. Commits in order: `feat(lean)`, `test(lean)`, `feat(parse)` and `feat(elab)`, `test(parse)` and `test(elab)`, `feat(srcgen)`, and `test` for the new pins. The Lean commit adds the builtins `u` and `s`, the fit check at the call, and the `S001` rule in `Parse` and `Print`. Done: `just ci` passes. `0x13.u(7)`, `0b101.u(3)`, `0.u(32)`, `(-5).s(8)`, and `0.u(N)` in a generic function elaborate in both front ends with equal core text. `0xFF.u(4)` is `S012` at the call with the text of `UInt[4](255)`. `-1.u(8)` is `S001`, and `true.u(8)` is `S010`. A local `u` before `3.u(8)` is `S003` "Receiver call of a local".

5. **The separators**, about 300 lines with tests: the lexers, `parse_print`, and pins. Done: `0xFFFF_F000` and `0x0000_1000.u(32)` elaborate in both front ends, and `1__0` keeps its `S001` of today.

6. **The book.** `test(doc)` for the example files of the form `v.u(W)`, then `docs(doc)` for chapter 2 and `A-verilog.md`, about 150 lines. Done: `just ci` passes, with `book-examples`.

7. **The library.** `refactor(lib)` for the rest of the rewrite of section 6, the 87 literals of a1, a2, b1, b2, d1, and d2, about 200 lines. If a fuel pin or a `sec` name changes, the commit is `feat(lib)`, and a `test` commit after it changes the pin. Done: `just ci` passes. The STEP vectors of `tests/source/lib/` do not change. A search for `[US]Int\[[^]]+\]\(-?(0x[0-9A-Fa-f]+|0b[01]+|[0-9]+)\)` in `lib/*/lib.si` finds nothing.

The rewrite of a0 and b3 (49 literals) needs no change of the language. It goes in now as a `refactor(lib)`, and it is not a slice of this ADR.

## Consequences

- A hardware `if` or `match` of integers takes the type of its typed use, as a plain literal does. The trap of #719 goes away: `y := if (c) { 1 } else { 2 };` is valid.
- A value with a width has one short form, `0x13.u(7)`, for a constant width and for a generic width. It is the form of Chisel. The long form `UInt[7](0x13)` stays valid, because it is the conversion `T(n)`.
- A literal that does not fit stays an error, also in the short form. No literal loses bits in silence.
- A `let` without a type still needs a type for a select of integers. The source writes it once on the `let`, not on each arm.
- The rewrite of `lib/` shifts some call numbers in the emitted names, and the fuel of the library goes down.

## Alternatives considered

- **Only inference.** It removes 94 of 136 literals, but 42 bit fields and operands keep the long form, because no use gives them a width.
- **Only a width form.** Each of the 136 gets shorter, but a typed `:=` target still does not reach the arms. The trap of `S011` with a typed target stays.
- **A `let` without a type keeps the select waiting.** The `let` then has no core value, and each use builds its own `mux`, also at two widths. It removes the 15 `let` types of a2. It also adds a second kind of hardware `let` with no name in the Verilog.
- **Bidirectional typing with an expected type in each call of `eval`.** Each expression form then reads an expected type. The evaluator already has the concept of a literal that waits, so this ADR uses it and adds one case.
- **Form A, the sized literal of SystemVerilog: `7'h13`, `3'b101`, `32'd0` (sections 4 and 5).** It is the shortest form after B, and hardware engineers read it each day. The owner did not take it, because it has no generic width: `N'd0` does not exist, so generic code keeps `UInt[N](v)`. It is also a second kind of literal with a new token.
- **Candidates B to F of section 4.** Section 4 gives the reasons.
- **Candidates 1, 2b, 3, and 4 of section 5.** Section 5 gives the reasons.
- **A width from leading zeros.** A deleted zero changes the type with no error.

## Decided questions

The owner decided each question on 2026-12-26:

- **(a) Form R against form A against form B.** Decided: R (section 5). A is the form of SystemVerilog, and B is 36 characters shorter than A. Neither comes next to R.

  ```text
  R: (0.u(3), st.mie, 0.u(19))    tvec & ~3.u(32)    0.u(N)
  A: (3'd0, st.mie, 19'd0)        tvec & ~32'd3      UInt[N](0)
  B: (0u3, st.mie, 0u19)          tvec & ~3u32       UInt[N](0)
  ```

- **(b) A `let` without a type.** Decided: it is an error that asks for the type, as this ADR recommends.

  ```text
  error:  let id = if (first) { 0 } else { 1 };   // S011 asks for `: UInt[1]`
  ```

- **(c) Generic widths.** Decided with R: `0.u(N)` serves a constant width and a generic width.

  ```text
  today:  let mut bits: UInt[B] = 0;     UInt[M](1 << i)
  with R: let mut bits = 0.u(B);         (1 << i).u(M)
  ```

- **(d) Pattern literals.** Decided: a next ADR decides them. The decode table is a static array, not a `match`. One of its 18 raw mask rows, LR.W, could then hold don't-care digits:

  ```text
  now:    Encoding(0xF9F0307F, 0x1000002F)
  later:  0b00010??_00000_?????_?00_?????_0101111, with a width from that ADR
  ```

## Open

- **Inference through `~` and `<<`.** This ADR excludes it, because a static `~1` is -2 today. The four cases of d1 and the two selects of d2 use `v.u(W)` on one operand.

- **The parts of a container.** `(h, 1)` against `(h, 2)` in the arms of an `if` stays `S011`. The select of integers covers a scalar position only. The measurement found no such case in `lib/`.

- **The texts of values.** A text prints a finite value as `UInt[8](3)` today. This ADR keeps that form, so no other pin changes. A later change can print `3.u(8)`.

- **Details of R that this ADR did not analyse.** The spec slice fixes them:

  - The text of the `S010` row "Width of a value that is no integer".
  - The charge of a call of `u` and `s`, and whether such a call takes a call number in the emitted names, as `T(n)` does.

- **Claims not verified:**

  - The size of the change to `parse_print`. The `S001` rule against a minus needs the printer to keep the parentheses of `-(1.u(8))`, so `parse_print` gets a case.
  - That the built select gives the same core text as the typed arms. The measurement deleted one type at a time, and one arm kept its type.
  - That no test pins the fuel or the call numbers of a library design.
  - That `srcgen` stays within `srcgen-size`.
  - That no valid source has a number directly before `_` and a digit. The probe `0x12_34` gives `S001` today.

## Decisions that the owner must confirm

- A hardware `if` or `match` whose arms are integers that differ waits for its type, as `[]` does. Each typed use and each position of the operand rule gives it the type. Reason: the trap of `S011` with a typed target, and one concept that exists already.
- A `let` without a type gives no type, so `S011` stays there with a text that names the fix. The owner decided this on 2026-12-26.
- The form of a width is R: `v.u(W)` and `v.s(W)`, two builtins of the prelude. `x.u(W)` is `UInt[W](x)`, and `x.s(W)` is `SInt[W](x)`. The owner decided this on 2026-12-26. The sized literal `7'h13` of SystemVerilog is not taken. Reason: one form for a constant width and a generic width, no new token, and no second kind of literal.
- `u` and `s` are ordinary prelude functions, `fn u(x: Int, comptime W: Nat) -> UInt[W]` and the same for `s`. The plain call stays valid, and the house style writes the receiver form. This rule was decided at the acceptance.
- A value that does not fit is `S012` at the call. A receiver that is not a static integer is `S010`. A unary `-` directly before a number with `.u` or `.s` is `S001`, with the fixes `255.u(8)` and `(-1).s(8)`.
- A call is no pattern. The lexer gets no new token, the AST gets no node `Expr.sized`, and `srcgen` writes `v.u(w)`.
- `_` can stand between two digits of each number literal, in a slice of its own.
- An arm that does not fit is `S012` at the arm.
- 49 literals of `lib/` move now with no change of the language, outside the slices of this ADR.
- No width comes from leading zeros. Don't-care digits wait for their own ADR, as the owner decided on 2026-12-26.
- No error code changes. Two `S011` texts change, and four rows are new.
- The slices are the spec, the acceptance, inference, the width form, the separators, the book, and the library.
