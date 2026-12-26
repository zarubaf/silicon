# 49. A `UInt` takes a bit range `x[hi:lo]` and a bit index `x[i]`

- Status: proposed
- Date: 2026-12-26

## Context

The language has no syntax for the bits of a value. [ADR 0042](0042-reinterpret-gives-the-bits-of-each-hardware-data-type.md) made bit selection a matter of the library. Its alternative (E) rejected `x[hi:lo]`, `x[i]`, and `{a, b}`. The package `base` then got `bits`, `bit`, `cat`, and `cat_array` (#749), and [ADR 0043](0043-a-call-can-leave-out-the-static-arguments-that-argument-types-fix.md) made their calls shorter.

The owner then read the port of Rocket in `lib/rocket/lib.si` and reversed the decision on 2026-12-26 (#835). The library form reads badly. The language gets real syntax for a bit range of a value, such as `x[7:0]`, and for one bit. The standing direction of the owner applies to each choice below:

- orthogonal concepts, and one concept where two overlap;
- few keywords;
- a mistake must not be silent;
- a form that is useful beyond one design.

This ADR decides the forms, the types, the bounds, the left side of `:=`, the concatenation, the lowering, the texts, the migration, and the slices.

### The library form in real code

`lib/rocket/lib.si` has 216 calls of `b::bits` and `b::bit` on 153 lines: 123 calls of `bits` and 93 calls of `bit`. It also has 23 calls of `b::cat` and 35 concatenations as `reinterpret(UInt[N], (low, ..., high))`. No other package of `lib/` calls `bits` or `bit`.

A call names the low bit and the width, `b::bits(LO, N, x)`. The data sheet and the Chisel source name the high bit and the low bit. Thus each call needs the sum `LO + N - 1` in the head of the reader. The issue text of #835 shows the risk. It reads `b::bits(66, 33, 32, remainder)` as `remainder[65:33]`, but the call gives the bits 64 to 33. The Chisel source of `MulDiv` has `remainder(2*w, w+1)` with `w = 32`, which is also 64 to 33.

The review of this ADR sorted the 216 calls into four classes:

| Class                                | Calls | Example                          | New form                             |
| ------------------------------------ | ----- | -------------------------------- | ------------------------------------ |
| A static range of a name             | 121   | `b::bits(7, 5, c)`               | `c[11:7]`                            |
| A static bit of a name               | 91    | `b::bit(31, io_in1)`             | `io_in1[31]`                         |
| An expression as the operand         | 2     | `b::bit(0, sboard >> rd)`        | `(sboard >> rd)[0]`                  |
| A bound computed in a `comptime for` | 2     | `b::bits(8 * (i % 4), 8, wdata)` | `wdata[8 * (i % 4) + 7:8 * (i % 4)]` |

Eighteen calls use the long form with the width of the operand first, for example `b::bits(66, 0, 32, remainder)`. Each class has a form in section 1, so no call stays in the library.

### What exists today

An LSF job ran small sources of this ADR in both front ends on `main` at `2c6075a8`. Both front ends gave the same bytes in each case:

| Source                                                  | Result in both front ends                                                                                                      |
| ------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------ |
| `o := x[3];` with `x: UInt[8]`                          | `S010` "an index needs an array, a list, or a tuple, not hardware UInt[8]"                                                     |
| `o := v[0];` with `let v = UInt[8](5);`                 | `S010` "an index needs an array, a list, or a tuple, not UInt[8]"                                                              |
| `o := n[0] == 1;` with `let n = 5;`                     | `S010` "an index needs an array, a list, or a tuple, not Int"                                                                  |
| `o := x[7:4];`                                          | `S001` "expected `,` or `]`" at the `:`                                                                                        |
| `o := x[0..4];`                                         | `S001` "expected `,` or `]`" at the `..`                                                                                       |
| `o := x[true ? 1 : 0];`                                 | `S001` "invalid character" at the `?`. The language has no `?:`                                                                |
| `o := {x, x};`                                          | `S001` "expected an expression" at the `{`                                                                                     |
| `o := a[i];` with the port `i: UInt[2]`                 | `S005` "`i` is a port; write a static value at a static position, for example a literal, a `const`, or a `comptime` parameter" |
| `let i = y; o := a[i];` with the port `y`               | `S011` "a static position needs a static value, not a value of `UInt[8]`"                                                      |
| `o := a[4];` with `a: [UInt[4]; 4]`                     | `S013` "the index 4 is out of range for 4 element(s)" at the `4`                                                               |
| `o := x[0, 1];`                                         | `S010` "an index of a value has one argument"                                                                                  |
| `o := a[SInt[2](1)];`                                   | `S010` "an index is a static integer, not SInt[2]"                                                                             |
| `input z: UInt[0];`                                     | `S012` "the width 0 is not 1 to 65536"                                                                                         |
| `o[0] := p; o[1] := p;` with `o: [UInt[4]; 2]`          | `S017` "a `:=` target is a whole resource, not a part of a value; bind the whole resource, for example `r := P(a, b);`"        |
| `let mut v = UInt[8](0); v[3] = p;`                     | `S010` "an index needs an array, a list, or a tuple, not UInt[8]"                                                              |
| `f(v) = x;` and `f(o) := x;`                            | `S001` "expected `;`" at the `=` and at the `:=`                                                                               |
| `o := reinterpret([Bool; 8], x)[3];`                    | `(assign o (extract x 3 1))`                                                                                                   |
| `bits(4, 4, x)`, `bit(3, x)`, and `cat(x, y)` of `base` | `(extract (shru x (const 8 4)) 0 4)`, `(extract (shru x (const 8 3)) 0 1)`, and `(concat x y)`                                 |
| `bits(6, 4, x)` with `x: UInt[8]`                       | `S014` `static assertion failed: bits needs LO + N <= W, not LO = 6, N = 4, W = 8` at the `static_assert` in the library       |
| `fn low(comptime N: Nat, x: UInt[N]) -> UInt[N - 1]`    | Valid. The width `N - 1` evaluates at the instantiation                                                                        |

`firtool` 1.160 writes the three calls of `base` as `assign o = x[7:4];`, `assign b = x[3];`, and `assign c = {x, y};`.

The rows give five facts for the decision:

- **An index of an array is static.** A hardware index is `S005` for a port and `S011` for another value. The book states this rule in chapter 5, "The index is static". A selection by a signal is a library function, for example `b::select`.
- **A `:=` target is a whole resource.** A part of an array or a struct on the left of `:=` is `S017` today. No partial drive exists.
- **The view of a `UInt` as `[Bool; W]` exists.** `reinterpret([Bool; 8], x)[3]` is the bit 3 of `x`, and it lowers to one `extract`.
- **`:` is free inside `[` and `]`.** No rule of the grammar puts `:` after an expression today. The parsers reject it, so no valid source changes its meaning.
- **No width 0 exists.** Thus no value has an empty bit range.

### Where the code lives

| Part                                        | Lean                                                    | Rust                                                                         |
| ------------------------------------------- | ------------------------------------------------------- | ---------------------------------------------------------------------------- |
| Lexer: `:` and `..` are tokens              | `shortSymbols`, `longSymbols` in `Source/Lex.lean`      | `crates/syntax/src/lexer.rs`, `SyntaxKind::Colon` and `DotDot`               |
| Postfix `[` of an expression and of a place | `Parse.suffixes` in `Source/Parse.lean`                 | the postfix loop with `IndexExpr` in `crates/parse/src/expr.rs`              |
| AST node of an index                        | `Expr.index` in `Source/Syntax.lean`, and `Expr.place`  | `Expr::Index` in `crates/parse/src/ast.rs`                                   |
| Index of a value                            | `indexOf` and `pickAt` in `Source/Eval/Container.lean`  | `index_expr` in `crates/elab/src/eval.rs`, and `crates/elab/src/eval/agg.rs` |
| Steps of a place                            | `placeStep` and `placeWalk` in `Source/Eval/Place.lean` | `crates/elab/src/eval/place.rs`                                              |
| The core `extract`                          | `Core.Expr.extract` in `Core/Syntax.lean`               | `Bits::extract` in `crates/core-ir/src/value.rs`                             |
| Lift of `extract` to source                 | none                                                    | `crates/srcgen/src/lift.rs` gives `resize(UInt[n], (x >> lo))`               |

## Decision

### 1. The forms: `x[hi:lo]` and `x[i]`

A value `x` of type `UInt[W]` takes two new postfix forms:

- **The bit range** `x[hi:lo]`: the bits `hi` down to `lo`, both included. Its type is `UInt[hi - lo + 1]`.
- **The bit index** `x[i]`: the bit `i`. Its type is `Bool`.

No other form of a bit selection exists. These are the forms of SystemVerilog and of the Verilog that `firtool` writes. A hardware engineer reads them without a manual.

The bit index needs no new syntax. A `UInt[W]` reads as the array `[Bool; W]`, and its index follows the rules of an array index. Section 4 gives this rule.

The options:

| Option                                                 | For                                                                                                                                                     | Against                                                                                                                                              |
| ------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------- |
| A. `x[hi:lo]` and `x[i]` (recommended)                 | The form of each HDL and of the data sheet. The bounds are the numbers of the data sheet, so no sum is necessary. The emitted Verilog has the same text | A second meaning of `:` next to the type of a declaration. A user from Rust reads it as foreign                                                      |
| B. `x[lo +: n]` of SystemVerilog, also or alone        | Generic code gives the low bit and the width, as `b::bits` does. The width is visible in the source                                                     | Two forms of one selection break "one way". Two sites of `lib/` have this shape. `+:` is a new token                                                 |
| C. `x[lo..hi]`, the range of `comptime for`            | The language already has `..` in `comptime for i in 0..N`. A reuse of the form keeps one concept of a range                                             | `..` excludes its upper end, so `x[7:0]` becomes `x[0..8]`. The low bound comes first, against each data sheet. The range of a loop is no expression |
| D. `x[lo..=hi]`                                        | It includes both ends, as the data sheet does                                                                                                           | A new token `..=` and a second range form. The low bound still comes first                                                                           |
| E. Keep `b::bits(lo, n, x)`                            | No change of the grammar                                                                                                                                | The owner rejected it on the evidence of Rocket                                                                                                      |
| F. A distinct form for one bit, for example `x.bit(i)` | One meaning for each postfix form                                                                                                                       | A `UInt` is a vector of bits in each HDL. The view as `[Bool; W]` makes `x[i]` the existing array index                                              |

Option C has a fair case: the language already has a range, and one concept is better than two. But the range of a loop counts up and excludes its end. A bit range of an HDL counts down and includes its ends. A reuse of `..` with the bit order thus gives `x[7..0]`, a range that `comptime for` reads as empty. A reuse with the loop order gives `x[0..8]`, which nobody reads as the low byte at a glance. The two concepts differ, so they keep two forms.

Option B has a fair case for generic code. Two sites of `lib/` would use it: `b::bits(8 * (i % 4), 8, wdata)` in Rocket near the line 1797, and `last_beat` in `lib/tilelink`. Option A writes it as `wdata[8 * (i % 4) + 7:8 * (i % 4)]`. A `let lo = 8 * (i % 4);` first gives `wdata[lo + 7:lo]`. This cost is small, so B does not pay for a second form.

**The grammar.** The v0.1 grammar changes in two rules:

```text
before: postfix = primary, { "(", [ arguments ], ")" | "[", arguments, "]" | ".", ( IDENT | DEC ) } ;
after:  postfix = primary, { "(", [ arguments ], ")" | "[", arguments, "]" | "[", expr, ":", expr, "]"
                           | ".", ( IDENT | DEC ) } ;
before: place = place_base, { "[", expr, "]" | ".", ( IDENT | DEC ) } ;
after:  place = place_base, { "[", expr, [ ":", expr ], "]" | ".", ( IDENT | DEC ) } ;
```

`type_postfix` does not change. `UInt[7:0]` in a type position thus stays `S001` "expected `,` or `]`". A port index, as in `input req[i]: T;`, does not change either.

**No ambiguity.** The parser decides after the first expression inside the `[`. The next token is `,`, `]`, or `:`. Only `:` starts a range, and a range has exactly two bounds. Each bound is a full `expr`, also an `if` expression. These are the other places of `:` and of `?`:

- **Type ascription.** `let x: T`, a parameter, a field, a port, `reg`, `wire`, and `const` put `:` after a name, never after an expression. The grammar puts no `[` around them.
- **The conditional.** The language has no `?:`. `?` is an invalid character (table above). The conditional is `if (c) { a } else { b }`.
- **Struct values.** A constructor takes positional arguments, `P[8](a, b)`. No `field: value` form exists.
- **`match`.** An arm uses `=>`, a token of its own.
- **Paths.** `::` is one token by the longest match, so `x[b::W - 1:0]` reads the path `b::W`. A typo `x[7::0]` is `S001` at the `::`.
- **The array type.** `[T; N]` is a primary that decides at its own `[` on the `;`. A postfix `[` never meets it.

Thus each source that parses today keeps its parse, and each new parse was `S001` before. The proof `parse_print` keeps its statement.

**The AST.** Both front ends get one node: `Expr.range (pos) (base hi lo : Expr)` in Lean and `Expr::Range { pos, base, hi, lo }` in Rust. A range of a place is a place for the parser (`Expr.place`), so a range on the left gets a typed text, not `S001` (section 5). The dump of section 11.1 prints `(range BASE HI LO)`. The printer writes `BASE[HI:LO]`.

### 2. The operand types

| Operand                       | Bit range and bit index                                | Reason                                                                                                                                                 |
| ----------------------------- | ------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `UInt[W]`, hardware or static | Valid                                                  | The one type whose value is a plain vector of bits                                                                                                     |
| `SInt[W]`                     | `S010`; write `reinterpret(UInt[W], s)[hi:lo]`         | See below                                                                                                                                              |
| `Bool`                        | `S010`                                                 | A `Bool` is one bit. Its bit 0 is the value itself                                                                                                     |
| A struct or an enum           | `S010`; `reinterpret(UInt[data_bits(T)], v)` first     | A field has a name already. The bits of an aggregate need one visible step ([ADR 0042](0042-reinterpret-gives-the-bits-of-each-hardware-data-type.md)) |
| An array, a tuple, or a list  | `x[i]` selects an element, as today. A range is `S010` | Section 4                                                                                                                                              |
| A static `Int` or `Nat`       | `S010`                                                 | A `Nat` has no width, so no bound check is possible. `(n >> i) & 1` stays the static idiom                                                             |

**The forms refuse `SInt`.** SystemVerilog gives an unsigned result for a part select of a signed value. A user who expects a signed field then gets a silent zero extension. That is a mistake that must not be silent. The sign bit of `s` reads as `s < 0`, so the most common use needs no range. Each of the 216 calls of Rocket has a `UInt` operand already, because `bits` takes `UInt[W]`. Thus the rule costs the migration nothing. A later ADR can permit `SInt` with no break, and the reverse is a break.

**A static `UInt` is valid.** `UInt[8](5)[0]` is `true`. The static value uses the same `BitVec` function as the core `extract`. Thus the rule of `static_op_agrees` covers it.

### 3. The bounds and the width

**The bounds are static.** `hi`, `lo`, and `i` are static positions, as each index of a container is. They follow the four checks of an index in section 5.2 of the front-end spec, in this order:

1. Each bound is static: a port is `S005` in pass 4, and another hardware value is `S011` in pass 5. The texts of today apply.
2. The operand is a `UInt[W]` (`S010`, section 8).
3. Each bound is a static `Int` or `UInt`. An `SInt` bound is `S010` "an index is a static integer, not SInt[2]", as today.
4. The range is in order and in range (`S013`, section 8).

The base evaluates first, then `hi`, then `lo`, in source order. Check 4 tests the order first: `hi < lo` is `S013` at `hi`. Then it tests `0 <= lo` and `hi < W`. A bound outside is `S013` at that bound, `hi` first. The texts name the bound and the type, for example `UInt[8]`.

`hi == lo` is valid and gives `UInt[1]`. The width is at least 1, so no empty range exists. `UInt[0]` stays `S012`. Thus `x[i:i]` is the bit as `UInt[1]`, and `x[i]` is the bit as `Bool`.

**A dynamic bit index is out.** `x[i]` with a hardware `i` is a multiplexer, and an array index with a hardware `i` is `S005` or `S011` today. The two forms agree: both take a static index only. A selection by a signal stays explicit in the library:

- `b::select(reinterpret([Bool; 32], x), i)` with `i: UInt[5]`, a balanced tree;
- `((x >> i) & 1) == 1`, a shifter.

A later ADR can permit a hardware index for both forms together, with one rule.

**The width is a fact of the instantiation.** The type of `x[hi:lo]` is `UInt[hi - lo + 1]`. The bounds are static values, so the width is a static `Nat` when the node evaluates. Section 4.2 of the front-end spec checks each width per instantiation. Thus generic code needs no arithmetic over symbols: `x[N - 1:0]` with a parameter `N` is valid. The probe `fn low(comptime N: Nat, x: UInt[N]) -> UInt[N - 1]` above shows the same rule for a result type.

### 4. One postfix form, two meanings

`a[i]` on an array selects an element, and `x[i]` on a `UInt[W]` selects a bit. One rule gives both meanings: a `UInt[W]` is a vector of `W` bits, and its index selects in the view `[Bool; W]`. Thus `x[i]` equals `reinterpret([Bool; W], x)[i]`, which is valid today. The new form does not add a concept. It removes the `reinterpret` from a view that each HDL reader already has. The bit 0 is the element 0, as in the packing order of [ADR 0042](0042-reinterpret-gives-the-bits-of-each-hardware-data-type.md).

**The view applies to reads only.** A write through the view is valid today in three explicit steps:

```text
let mut b = reinterpret([Bool; 8], v);
b[3] = p;
v = reinterpret(UInt[8], b);
```

This ADR does not make `v[3] = p` valid. The reasons:

- No site of `lib/` writes one bit of a local. The two writes of a field in Rocket write a struct field with `b::cat`.
- [ADR 0044](0044-place-update-binds-only-the-new-part.md) binds the leaves of the new part. A bit is a part of one leaf, so the update needs a new rule below a leaf.
- A write of a range belongs with a range on the left of `:=`. Section 5 and question (d) of "Open" keep both for one later ADR.
- A later ADR can permit the write with no break. Each such source is `S010` now.

The postfix `[` already has more than one meaning by its operand. It gives a type with `UInt[8]`, a struct specialization with `P[8]`, a port of a family with `req[k]`, and a character of a string with `s[i]`. A bit index is one more case of this kind.

A chain reads from left to right:

- `regs[3][31]` is the bit 31 of the element 3 of an array of `UInt[32]`.
- `regs[3][7:0]` is the low byte of the element 3.
- `insn[19:15][1:0]` is the two low bits of the field. `insn.b::bits(15, 5).b::bits(0, 2)` of the book, chapter 10, becomes this form.

**A range on an array is out of scope.** `a[3:1]` would give a sub-array. The reference designs need it rarely, and the high-first order is a convention of bit vectors, not of arrays. `a[3:1]` is `S010` "Bit range of a container" (section 8). Its text names the element index. A later ADR can add a sub-array, if a use shows up.

### 5. The left side of `:=` and of `=`

A bit range and a bit index are no target. The rule is the rule of today for a part of an array or a struct:

- **`:=`.** `r[3:0] := v;` is `S017` "Bit range as a target". The text of today shows a struct, so the row gets a text that names the fix: drive the whole value. A wire, a register, an output, and a child input keep one whole binding. `S018` does not change.
- **`=`.** `v[3:0] = p;` on a `let mut` local is `S010` "Bit range as a place". The text names the whole value with a concatenation.
- **A `mut` actual.** A range as the argument of a `mut` parameter is `S010` "Bit range as a place" too.

The parser accepts the range as a place step, so each case gets a typed text at the evaluation, not `S001` "expected `;`".

Real code needs no partial write. Chisel has no assignment to a part of a `UInt`, so the Chisel sources of `lib/` have none. The port of Rocket has two writes of a field of a value, both in `counter_next`. Each one joins the new bits and the old bits with `b::cat`. A partial drive needs a binding rule for each bit and a new kind of `S018`. Two sites do not pay for that.

A local place update of a range has one clear meaning by [ADR 0044](0044-place-update-binds-only-the-new-part.md): the root gets a new leaf of `concat` and `extract` nodes. It can come later with no break. The register update keeps its one `:=`.

### 6. Concatenation: the main finding, and the choice of the owner

The ranges remove the sums from Rocket. The concatenation is then the main cost of reading that remains. This section gives the owner the candidates in code. The recommendation is option (i).

**The problem.** Rocket joins values in 58 places: 35 tuples with `reinterpret` and 23 calls of `b::cat`. Two orders meet in each tuple:

- A tuple lists its parts from the low end. `reinterpret(UInt[5], (c, a))` gives `(concat a c)`: the first element takes the low bits (front-end spec, section 5.1, **Bits of a value**).
- Each range inside the tuple reads from the high end, `c[10:9]`.

Thus the order flips at two levels. The text reads backwards against Chisel `Cat`, against SystemVerilog `{}`, and against the immediate tables of the RISC-V specification. These list the high part first.

`b::cat(high, low)` has the high-first order, but it has two other limits:

- It takes exactly two parts, so three parts nest: `b::cat(a, b::cat(b, c))`. The language has no variadic function.
- It takes `UInt` only. A `Bool` part, such as `fits` or `c[12]`, needs `reinterpret(UInt[1], x)` or the range `x[i:i]`.

**The candidates.**

- **(i) An infix operator `a ## b`, as in Chisel.** The left operand takes the high bits. `#` is no token today: neither `shortSymbols` and `longSymbols` of `Source/Lex.lean` nor the table of `crates/syntax/src/lexer.rs` has it. Thus `#` is `S001` "invalid character", and no valid source changes its meaning. The draft ADR 0050 on sized literals uses only `'` after a number, so `8'h5A ## x` reads one way.
- **(ii) A form with any count of parts, most significant first.** A built-in `cat(a, b, c)` of the prelude, or a bracket form `[| a, b, c |]`. The first needs a function with no fixed arity, which the prelude does not have (`S007`). The second needs two new tokens and a new primary.
- **(iii) The library.** `b::cat` keeps its order. It could take `Bool` parts through a generic parameter with `data_bits`, but that parameter also takes a struct with no visible step. Three parts still nest, because no function takes any count of parameters.

The three real excerpts in each form. The RVC jump immediate, from the line 407:

```text
today: reinterpret(UInt[12], (UInt[1](0), c[5:3], c[11], c[2], c[7], c[6], c[10:9], c[8], c[12]))
(i):   c[12] ## c[8] ## c[10:9] ## c[6] ## c[7] ## c[2] ## c[11] ## c[5:3] ## UInt[1](0)
(ii):  cat(c[12], c[8], c[10:9], c[6], c[7], c[2], c[11], c[5:3], UInt[1](0))
(iii): b::cat(c[12:12], b::cat(c[8:8], b::cat(c[10:9], b::cat(c[6:6], b::cat(c[7:7],
           b::cat(c[2:2], b::cat(c[11:11], b::cat(c[5:3], UInt[1](0)))))))))
(iv):  {c[12], c[8], c[10:9], c[6], c[7], c[2], c[11], c[5:3], UInt[1](0)}
```

The counter write of the CSR file, from the line 1185:

```text
today: b::cat(c.large[57:26], wdata[31:6])
(i):   c.large[57:26] ## wdata[31:6]
(ii):  cat(c.large[57:26], wdata[31:6])
(iii): b::cat(c.large[57:26], wdata[31:6])
(iv):  {c.large[57:26], wdata[31:6]}
```

Three parts with a `Bool`, the divide step of `MulDiv`, from the line 117:

```text
today: b::cat(upper, b::cat(remainder[31:0], reinterpret(UInt[1], fits)))
(i):   upper ## remainder[31:0] ## fits
(ii):  cat(upper, remainder[31:0], fits)
(iii): b::cat(upper, b::cat(remainder[31:0], reinterpret(UInt[1], fits)))
(iv):  {upper, remainder[31:0], fits}
```

Forms (i), (ii), and (iv) list the parts in the order of the data sheet. The RVC line of (i) is the table `offset[11|4|9:8|10|6|7|3:1|5]` of the RISC-V specification, part by part.

**The rules of option (i):**

- **Grammar.** A new level between `comparison` and `shift`: `concat = shift, { "##", shift } ;`. It binds weaker than each arithmetic operator and each shift, and stronger than each comparison. Thus `a +% 1 ## b` is `(a +% 1) ## b`, and `a ## b == c` is `(a ## b) == c`. Chisel binds `##` stronger than `+`, so a port from Chisel keeps its parentheses.
- **Associativity.** Left. A join is associative, so the order of the nodes does not change the bits.
- **Operands.** A `UInt[W]` or a `Bool`, static or hardware. A `Bool` has 1 bit. `SInt`, an aggregate, `Int`, and `Nat` are `S010` with a `reinterpret` fix or a width fix, as for a range. `x ## 0` is thus `S010`, because `0` has no width. `x ## UInt[2](0)` and, with ADR 0050, `x ## 2'd0` are valid.
- **Width.** `UInt[A] ## UInt[B]` has the type `UInt[A + B]`. A sum above 65536 is `S012`, as each width is.
- **Lowering.** `(concat a b)` with `a` high, the core node that `b::cat` makes today. A chain gives nested `concat` nodes. A static pair gives a static `UInt`, so `static_op_agrees` gets a row.
- **Printer.** `a ## b ## c`, with parentheses only where the precedence needs them. The dump has `(binary concat A B)`.
- **SystemVerilog.** `{a, b}`. The probe of `b::cat` showed `assign c = {x, y};`. This ADR expects that the canonicalizer of `firtool` flattens a nested chain into one `{a, b, c}`. Slice 4 checks this.

**The cost of option (i).** One token in two lexers, one binary operator, its texts, one lowering row, one row of `static_op_agrees`, the `parse_print` case, and a lift of `concat` in `srcgen`. The estimate is 300 to 500 lines outside test data, slice 4 of section 11.

Before the answer of the owner, this ADR recommended option (i). It gives one order, the order of the data sheet, with any count of parts. It accepts `Bool`, and it adds one operator and no keyword.

**The owner answer of 2026-12-26.** The owner judged `##` acceptable and asked about the form of SystemVerilog, `{a, b, c}`, with a trailing comma. The candidate (iv) below works that form out in full, against `##`.

- **(iv) The brace form `{a, b, c}`, as in SystemVerilog.** The first part takes the high bits. A trailing comma is valid: `{a, b,}`.

**Can both parsers tell a concatenation from a block?** Yes, with one token of lookahead and no change of the statement rules. The facts of today, from both front ends on `main` at `9a13ec15`:

| Source                                  | Result in both front ends                  |
| --------------------------------------- | ------------------------------------------ |
| `o := {x};` and `let v = {x};`          | `S001` "expected an expression" at the `{` |
| `o := if (c) {x, y} else {x};`          | `S001` "expected `}`" at the `,`           |
| `0 => {x},` as a `match` arm            | `S001` "expected an expression" at the `{` |
| `if (c) { let a = x; a } else { x }`    | `S001` "expected an expression" at `let`   |
| `fn f(x: UInt[8]) -> UInt[8] { x }`     | `S001` "expected `;`" after `x`            |
| `{ let a = x; o := a; }` as a statement | Valid: a block statement                   |

Thus Silicon has no block with a value. A block is a statement only, and a function returns with `return`. The arm of an `if` is `{`, one expression, `}`, as a part of the `if` form. A `{` at the start of an expression is free in both parsers.

**The rule.** `primary` gets one case: a `{` starts a concatenation. The parts follow as the arguments of an array literal `[a, b]`, with a comma between them and an optional comma at the end. The parsers already have this list:

- Lean: `Parse.primary` reads `[` with `args f "]"`. The new case reads `{` with `args f "}"` and makes `Expr.concat (pos) (parts : List Expr)`.
- Rust: `primary` in `crates/parse/src/expr.rs` calls `array` at `[`. The new case calls the same list with `RBrace` and makes a `ConcatExpr` node.
- `stmt` does not change. It reads a `{` at the start of a statement as a block, as today. A statement can start with an expression only at a name or an `@`.

The proof `parse_print` gets the case of the new primary. It follows the case of the array literal in `Parse/Expr.lean`, which already reads a list up to a closing token. The printer writes `{a, b}` with no trailing comma, so the parse of the print gives the same AST.

**The edge cases:**

- **One part.** `{a}` is a concatenation of one part, so its value is `a`. `{a,}` is the same.
- **No part.** `{}` is `S001`, because no `UInt[0]` exists (section 12). With a zero width later, `{}` can become the empty value.
- **Replication.** `{4{x}}` is out of scope. The core node `replicate` exists, and a later ADR can add a form with a use.
- **A trailing comma.** It is valid, as in an array literal. It also keeps a list across lines easy to change.

**The traps, and what each parser does:**

| Source                       | Meaning under (iv)                                              | What the user writes           |
| ---------------------------- | --------------------------------------------------------------- | ------------------------------ |
| `if (c) {a, b} else {d}`     | `S001` "expected `}`" at the `,`. The braces belong to the `if` | `if (c) { {a, b} } else { d }` |
| `if (c) {a} else {d}`        | The arms `a` and `d`, as today                                  | Nothing new                    |
| `0 => {a, b},` in a `match`  | A concatenation: an arm is an expression                        | Nothing new                    |
| `fn f() -> UInt[8] { a, b }` | `S001` "expected `;`" at the `,`: the body is a block           | `return {a, b};`               |
| `let x = {a, b};`            | A concatenation                                                 | Nothing new                    |

The first row is the only real trap. A hardware engineer reads `if (c) {a, b}` as a concatenation in an arm. The parser reports it, so the mistake is not silent. The text of the `S001` can name the fix `{ {a, b} }`. A later rule can read the arm braces as a concatenation, because `{a}` and `a` have one value. This ADR does not take that rule.

**Braces with more meanings.** `{` opens a block statement, the arms of an `if`, the arms of a `match`, a body, and a domain map today. Issue #841 plans a record with named fields, `Parcel { pc: a, bits: b }`. The record form follows a type name, and the concatenation starts an expression, so the token before the `{` decides. The two forms stay apart:

- A record without its name, `{ pc: a, bits: b }`, is `S001` at the `:`.
- A missing `;` in a block is `S001`, because `,` separates no statements.
- A missing `,` in a concatenation, `{a b}`, is `S001`.
- A swap of two parts is silent in each form, as in SystemVerilog and Chisel.

No typo found changes a meaning silently. The cost is a fifth meaning of `{`, each in its own position. That cost is against "orthogonal concepts", but each meaning has its own syntax position.

**Precedence.** `##` needs a level, and braces need none. Under the level of option (i):

| Source        | Meaning under (i) | Chisel          |
| ------------- | ----------------- | --------------- |
| `a ## b +% c` | `a ## (b +% c)`   | `(a ## b) +% c` |
| `a ## b == c` | `(a ## b) == c`   | the same        |
| `!a ## b`     | `(!a) ## b`       | the same        |

The first row differs from Chisel. The width check finds most such errors, because the two parses need different widths of `c`. A reader still needs the table. A rule that refuses `##` next to an arithmetic or a shift operator without parentheses removes the question. It is an `S001` rule, as for `a < b < c` today. With braces, `{a, b +% c}` has one reading.

**Lines.** The 9 parts of the RVC jump immediate across three lines:

```text
braces:
    let jump_imm = {
        c[12], c[8], c[10:9], c[6],
        c[7], c[2], c[11], c[5:3],
        UInt[1](0),
    };
operator:
    let jump_imm = c[12] ## c[8] ## c[10:9] ## c[6]
        ## c[7] ## c[2] ## c[11] ## c[5:3]
        ## UInt[1](0);
```

The list adds and removes a line with no change of the other lines. The operator chain needs `##` at each line start or end.

**Diagnostics.** A part that is not a `UInt` or a `Bool` gets the rows of option (i) in both forms, at the part. A list gives the number of the part in the text: "the part 3 of the concatenation is SInt[4]; write `reinterpret(UInt[4], x)`". An operator gives the position of the operand only.

**The output.** Both forms lower to one `concat` chain and give `{a, b, c}` in the emitted SystemVerilog.

**A third spelling.** `@cat(a, b, c)` uses the `@` builtins of slice 4. It needs no new token and has no clash. But the five `@` builtins are queries of the elaboration, not operations on hardware. A sixth builtin with any number of operands mixes two kinds in one family. `[| a, b |]` needs two new tokens for the look of the braces. Neither is better than (iv).

**The cost of option (iv).** One primary in two parsers, with the list of the array literal. The rest equals option (i): texts, lowering, `static_op_agrees`, `parse_print`, and `srcgen`. No lexer changes. The estimate is 250 to 450 lines outside test data.

**The recommendation is option (iv), braces, with moderate strength.** Both (i) and (iv) work. Braces win on four points:

- the look of SystemVerilog and of the data sheet;
- a list across lines with a trailing comma;
- no precedence level and no table for a reader;
- no new token.

`##` wins on one point: `{` keeps fewer meanings, and `if (c) {a, b}` cannot occur. That trap gives an error, not a silent change. The owner decides.

**One migration.** The 58 sites change in slice 5 with the 216 ranges, in one pull request. A second pass over the same lines costs a second review of Rocket. Thus the owner decides this section before slice 5. With option (iii), slice 5 keeps the 35 tuples and the 23 calls as they are. The excerpts above have a line for option (iv) too.

### 7. Semantics and lowering

The core IR does not change. Its `extract` node has the exact meaning:

| Source                         | Core                                                              |
| ------------------------------ | ----------------------------------------------------------------- |
| `x[hi:lo]` on hardware         | `(extract x lo (hi - lo + 1))`                                    |
| `x[i]` on hardware             | `(extract x i 1)`, a value of type `Bool`                         |
| Either form on a static `UInt` | `(const n v)` of the static result, by the rule of a static value |

The lowering makes one `extract` node and no shift. `b::bits` makes `(extract (shru x (const 8 4)) 0 4)` today, so the core IR gets smaller. The node charges 1 in the lowering, as each core node does. The range node charges 1 at its node, then its bounds charge as expressions, as an index does. The cost spec gets the row.

The Lean proofs that change:

- **`parse_print`** (`Source/Proof/ParsePrint/`). `Tokens.lean`, `Erase.lean`, `Parse/Expr.lean`, `Parse/Stmt.lean`, `Statement.lean`, and `Run.lean` get the case of the range node. `Parse/Stmt.lean` has its own case `| index =>` for a place. The statement and the precondition do not change.
- **The fuel proofs** (`Source/Proof/Fuel/`). They follow the new branch of `Eval`. The statement of `eval_cost` does not change.
- **`static_op_agrees`** (`Source/Proof/StaticOps/`). It gets the row of a static range. The function is the one of the core `extract`.

The emitted SystemVerilog is `x[7:4]` and `x[3]`, as `firtool` writes for the library form today. The name map does not change: it holds ports, registers, memories, and instances, and no `let` name.

### 8. Diagnostics

No code is new, and no code goes away. The rule `arch-codes` thus sees no change. The rows of section 6.2 of the front-end spec, with `{v}` the text of the operand value as today:

| Code   | Case                              | Message                                                                                                  |
| ------ | --------------------------------- | -------------------------------------------------------------------------------------------------------- |
| `S010` | Index of a value (changed)        | an index needs an array, a list, a tuple, or a UInt, not {v}; remove the index                           |
| `S010` | Bit index of other data (new)     | an index of {v} needs a UInt; write `reinterpret(UInt[{n}], x)[i]`                                       |
| `S010` | Bit range of a container (new)    | a bit range `[hi:lo]` needs a UInt, not {v}; select each element with a static index                     |
| `S010` | Bit range of other data (new)     | a bit range `[hi:lo]` needs a UInt, not {v}; write `reinterpret(UInt[{n}], x)[hi:lo]`                    |
| `S010` | Bit range of a static value (new) | a bit range `[hi:lo]` needs a UInt, not {v}; give the value a width first, for example `UInt[8](n)[3:0]` |
| `S010` | Bit range of a type (new)         | a type takes its arguments as `[a, b]`, not as a bit range `[hi:lo]`                                     |
| `S010` | Bit range as a place (new)        | a bit range is not a place; assign the whole value, for example `v = {v[7:4], x};`                       |
| `S017` | Bit range as a target (new)       | a bit range is not a `:=` target; drive the whole value, for example `r := {r[7:4], x};`                 |
| `S013` | Bit out of range (new)            | the bit {i} is out of range for {t}; use a bit from {m} down to 0                                        |
| `S013` | Bit range out of range (new)      | the bit range [{hi}:{lo}] is out of range for {t}; use bounds from {m} down to 0                         |
| `S013` | Reversed bit range (new)          | the bit range [{hi}:{lo}] has its high bound below its low bound; write [{lo}:{hi}]                      |

The placeholders: `{n}` is `data_bits` of the type of the operand, `{t}` is the type, and `{m}` is `W - 1`. "Bit index of other data" and "Bit range of other data" apply to an operand of a hardware data type that is not a `UInt`. "Bit range of a static value" applies to each other value that is not a container, for example `Int` or `String`.

The row "Index of a value" is new in the table, and its text changes. Its site is `unlisted` in `tests/inventory/spec-texts.txt` today (#354), so the inventory line goes away. One pin changes: `tests/source/check/s010_typeof_memory_step.si` gets "an index needs an array, a list, a tuple, or a UInt, not a memory".

The texts of these cases stay:

- `S005` and `S011` of a bound that is not static;
- `S010` "an index is a static integer, not {t}" of each bound;
- `S010` "an index of a value has one argument" of `x[0, 1]`;
- `S001` "expected `,` or `]`" of a range in a type position and of `x[a:b, c]`.

The rule `spec-texts` reads each row and the literals of both front ends in both directions. Each new row gets a pin in `tests/source/check/`.

The two place rows show the concatenation of section 6 in the form that the owner chooses. With option (iii) of section 6, the examples become `v = b::cat(v[7:4], x);` and `r := b::cat(r[7:4], x);`. The same holds when slice 3 merges before slice 4. Slice 4 then changes the two texts to the chosen form. Section 12 adds the row "Empty bit range".

### 9. Migration

`bits` and `bit` go away from `base`. One form for one selection is the rule of the owner. A static argument as a value has a form in the syntax: `x[lo + n - 1:lo]`. `cat`, `cat_array`, and `reverse` stay until the owner decides section 6. The README of `base` changes its table of bit functions. The version of `base` is 0.1.0, and its contract can change until 1.0.

[ADR 0042](0042-reinterpret-gives-the-bits-of-each-hardware-data-type.md) also named a function `bit_at` for a bit at a hardware index. `base` never got it, and it does not come now. A hardware bit read is `(x >> i)[0]`, and Rocket has one such site.

The rewrite of `lib/rocket/lib.si` is mechanical:

| Before                                                                                | After                                                                   |
| ------------------------------------------------------------------------------------- | ----------------------------------------------------------------------- |
| `b::bits(LO, N, x)` with literals                                                     | `x[LO + N - 1:LO]`, with the sum as one literal                         |
| `b::bits(W, LO, N, x)`                                                                | the same, and `W` goes away                                             |
| `b::bit(I, x)` and `b::bit(W, I, x)`                                                  | `x[I]`                                                                  |
| `reinterpret(UInt[1], b::bit(I, x))`                                                  | `x[I:I]`                                                                |
| A computed bound in a `comptime for` (two sites)                                      | `m_interrupts[i]`, and `wdata[lo + 7:lo]` after `let lo = 8 * (i % 4);` |
| An operand that is not a name, for example `b::bits(0, 32, reinterpret(UInt[33], e))` | `reinterpret(UInt[33], e)[31:0]`                                        |

The `.deps` maps of `lib/` hold the SHA-256 of `base/lib.si` and `rocket/lib.si`, so their digests change in the same commit. These files outside `lib/rocket` name `bits` or `bit` and change too:

- `lib/base/README.md`: the table of bit functions and the Chisel note `x(hi, lo)`;
- `tests/source/lib/base/bits.si`, `bits_range.si`, and `receiver_path.si`, and `tests/source/lib/rocket/`;
- `tests/source/check/s007_receiver_path_short_arity.si`: it calls `insn.b::bits` with too many arguments, so it moves to another function with an inferable parameter, for example `b::update`, and keeps `S007`;
- `tests/source/book/ch10/fields.si` and its block in chapter 10;
- `doc/book/05-aggregates.md`, near the line 748: the example `insn.b::bits(7, 5)` of a receiver call with a path. The lines `rocket_self` (`PASS`) and `rocket_mutant` (`FAIL`) of `tests/inventory/sec.txt` must keep their results.

The book changes in four places:

- chapter 2: a section on the bits of a `UInt`;
- chapter 5: the index of a `UInt`;
- chapter 10: the table of `base` and the example `fields.si`;
- appendix A: the rows of `x[7:4]` and `x[3]`.

### 10. Before and after: five excerpts of `lib/rocket/lib.si`

The divider of `MulDiv`, from the line 94:

```text
before:
    let op = operation(b::bits(5, 0, 3, io_req_bits_fn));
    let sign_a = op.signed_a && b::bit(32, 31, io_req_bits_in1);
    let result = if (res_hi) { b::bits(66, 33, 32, remainder) } else { b::bits(66, 0, 32, remainder) };
    let difference = b::bits(66, 32, 33, remainder) -% divisor;
    let fits = !b::bit(33, 32, difference);
    let digit = reinterpret(SInt[9], b::cat(1, 8, b::bits(66, 32, 1, remainder), b::bits(66, 0, 8, remainder)));
after:
    let op = operation(io_req_bits_fn[2:0]);
    let sign_a = op.signed_a && io_req_bits_in1[31];
    let result = if (res_hi) { remainder[64:33] } else { remainder[31:0] };
    let difference = remainder[64:32] -% divisor;
    let fits = !difference[32];
    let digit = reinterpret(SInt[9], b::cat(remainder[32:32], remainder[7:0]));
```

The ALU, from the line 225:

```text
before:
    let sign1 = b::bit(31, io_in1);
    let slt = if (sign1 == sign2) { b::bit(31, adder_out) } else { if (b::bit(1, io_fn)) { sign2 } else { sign1 } };
    io_cmp_out := b::bit(0, io_fn) != compare;
    let shamt = b::bits(0, 5, io_in2);
    let shout_r = b::bits(0, 32, reinterpret(UInt[33], extended >> shamt));
after:
    let sign1 = io_in1[31];
    let slt = if (sign1 == sign2) { adder_out[31] } else { if (io_fn[1]) { sign2 } else { sign1 } };
    io_cmp_out := io_fn[0] != compare;
    let shamt = io_in2[4:0];
    let shout_r = reinterpret(UInt[33], extended >> shamt)[31:0];
```

The encoder of a B-type instruction, line 357. A `Bool` packs as one bit, so `imm[11]` takes the place of `b::bits(11, 1, imm)`:

```text
before:
    return reinterpret(UInt[32], (opcode, b::bits(11, 1, imm), b::bits(1, 4, imm), funct3, rs1, rs2, b::bits(5, 6, imm), b::bits(12, 1, imm)));
after:
    return reinterpret(UInt[32], (opcode, imm[11], imm[4:1], funct3, rs1, rs2, imm[10:5], imm[12]));
```

The RVC expander, quadrant 1, from the line 402:

```text
before:
    let rd = b::bits(7, 5, c);
    let imm = reinterpret(UInt[6], (b::bits(2, 5, c), b::bit(12, c)));
    let jump_imm = reinterpret(UInt[12], (UInt[1](0), b::bits(3, 3, c), b::bit(11, c), b::bit(2, c), b::bit(7, c), b::bit(6, c), b::bits(9, 2, c), b::bit(8, c), b::bit(12, c)));
after:
    let rd = c[11:7];
    let imm = reinterpret(UInt[6], (c[6:2], c[12]));
    let jump_imm = reinterpret(UInt[12], (UInt[1](0), c[5:3], c[11], c[2], c[7], c[6], c[10:9], c[8], c[12]));
```

The wide counter of the CSR file, from the line 1183:

```text
before:
    let carry = b::bit(6, next_small) && !inhibit;
    let written_low = WideCounter(b::bits(0, 6, wdata), b::cat(b::bits(26, 32, c.large), b::bits(6, 26, wdata)));
    let written_high = WideCounter(c.small, b::cat(wdata, b::bits(0, 26, c.large)));
after:
    let carry = next_small[6] && !inhibit;
    let written_low = WideCounter(wdata[5:0], b::cat(c.large[57:26], wdata[31:6]));
    let written_high = WideCounter(c.small, b::cat(wdata, c.large[25:0]));
```

Each bound of the new form is a number of the data sheet or of the Chisel source. The tuples of the RVC immediates still list their parts from the low end. Section 6 gives the forms that remove that cost.

### 11. The slices

Each slice stays below 1,500 changed lines outside test data, or it names #835 in a `Size-Exempt:` trailer. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`).

1. **The spec.** One pull request with prose only:

   - Front-end spec: a departure of section 1 with the grammar of section 1 of this ADR. The rules of sections 5.1 and 5.2 for the operand, the bounds, and the checks. A row of section 7.4. Section 10.3 for `static_op_agrees`.
   - The rows of section 8 in section 6.2, also the new text of "Index of a value".
   - Cost spec: the charge of the range node.
   - The history of the front end: decision row F82.
   - A `test` commit after the `docs` commits: the lines `lean`, `rust`, and `pin` of #835 in `tests/inventory/spec-texts.txt` for each new row. `cargo xtask check` reports a missing site as a warning, so the `docs` commit passes alone. `just ci` runs `spec-texts --strict`, so the pull request needs the lines.
   - Done: `just ci` passes, with `doc-sentence-lines` and `spec-texts --strict`. No file below `lean/`, `crates/`, or `tests/` changes, except the inventory lines.

2. **Acceptance.** The owner sets this ADR to `accepted`. The status of ADR 0042 becomes "accepted, partly superseded by ADR 0049", for its alternative (E) and the library form of `bits` and `bit`. Done: only the two status lines change.

3. **The implementation.** One pull request with these commits, in order:

   1. `feat(lean)`: `Syntax`, `Parse`, `Print`, `Resolve`, `Check`, the evaluation in `Eval` and `Eval/Container`, the places in `Eval/Place`, `Eval/Scan`, `Eval/Infer`, `Eval/Reflect`, and `Eval/Target`. Also the proofs of section 7. `lake build` passes with no `sorry`.
   2. `test(lean)`: the `#guard` pins of `Source/Test/` for the parse, the print, the dump, and the evaluation. The `lean` gap lines of #835 go away.
   3. `feat(parse)`, `feat(resolve)`, `feat(typeck)`, `feat(elab)`: the Rust front end, one commit for each crate, in the order of the pipeline. `typeck` marks the two bounds as static positions.
   4. `test(parse)` and `test(elab)`: the Rust unit test expectations of the dump and of the texts, in commits of their own. The `rust` gap lines of #835 go away.
   5. `feat(srcgen)`: the lift writes `(extract x lo w)` as `x[lo + w - 1:lo]` for one choice of the generator, and keeps the `resize` form for the other. Then `diff-si` covers the form. The rule `srcgen-size` must pass. The review measured 24,799 lines of `srcgen` and 32,634 lines of `elab`: 76.0% against 83%, about 2,280 lines of room. A `test(srcgen)` commit then changes the expected lifts in `lift.rs`.
   6. `test`: the source files of `tests/source/run/`, `tests/source/check/`, and `tests/source/parse/`, and the changed pin. The inventory loses the `pin` lines of #835 and the `unlisted` line of the old index text.

   Done: `just ci` passes. Both front ends give equal core IR and equal vectors for each new file. `silicon build` of `x[7:4]` gives `(extract x 4 4)` and `assign o = x[7:4];`.

4. **The concatenation (with option iv or i of section 6).** One pull request in the commit order of slice 3. It holds the spec rows, the grammar departure, and the new primary or `##` in the lexers. It also holds the operation, its texts, its lowering to `concat`, and the lift of `concat` in `srcgen`. Done: `just ci` passes, and `silicon build` of the form gives `(concat a b)` and `{a, b}`. With option iii, this slice changes `lib/base` instead.

5. **The library.** One pull request with three commits, in order:

   1. `refactor(lib)`: `lib/rocket` moves to the syntax by the table of section 9, and to the concatenation form of section 6. The `.deps` digests follow. No test expectation changes.
   2. `test`: the tests of `base`, the arity test, and the book example `fields.si` with its block move off `bits` and `bit`.
   3. `refactor(lib)!`: `lib/base` loses `bits` and `bit`, with its README and its digests.

   The 58 concatenations change in the same pull request as the ranges, so each line of Rocket changes once. Thus the owner decides section 6 before slice 5.

   Done: no call of `b::bits` or `b::bit` is left in `lib/`, `tests/`, and `doc/book/`. `cargo xtask sec` keeps each line of `tests/inventory/sec.txt`.

6. **The book.** Chapters 2, 5, and 10, and appendix A get the ranges and the concatenation. The examples live under `tests/source/book/`. Done: `just ci` passes, with `book-examples`.

**The size.** The commit `5aa56b76` of [ADR 0046](0046-a-receiver-call-can-name-its-function-by-a-path.md) changed 423 lines in 14 Lean files: a parse, a print, and a resolve rule. This change adds an evaluation rule, a static operation, and the fuel cases too. The estimate for slice 3, outside test data:

| Part                 | Lines          |
| -------------------- | -------------- |
| Lean code and proofs | 700 to 1,000   |
| Rust code            | 400 to 550     |
| `srcgen`             | 30 to 60       |
| Total                | 1,130 to 1,610 |

The upper end is above 1,500. Thus the pull request can need a split. The split point is after the commit `test(lean)`. The first pull request holds the Lean commits only. The second holds the Rust commits, `srcgen`, and the shared files of `tests/source/`. No shared file uses the form before the second pull request, so `main` stays green between the two. A `Size-Exempt:` trailer with #835 is the other choice. Slice 4 changes 300 to 500 lines. Slice 5 changes about 350 lines of `lib/`. Slice 1 and slice 6 change about 150 lines each.

### 12. Zero width and negative bounds

The owner named a fault of Verilog: `i[NrBuses-1:0]` with `NrBuses = 0` gives a negative bound and a zero size. This section states what Silicon does today and what this ADR adds.

The facts, from both front ends on `main` at `9a13ec15`. Both gave the same bytes:

| Case                                              | Result today                                                                               |
| ------------------------------------------------- | ------------------------------------------------------------------------------------------ |
| A type `UInt[0]`                                  | `S012` "the width 0 is not 1 to 65536". The row of `S012` says "A width is 1 to 65536"     |
| `input x: UInt[N];` with the top `Top(0)`         | The same `S012` at the type, at the line of the port                                       |
| `output o: UInt[N - 1];` with `N = 0`             | `N - 1` is the static `Int` -1, not an error. Then `S012` "the width -1 is not 1 to 65536" |
| `n - 1` passed to a `Nat` parameter, with `n = 0` | `S012` "-1 is not a Nat; use an integer that is 0 or more"                                 |
| `input a: [UInt[8]; 0];`                          | Valid. An empty type has no core port (front-end spec, section 7.5)                        |
| `comptime for i in 0..0`                          | Valid, with no pass                                                                        |
| `UInt[log2_ceil(1)]`                              | `S012` "the width 0 is not 1 to 65536". `b::index_width` gives at least 1 for this reason  |
| A concatenation with a part of width 0            | No such part exists                                                                        |
| The core IR                                       | `E005`: each declared number is at least 1 (core IR spec)                                  |

Thus Silicon never gives a silent wrong width. Each zero or negative width is `S012` at the type, with the value in the text. The Verilog fault cannot occur.

**`x[N-1:0]` at `N = 0` under this ADR.** The operand `x: UInt[N]` is already `S012` at its declaration. With an operand of another width, the bounds are -1 and 0. The range then has `hi - lo + 1 = 0` bits. This case gets its own row, so its text names the empty range, not a reversed range:

| Code   | Case                  | Message                                                                                                   |
| ------ | --------------------- | --------------------------------------------------------------------------------------------------------- |
| `S013` | Empty bit range (new) | the bit range [{hi}:{lo}] has no bits; a range has at least one bit, so guard the case with `comptime if` |

"Reversed bit range" keeps the cases with `hi < lo - 1`. Both rows name the values of the bounds. The position is the bound `hi`, so the expression with the parameter is in the line of the text.

**Should `UInt[0]` be a legal type?** Chisel has wires of width 0, and SystemVerilog has none. With a legal type of width 0, generic code becomes total. Then the type `UInt[N]` works at `N = 0` with no `comptime if`. Its only value is zero. The language already has empty types such as `()` and `[T; 0]` today. A port, a register, or a wire of an empty type has no core node, and it still needs one `:=`. Section 7.5 of the front-end spec gives the rule. Thus most of the machinery exists.

A `UInt[0]` must then become total in these places:

- ports, wires, and registers of `UInt[0]`, by the rules of an empty type;
- arrays of length 0, as today;
- the identity of a concatenation: `{}` or a part of width 0;
- `==` of two `UInt[0]` values, which is always `true`;
- the operators, `resize`, and `reinterpret` to and from `UInt[0]`, also of an empty aggregate;
- the emitted SystemVerilog, which has no signal of width 0: such a port disappears from the text and from the name map;
- the `S012` row, which becomes "0 to 65536";
- `b::index_width`, which can then give `log2_ceil(n)`.

The core IR keeps its rule `E005`. A value of width 0 lowers to no node, as an empty type does today.

**The effect on this ADR.** An inclusive range `[hi:lo]` cannot write an empty range: `x[N-1:0]` at `N = 0` needs the bound -1. A start and a width, `x[lo +: n]` with `n = 0`, can write it. So can a half-open range. Thus generic code that must work at `N = 0` needs one of those forms, if `UInt[0]` becomes legal.

**The recommendations:**

- Now: a width stays 1 to 65536, and `x[N-1:0]` at `N = 0` gives the row "Empty bit range". No width is ever silent.
- A separate ADR decides `UInt[0]`, with the list above. It needs a use first, for example a generic bus with no member in `lib/`.
- That ADR also revisits the owner decision on `+:`. With `UInt[0]`, `x[lo +: n]` is the form of generic code, and `x[hi:lo]` stays the form of fixed fields. Adding `+:` then breaks nothing.

## Consequences

- A field of a value reads as in the data sheet: `insn[11:7]`, `io_in1[31]`. No sum of a low bit and a width remains.
- The core IR of a selection gets smaller: one `extract` and no shift.
- A `UInt[W]` and a `[Bool; W]` have one index rule: static, in range, and `S013` outside.
- A signed value, a `Bool`, and an aggregate need one visible `reinterpret` before a selection. A mistake in the sign is not silent.
- A partial drive stays impossible. A write of a field joins the whole value with `b::cat`.
- `base` loses `bits` and `bit`, and each call in `lib/` changes.
- The owner decides the concatenation before the library moves (section 6). Each line of Rocket then changes once.

## Alternatives considered

- **B, C, D, E, and F of section 1.** Section 1 gives the case of each.
- **The result of `x[i]` as `UInt[1]`, as in SystemVerilog.** A condition then needs `x[i] == 1`. The view `[Bool; W]` gives `Bool`, and 93 calls of `bit` in Rocket use a `Bool`.
- **An unsigned range of an `SInt`, as in SystemVerilog.** The result loses the sign with no message.
- **A hardware bit index.** It makes one postfix form a multiplexer, and the array index stays static. The two forms then disagree.
- **A partial drive with `S018` for each bit.** Two sites in `lib/` do not pay for a binding rule for each bit.
- **`{a, b}` for a concatenation.** Section 6 gives the reasons.
- **`bits` and `bit` kept as thin functions.** Two forms of one selection remain, and the receiver form `x.b::bits(lo, n)` keeps the sum.

## Open

The owner answered the questions of the review on 2026-12-26:

- **(a) `[hi:lo]` only, or `+:` too.** Decided: `[hi:lo]` only, "yes for now". Two sites of `lib/` have a computed low bit and a width:

  ```text
  [hi:lo] only: wdata[8 * (i % 4) + 7:8 * (i % 4)]
  with +:      wdata[8 * (i % 4) +: 8]
  ```

  Section 12 names the case that can bring `+:` back: a legal `UInt[0]`.

- **(b) A hardware index.** Not answered. The recommendation "not now" stays the default. Rocket has one hardware bit read and one dynamic bit write, both as masks today. It also has 12 element selects on arrays by a signal.

  ```text
  static only:    (sboard >> rd)[0]
  hardware index: sboard[rd]
  ```

  The book states the rule "The index is static" in chapter 5, and the array index keeps it. A later ADR can permit a hardware `x[i]` and `a[i]` together. It can require that `2^width(i)` equals the length, so no index is out of range.

- **(c) The concatenation.** Open. The owner judged `##` acceptable and asked about `{a, b, c}`. Section 6 works out both. Recommendation: the brace form, option (iv), with moderate strength.

- **(d) A range on the left side.** Decided: later. Rocket has two static writes of a field:

  ```text
  whole value:  r := {r[63:32], wdata};
  range target: r[31:0] := wdata;
  ```

  A later ADR takes it with the local write of section 4.

These points stay as section 2 and section 1 decide them, and the review confirmed them on the code:

- **`x[i]` stays `Bool`.** Each of the 93 uses of `bit` in Rocket is a `Bool`. A `UInt[1]` as a condition, `if (u1)`, is `S010`.
- **`SInt` stays refused.** Two sites need a `reinterpret` first.

Claims that this ADR did not measure:

- **The size of slices 3 and 4.** The estimate comes from ADR 0046. Nobody measured it on a draft.
- **The output of a chain of `concat` nodes.** This ADR expects one `{a, b, c}` from `firtool`, but did not measure it.
- **The dump name `range`.** It is a name of the AST only. A name such as `bits` is also possible.

## Decisions that the owner must confirm

- The forms are `x[hi:lo]` and `x[i]`, with no `+:` and no `..` form. The owner decided this on 2026-12-26, for now. Reason: the form of each HDL and of the data sheet, and one way to write it.
- `x[i]` gives a `Bool`, and `x[i:i]` gives a `UInt[1]`. Reason: a `UInt[W]` reads as `[Bool; W]`, and `reinterpret([Bool; W], x)[i]` already gives this result.
- Only a `UInt` takes the forms, static or hardware. `SInt`, `Bool`, aggregates, `Int`, and `Nat` are `S010`. Reason: one meaning, and a lost sign is not silent.
- The bounds are static. A bound out of range, an empty range, and a reversed range are `S013`. Reason: the rule of an array index, and no width 0.
- A range on an array is out of scope, with an `S010` text.
- A range is no target of `:=` (`S017`) or of `=` (`S010`). The owner decided on 2026-12-26 that a range on the left comes later. Reason: no partial drive exists, and two sites in `lib/` need none.
- Concatenation gets the brace form `{a, b, c}`, first part high, with `Bool` parts and a trailing comma (section 6, option iv). The operator `a ## b` is the alternative. Reason: one order, the order of the data sheet, any count of parts, and no precedence level.
- A width stays 1 to 65536 in this ADR. A separate ADR decides `UInt[0]` and revisits `+:` with it (section 12).
- A range lowers to one core `extract`, and the core IR does not change.
- `bits` and `bit` go away from `base`, and `lib/rocket` moves to the syntax.
- The slices are the spec, the acceptance, the implementation, the concatenation, the library, and the book.
