# Hardware basics

This chapter gives you the parts of a module body: ports, types, operators, the hardware `if`, wires, and registers. Each part comes with the error that a SystemVerilog habit causes. The chapter ends with a larger module that uses each part.

The examples are in [`tests/source/book/ch02/`](../../tests/source/book/ch02). The link above an example names its file.

## A combinational module

[`adder.si`](../../tests/source/book/ch02/adder.si) adds two numbers:

```si ch02/adder.si#adder
module Adder() domains() {
    input a: UInt[8];
    input b: UInt[8];
    output sum: UInt[8];
    sum := a +% b;
}
```

The clause `domains()` gives the module an empty list of clock domains. Such a module is combinational: it has no clock, no reset, and no register. Without the clause, a module has the one domain `clock`, as the counter of chapter 1 has.

A port has a name and a type. `:=` connects a value to the output. The module has one statement for each part of the circuit, and it has no `assign` keyword and no process.

Run it. A combinational top has no reset entry in its source vector:

```sh
silicon run tests/source/book/ch02/adder.si --top 'Adder()' <<'EOF'
in=(a 3 b 4)
in=(a 200 b 100)
in=(a 255 b 1)
EOF
```

```text
out=(sum 7)
out=(sum 44)
out=(sum 0)
```

The second line shows why the operator has the name `+%`. The sum of 200 and 100 does not fit 8 bits, so the result is 300 modulo 256. The `%` in the operator tells the reader of the source that the result wraps.

The plain `+` exists too, but not for hardware. [`plus.si`](../../tests/source/book/ch02/plus.si) uses it:

```si ch02/plus.si
// Chapter 2: `+` is the operator of the static integers, not of hardware.
// TOP Adder()
module Adder() domains() {
    input a: UInt[8];
    input b: UInt[8];
    output sum: UInt[8];
    // expected-error S010 @+2
    // expected-message: `+` accepts only Int and Nat; hardware has `+%`, `-%`, and `*%`
    sum := a + b;
}
```

`+` adds the integers of elaboration, which have no width and never wrap. Chapter 3 uses it for parameters. The operators `-` and `*` have the same rule. For a hardware value, write `+%`, `-%`, or `*%`.

## Three types

Hardware data has three scalar types:

- `Bool` is one bit with the values `true` and `false`. It is the type of a condition.
- `UInt[W]` is an unsigned integer of `W` bits.
- `SInt[W]` is a signed integer of `W` bits in two's complement.

The width `W` is 1 to 65536. [`types.si`](../../tests/source/book/ch02/types.si) uses each type:

```si ch02/types.si#types
module Types() domains() {
    input level: UInt[8];
    input offset: SInt[8];
    input valid: Bool;
    output high: Bool;
    output below_zero: Bool;
    output masked: UInt[8];
    output centered: SInt[8];
    high := valid && level >= 128;
    below_zero := offset < 0;
    masked := level & 0x0F;
    centered := offset -% 100;
}
```

The file holds these source vectors. Each line is one test step with its inputs and its expected outputs:

```si ch02/types.si#steps
// STEP in=(level 200 offset 5 valid true) out=(below_zero false centered -95 high true masked 8)
// STEP in=(level 200 offset -5 valid false) out=(below_zero true centered -105 high false masked 8)
// STEP in=(level 127 offset -30 valid true) out=(below_zero true centered 126 high false masked 15)
```

In the third step, `offset -% 100` is -30 minus 100. The result -130 does not fit `SInt[8]`, so it wraps to 126.

### Literals

A number is decimal, hexadecimal with `0x`, or binary with `0b`. A `_` can stand between two digits, for example in `0xFFFF_F000` or `0b0110_0011`, and it has no other effect. A literal has no width suffix. It is an integer of elaboration, and it gets the type of the position that uses it. In `level >= 128`, the literal becomes a `UInt[8]`, because `level` is a `UInt[8]`. In `offset < 0`, the literal becomes an `SInt[8]`.

A literal must fit its type. [`literal_fit.si`](../../tests/source/book/ch02/literal_fit.si) adds 256 to a value of 8 bits:

```si ch02/literal_fit.si
// Chapter 2: a literal must fit the type of its use.
// TOP Fit()
module Fit() domains() {
    input a: UInt[8];
    output y: UInt[8];
    // expected-error S012 @+2
    // expected-message: 256 does not fit UInt[8]; use a value in the range of UInt[8]
    y := a +% 256;
}
```

SystemVerilog truncates such a constant, and at most a lint tool tells you. In Silicon, a constant that loses bits is an error. `S012` is the code of the fit rule. The same rule checks a reset value, and it rejects `-1` for a `UInt`.

### A `Bool` is not an integer

`Bool` and `UInt[1]` are different types. [`condition.si`](../../tests/source/book/ch02/condition.si) uses an integer of 1 bit as a condition:

```si ch02/condition.si
// Chapter 2: an integer is not a condition.
// TOP Pick()
module Pick() domains() {
    input a: UInt[8];
    input b: UInt[8];
    input sel: UInt[1];
    output y: UInt[8];
    // expected-error S010 @+2
    // expected-message: a condition is a Bool, not UInt[1]
    y := if (sel) { a } else { b };
}
```

A comparison makes a `Bool` from an integer. [`condition_fixed.si`](../../tests/source/book/ch02/condition_fixed.si) has the correct module:

```si ch02/condition_fixed.si#pick
module Pick() domains() {
    input a: UInt[8];
    input b: UInt[8];
    input sel: UInt[1];
    output y: UInt[8];
    y := if (sel == 1) { a } else { b };
}
```

The rule works in both directions: a `Bool` has no arithmetic. The language has no implicit conversion between the two types, so `if (count)` cannot mean `if (count != 0)` by accident.

## Operators

These operators work on hardware values:

- `+%`, `-%`, and `*%` take two integers of one type. The result has that type and wraps.
- Unary `-` negates an integer and wraps. `~` inverts each bit.
- `&`, `|`, and `^` take two integers of one type and work on each bit.
- `<<` and `>>` shift an integer. The result has the type of the left operand. `>>` moves in zeros for a `UInt` and copies of the sign bit for an `SInt`.
- `==` and `!=` compare two values of one type and give a `Bool`.
- `<`, `<=`, `>`, and `>=` compare two integers of one type and give a `Bool`. For two `SInt` values, the comparison uses the sign.
- `!`, `&&`, and `||` take `Bool` operands and give a `Bool`.

A shift count is a `UInt` of any width, or a static integer that is not negative, for example a literal. The language has no division for hardware, because a divider is an architecture decision and not an operator.

[`operators.si`](../../tests/source/book/ch02/operators.si) uses them:

```si ch02/operators.si#operators
module Operators() domains() {
    input a: UInt[8];
    input b: UInt[8];
    input s: SInt[8];
    input n: UInt[3];
    output difference: UInt[8];
    output product: UInt[8];
    output flipped: UInt[8];
    output left: UInt[8];
    output right: UInt[8];
    output signed_right: SInt[8];
    output negated: SInt[8];
    output in_range: Bool;
    difference := a -% b;
    product := a *% b;
    flipped := ~a ^ b;
    left := a << n;
    right := a >> 2;
    signed_right := s >> 2;
    negated := -s;
    in_range := a >= 10 && a < 100 || a == 255;
}
```

```si ch02/operators.si#steps
// STEP in=(a 3 b 5 n 1 s -100) out=(difference 254 flipped 249 in_range false left 6 negated 100 product 15 right 0 signed_right -25)
// STEP in=(a 20 b 20 n 7 s 64) out=(difference 0 flipped 255 in_range true left 0 negated -64 product 144 right 5 signed_right 16)
// STEP in=(a 255 b 2 n 3 s -128) out=(difference 253 flipped 2 in_range true left 248 negated -128 product 254 right 63 signed_right -32)
```

Three results are worth a second look:

- In the second step, `left` is 0. The count 7 moves each set bit of 20 out of the 8 bits.
- In the first step, `signed_right` is -25. The shift of an `SInt` keeps the sign.
- In the third step, `negated` is -128. The value 128 does not fit `SInt[8]`, so the negation of -128 wraps to -128.

### One type for both operands

An operator does not change a width. [`mixed_widths.si`](../../tests/source/book/ch02/mixed_widths.si) multiplies a sample of 8 bits by a gain of 4 bits:

```si ch02/mixed_widths.si
// Chapter 2: an operator takes two operands of one type.
// TOP Scale()
module Scale() domains() {
    input sample: UInt[8];
    input gain: UInt[4];
    output scaled: UInt[12];
    // expected-error S010 @+2
    // expected-message: `*%` does not accept UInt[8] and UInt[4]
    scaled := sample *% gain;
}
```

SystemVerilog accepts this line and applies its width rules. Those rules depend on the context of the expression, and they are a known source of defects. Silicon has one rule: the two operands have one type, and the result has that type. You decide the width of the result, and you write the decision down.

`resize(T, x)` changes the width of an integer `x` to the width of the type `T`. [`resize.si`](../../tests/source/book/ch02/resize.si) makes both operands 12 bits wide, so the product cannot wrap:

```si ch02/resize.si#scale
module Scale() domains() {
    input sample: UInt[8];
    input gain: UInt[4];
    output scaled: UInt[12];
    scaled := resize(UInt[12], sample) *% resize(UInt[12], gain);
}
```

`resize` follows these rules:

- A wider `UInt` gets zeros in its new high bits.
- A wider `SInt` gets copies of its sign bit, so the value stays the same.
- A narrower type drops the high bits. This is the one place where you ask for a loss of bits.
- The signedness stays. `resize` does not change a `UInt` to an `SInt`.

`reinterpret(T, x)` changes the signedness and keeps the width and the bits. [`conversions.si`](../../tests/source/book/ch02/conversions.si) shows both functions:

```si ch02/conversions.si#conversions
module Conversions() domains() {
    input u: UInt[8];
    input s: SInt[8];
    output wide_u: UInt[16];
    output wide_s: SInt[16];
    output low: UInt[4];
    output pattern: UInt[8];
    output magnitude: UInt[8];
    wide_u := resize(UInt[16], u);
    wide_s := resize(SInt[16], s);
    low := resize(UInt[4], u);
    pattern := reinterpret(UInt[8], s);
    magnitude := reinterpret(UInt[8], if (s < 0) { -s } else { s });
}
```

```si ch02/conversions.si#steps
// STEP in=(s -3 u 200) out=(low 8 magnitude 3 pattern 253 wide_s -3 wide_u 200)
// STEP in=(s 100 u 18) out=(low 2 magnitude 100 pattern 100 wide_s 100 wide_u 18)
// STEP in=(s -128 u 255) out=(low 15 magnitude 128 pattern 128 wide_s -128 wide_u 255)
```

In the first step, `s` is -3. `wide_s` is still -3 in 16 bits. `pattern` shows the same 8 bits as an unsigned number, 253.

### A literal with a width

Some operators give a literal operand no type. `~`, unary `-`, and the left operand of `<<` and `>>` take their type from their operand. A literal operand thus stays an integer of elaboration, without a width. [`align.si`](../../tests/source/book/ch02/align.si) clears the two low bits of an address:

```si ch02/align.si
// Chapter 2: `~` takes its type from its operand, and a static operand gives a negative number.
// TOP Align()
module Align() domains() {
    input address: UInt[32];
    output aligned: UInt[32];
    // expected-error S012 @+2
    // expected-message: -4 does not fit UInt[32]; use a value in the range of UInt[32]
    aligned := address & ~3;
}
```

An integer of elaboration has no width, so `~3` gives -4. Then the other operand, `address`, gives -4 the type `UInt[32]`, as for each literal operand. -4 does not fit that type.

To give a literal a width, call `u` or `s` on it. `3.u(32)` is the value 3 as a `UInt[32]`, and `(-5).s(8)` is the value -5 as an `SInt[8]`. [`align_fixed.si`](../../tests/source/book/ch02/align_fixed.si) has the fix:

```si ch02/align_fixed.si#align
module Align() domains() {
    input address: UInt[32];
    output aligned: UInt[32];
    output page: UInt[32];
    output offset: SInt[8];
    aligned := address & ~3.u(32);
    page := address & 0xFFFF_F000;
    offset := (-5).s(8);
}
```

```si ch02/align_fixed.si#steps
// STEP in=(address 4660) out=(aligned 4660 offset -5 page 4096)
// STEP in=(address 4294967295) out=(aligned 4294967292 offset -5 page 4294963200)
```

The width call follows these rules:

- `3.u(32)` comes before `~`, because a call after a value binds more strongly than an operator before it. `~3.u(32)` thus inverts the 32 bits of the value 3.
- The width is a static value. It can be a parameter, for example `0.u(W)`.
- The value must fit the width. `0x1F.u(4)` is the error `S012`, because 31 does not fit `UInt[4]`.
- The value before the dot is a static integer. To change the width of a hardware value, use `resize` of [the section before](#one-type-for-both-operands).

`page` needs no width call. The operand `address` gives the literal `0xFFFF_F000` its type, as `level` gave a type to `128` above. Write a width only where no use gives one. The form `v.u(W)` is a receiver call, which chapter 5 explains.

A `-` directly before a number with `.u` or `.s` is an error. [`width_minus.si`](../../tests/source/book/ch02/width_minus.si) shows it:

```si ch02/width_minus.si
// Chapter 2: a `-` directly before a number with `.u` or `.s` is a syntax error.
// TOP Ones()
module Ones() domains() {
    output all: UInt[8];
    // expected-error S001 @+2
    // expected-message: a `-` before `1.u(8)` or `1.s(8)` applies after the call, not to the number; write the value, for example `255.u(8)`, or a signed value, for example `(-1).s(8)`
    all := -1.u(8);
}
```

The call binds more strongly than the `-`. Thus `-1.u(8)` is the negation of `1.u(8)`, and that negation wraps to 255. A reader expects -1, so the language rejects the form. Write the value that you mean: `255.u(8)`, or `(-1).s(8)` for a signed value. [The hardware style guide](../guide/hardware-style.md#constants-and-enums) gives the house rules for widths.

### Bit ranges and concatenation

A data sheet gives each field of a word its bits, for example the bits 15 to 12. Three forms take a word apart and put it together with the bounds of the data sheet. [`bits.si`](../../tests/source/book/ch02/bits.si) uses each form:

```si ch02/bits.si#fields
module Fields() domains() {
    input word: UInt[16];
    output opcode: UInt[4];
    output low: UInt[8];
    output negative: Bool;
    output swapped: UInt[16];
    opcode := word[15:12];
    low := word[7:0];
    negative := word[15];
    swapped := word[7:0] ## word[15:8];
}
```

```si ch02/bits.si#steps
// STEP in=(word 41394) out=(low 178 negative true opcode 10 swapped 45729)
// STEP in=(word 3841) out=(low 1 negative false opcode 0 swapped 271)
```

- `word[15:12]` is a bit range: the bits 15 down to 12. The high bound comes first, as in the data sheet. The result is a `UInt[4]`.
- `word[15]` is a bit index. It gives the bit 15 as a `Bool`, so it can be a condition. `word[15:15]` gives the same bit as a `UInt[1]`.
- `a ## b` is a concatenation. The first operand gives the high bits, as in a table of the data sheet. Each operand is a `UInt` or a `Bool`, and the result is a `UInt` with the sum of the widths.

In the first step, `word` is 0xA1B2. `opcode` is 0xA, `low` is 0xB2, and `swapped` is 0xB2A1.

The bounds are static values, so a hardware value cannot select the bits. Only a `UInt` takes a bit range or a bit index. For an `SInt`, first make a `UInt` with `reinterpret`. A bit range is not a `:=` target: bind the whole value one time, and build it with `##`.

`word[7:0]` gives the same value as `resize(UInt[8], word)`. The range also names the bits that stay, so prefer it where the bits have a meaning.

`##` binds less strongly than a shift and more strongly than a comparison. Thus `a ## b << 1` shifts only `b`, and `a ## b == c` compares the joined value with `c`. A chain `a ## b ## c` joins from left to right.

A reversed range is an error. [`range_order.si`](../../tests/source/book/ch02/range_order.si) writes the low bound first:

```si ch02/range_order.si
// Chapter 2: a bit range names the high bound first.
// TOP Fields()
module Fields() domains() {
    input word: UInt[16];
    output low: UInt[8];
    // expected-error S013 @+2
    // expected-message: the bit range [0:7] has its high bound below its low bound; write [7:0]
    low := word[0:7];
}
```

`S013` is the code of a static fault. A bound outside the width of the value has the same code.

`##` gives its operands no type, so a literal operand does not get the type of the other operand. [`concat_literal.si`](../../tests/source/book/ch02/concat_literal.si) pads a byte with four zero bits:

```si ch02/concat_literal.si
// Chapter 2: `##` gives its operands no type, so a literal operand needs a width.
// TOP Pad()
module Pad() domains() {
    input x: UInt[8];
    output y: UInt[12];
    // expected-error S010 @+2
    // expected-message: an operand of `##` needs a UInt or a Bool, not Int; give the value a width first, for example `n.u(8)`
    y := 0 ## x;
}
```

The width of the result depends on the width of each operand, so a literal without a width cannot be an operand. Write `0.u(4) ## x`, with the width call of [the section on widths](#a-literal-with-a-width). [The hardware style guide](../guide/hardware-style.md#bit-ranges) gives the house rules for bit ranges.

## The hardware `if`

The hardware `if` is an expression, not a statement. It gives one of two values, and it is a multiplexer in the circuit. Both arms always exist, and the condition selects one value. Thus `if` needs an `else`, and each arm holds one expression.

An `else` arm is a block in braces, or the next `if`. [`select.si`](../../tests/source/book/ch02/select.si) selects one of four values with a chain of `else if`:

```si ch02/select.si#select
module Select() domains() {
    input a: UInt[8];
    input b: UInt[8];
    input mode: UInt[2];
    output y: UInt[8];
    y := if (mode == 0) {
        a
    } else if (mode == 1) {
        b
    } else if (mode == 2) {
        a +% b
    } else {
        0
    };
}
```

The chain is the same `if` as an `if` in the braces of the `else` arm. The last `else` is necessary, because the multiplexer needs a value for each value of the conditions. Each condition of this chain compares `mode` with a constant. [Chapter 7](07-enums.md#a-match-on-a-number) writes such a select as a `match`, which shows that the cases are disjoint and complete. [The hardware style guide](../guide/hardware-style.md#a-chain-of-conditions-and-a-match) asks for the `match` for a select of one value.

The first condition that is true selects its arm, so the order of the conditions is their priority. [`else_if.si`](../../tests/source/book/ch02/else_if.si) selects by two independent flags:

```si ch02/else_if.si#else_if
module Select() domains() {
    input a: UInt[8];
    input b: UInt[8];
    input clear: Bool;
    input take_b: Bool;
    output y: UInt[8];
    y := if (clear) { 0 } else if (take_b) { b } else { a };
}
```

When `clear` and `take_b` are both true, `y` is 0, because `clear` comes first. A chain is the correct form for such conditions. A module body has no hardware `if` statement. You cannot put a `:=` into an arm. Write one `:=` and select the value on its right side. The section on wires shows why.

The two arms have one type. [`if_arms.si`](../../tests/source/book/ch02/if_arms.si) mixes two widths:

```si ch02/if_arms.si
// Chapter 2: the two arms of a hardware `if` have one type.
// TOP Select()
module Select() domains() {
    input a: UInt[8];
    input b: UInt[4];
    input first: Bool;
    output y: UInt[8];
    // expected-error S010 @+2
    // expected-message: the arms of an `if` have one type, not hardware UInt[8] and hardware UInt[4]
    y := if (first) { a } else { b };
}
```

Use `resize` on the narrow arm, as for an operator.

A literal in an arm gets the type of the other arm. In `select.si`, the `0` of the last arm becomes a `UInt[8]`. Two literal arms that differ have no hardware arm that gives them a type. Such an `if` waits for its type, as a literal does. The use of the `if` gives the type. Thus `step := if (fast) { 2 } else { 1 };` is valid, because `step` has the type `UInt[8]`. A `let` without a type gives no type, as [`if_literals.si`](../../tests/source/book/ch02/if_literals.si) shows:

```si ch02/if_literals.si
// Chapter 2: two literal arms wait for a type, and a `let` without a type gives them none.
// TOP Step()
module Step() domains() {
    input fast: Bool;
    output step: UInt[8];
    // expected-error S011 @+2
    // expected-message: the arms of a hardware `if` are the integers 2 and 1, and no use gives them a type; give the `let` a type, or give one arm a width, for example `1.u(8)`
    let s = if (fast) { 2 } else { 1 };
    step := s;
}
```

A hardware value needs a width, and a literal has none. `S011` is the code of this stage rule, and chapter 3 explains the two stages. The fix is a type on the `let`, as [`if_literals_fixed.si`](../../tests/source/book/ch02/if_literals_fixed.si) shows:

```si ch02/if_literals_fixed.si#step
module Step() domains() {
    input fast: Bool;
    output step: UInt[8];
    let s: UInt[8] = if (fast) { 2 } else { 1 };
    step := s;
}
```

The typed `let` is a use with a type, so both arms become `UInt[8]` values. The message names a second fix: a width on one arm, for example `1.u(8)`. The other arm then gets the type of that arm.

## Wires

A wire gives a name to a value. Use it when more than one place reads the value. [`wire.si`](../../tests/source/book/ch02/wire.si) computes a sum of 9 bits one time and uses it two times:

```si ch02/wire.si#average
module Average() domains() {
    input a: UInt[8];
    input b: UInt[8];
    output mean: UInt[8];
    output odd: Bool;
    wire total: UInt[9];
    total := resize(UInt[9], a) +% resize(UInt[9], b);
    mean := total[8:1];
    odd := total[0];
}
```

`wire total: UInt[9];` declares the wire, and `total := ...;` binds its value. `total[8:1]` drops the low bit, so `mean` is half of the sum. `total[0]` is the low bit, and it is true for an odd sum. An output works the same way: the port declaration comes first, and one `:=` binds it. A module can also read its own output, as it reads a wire.

### Exactly one binding

A wire, an output, and a register have exactly one `:=`. Chapter 1 showed the error of a missing binding. [`wire_twice.si`](../../tests/source/book/ch02/wire_twice.si) has one binding too many:

```si ch02/wire_twice.si
// Chapter 2: a wire has one binding. A default and a later binding are two bindings.
// TOP Gate()
module Gate() domains() {
    input data: UInt[8];
    input open: Bool;
    output y: UInt[8];
    wire gated: UInt[8];
    gated := 0;
    // expected-error S018 @+2
    // expected-message: `gated` has a second binding; the first binding is at 8:5, and the declaration is at 7:5; remove one of the two bindings
    gated := data;
    y := gated;
}
```

In an `always_comb` block of SystemVerilog, this pattern is usual: a default first, then an assignment that wins. It works there because the statements of a block run in order. A Silicon module body is not a sequence of events. Each `:=` is a connection, and two connections to one wire are a short circuit. The condition `open` belongs in the value, as in [`wire_gate.si`](../../tests/source/book/ch02/wire_gate.si):

```si ch02/wire_gate.si#gate
module Gate() domains() {
    input data: UInt[8];
    input open: Bool;
    output y: UInt[8];
    wire gated: UInt[8];
    gated := if (open) { data } else { 0 };
    y := gated;
}
```

This rule has a benefit for the reader. To find what drives a wire, you look for its one `:=`. No other statement can change the result.

A `:=` target is a wire, a register, an output of the module, or an input of a child instance. An input of the module is not a target, because the parent drives it.

### No combinational cycle

[`wire_loop.si`](../../tests/source/book/ch02/wire_loop.si) tries to keep a sum in a wire:

```si ch02/wire_loop.si
// Chapter 2: a wire that reads its own value is a combinational cycle.
// TOP Sum()
module Sum() domains() {
    input x: UInt[8];
    output y: UInt[8];
    wire total: UInt[8];
    // expected-error S020 @+2
    // expected-message: the design has a combinational cycle through this statement, so its value depends on itself in one cycle; break the cycle with a register
    total := total +% x;
    y := total;
}
```

A wire has no state. Its value in a cycle depends only on its binding in that cycle. Here the value of `total` depends on `total` in the same cycle, and that is a combinational cycle. `S020` is its code. The check runs on the whole design, so it also finds a cycle that goes through more than one module. A value that depends on its own past needs a register.

## Registers

[`register.si`](../../tests/source/book/ch02/register.si) is the sum with a register:

```si ch02/register.si#sum
module Sum() {
    input x: UInt[8];
    output y: UInt[8];
    reg total: UInt[8] = 0;
    total := total +% x;
    y := total;
}
```

```si ch02/register.si#steps
// STEP in=(clock$0rst true x 9) out=(y 0)
// STEP in=(clock$0rst false x 5) out=(y 0)
// STEP in=(clock$0rst false x 7) out=(y 5)
// STEP in=(clock$0rst false x 1) out=(y 12)
```

`reg total: UInt[8] = 0;` declares a register with its reset value. `total := ...;` binds its next value. The right side reads `total`, and this read gives the value before the clock edge. The register breaks the cycle.

A register follows these rules:

- The reset value is not optional. It is a static value, and it must fit the type.
- At each clock edge, the register takes its reset value if the reset is true. If the reset is false, it takes its next value.
- A register has no enable input. To hold a value, bind the register to its own value: `r := if (en) { x } else { r };`.
- The clock and the reset come from the clock domain of the module. A module with `domains()` cannot have a register.

The first step of the vectors applies the reset with `x` at 9. The reset wins, so the sum starts at 0 and not at 9.

### Each next value reads the old state

All registers of a design update at the same time. Each right side reads the values before the edge. [`swap.si`](../../tests/source/book/ch02/swap.si) thus needs no temporary value to exchange two registers:

```si ch02/swap.si#swap
module Swap() {
    input swap: Bool;
    output first: UInt[8];
    output second: UInt[8];
    reg a: UInt[8] = 1;
    reg b: UInt[8] = 2;
    a := if (swap) { b } else { a };
    b := if (swap) { a } else { b };
    first := a;
    second := b;
}
```

```si ch02/swap.si#steps
// STEP in=(clock$0rst false swap false) out=(first 0 second 0)
// STEP in=(clock$0rst true swap false) out=(first 0 second 0)
// STEP in=(clock$0rst false swap true) out=(first 1 second 2)
// STEP in=(clock$0rst false swap false) out=(first 2 second 1)
// STEP in=(clock$0rst false swap true) out=(first 2 second 1)
```

This is the behavior of two nonblocking assignments in SystemVerilog. Silicon has no blocking assignment to a register, so the order of the two statements cannot matter.

Look at the first step. It runs before a reset, and both outputs are 0, not 1 and 2. `run` starts each register at zero. This start is a convention of the tool, and the language does not promise a value before the first reset. The second step applies the reset, and the third step shows the reset values.

Note: the v0.1 language proposal starts a simulation with each register at its reset value. The compiler departs from it on purpose. A real register has no defined value before its first reset, and the language does not promise more than the hardware gives.

### An output can read an input and a register

[`rise.si`](../../tests/source/book/ch02/rise.si) finds a rising edge of its input:

```si ch02/rise.si#rise
module Rise() {
    input x: Bool;
    output rise: Bool;
    reg last: Bool = false;
    last := x;
    rise := x && !last;
}
```

```si ch02/rise.si#steps
// STEP in=(clock$0rst true x false) out=(rise false)
// STEP in=(clock$0rst false x true) out=(rise true)
// STEP in=(clock$0rst false x true) out=(rise false)
// STEP in=(clock$0rst false x false) out=(rise false)
// STEP in=(clock$0rst false x true) out=(rise true)
```

`rise` depends on the input `x` of the same cycle and on the register. An output line of `run` shows the outputs before the clock edge. It thus shows what the inputs of the cycle and the old state give.

## Implicit reads

The name of a register or of a wire has two uses. On the left side of `:=`, the name is the target of the connection. In an expression, the name gives the value. For a register, this is the value before the clock edge. For a wire, it is the value of the cycle. The language calls the second use an implicit read. The examples of this chapter use it in each `total +% x` and in each `y := total;`.

You need no more for the modules of this chapter. The rule has more parts when a name of a register goes into a `let` or into a function. Chapter 8 gives them, with the explicit form `read`.

## A larger example

[`accumulator.si`](../../tests/source/book/ch02/accumulator.si) uses each part of this chapter. The module adds a signed `delta` to a sum when `enable` is true. The sum does not wrap: it stops at the largest and at the smallest value of its type. `clear` sets the sum to zero.

```si ch02/accumulator.si#accumulator
module Accumulator() {
    input clear: Bool;
    input enable: Bool;
    input delta: SInt[8];
    output total: SInt[10];
    output saturated: Bool;

    reg sum: SInt[10] = 0;

    // One more bit holds each possible result.
    wire wide: SInt[11];
    wide := resize(SInt[11], sum) +% resize(SInt[11], delta);

    wire above: Bool;
    wire below: Bool;
    above := wide > 511;
    below := wide < -512;

    wire limited: SInt[10];
    limited := if (above) { 511 } else if (below) { -512 } else { resize(SInt[10], wide) };

    sum := if (clear) { 0 } else if (enable) { limited } else { sum };
    total := sum;
    saturated := enable && (above || below);
}
```

Read the module in four steps:

1. **The exact sum.** The sum of an `SInt[10]` and an `SInt[8]` always fits 11 bits. Both operands go to `SInt[11]` with `resize`, which keeps their signs. `wide` thus never wraps.
2. **The limits.** `above` and `below` compare the exact sum with the limits of `SInt[10]`. The literals `511` and `-512` become `SInt[11]` values.
3. **The saturation.** `limited` is a limit or the exact sum in 10 bits. The last `resize` drops one bit. It loses nothing, because the two conditions before it exclude each value outside 10 bits.
4. **The register.** `clear` has priority over `enable`, and the last arm holds the sum.

The source vectors drive the sum to both limits:

```si ch02/accumulator.si#steps
// STEP in=(clock$0rst true clear false delta 0 enable false) out=(saturated false total 0)
// STEP in=(clock$0rst false clear false delta 127 enable true) out=(saturated false total 0)
// STEP in=(clock$0rst false clear false delta 127 enable true) out=(saturated false total 127)
// STEP in=(clock$0rst false clear false delta 127 enable false) out=(saturated false total 254)
// STEP in=(clock$0rst false clear false delta 127 enable true) out=(saturated false total 254)
// STEP in=(clock$0rst false clear false delta 127 enable true) out=(saturated false total 381)
// STEP in=(clock$0rst false clear false delta 127 enable true) out=(saturated true total 508)
// STEP in=(clock$0rst false clear false delta -1 enable true) out=(saturated false total 511)
// STEP in=(clock$0rst false clear true delta -1 enable true) out=(saturated false total 510)
// STEP in=(clock$0rst false clear false delta -128 enable true) out=(saturated false total 0)
// STEP in=(clock$0rst false clear false delta -128 enable true) out=(saturated false total -128)
// STEP in=(clock$0rst false clear false delta -128 enable true) out=(saturated false total -256)
// STEP in=(clock$0rst false clear false delta -128 enable true) out=(saturated false total -384)
// STEP in=(clock$0rst false clear false delta -128 enable true) out=(saturated true total -512)
// STEP in=(clock$0rst false clear false delta -128 enable true) out=(saturated true total -512)
```

The first steps add 127 when `enable` is true, and the output `total` shows the sum before the edge. In the seventh step, the sum is 508, and 508 plus 127 is above the limit. `saturated` is true in that cycle, and the next line shows 511. The line with `clear` true shows the old sum 510, and the line after it shows 0.

Compare the module with its SystemVerilog form. Each width change is visible as a `resize`, and no operator changes a width silently. Each wire has one binding, and the priority of `clear` over `enable` is in one expression.

## The errors of this chapter

| Code | Rule | Example |
| -- | -- | -- |
| `S001` | The source follows the grammar | `width_minus.si` |
| `S010` | Operands, conditions, and arms have the required types | `plus.si`, `condition.si`, `mixed_widths.si`, `concat_literal.si`, `if_arms.si` |
| `S011` | A hardware `if` with literal arms gets its type from its use | `if_literals.si` |
| `S012` | A value fits its type | `literal_fit.si`, `align.si` |
| `S013` | A bit range is in order and inside the width | `range_order.si` |
| `S018` | Each wire, output, and register has exactly one binding | `wire_twice.si`, `counter_unbound.si` of chapter 1 |
| `S020` | The design has no combinational cycle | `wire_loop.si` |

Chapter 3 goes to the other stage of the language: the code that runs in the compiler and builds the circuit.
