# Comptime

Chapter 2 built circuits of a fixed size. This chapter gives you the code that runs in the compiler: constants, parameters, branches, loops, and functions. That code computes widths, selects parts, and repeats parts. The keyword `comptime` marks most of it.

The examples are in [`tests/source/book/ch03/`](../../tests/source/book/ch03). The link above an example names its file.

## Two stages

A Silicon source file is a program, and the compiler executes it. This step is elaboration. Elaboration executes the statements of a module body in source order. Some statements add a part to the circuit, for example `reg` and `:=`. Other statements only compute a value that a later statement uses. When elaboration ends, the program is gone, and the circuit stays.

Each value thus belongs to one of two stages:

- A **static value** is a value that elaboration knows completely. A literal, a constant, a parameter, and a type are static values.
- A **hardware value** is a signal of the circuit. It has a type and a place in the circuit, but it has a value only in a clock cycle. A port, a register, and a wire give hardware values. An operator with one hardware operand gives a hardware value too.

A value can go from the static stage to the hardware stage. The literal `1` in `count +% 1` becomes a constant of the circuit. No value goes the other way: a signal never becomes a static value. Some positions of the language need a static value, for example a width. The last sections of this chapter show the error that you get there for a hardware value.

SystemVerilog has the same two stages, but it gives them separate constructs: `parameter`, `localparam`, and `generate` for the first, and processes for the second. Silicon has one language for both. One `+%` adds two static values of a `UInt` type or two signals.

## Constants

[`const.si`](../../tests/source/book/ch03/const.si) makes one pulse in each period of 6 cycles:

```si ch03/const.si#tick
const CLOCK_HZ: Nat = 12;
const TICK_HZ: Nat = 2;
const PERIOD: Nat = CLOCK_HZ / TICK_HZ;

module Tick() {
    output tick: Bool;
    reg count: UInt[8] = 0;
    count := if (count == PERIOD - 1) { 0 } else { count +% 1 };
    tick := count == PERIOD - 1;
}
```

A `const` item gives a name to a static value. It has a name, a type, and a value. It stands at the top level of a file, next to the modules. The order of the items of a file has no effect, so a module can use a constant that comes later. Elaboration computes a constant one time, at its first use.

The type `Nat` is an integer that is 0 or more. The type `Int` is an integer with a sign. These two types exist only in elaboration. They have no width, and their operations never wrap:

- `+`, `-`, and `*` give the exact result.
- `/` drops the fraction, and `%` gives the remainder. A division by zero is an error with the code `S013`.
- `<<` multiplies by a power of 2 and drops no high bit. Thus `1 << 100` is a number with 31 digits. `>>` drops low bits, so it rounds toward minus infinity. `/` rounds toward zero. Thus `-7 >> 1` is -4, and `-7 / 2` is -3.
- The comparisons and `&&`, `||`, and `!` work as for hardware. They give a static `Bool`.

Chapter 2 showed the other side of this rule: `+` does not accept a hardware value, and `+%` does.

The command `eval` computes one static expression in the scope of a file. Use it to try an expression:

```sh
silicon eval tests/source/book/ch03/const.si 'PERIOD * 2'
silicon eval tests/source/book/ch03/const.si '-7 / 2'
silicon eval tests/source/book/ch03/const.si '-7 >> 1'
silicon eval tests/source/book/ch03/const.si '1 << 100'
silicon eval tests/source/book/ch03/const.si 'PERIOD > 3 && CLOCK_HZ == 12'
```

```text
(int 12)
(int -3)
(int -4)
(int 1267650600228229401496703205376)
(bool true)
```

Each output line gives the type and the value. The second and third lines show the two ways to round a negative number.

Look at what the constants leave in the circuit:

```sh
silicon elab tests/source/book/ch03/const.si --top 'Tick()'
```

```text
(design Tick
  (module Tick
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (output tick (bits 1))
    (reg count (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (next count (mux (icmp eq count (const 8 5)) (const 8 0) (add count (const 8 1))))
    (assign tick (icmp eq count (const 8 5)))))
```

The core IR has no `PERIOD` and no division. It holds only the result, `(const 8 5)`. The static expression `PERIOD - 1` has the value 5. Its use next to `count` gives it the type `UInt[8]`. This is the rule for a literal of chapter 2. A static integer gets the type of the position that uses it, and it must fit.

The file holds these source vectors. The pulse comes in the cycle in which the count is 5:

```si ch03/const.si#steps
// STEP in=(clock$0rst true) out=(tick false)
// STEP in=(clock$0rst false) out=(tick false)
// STEP in=(clock$0rst false) out=(tick false)
// STEP in=(clock$0rst false) out=(tick false)
// STEP in=(clock$0rst false) out=(tick false)
// STEP in=(clock$0rst false) out=(tick false)
// STEP in=(clock$0rst false) out=(tick true)
// STEP in=(clock$0rst false) out=(tick false)
```

## Parameters

A constant fixes the period for each use of the module. A parameter lets each use select it. [`parameter.si`](../../tests/source/book/ch03/parameter.si) has the period as a parameter:

```si ch03/parameter.si#tick
module Tick(comptime Period: Nat) {
    output tick: Bool;
    reg count: UInt[8] = 0;
    let last = Period - 1;
    let wrap = count == last;
    count := if (wrap) { 0 } else { count +% 1 };
    tick := wrap;
}
```

A parameter of a module has the keyword `comptime`, a name, and a type. The keyword tells you that the argument is a static value. A module has no other kind of parameter: a signal comes into a module through a port.

The top selection gives the argument of the top module:

```sh
silicon elab tests/source/book/ch03/parameter.si --top 'Tick(6)'
```

```text
(design Tick$6
  (module Tick$6
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (output tick (bits 1))
    (reg count (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (let wrap (bits 1) (icmp eq count (const 8 5)))
    (next count (mux wrap (const 8 0) (add count (const 8 1))))
    (assign tick wrap)))
```

The module of the design has the name `Tick$6`. The compiler makes one module for each set of arguments, and the name holds the arguments. Chapter 4 gives the rules for these names.

An argument of the top selection is a literal. `Tick(2 + 4)` is not a valid top selection, and the command then stops with the exit code 2.

### `let` names a value

The module has two `let` statements. A `let` gives a name to a value. `let last = Period - 1;` names a static value. `let wrap = count == last;` names a hardware value, because `count` is a register. One keyword serves both stages, and the stage of the name is the stage of its value.

A `let` can state its type: `let last: Nat = Period - 1;`. Without the type, the name has the type of its value.

A hardware `let` looks like a wire, and the core IR above shows it as one node, `(let wrap ...)`. The difference is in the source. A `wire` is a part of the circuit with its own declaration, and a later `:=` binds it. A `let` only names a value that exists already. Use `let` for an intermediate value. Use `wire` when a statement must read the value before the statement that computes it.

A name is unique in its scope. A second `let` with the same name in one block is an error with the code `S002`. A block in braces is a new scope, and a name of an inner block can hide a name of an outer block.

### An argument can break a module

`Tick` keeps its count in 8 bits. [`parameter_fit.si`](../../tests/source/book/ch03/parameter_fit.si) is the same module with the top selection `Tick(300)`:

```si ch03/parameter_fit.si
// Chapter 3: an argument can break a module. The period 300 needs more than 8 bits.
// TOP Tick(300)
module Tick(comptime Period: Nat) {
    output tick: Bool;
    reg count: UInt[8] = 0;
    let last = Period - 1;
    // expected-error S012 @+2
    // expected-message: 299 does not fit UInt[8]; use a value in the range of UInt[8]
    let wrap = count == last;
    count := if (wrap) { 0 } else { count +% 1 };
    tick := wrap;
}
```

The value 299 meets the register of 8 bits in the comparison, and it does not fit. The module is correct for a period from 1 to 256 and wrong above it. The compiler cannot find this error when it reads the module, because a check of a width needs the value of `Period`. It runs such a check for each set of arguments, when elaboration executes the body.

The error is good news. SystemVerilog accepts a comparison of 8 bits with 299, and that comparison is never true. The next section removes the limit.

## `comptime fn`: compute in the compiler

The correct width of the counter depends on the period. A function computes it. [`comptime_fn.si`](../../tests/source/book/ch03/comptime_fn.si) has this function:

```si ch03/comptime_fn.si#bits_for
comptime fn bits_for(n: Nat) -> Nat {
    return if (n < 2) { 1 } else { 1 + bits_for(n / 2) };
}
```

`bits_for(n)` gives the number of bits that the value `n` needs. A function has a name, parameters with types, a result type after `->`, and a body. A `return` statement gives the result.

A `comptime fn` promises that it makes no hardware, and the compiler checks the promise. The function takes static values and gives a static value. Its call can thus stand where the language needs a static value, for example in a width.

The function calls itself. Its `if` has a static condition, so it is not a multiplexer: elaboration evaluates the condition and then only the selected arm. The recursion thus ends when `n` is below 2. The static `&&` and `||` skip their right operand in the same way. The language has no `while` loop. A function that calls itself and the `comptime for` of this chapter do that work.

Try the function with `eval`:

```sh
silicon eval tests/source/book/ch03/comptime_fn.si 'bits_for(255)'
silicon eval tests/source/book/ch03/comptime_fn.si 'bits_for(256)'
silicon eval tests/source/book/ch03/comptime_fn.si 'bits_for(299)'
```

```text
(int 8)
(int 9)
(int 9)
```

The module uses the function in the type of its register:

```si ch03/comptime_fn.si#tick
module Tick(comptime Period: Nat) {
    output tick: Bool;
    static_assert(Period >= 1, "the period is at least one cycle");
    let last = Period - 1;
    reg count: UInt[bits_for(last)] = 0;
    let wrap = count == last;
    count := if (wrap) { 0 } else { count +% 1 };
    tick := wrap;
}
```

A type is an expression. `UInt[bits_for(last)]` calls the function, and `UInt[W + 1]` is valid too. The period 300 now gives a register of 9 bits:

```sh
silicon elab tests/source/book/ch03/comptime_fn.si --top 'Tick(300)'
```

```text
(design Tick$300
  (module Tick$300
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (output tick (bits 1))
    (reg count (bits 9) clock$0clk (reset sync clock$0rst (const 9 0)))
    (let wrap (bits 1) (icmp eq count (const 9 299)))
    (next count (mux wrap (const 9 0) (add count (const 9 1))))
    (assign tick wrap)))
```

### `static_assert`: reject a bad argument

The module starts with a `static_assert`. It has a static condition and a message. If the condition is false, elaboration stops. [`static_assert.si`](../../tests/source/book/ch03/static_assert.si) selects the period 0:

```si ch03/static_assert.si
// Chapter 3: a `static_assert` rejects an argument that the module does not support.
// TOP Tick(0)
comptime fn bits_for(n: Nat) -> Nat {
    return if (n < 2) { 1 } else { 1 + bits_for(n / 2) };
}
module Tick(comptime Period: Nat) {
    output tick: Bool;
    // expected-error S014 @+2
    // expected-message: static assertion failed: the period is at least one cycle
    static_assert(Period >= 1, "the period is at least one cycle");
    let last = Period - 1;
    reg count: UInt[bits_for(last)] = 0;
    let wrap = count == last;
    count := if (wrap) { 0 } else { count +% 1 };
    tick := wrap;
}
```

`S014` is the code of a failed `static_assert`. Without the assertion, the period 0 fails two lines later. `Period - 1` is then -1, and the parameter of `bits_for` is a `Nat`. That error is correct, but it speaks about the inside of the module. The assertion speaks about the argument, which is what the user of the module must change.

Write a `static_assert` for each limit of a parameter. It is the documentation that the compiler reads.

## `comptime if`: select statements

The hardware `if` of chapter 2 selects a value in each cycle. A `comptime if` selects statements one time, in elaboration. [`comptime_if.si`](../../tests/source/book/ch03/comptime_if.si) has a register only when its parameter asks for one:

```si ch03/comptime_if.si#stage
module Stage(comptime Registered: Bool) {
    input x: UInt[8];
    output y: UInt[8];
    comptime if (Registered) {
        reg held: UInt[8] = 0;
        held := x;
        y := held;
    } else {
        y := x;
    }
}
```

Elaboration executes only the selected branch. The other branch leaves no part in the circuit. Compare the two designs:

```sh
silicon elab tests/source/book/ch03/comptime_if.si --top 'Stage(true)'
```

```text
(design Stage$1b
  (module Stage$1b
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input x (bits 8))
    (output y (bits 8))
    (reg held (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (next held x)
    (assign y held)))
```

```sh
silicon elab tests/source/book/ch03/comptime_if.si --top 'Stage(false)'
```

```text
(design Stage$0b
  (module Stage$0b
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input x (bits 8))
    (output y (bits 8))
    (assign y x)))
```

The two forms of `if` differ in these points:

| Point | Hardware `if` | `comptime if` |
| -- | -- | -- |
| Form | An expression | A statement |
| Condition | A `Bool` of the circuit | A static `Bool` |
| Arms | One expression in each arm | Statements, also declarations and `:=` |
| `else` | Necessary | Optional |
| Result | A multiplexer with both arms | The parts of the selected branch only |

The output `y` has a `:=` in each branch, and that does not break the rule of exactly one binding. The rule counts the statements that elaboration executes, and it executes one of the two.

The compiler checks the syntax and the names of both branches. It checks the types and the widths only in the selected branch. A branch that is wrong for one argument thus stays silent until a top selection selects it.

The source vectors of the file use `Stage(true)`. The output shows each input one cycle later:

```si ch03/comptime_if.si#steps
// STEP in=(clock$0rst true x 5) out=(y 0)
// STEP in=(clock$0rst false x 6) out=(y 0)
// STEP in=(clock$0rst false x 7) out=(y 6)
```

### `error`: stop in a function

`error(message)` stops elaboration when a statement executes it. Use it in a branch that has no valid result. [`error.si`](../../tests/source/book/ch03/error.si) gives a shift count for a gain of 2 or 4:

```si ch03/error.si
// Chapter 3: `error` stops elaboration when a function reaches a case that it does not support.
// TOP Scale(3)
comptime fn shift_for(gain: Nat) -> Nat {
    comptime if (gain == 2) {
        return 1;
    }
    comptime if (gain == 4) {
        return 2;
    }
    // expected-error S014 @+2
    // expected-message: error: the gain is 2 or 4
    error("the gain is 2 or 4");
}
module Scale(comptime Gain: Nat) domains() {
    input x: UInt[8];
    output y: UInt[8];
    y := x << shift_for(Gain);
}
```

The top selection `Scale(3)` reaches the `error` call, which has the code `S014` too. `Scale(4)` returns before it and gives a valid design. A `comptime if` in a function can thus end the function early with a `return`.

## `comptime for`: repeat statements

A `comptime for` executes its body one time for each integer of a range. [`comptime_for.si`](../../tests/source/book/ch03/comptime_for.si) counts the bits of its input that are 1:

```si ch03/comptime_for.si#popcount
module PopCount(comptime W: Nat) domains() {
    input x: UInt[W];
    output count: UInt[8];
    let mut sum = UInt[8](0);
    comptime for i in 0..W {
        let bit = ((x >> i) & 1) == 1;
        sum = if (bit) { sum +% 1 } else { sum };
    }
    count := sum;
}
```

The range `0..W` starts at 0 and ends before `W`. Elaboration computes the two limits one time. The loop variable `i` is a static `Int` in the body. An empty range executes nothing.

### `let mut` and `=`

The loop needs a value that changes from one pass to the next. A plain `let` cannot change. `let mut` declares a local that an assignment with `=` can replace.

`=` and `:=` are different operations, and the difference is the center of this chapter:

- `sum = e;` is an event of elaboration. It replaces the value that the name `sum` holds. Later statements see the new value.
- `y := e;` is a part of the circuit. It connects a value to a wire, a register, or an output, and it holds in each cycle.

In the loop, `sum` is not a register and not a counter. It is a name that points to the newest node of a chain. Each pass builds one multiplexer on the node of the pass before it. The core IR for a width of 3 shows the chain:

```sh
silicon elab tests/source/book/ch03/comptime_for.si --top 'PopCount(3)'
```

```text
(design PopCount$3
  (module PopCount$3
    (input x (bits 3))
    (output count (bits 8))
    (let i$0$bit (bits 1) (icmp eq (and (shru x (const 3 0)) (const 3 1)) (const 3 1)))
    (let i$0$sum (bits 8) (mux i$0$bit (const 8 1) (const 8 0)))
    (let i$1$bit (bits 1) (icmp eq (and (shru x (const 3 1)) (const 3 1)) (const 3 1)))
    (let i$1$sum (bits 8) (mux i$1$bit (add i$0$sum (const 8 1)) i$0$sum))
    (let i$2$bit (bits 1) (icmp eq (and (shru x (const 3 2)) (const 3 1)) (const 3 1)))
    (let i$2$sum (bits 8) (mux i$2$bit (add i$1$sum (const 8 1)) i$1$sum))
    (assign count i$2$sum)))
```

Each pass has its own names. `i$1$sum` is the value of `sum` after the pass with `i` at 1. The loop is gone, and three copies of its body stay. This is what a `generate for` of SystemVerilog does, but here the loop also carries a value through its passes.

The first value of `sum` is `UInt[8](0)`, a static value with a hardware type. The first value gives a `let mut` local its type, so each later value is a `UInt[8]` too.

```si ch03/comptime_for.si#steps
// STEP in=(x 0) out=(count 0)
// STEP in=(x 1) out=(count 1)
// STEP in=(x 176) out=(count 3)
// STEP in=(x 255) out=(count 8)
```

The target of `=` is a `let mut` local. Chapter 5 adds one more target, a function parameter with `mut`. [`reg_assign.si`](../../tests/source/book/ch03/reg_assign.si) uses `=` on a register, as a SystemVerilog habit suggests:

```si ch03/reg_assign.si
// Chapter 3: `=` changes a local of elaboration. It does not bind a register.
// TOP Count()
module Count() {
    output value: UInt[8];
    reg count: UInt[8] = 0;
    // expected-error S010 @+2
    // expected-message: the root of a place is a `let mut` local
    count = count +% 1;
    value := count;
}
```

The message says that the left side of `=` must start at a `let mut` local. A register gets its next value with `:=`.

### Declarations in a loop

A loop body can declare a register, a wire, or an instance. Each pass then makes its own part. [`delay.si`](../../tests/source/book/ch03/delay.si) delays its input by `N` cycles:

```si ch03/delay.si#delay
module Delay(comptime N: Nat) {
    input x: UInt[8];
    output y: UInt[8];
    let mut value = x;
    comptime for i in 0..N {
        reg stage: UInt[8] = 0;
        stage := value;
        value = stage;
    }
    y := value;
}
```

Each pass declares one register and binds it to the value of the pass before it. The statement `value = stage;` reads the register, because `value` holds data of the type `UInt[8]`. The design for `N` at 2 has two registers with the names of their passes:

```sh
silicon elab tests/source/book/ch03/delay.si --top 'Delay(2)'
```

```text
(design Delay$2
  (module Delay$2
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input x (bits 8))
    (output y (bits 8))
    (reg i$0$stage (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (reg i$1$stage (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (let i$0$value (bits 8) i$0$stage)
    (let i$1$value (bits 8) i$1$stage)
    (let value (bits 8) x)
    (next i$0$stage value)
    (next i$1$stage i$0$value)
    (assign y i$1$value)))
```

The name `stage` exists only inside one pass, because the loop body is a block. `value` carries the output of a pass to the next pass and to the statement after the loop.

## `fn`: helpers that build hardware

A function without `comptime` is a helper. [`fn.si`](../../tests/source/book/ch03/fn.si) has two of them:

```si ch03/fn.si#clamp
fn max(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] {
    return if (a > b) { a } else { b };
}
fn min(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] {
    return if (a < b) { a } else { b };
}
module Clamp() domains() {
    input x: UInt[8];
    input low: UInt[8];
    input high: UInt[8];
    output y: UInt[8];
    y := min(8, max(8, x, low), high);
}
```

A call of a helper is not an instance of a module. Elaboration executes the body of the helper in the module that calls it. The nodes of the body thus become nodes of that module. The core IR shows them with the name of the function and the number of the call. The numbers count the calls of a body from the outside in. `min` is the outer call, so it is call 0, and `max` in its argument is call 1:

```sh
silicon elab tests/source/book/ch03/fn.si --top 'Clamp()'
```

```text
(design Clamp
  (module Clamp
    (input high (bits 8))
    (input low (bits 8))
    (input x (bits 8))
    (output y (bits 8))
    (let max$1c$0ret (bits 8) (mux (icmp ugt max$1c$a max$1c$b) max$1c$a max$1c$b))
    (let max$1c$a (bits 8) x)
    (let max$1c$b (bits 8) low)
    (let min$0c$0ret (bits 8) (mux (icmp ult min$0c$a min$0c$b) min$0c$a min$0c$b))
    (let min$0c$a (bits 8) max$1c$0ret)
    (let min$0c$b (bits 8) high)
    (assign y min$0c$0ret)))
```

A function parameter with `comptime` takes a static argument, and a later type can use it. `max(8, x, low)` passes the width first. The next section shows a shorter call without the width.

These rules hold for a function:

- Each parameter and the result have a type. An argument must have the type of its parameter. A static integer gets that type, as a literal does.
- A parameter without `comptime` takes a static value or a hardware value. A call with only static arguments gives a static value.
- A helper is not a border of the hardware. It gives no module and no instance in the output.
- A `comptime fn` cannot take a hardware value. It also cannot declare a register or use `:=`.

A helper can do more than compute a value: it can declare registers in the module that calls it. Chapter 8 shows such helpers.

### The short form of a call

In `max(8, x, low)`, the width 8 is also in the type of `x`. A call can leave out each static argument that the type of another argument fixes. [`fn_short.si`](../../tests/source/book/ch03/fn_short.si) has the same two functions and a shorter call:

```si ch03/fn_short.si#clamp
module Clamp() domains() {
    input x: UInt[8];
    input low: UInt[8];
    input high: UInt[8];
    output y: UInt[8];
    y := min(max(x, low), high);
}
```

The parameter `a` has the type `UInt[W]`, and the argument `x` has the type `UInt[8]`. Thus `W` is 8. The two forms give the same core IR.

These rules hold for the short form:

- A static parameter is **inferable** when the type of a parameter without `comptime` names it directly. `UInt[W]` and `SInt[W]` name `W` directly. The arrays, tuples, and structs of chapter 5 name their parts directly too.
- A name inside a computation is not inferable. For `x: UInt[W + 1]`, the call gives `W`. A parameter that only the result type names also stays in the call.
- A call gives all inferable arguments or none of them. The number of arguments tells the form. The other static arguments stay in their order.
- The first argument that fixes a parameter gives its value. Each other argument then gets the usual type check.
- A static integer has no width, so it fixes no parameter. `max(x, 5)` is correct, because `x` fixes `W`. `max(3, 5)` is an error:

```si ch03/fn_literal.si
// Chapter 3: a static integer has no width, so it fixes no static parameter.
// TOP Limit()
fn max(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] {
    return if (a > b) { a } else { b };
}
module Limit() domains() {
    output y: UInt[8];
    // expected-error S007 @+2
    // expected-message: `max` leaves out `W`, but `a` gets a value of `Int`, which does not have the form `UInt[W]`; pass a value of the form `UInt[W]` as `a`
    y := max(3, 5);
}
```

The text names the parameter that the call leaves out and the argument that does not fix it. The full form `max(8, 3, 5)` is correct.

## The stage rule

You now know both forms of each construct, and one error becomes probable: a hardware value where the language needs a static value. [`stage.si`](../../tests/source/book/ch03/stage.si) writes the counter with a `comptime if`, because that form accepts `:=` in its branches:

```si ch03/stage.si
// Chapter 3: a `comptime if` needs a static condition. `wrap` is a hardware value.
// TOP Tick(6)
module Tick(comptime Period: Nat) {
    output tick: Bool;
    reg count: UInt[8] = 0;
    let wrap = count == Period - 1;
    // expected-error S011 @+2
    // expected-message: a static condition needs a static Bool, not hardware Bool
    comptime if (wrap) {
        count := 0;
    } else {
        count := count +% 1;
    }
    tick := wrap;
}
```

`wrap` is a hardware value. It is true in some cycles and false in others, and elaboration runs before the first cycle. Elaboration cannot select a branch, so the design has no meaning. `S011` is the code of this stage rule: a static position gets a static value.

The fix is the hardware `if`. It keeps both arms in the circuit and selects one value in each cycle. [`stage_fixed.si`](../../tests/source/book/ch03/stage_fixed.si) has the correct module:

```si ch03/stage_fixed.si#tick
module Tick(comptime Period: Nat) {
    output tick: Bool;
    reg count: UInt[8] = 0;
    let wrap = count == Period - 1;
    count := if (wrap) { 0 } else { count +% 1 };
    tick := wrap;
}
```

When you want an `if` with `:=` in its arms, ask which stage the condition has. A parameter selects parts, so it needs a `comptime if`. A signal selects a value, so it needs one `:=` with a hardware `if` on its right side.

These positions need a static value:

- A width, as in `UInt[W]`, and each other argument of a type.
- The condition of a `comptime if` and the limits of a `comptime for`.
- An argument for a `comptime` parameter, and each argument of a `comptime fn`.
- An argument of a module, which chapter 4 shows.
- The condition of a `static_assert`.
- The reset value of a register.

The rule has a second code. [`stage_port.si`](../../tests/source/book/ch03/stage_port.si) names a port directly in the condition:

```si ch03/stage_port.si
// Chapter 3: a `comptime if` that names a port.
// TOP Gate()
module Gate() domains() {
    input open: Bool;
    input data: UInt[8];
    output y: UInt[8];
    // expected-error S005 @+2
    // expected-message: `open` is a port; write a static value at a static position, for example a literal, a `const`, or a `comptime` parameter
    comptime if (open) {
        y := data;
    } else {
        y := 0;
    }
}
```

`S005` reports a static position that names a port, a register, a wire, or an instance. The compiler finds this case from the names alone, before elaboration starts. It thus reports the error also for a module that no top selection uses. `S011` reports each other hardware value, for example the local `wrap` above. That check needs elaboration, because the stage of a local depends on its value.

## A larger example

[`debounce.si`](../../tests/source/book/ch03/debounce.si) filters an input of a push button. The output changes only after the input had one value for `Samples` cycles.

```si ch03/debounce.si#debounce
fn keep(state: Bool, set: Bool, clear: Bool) -> Bool {
    return if (set) { true } else {
        if (clear) { false } else { state }
    };
}

module Debounce(comptime Samples: Nat) {
    input x: Bool;
    output y: Bool;
    static_assert(Samples >= 2, "a filter needs at least two samples");

    let mut newest = x;
    let mut all_high = true;
    let mut all_low = true;
    comptime for i in 0..Samples {
        reg sample: Bool = false;
        sample := newest;
        newest = sample;
        all_high = all_high && sample;
        all_low = all_low && !sample;
    }

    reg state: Bool = false;
    state := keep(state, all_high, all_low);
    y := state;
}
```

Read the module in four steps:

1. **The limit.** One sample is no filter, so the `static_assert` rejects a parameter below 2.
2. **The delay line.** The loop declares one register for each sample, as `delay.si` does. `newest` carries the output of a pass to the next pass.
3. **The two conditions.** `all_high` starts as the static value `true`. Each pass replaces it with an AND of its old value and one sample. After the loop, it is a chain of AND gates over the samples. `all_low` is the same chain for the inverted samples.
4. **The state.** The helper `keep` gives the next value of the register `state`. The output goes high when each sample is high, and it goes low when each sample is low.

The source vectors use `Debounce(3)`:

```si ch03/debounce.si#steps
// STEP in=(clock$0rst true x false) out=(y false)
// STEP in=(clock$0rst false x true) out=(y false)
// STEP in=(clock$0rst false x false) out=(y false)
// STEP in=(clock$0rst false x true) out=(y false)
// STEP in=(clock$0rst false x true) out=(y false)
// STEP in=(clock$0rst false x true) out=(y false)
// STEP in=(clock$0rst false x false) out=(y false)
// STEP in=(clock$0rst false x true) out=(y true)
// STEP in=(clock$0rst false x false) out=(y true)
// STEP in=(clock$0rst false x false) out=(y true)
// STEP in=(clock$0rst false x false) out=(y true)
// STEP in=(clock$0rst false x false) out=(y true)
// STEP in=(clock$0rst false x false) out=(y false)
```

The input is high for one cycle first, and the output does not move. Later it is high for three cycles. The three registers then hold three high samples, and the output goes high one cycle after that. One low sample in between does not bring the output down. It goes low only after three low samples.

One loop builds the registers and both conditions, for each number of samples. The check of the parameter is one statement, and it runs before a simulation exists.

## The errors of this chapter

| Code | Rule | Example |
| -- | -- | -- |
| `S005` | A static position does not name a port, a register, or a wire | `stage_port.si` |
| `S007` | A call has one argument for each parameter, or for each parameter that is not inferable | `fn_literal.si` |
| `S010` | The target of `=` is a `let mut` local or a `mut` parameter | `reg_assign.si` |
| `S011` | A static position gets a static value | `stage.si` |
| `S012` | A value fits its type, also a value that comes from a parameter | `parameter_fit.si` |
| `S014` | A `static_assert` condition is true, and no `error` call executes | `static_assert.si`, `error.si` |

Chapter 4 puts modules into modules, and it shows what the arguments of a module do to its name.
