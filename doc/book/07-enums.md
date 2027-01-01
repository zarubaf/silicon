# Enums and `match`

A state machine, a decoder, and a table of commands select between named cases. Chapter 2 has one tool for them: a chain of `if` expressions over a number. This chapter gives the cases names with an `enum`, and it selects between them with a `match`. It builds a state machine in steps: the states, the `match`, the coverage rule, the circuit of a `match`, and a state that holds data. Then it puts an enum at a port, applies `match` to numbers, and shows why an enum has no `==`. It ends with a serial sender.

The examples are in [`tests/source/book/ch07/`](../../tests/source/book/ch07). The link above an example names its file.

Note: the v0.1 language proposal has no `enum` and no `match`. The compiler adds both.

## An enum

A state machine waits for a start, runs until its work finishes, and then keeps a flag until an acknowledge. [`handshake.si`](../../tests/source/book/ch07/handshake.si) declares the three states:

```si ch07/handshake.si#state
enum State: UInt[2] {
    Idle = 0,
    Run = 1,
    Done = 2,
}
```

An `enum` item declares a type with a set of cases. A case is a variant. The item has these parts:

- `State` is the name of the type.
- `UInt[2]` is the tag type. The tag is the number that tells the variants apart in the circuit. A tag type is always a `UInt`.
- `Idle = 0` declares the variant `Idle` with the tag 0. Each variant has its own tag, and the tag must fit the tag type.

You write each tag yourself. The numbers are the encoding of the states, and the encoding is a design decision: it is visible at a port and in a waveform. SystemVerilog gives you numbers when you write none. Silicon does not select them for you.

`State::Idle` is a value of the type `State`. The form with `::` is a variant path: the name of the enum, then the name of the variant. An enum is hardware data, so a port, a register, a wire, and a word of a memory can have the type `State`.

An enum type is nominal, as a struct type is. Two enums with equal variants are two types.

## `match`

The module keeps its state in a register and computes the next state with a `match`:

```si ch07/handshake.si#handshake
module Handshake() {
    input start: Bool;
    input finish: Bool;
    input ack: Bool;
    output busy: Bool;
    output done: Bool;
    reg state: State = State::Idle;
    state := match (state) {
        State::Idle => if (start) { State::Run } else { State::Idle },
        State::Run => if (finish) { State::Done } else { State::Run },
        State::Done => if (ack) { State::Idle } else { State::Done },
        _ => State::Idle,
    };
    busy := match (state) {
        State::Run => true,
        _ => false,
    };
    done := match (state) {
        State::Done => true,
        _ => false,
    };
}
```

A `match` is an expression, as the hardware `if` is. The value in the parentheses is the scrutinee. Each line in the braces is an arm: a pattern, then `=>`, then one expression. The `match` gives the expression of the arm whose pattern matches the scrutinee.

- `State::Run` as a pattern matches the variant `Run`.
- `_` matches each value that no arm before it matches. It is the last arm.

The rules of the hardware `if` hold for a `match` on a signal:

- Each arm holds one expression, and the arms have one type. A literal in an arm gets the type of the other arms.
- The circuit holds each arm, and the scrutinee selects one value in each cycle.
- An arm has no `:=`. Write one `:=` and select the value on its right side.

To use a `match` as an operand of an operator, put it in parentheses.

The first `match` reads as a state table. Each arm gives the next state of one state, and an `if` in the arm selects on the inputs. The source vectors go through the three states one time:

```si ch07/handshake.si#steps
// STEP in=(clock$0rst true ack false finish false start false) out=(busy false done false)
// STEP in=(clock$0rst false ack false finish false start true) out=(busy false done false)
// STEP in=(clock$0rst false ack false finish false start false) out=(busy true done false)
// STEP in=(clock$0rst false ack false finish true start false) out=(busy true done false)
// STEP in=(clock$0rst false ack false finish false start true) out=(busy false done true)
// STEP in=(clock$0rst false ack true finish false start false) out=(busy false done true)
// STEP in=(clock$0rst false ack false finish false start false) out=(busy false done false)
```

The fifth step has `start` true in the state `Done`. No arm of `Done` reads `start`, so the machine stays there until `ack`.

## The coverage rule

The last arm of the first `match` looks useless. The enum has three variants, and three arms name them. [`handshake_open.si`](../../tests/source/book/ch07/handshake_open.si) has the module without that arm:

```si ch07/handshake_open.si
// Chapter 7: a `match` covers each value of its type. The tag type has four values.
// TOP Handshake()
enum State: UInt[2] {
    Idle = 0,
    Run = 1,
    Done = 2,
}
module Handshake() {
    input start: Bool;
    input finish: Bool;
    input ack: Bool;
    output busy: Bool;
    reg state: State = State::Idle;
    // expected-error S021 @+2
    // expected-message: the tag `3` of `State` has no variant, but a port or a memory can hold it; add `_ => ...` as the last arm
    state := match (state) {
        State::Idle => if (start) { State::Run } else { State::Idle },
        State::Run => if (finish) { State::Done } else { State::Run },
        State::Done => if (ack) { State::Idle } else { State::Done },
    };
    busy := match (state) {
        State::Run => true,
        _ => false,
    };
}
```

`S021` is the code of the coverage rule: the arms of a `match` match each value of the scrutinee type exactly one time. The rule counts the values of the type, not the variants that you declared. The tag of `State` has 2 bits, so a value of the type has one of four tags. The tag 3 has no variant, and no arm matches it.

The rule does not ask whether this register can reach the tag 3. It looks only at the type. A value of the type `State` can come from a port, or from a word of a memory that no write filled. Such a value can have each tag. A `match` is a circuit, and a circuit gives a result for each input. Silicon has no `X` that can stand for "this does not occur", so you decide the result.

The fix is the arm `_ => State::Idle`. It says what the machine does in a state that has no name: it goes back to `Idle`. In SystemVerilog, a `case` without a `default` keeps the old value in this state, and in combinational logic that is a latch. Here the decision is one line of the source.

The other two `match` expressions of `handshake.si` need `_` for the same reason. `State::Run => true` alone covers one tag of four.

## An enum in the circuit

The core IR has no enum. The register `state` is a register for the tag:

```sh
silicon elab tests/source/book/ch07/handshake.si --top 'Handshake()' | grep reg
```

```text
    (reg state$tag (bits 2) clock$0clk (reset sync clock$0rst (const 2 0)))
```

The reset value `State::Idle` became the tag 0. The lines of the output `busy` show the form of a `match`:

```sh
silicon elab tests/source/book/ch07/handshake.si --top 'Handshake()' | grep busy
```

```text
    (output busy (bits 1))
    (let busy$0t (bits 1) (icmp eq state$tag (const 2 1)))
    (assign busy (or (and (replicate busy$0t 1) (const 1 1)) (and (replicate (xor busy$0t (const 1 1)) 1) (const 1 0))))
```

`busy$0t` compares the tag with 1, the tag of `Run`. It is the select of the first arm. The select of the arm `_` is its inverse. The result is an OR over the arms, and each arm is the AND of its select and its value.

A chain of `if` expressions is a priority multiplexer: the second condition counts only when the first is false. A `match` is a parallel multiplexer. The coverage rule makes exactly one select true, so the arms need no priority. The order of the arms before `_` thus has no effect on the result.

## A variant with a payload

The machine above needs a `finish` input from a counter outside. [`timer.si`](../../tests/source/book/ch07/timer.si) counts by itself. Its state `Run` holds the number of cycles that remain:

```si ch07/timer.si#state
enum State: UInt[2] {
    Idle = 0,
    Run(UInt[4]) = 1,
    Done = 2,
}
```

`Run(UInt[4])` is a variant with a payload: a value that belongs to the variant. The parentheses hold the type of the payload. A variant can have more than one payload value, as in `Pair(Bool, UInt[4])`. A payload type is hardware data.

```si ch07/timer.si#timer
module Timer() {
    input start: Bool;
    input length: UInt[4];
    input ack: Bool;
    output busy: Bool;
    output done: Bool;
    output left: UInt[4];
    reg state: State = State::Idle;
    state := match (state) {
        State::Idle => if (start) { State::Run(length) } else { State::Idle },
        State::Run(n) => if (n == 0) { State::Done } else { State::Run(n -% 1) },
        State::Done => if (ack) { State::Idle } else { State::Done },
        _ => State::Idle,
    };
    busy := match (state) {
        State::Run(_) => true,
        _ => false,
    };
    done := match (state) {
        State::Done => true,
        _ => false,
    };
    left := match (state) {
        State::Run(n) => n,
        _ => 0,
    };
}
```

Two forms are new:

- `State::Run(length)` makes a value of the variant `Run` with the payload `length`. This form is a constructor.
- `State::Run(n)` as a pattern matches the variant `Run` and gives its payload the name `n`. The name is a binder. It exists only in the expression of its arm.

A pattern has one binder for each payload value. Write `_` in the place of a binder when the arm does not use the value, as in `State::Run(_)`.

The count is a part of the state `Run`, and no other state has it. The arm of `Idle` cannot read a count by accident, because no name gives it one. With a separate count register, each arm can read the count, also when its value has no meaning.

```si ch07/timer.si#steps
// STEP in=(clock$0rst true ack false length 0 start false) out=(busy false done false left 0)
// STEP in=(clock$0rst false ack false length 2 start true) out=(busy false done false left 0)
// STEP in=(clock$0rst false ack false length 9 start true) out=(busy true done false left 2)
// STEP in=(clock$0rst false ack false length 0 start false) out=(busy true done false left 1)
// STEP in=(clock$0rst false ack false length 0 start false) out=(busy true done false left 0)
// STEP in=(clock$0rst false ack false length 0 start false) out=(busy false done true left 0)
// STEP in=(clock$0rst false ack true length 0 start false) out=(busy false done true left 0)
// STEP in=(clock$0rst false ack false length 0 start false) out=(busy false done false left 0)
```

The second step starts a run with the length 2. The third step has `start` true again with the length 9, but the machine is in `Run`, and that arm does not read `start`. The run thus has three cycles, with 2, 1, and 0 on `left`.

### The two parts of an enum value

In the circuit, an enum value has two parts: the tag and the payload. The state register is now two registers:

```sh
silicon elab tests/source/book/ch07/timer.si --top 'Timer()' | grep reg
```

```text
    (reg state$payload (bits 4) clock$0clk (reset sync clock$0rst (const 4 0)))
    (reg state$tag (bits 2) clock$0clk (reset sync clock$0rst (const 2 0)))
```

The enum has one payload part for all its variants. Its width is the width of the largest payload, here the 4 bits of `Run`. A variant without a payload sets it to zero. The command `eval` shows the two parts of a static enum value:

```sh
silicon eval tests/source/book/ch07/timer.si 'State::Idle'
silicon eval tests/source/book/ch07/timer.si 'State::Run(9)'
silicon eval tests/source/book/ch07/timer.si 'data_bits(State)'
```

```text
(enum (enum root State ()) 0 (uint 4 0))
(enum (enum root State ()) 1 (uint 4 9))
(int 6)
```

Each of the first two lines gives the type, then the tag, then the payload. The enum has 6 bits: 2 for the tag and 4 for the payload.

The two parts are not fields. `state.tag` is an error with the code `S010`. A `match` is the way to the variant and to its payload. Chapter 2 gave `reinterpret` for a change of the signedness. It also converts between an enum and a `UInt` with the same number of bits. When you need the bits, `reinterpret(UInt[6], state)` gives the full value as one number, with the tag in the low bits.

## An enum at a port

[`command.si`](../../tests/source/book/ch07/command.si) takes a command in each cycle and keeps a sum:

```si ch07/command.si#total
enum Command: UInt[2] {
    Keep = 0,
    Load(SInt[8]) = 1,
    Add(SInt[4]) = 2,
}
module Total() {
    input command: Command;
    output total: SInt[8];
    reg sum: SInt[8] = 0;
    sum := match (command) {
        Command::Keep => sum,
        Command::Load(value) => value,
        Command::Add(step) => sum +% resize(SInt[8], step),
        _ => sum,
    };
    total := sum;
}
```

A port of an enum type is two ports: the tag and the payload. In a source vector, they have the names `command.tag` and `command.payload`. Each value is an unsigned number:

```si ch07/command.si#steps
// STEP in=(clock$0rst true command.tag 0 command.payload 0) out=(total 0)
// STEP in=(clock$0rst false command.tag 1 command.payload 100) out=(total 0)
// STEP in=(clock$0rst false command.tag 2 command.payload 3) out=(total 100)
// STEP in=(clock$0rst false command.tag 2 command.payload 15) out=(total 103)
// STEP in=(clock$0rst false command.tag 2 command.payload 255) out=(total 102)
// STEP in=(clock$0rst false command.tag 3 command.payload 77) out=(total 101)
// STEP in=(clock$0rst false command.tag 0 command.payload 0) out=(total 101)
```

The payload has 8 bits, the width of the payload of `Load`. The vectors show three properties of the layout:

- **A small payload uses the low bits.** The fourth step gives `Add` the payload 15. The binder `step` is an `SInt[4]`, and the 4 low bits of 15 are the value -1. The sum goes from 103 to 102.
- **The other bits do not count.** The fifth step gives `Add` the payload 255. The binder reads only its 4 low bits, so the value is -1 again.
- **A tag without a variant can come in.** The sixth step gives the tag 3. The arm `_` keeps the sum.

The third property is the reason for the coverage rule. The module does not control what the other side of a port sends. Without the arm `_`, the tag 3 has no defined result. With it, the module does what its source says, for each bit pattern at the port.

The layout of an enum at a port is a part of the language. It is the tag, then one payload of the largest width. A small payload is in the low bits. A module of another language can thus drive the port.

## A `match` on a number

The scrutinee of a `match` can be a `Bool`, a `UInt`, or an `SInt`. A pattern is then a literal. [`literals.si`](../../tests/source/book/ch07/literals.si) has the selection of the module `Select` of chapter 2, with a `match` in the place of the chain of `if` expressions. It also has one more input, `invert`, for a `match` on a `Bool`:

```si ch07/literals.si#select
module Select() domains() {
    input a: UInt[8];
    input b: UInt[8];
    input mode: UInt[2];
    input invert: Bool;
    output y: UInt[8];
    let picked = match (mode) {
        0 => a,
        1 => b,
        2 => a +% b,
        3 => 0,
    };
    y := match (invert) {
        true => ~picked,
        false => picked,
    };
}
```

A `UInt[2]` has four values, and four arms name them. This `match` needs no `_`. A `match` on a `Bool` has the two patterns `true` and `false`.

```si ch07/literals.si#steps
// STEP in=(a 3 b 5 invert false mode 0) out=(y 3)
// STEP in=(a 3 b 5 invert false mode 1) out=(y 5)
// STEP in=(a 3 b 5 invert false mode 2) out=(y 8)
// STEP in=(a 3 b 5 invert true mode 3) out=(y 255)
```

A pattern is a literal, a variant path, or `_`. It is not an expression or a range. One arm can hold a list of patterns, as a later section shows. A literal pattern must fit the type of the scrutinee. A pattern has no width call: write `3`, not `3.u(2)`.

The arms of a `match` can all be literals, as the arms of an `if` can. Such a `match` waits for its type, and its use gives the type, as chapter 2 shows for the `if`. [`sizes.si`](../../tests/source/book/ch07/sizes.si) decodes a size code into a number of bytes:

```si ch07/sizes.si#size
module Size() domains() {
    input size: UInt[2];
    output bytes: UInt[4];
    bytes := match (size) {
        0 => 1,
        1 => 2,
        2 => 4,
        3 => 8,
    };
}
```

```si ch07/sizes.si#steps
// STEP in=(size 0) out=(bytes 1)
// STEP in=(size 1) out=(bytes 2)
// STEP in=(size 2) out=(bytes 4)
// STEP in=(size 3) out=(bytes 8)
```

The output `bytes` gives each arm the type `UInt[4]`. A `let` without a type gives no type, so `let n = match (size) { ... };` is the error `S011` of chapter 2. Give the `let` a type, or give one arm a width with `.u`.

The coverage rule has two more cases. Both have the code `S021`.

**A value in two arms.** [`arm_twice.si`](../../tests/source/book/ch07/arm_twice.si) has the pattern `1` two times:

```si ch07/arm_twice.si
// Chapter 7: each arm matches a value that no earlier arm matches.
// TOP Select()
module Select() domains() {
    input a: UInt[8];
    input b: UInt[8];
    input mode: UInt[2];
    output y: UInt[8];
    y := match (mode) {
        0 => a,
        1 => b,
        // expected-error S021 @+2
        // expected-message: this arm matches `1`, and the arm at 10:9 matches it too; remove one of the two patterns
        1 => a +% b,
        _ => 0,
    };
}
```

In a `case` of SystemVerilog, the first of two equal labels wins, and the second is dead code. Here the second arm is an error. The usual cause is a copy of a line with a label that did not change.

**A `_` that matches no value.** [`wild_unused.si`](../../tests/source/book/ch07/wild_unused.si) adds a `_` arm for safety:

```si ch07/wild_unused.si
// Chapter 7: a `_` arm matches at least one value.
// TOP Pick()
module Pick() domains() {
    input a: UInt[8];
    input b: UInt[8];
    input first: Bool;
    output y: UInt[8];
    y := match (first) {
        true => a,
        false => b,
        // expected-error S021 @+2
        // expected-message: the arms before `_` cover each value of `Bool`; remove the `_` arm
        _ => 0,
    };
}
```

A `default` that no value reaches is a habit from SystemVerilog, where it protects against `X`. Silicon has no `X`, so the arm is dead code. The rule has a benefit: when a `match` has a `_` arm, you know that some value reaches it.

### A list of patterns

Often, a group of values has one result. [`decode.si`](../../tests/source/book/ch07/decode.si) decodes an opcode of 3 bits, and each unit executes a group of opcodes:

```si ch07/decode.si#decode
module Decode() domains() {
    // 0 ADD, 1 SUB, 2 AND, 3 OR, 4 LOAD, 5 STORE, 6 BRANCH, 7 JUMP.
    input op: UInt[3];
    // 0 the ALU, 1 the memory, 2 the branch unit.
    output unit: UInt[2];
    // The instruction writes a register.
    output writes: Bool;
    unit := match (op) {
        0 | 1 | 2 | 3 => 0,
        4 | 5 => 1,
        6 | 7 => 2,
    };
    writes := match (op) {
        0 | 1 | 2 | 3 | 4 | 7 => true,
        5 | 6 => false,
    };
}
```

An arm can hold a list of patterns, with a `|` between two patterns. The arm matches each value that a pattern of its list matches. Thus `4 | 5 => 1` gives the memory unit to LOAD and STORE. A `|` after the `=>` is the bit OR of chapter 2, so `0 | 1 => a | b` has two patterns and one value.

The coverage rule counts each pattern of a list. The three arms of `unit` name the eight values of `UInt[3]`, so the `match` needs no `_`. A value in two patterns is the error `S021`, also when the two patterns are in one list.

A list of patterns cannot hold `_` or a binder, and the compiler rejects each of them with the error `S001`.

The source vectors give each opcode one time, so each pattern of each list matches one time:

```si ch07/decode.si#steps
// STEP in=(op 0) out=(unit 0 writes true)
// STEP in=(op 1) out=(unit 0 writes true)
// STEP in=(op 2) out=(unit 0 writes true)
// STEP in=(op 3) out=(unit 0 writes true)
// STEP in=(op 4) out=(unit 1 writes true)
// STEP in=(op 5) out=(unit 1 writes false)
// STEP in=(op 6) out=(unit 2 writes false)
// STEP in=(op 7) out=(unit 2 writes true)
```

In the circuit, an arm with a list has one select: the OR of the compares of its patterns. The arm then has one AND with its value, not one for each pattern. The list also tells the reader that the values share one result. With one arm for each value, the reader must compare the values of eight arms.

### A static scrutinee

The scrutinee can be a static value. [`static.si`](../../tests/source/book/ch07/static.si) selects on a parameter:

```si ch07/static.si#shift
module Shift(comptime Mode: Nat) domains() {
    input x: UInt[8];
    output y: UInt[8];
    y := match (Mode) {
        0 => x,
        1 => x << 1,
        2 => x >> 1,
        _ => 0,
    };
}
```

Elaboration then selects one arm and evaluates only that arm, as a static `if` does:

```sh
silicon elab tests/source/book/ch07/static.si --top 'Shift(2)'
```

```text
(design Shift$2
  (module Shift$2
    (input x (bits 8))
    (output y (bits 8))
    (assign y (shru x (const 8 1)))))
```

The coverage rule holds for a static scrutinee too, and it runs before the selection. A static integer has no largest value, so a `match` on a `Nat` or an `Int` always needs `_`.

## No `==` for an enum

[`equality.si`](../../tests/source/book/ch07/equality.si) compares a state with a variant:

```si ch07/equality.si
// Chapter 7: `==` does not compare two enum values.
// TOP Handshake()
enum State: UInt[2] {
    Idle = 0,
    Run = 1,
    Done = 2,
}
module Handshake() {
    input start: Bool;
    output busy: Bool;
    reg state: State = State::Idle;
    state := if (start) { State::Run } else { state };
    // expected-error S010 @+2
    // expected-message: `State` has no `==`; compare with `match (x) { E::V => true, _ => false }`
    busy := state == State::Run;
}
```

An enum type has no `==` and no `!=`. The message gives the other form, and the output `busy` of `handshake.si` uses it.

The vectors of `command.si` show one problem of an `==` on the bits of an enum. The fourth and the fifth step gave `Add` the payloads 15 and 255. Both values are the command "add -1", but their bits differ. A `match` compares what you name: the variant, and the payload values that the pattern binds.

The same rule holds for a type that has an enum as a part, for example a struct with a field of an enum type.

## A larger example

[`sender.si`](../../tests/source/book/ch07/sender.si) sends one byte on a serial line. The line is high when it has no data. A frame has three parts:

- A start bit, which is low.
- The 8 bits of the byte, from the lowest bit.
- A stop bit, which is high.

```si ch07/sender.si#state
enum State: UInt[2] {
    Idle = 0,
    Start(UInt[8]) = 1,
    Data(UInt[3], UInt[8]) = 2,
    Stop = 3,
}
```

```si ch07/sender.si#sender
module Sender() {
    input send: Bool;
    input byte: UInt[8];
    output line: Bool;
    output ready: Bool;
    reg state: State = State::Idle;
    state := match (state) {
        State::Idle => if (send) { State::Start(byte) } else { State::Idle },
        State::Start(word) => State::Data(7, word),
        State::Data(left, word) => if (left == 0) { State::Stop } else { State::Data(left -% 1, word >> 1) },
        State::Stop => State::Idle,
    };
    line := match (state) {
        State::Idle => true,
        State::Start(_) => false,
        State::Data(_, word) => word[0],
        State::Stop => true,
    };
    ready := match (state) {
        State::Idle => true,
        _ => false,
    };
}
```

Read the design in four steps:

1. **The states.** `Start` holds the byte while the start bit is on the line. `Data` holds two values: the number of bits that remain after this one, and the bits that are not sent yet.
2. **The next state.** `Idle` takes the byte when `send` is true. `Data` shifts its word one place to the right in each cycle, so the next bit is always the lowest bit. After 8 cycles, `left` is 0, and the machine goes to `Stop`.
3. **The line.** The third arm binds only the second payload value. The lowest bit of `word` is the bit on the line, and `word[0]` gives it as a `Bool`.
4. **The coverage.** The enum declares each tag of `UInt[2]`. The first two `match` expressions name each variant, so they have no `_` arm. A `_` arm there is the error of `wild_unused.si`.

The module has no register for the byte and no bit counter. Both are payloads of the states that use them. The command `eval` shows how the two values of `Data` share the payload part:

```sh
silicon eval tests/source/book/ch07/sender.si 'data_bits(State)'
silicon eval tests/source/book/ch07/sender.si 'State::Data(7, 77)'
```

```text
(int 13)
(enum (enum root State ()) 2 (uint 11 623))
```

The payload part has 11 bits, the 3 and the 8 bits of `Data`. The first value is in the low bits: 623 is 7 plus 77 times 8. `Start` uses the 8 low bits of the same part.

The source vectors send the byte 77, which is `0b01001101`:

```si ch07/sender.si#steps
// STEP in=(clock$0rst true byte 0 send false) out=(line true ready true)
// STEP in=(clock$0rst false byte 77 send true) out=(line true ready true)
// STEP in=(clock$0rst false byte 255 send true) out=(line false ready false)
// STEP in=(clock$0rst false byte 0 send false) out=(line true ready false)
// STEP in=(clock$0rst false byte 0 send false) out=(line false ready false)
// STEP in=(clock$0rst false byte 0 send false) out=(line true ready false)
// STEP in=(clock$0rst false byte 0 send false) out=(line true ready false)
// STEP in=(clock$0rst false byte 0 send false) out=(line false ready false)
// STEP in=(clock$0rst false byte 0 send false) out=(line false ready false)
// STEP in=(clock$0rst false byte 0 send false) out=(line true ready false)
// STEP in=(clock$0rst false byte 0 send false) out=(line false ready false)
// STEP in=(clock$0rst false byte 0 send false) out=(line true ready false)
// STEP in=(clock$0rst false byte 0 send false) out=(line true ready true)
```

The third step shows the start bit. The next 8 steps show the bits 1, 0, 1, 1, 0, 0, 1, 0, which is 77 from its lowest bit. Then the stop bit comes, and the last step shows `ready` again. The third step also has `send` true with the byte 255. The machine is not in `Idle`, so it does not take that byte.

Compare the module with its SystemVerilog form. That form has a state register, a shift register, a bit counter, and a `case` with a `default`. Each of the three registers is visible in each state. Here the state is one value, each `match` covers each tag, and no arm reads data that its state does not have.

## The errors of this chapter

| Code | Rule | Example |
| -- | -- | -- |
| `S010` | An enum type has no `==` and no `!=` | `equality.si` |
| `S021` | The arms of a `match` match each value of the type exactly once | `handshake_open.si`, `arm_twice.si`, `wild_unused.si` |

Chapter 8 goes back to the program that builds the circuit. It shows what the name of a register is, and how a function declares hardware for its caller.
