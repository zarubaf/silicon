# Generators

A Silicon source file is a program that builds a circuit. A generator is a part of that program that builds a part of the circuit from its arguments. Chapter 3 gave the loop and the helper function, and both could only pass values on. This chapter gives the last tool: the handle, a value that refers to a part of the circuit. With handles, a function declares a register for its caller, a list holds registers, and a statement binds a register that another function declared.

The chapter first shows what a handle is and why it is not a hardware value. Then it builds one generator in three steps, and it gives two rules for a helper. The last sections put instances into a list, declare ports in a helper, and build a queue.

The examples are in [`tests/source/book/ch08/`](../../tests/source/book/ch08). The link above an example names its file.

## The name of a register

Chapter 2 said that the name of a register has two uses: a target on the left side of `:=`, and a value in an expression. [`alias.si`](../../tests/source/book/ch08/alias.si) shows what is behind the two uses:

```si ch08/alias.si#counter
module Counter() {
    input enable: Bool;
    output value: UInt[8];
    reg count: UInt[8] = 0;
    let same = count;
    let now: UInt[8] = count;
    same := if (enable) { now +% 1 } else { now };
    value := same;
}
```

The name `count` is a **handle**: a value of elaboration that refers to one part of the circuit, here a register. The two `let` statements do two different things with it:

- `let same = count;` has no type. It keeps the handle. `same` and `count` are now two names for one register.
- `let now: UInt[8] = count;` has a data type. It reads the register. `now` is the output of the register, a hardware value.

The statement `same := ...;` thus binds the register `count`, and `value := same;` reads it. The core IR shows one register and no trace of the second name:

```sh
silicon elab tests/source/book/ch08/alias.si --top 'Counter()'
```

```text
(design Counter
  (module Counter
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output value (bits 8))
    (reg count (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (let now (bits 8) count)
    (next count (mux enable (add now (const 8 1)) now))
    (assign value count)))
```

`now` is a node of the circuit. `same` is not: a handle exists only in elaboration. A copy of a handle makes no register. It gives you one more name for the same register.

## Where a handle is read

The position of a name decides between the two uses. A position that needs data reads the handle, and this is the implicit read of chapter 2. Each other position keeps the handle. The table gives the most frequent positions:

| A position that reads the handle                               | A position that keeps the handle                     |
| -------------------------------------------------------------- | ---------------------------------------------------- |
| An operand of an operator, and a condition                     | A `let` without a type                               |
| The right side of `:=`                                         | A `let` with a handle type                           |
| A `let` with a data type, and an `=` to a local of such a type | An element of an array literal or of a tuple literal |
| An argument for a parameter of a data type                     | An argument for a parameter of a handle type         |
| A `return` in a function with a data result type               | A `return` in a function with a handle result type   |
| A constructor argument for a field of a data type              | A constructor argument for a field of a handle type  |
| An arm of a hardware `if` or `match`, and a scrutinee          | The target of `:=`                                   |

A register can have an aggregate type. A field or an index of such a register is data, so `r.a` reads the register `r`.

The function `read` is the explicit form. It takes a register or a wire. `read(count)` gives the data of the register, also in a position that keeps a handle. `let now = read(count);` is thus the same as the `let` with the type above.

The table explains two statements of the earlier chapters. `value = stage;` in the delay line of chapter 3 read the register, because `value` was a local of the type `UInt[8]`. `y := total;` in chapter 2 read the register, because it stood on the right side of `:=`.

Not each name of a signal is a handle. An input and an output of the module give data, and an output of a child gives data too. `read` does not accept them.

## Handle types

A handle has a type, and the type names the kind of the part:

| Part                | Declaration             | Type of the handle  |
| ------------------- | ----------------------- | ------------------- |
| A register          | `reg r: T = v;`         | `Reg[T]`            |
| A wire              | `wire w: T;`            | `Wire[T]`           |
| A memory            | `mem m: [T; N];`        | `Mem[T, N]`         |
| An instance         | `instance u = M(args);` | `Instance[M, args]` |
| An input of a child | The port `p` of `u`     | `Input[T]`          |

A `let` with a handle type keeps the handle: `let same: Reg[UInt[8]] = count;`. The type must be the exact type of the handle. No conversion applies, so a `Reg[UInt[8]]` is not a `Reg[UInt[4]]`.

The kind of a handle decides its uses:

- A register and a wire have one `:=`, and a data position reads them.
- A memory has its two port calls of chapter 6. No position reads a memory.
- An instance gives its ports with a dot, as in chapter 4.
- An input of a child has one `:=`. It is a target only, so no position reads it. `u.p` gives its handle in a position that keeps a handle.

## A handle is not a hardware value

Chapter 3 gave two kinds of value: a static value and a hardware value. A handle is a third kind, and the difference to a hardware value is the most important idea of this chapter.

A hardware value is a signal. It has a value in each cycle, and the circuit can do three things with it:

- A multiplexer selects it.
- A register keeps it.
- A port sends it to another module.

A handle is one part of the circuit. The set of parts does not change after elaboration. No signal can make a part, move a part, or select a part, because the circuit does not change while it runs. The next two errors show these limits. A third error shows that a handle is not a static value either.

**A signal does not select a handle.** [`select_register.si`](../../tests/source/book/ch08/select_register.si) wants to write one of two registers, and it lets an input select the target:

```si ch08/select_register.si
// Chapter 8: a signal does not select a register. The arms of a hardware `if` hold data.
// TOP Route()
module Route() {
    input second: Bool;
    input x: UInt[8];
    output sum: UInt[8];
    reg a: UInt[8] = 0;
    reg b: UInt[8] = 0;
    let target = if (second) { b } else { a };
    // expected-error S017 @+2
    // expected-message: a `:=` target is a wire, a register, an own output, or a child input, not a value of `UInt[8]`; select one of these, or assign a local with `=`
    target := x;
    sum := a +% b;
}
```

The `let` is valid, but it does not do what the author wants. An arm of a hardware `if` reads, so `target` is a multiplexer over the outputs of the two registers. A multiplexer has an output and no input that a `:=` can drive. `S017` is the code of the resource rule.

In software, `target` is a pointer, and the assignment writes through it. A circuit has no pointer. Each register has its own next value in each cycle, and the signal selects that value. [`select_fixed.si`](../../tests/source/book/ch08/select_fixed.si) has the correct module:

```si ch08/select_fixed.si#route
module Route() {
    input second: Bool;
    input x: UInt[8];
    output sum: UInt[8];
    reg a: UInt[8] = 0;
    reg b: UInt[8] = 0;
    a := if (second) { a } else { x };
    b := if (second) { x } else { b };
    sum := a +% b;
}
```

```si ch08/select_fixed.si#steps
// STEP in=(clock$0rst true second false x 0) out=(sum 0)
// STEP in=(clock$0rst false second false x 5) out=(sum 0)
// STEP in=(clock$0rst false second true x 7) out=(sum 5)
// STEP in=(clock$0rst false second false x 0) out=(sum 12)
```

A static condition is different. `let target = if (First) { a } else { b };` with a parameter `First` selects one handle in elaboration, and `target := x;` then binds that register. Elaboration can select a part. A signal cannot.

**A port and a register hold no handle.** [`handle_port.si`](../../tests/source/book/ch08/handle_port.si) tries to give a register to the parent:

```si ch08/handle_port.si
// Chapter 8: a port carries data. A handle type is not hardware data.
// TOP Share()
module Share() {
    input x: UInt[8];
    // expected-error S010 @+2
    // expected-message: `Reg[UInt[8]]` is a handle type, not hardware data; use its data type `UInt[8]`
    output state: Reg[UInt[8]];
    reg value: UInt[8] = 0;
    value := x;
    state := value;
}
```

A port, a register, a wire, and a word of a memory need hardware data, as chapters 5 and 6 said. A handle type is not hardware data: it has no bits. A port of the type `UInt[8]` carries the output of the register, which is all that a wire between two modules can carry.

**A module argument holds no handle.** [`handle_argument.si`](../../tests/source/book/ch08/handle_argument.si) passes a register as an argument:

```si ch08/handle_argument.si
// Chapter 8: a module argument is static. A handle does not go to another module.
// TOP Top()
module Watch(comptime Target: Reg[UInt[8]]) {
    output high: Bool;
    high := Target >= 128;
}
module Top() {
    input x: UInt[8];
    output high: Bool;
    reg value: UInt[8] = 0;
    value := x;
    let handle = value;
    // expected-error S011 @+2
    // expected-message: a module argument holds the register `value`, but it takes only static values; pass the data through a port, or use it in the module that declares it
    instance watch = Watch(handle);
    high := watch.high;
}
```

`S011` is the code of the stage rule. The file passes the register through the local `handle` on purpose. `Watch(value)` names a register in a static position, and that is the error `S005` of chapters 3 and 4, which the compiler finds from the names alone. Through a local, only elaboration knows what the argument holds, and it reports `S011`. Both codes state one rule.

A static value such as 8 means the same in each module. A handle belongs to the one module that holds its part. If the language accepted this argument, `Watch` could read a register of `Top` without a port, and it could bind that register. Chapter 4 promised that the ports of a module are its full interface. This rule keeps the promise: a handle never leaves the module that declares its part.

The three kinds of value compare as follows:

| Question                                       | Static value  | Hardware value          | Handle                                      |
| ---------------------------------------------- | ------------- | ----------------------- | ------------------------------------------- |
| What does elaboration know?                    | The value     | The type, not the value | The part of the circuit                     |
| Can it be a module argument?                   | Yes           | No                      | No                                          |
| Can a port or a register hold it?              | As a constant | Yes                     | No                                          |
| Can a list hold it?                            | Yes           | No                      | Yes                                         |
| Can a local carry it to the left side of `:=`? | No            | No                      | A register, a wire, and an input of a child |

An output of the module is a target of `:=` only by its own name. That name is not a handle, so no local and no parameter carries the output to another `:=`.

## A generator, step by step

The goal is a bank of registers with a write bus and a read bus. Four small functions build it: two declare the registers, one binds them, and one reads them.

### Step 1: a helper declares a register

[`bank_slot.si`](../../tests/source/book/ch08/bank_slot.si) has a function that declares one register:

```si ch08/bank_slot.si#slot
fn slot(comptime Start: UInt[8]) -> Reg[UInt[8]] {
    reg value: UInt[8] = Start;
    return value;
}
```

A `fn` without `comptime` can declare a register, a wire, a memory, and an instance, and it can bind with `:=`. The result type of `slot` is a handle type, so the `return` keeps the handle. With the result type `UInt[8]`, the `return` reads the register, and the caller gets data.

```si ch08/bank_slot.si#pair
module Pair() {
    input x: UInt[8];
    input load: Bool;
    output first: UInt[8];
    output second: UInt[8];
    let a = slot(1);
    let b = slot(2);
    a := if (load) { x } else { a };
    b := if (load) { a } else { b };
    first := a;
    second := b;
}
```

The helper declares the register, and the module binds it. Each call of `slot` declares a new register:

```sh
silicon elab tests/source/book/ch08/bank_slot.si --top 'Pair()'
```

```text
(design Pair
  (module Pair
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input load (bits 1))
    (input x (bits 8))
    (output first (bits 8))
    (output second (bits 8))
    (reg slot$0c$value (bits 8) clock$0clk (reset sync clock$0rst (const 8 1)))
    (reg slot$1c$value (bits 8) clock$0clk (reset sync clock$0rst (const 8 2)))
    (next slot$0c$value (mux load x slot$0c$value))
    (next slot$1c$value (mux load slot$0c$value slot$1c$value))
    (assign first slot$0c$value)
    (assign second slot$1c$value)))
```

Two facts are in this output:

- **The registers belong to `Pair`.** A helper is not a module. Its call makes no instance and no module of the output. Elaboration executes the body of `slot` in the module that calls it, and the parts of the body become parts of that module.
- **The name of a register holds its call.** `slot$0c$value` is the register `value` of the call 0 of `slot`. The compiler numbers the calls of a body from 0, in the order of the source. An outer call comes before the calls in its arguments. The names `a` and `b` of the module are not in the output, because a `let` that keeps a handle makes no node.

```si ch08/bank_slot.si#steps
// STEP in=(clock$0rst true load false x 0) out=(first 0 second 0)
// STEP in=(clock$0rst false load false x 9) out=(first 1 second 2)
// STEP in=(clock$0rst false load true x 9) out=(first 1 second 2)
// STEP in=(clock$0rst false load true x 8) out=(first 9 second 1)
// STEP in=(clock$0rst false load false x 0) out=(first 8 second 9)
```

The second step shows the two reset values, 1 and 2. Each call gave its own argument to `Start`.

### Step 2: a list holds the handles

A bank has `N` registers, so the module cannot name each of them. [`bank_list.si`](../../tests/source/book/ch08/bank_list.si) adds a function that declares `N` registers and returns them in a list:

```si ch08/bank_list.si#slots
fn slot(comptime Start: UInt[8]) -> Reg[UInt[8]] {
    reg value: UInt[8] = Start;
    return value;
}
fn slots(comptime N: Nat) -> List[Reg[UInt[8]]] {
    let mut result = list(Reg[UInt[8]]);
    comptime for i in 0..N {
        result.push(slot(i));
    }
    return result;
}
```

Chapter 5 said that a list holds no hardware value. A handle is not a hardware value, so a list can hold it. `List[Reg[UInt[8]]]` is a list of handles of registers. An array, a tuple, and a struct can hold handles too.

The module gets the list and binds each register through it:

```si ch08/bank_list.si#line
module Line(comptime N: Nat) {
    input x: UInt[8];
    input load: Bool;
    output last: UInt[8];
    let all = slots(N);
    all[0] := if (load) { x } else { all[0] };
    comptime for i in 1..N {
        all[i] := if (load) { all[i - 1] } else { all[i] };
    }
    last := all[N - 1];
}
```

`all[i]` selects one handle of the list. On the left side of `:=`, it is the target: the statement binds the register that the handle refers to. In the arm on the right side, the same text reads that register. The table above gives both results.

Compare the module with the delay line of chapter 3. There, the loop that declared a register also had to bind it, because the name `stage` ended with the pass. Here, one loop declares the registers, in another function. A second loop binds them. The list carries the registers from the first loop to the second.

```sh
silicon elab tests/source/book/ch08/bank_list.si --top 'Line(3)' | grep reg
```

```text
    (reg slots$0c$i$0$slot$2c$value (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (reg slots$0c$i$1$slot$2c$value (bits 8) clock$0clk (reset sync clock$0rst (const 8 1)))
    (reg slots$0c$i$2$slot$2c$value (bits 8) clock$0clk (reset sync clock$0rst (const 8 2)))
```

A name is the path of elaboration to the declaration, from the outside in. `slots$0c$i$1$slot$2c$value` has four parts:

- `slots$0c` is the call 0 of the module body, which calls `slots`.
- `i$1` is the pass with `i` at 1.
- `slot$2c` is the call 2 of the body of `slots`, which calls `slot`.
- `value` is the register.

The call of `slot` has the number 2, because `list` and `push` are calls of the body of `slots` too. The names are long, but a name holds no line number. A new comment or a blank line thus changes no name.

```si ch08/bank_list.si#steps
// STEP in=(clock$0rst true load false x 0) out=(last 0)
// STEP in=(clock$0rst false load true x 7) out=(last 2)
// STEP in=(clock$0rst false load true x 8) out=(last 1)
// STEP in=(clock$0rst false load true x 9) out=(last 0)
// STEP in=(clock$0rst false load false x 0) out=(last 7)
```

The registers start with the reset values 0, 1, and 2. Each step with `load` moves each value one register on, so `last` shows 2, 1, 0, and then the first input, 7.

### Step 3: helpers bind and read

[`bank.si`](../../tests/source/book/ch08/bank.si) has the two functions of step 2 and two more. The first binds each register of a list:

```si ch08/bank.si#bind
fn store(all: List[Reg[UInt[8]]], address: UInt[8], data: UInt[8], enable: Bool) -> () {
    comptime for i in 0..all.len() {
        all[i] := if (enable && address == i) { data } else { all[i] };
    }
    return ();
}
```

The parameter `all` has a type with handles, so the argument keeps its handles. `address`, `data`, and `enable` have data types. A register as an argument for one of them is read.

The second function reads one register of the list, and a signal selects it:

```si ch08/bank.si#read
fn pick(all: List[Reg[UInt[8]]], address: UInt[8]) -> UInt[8] {
    let mut result = read(all[0]);
    comptime for i in 1..all.len() {
        result = if (address == i) { all[i] } else { result };
    }
    return result;
}
```

The function has the form of the function `select` of chapter 5, with one difference: the `read` in its first statement. [`bank_result.si`](../../tests/source/book/ch08/bank_result.si) shows the function without it:

```si ch08/bank_result.si
// Chapter 8: a `let` without a type keeps a handle, so the local has a handle type.
// TOP Top()
fn pick(all: List[Reg[UInt[8]]], address: UInt[8]) -> UInt[8] {
    let mut result = all[0];
    comptime for i in 1..all.len() {
        // expected-error S010 @+2
        // expected-message: expected `Reg[UInt[8]]`, but the value is a value of `UInt[8]`; a handle type takes only a handle of exactly this type, and a `let` with no type keeps a handle; give such a handle, or keep data with `let x = read(r);`
        result = if (address == i) { all[i] } else { result };
    }
    return result;
}
module Top() {
    input x: UInt[8];
    input address: UInt[8];
    output y: UInt[8];
    reg a: UInt[8] = 0;
    reg b: UInt[8] = 0;
    a := x;
    b := a;
    let mut both = list(Reg[UInt[8]]);
    both.push(a);
    both.push(b);
    y := pick(both, address);
}
```

`let mut result = all[0];` has no type, so it keeps the handle, and `result` is a local of the type `Reg[UInt[8]]`. The hardware `if` of the next statement gives data. Data is not a handle, so the assignment fails. Here the rule for a `let` without a type does not do what a new user expects. `read(all[0])` makes the first value data, and `result` then has the type `UInt[8]`. The type on the `let` does the same: `let mut result: UInt[8] = all[0];`. The `all[i]` in the arm needs no `read`, because an arm reads.

With the four functions, the module needs three statements after its ports:

```si ch08/bank.si#bank
module Bank(comptime N: Nat) {
    input write_address: UInt[8];
    input write_data: UInt[8];
    input write_enable: Bool;
    input read_address: UInt[8];
    output read_data: UInt[8];
    let all = slots(N);
    store(all, write_address, write_data, write_enable);
    read_data := pick(all, read_address);
}
```

```si ch08/bank.si#steps
// STEP in=(clock$0rst true read_address 0 write_address 0 write_data 0 write_enable false) out=(read_data 0)
// STEP in=(clock$0rst false read_address 2 write_address 1 write_data 50 write_enable true) out=(read_data 2)
// STEP in=(clock$0rst false read_address 1 write_address 2 write_data 60 write_enable false) out=(read_data 50)
// STEP in=(clock$0rst false read_address 2 write_address 0 write_data 90 write_enable true) out=(read_data 2)
// STEP in=(clock$0rst false read_address 7 write_address 0 write_data 0 write_enable false) out=(read_data 90)
```

The second step writes 50 to the register 1, and the third step reads it. The third step has `write_enable` false, so the register 2 keeps its reset value. The fourth step writes 90 to the register 0. The address 7 of the last step names no register, and `pick` then gives the register 0, which holds 90.

The functions are a small library. `Line` of step 2 and `Bank` use the same function `slots`, and each binds the registers in its own way. In SystemVerilog, a function cannot declare a register, so such a part needs a module with ports. A helper has no border: it works on the registers of its caller.

## Two rules for a helper

### One binding, through each name

A register has exactly one `:=`. The rule counts the register, not the name. [`bank_twice.si`](../../tests/source/book/ch08/bank_twice.si) has a helper that binds its register and returns the handle:

```si ch08/bank_twice.si
// Chapter 8: a register has one binding, through each of its names.
// TOP Top()
fn held(x: UInt[8], load: Bool) -> Reg[UInt[8]] {
    reg value: UInt[8] = 0;
    value := if (load) { x } else { value };
    return value;
}
module Top() {
    input x: UInt[8];
    input load: Bool;
    input clear: Bool;
    output y: UInt[8];
    let state = held(x, load);
    // expected-error S018 @+2
    // expected-message: `value` has a second binding; the first binding is at 5:5, and the declaration is at 4:5; remove one of the two bindings
    state := if (clear) { 0 } else { state };
    y := state;
}
```

`state` in the module and `value` in the helper are one register, and it has two bindings. `S018` is the binding rule of chapter 2. The message names the register by its declaration, and it gives the position of the first binding in the helper.

A handle thus gives no way around the rule. The author of a helper decides who binds a register: the helper, or its caller. A helper that binds its register can return data. Its caller then cannot bind the register a second time by accident.

The other side of the rule holds too. A register that no statement binds is an error with the code `S018`, also when a helper declared it.

### No hardware in an arm

[`helper_arm.si`](../../tests/source/book/ch08/helper_arm.si) calls a helper that declares a register in an arm of a hardware `if`:

```si ch08/helper_arm.si
// Chapter 8: a helper that declares a register does not run in an arm of a hardware `if`.
// TOP Top()
fn delayed(x: UInt[8]) -> UInt[8] {
    // expected-error S016 @+2
    // expected-message: a hardware arm has no graph effect such as `delayed`; call `delayed` before the `if` or `match`, and use its result in the arm
    reg value: UInt[8] = 0;
    value := x;
    return value;
}
module Top() {
    input x: UInt[8];
    input slow: Bool;
    output y: UInt[8];
    y := if (slow) { delayed(x) } else { x };
}
```

This is the effect rule of chapter 6. An arm holds a value, and a signal cannot decide whether a register exists. The error is at the declaration in the helper, and the message names the call that the arm makes. The fix is in the message: `let late = delayed(x);` before the `if`, and `late` in the arm.

A `comptime fn` has the opposite promise: it makes no hardware. A declaration in a `comptime fn` is an error with the code `S006`. Each argument of such a function is a static position, so it takes no register. [`comptime_argument.si`](../../tests/source/book/ch08/comptime_argument.si) passes one:

```si ch08/comptime_argument.si
// Chapter 8: an argument of a `comptime fn` is a static position. The name of a register is not a static value.
// TOP Top()
comptime fn twice(n: UInt[8]) -> UInt[8] {
    return n +% n;
}
module Top() {
    input x: UInt[8];
    output y: UInt[8];
    reg value: UInt[8] = 0;
    value := x;
    // expected-error S005 @+2
    // expected-message: `value` is a register; a static position needs a static value, for example a constant or a `comptime` parameter; use the hardware value in a hardware `if` or `match`, or pass it through a port
    y := twice(value);
}
```

The argument names the register, so the code is `S005`, as for the module argument `Watch(value)` above. The split of chapters 3 and 4 holds here too. The same register through a local, as in `let same = value;` and `twice(same)`, gives `S011`.

## Instances in a list

An instance is a part of the circuit, so its name is a handle too. Chapter 4 built a decimal counter in a loop, and it could only carry a signal out of the loop. [`digits.si`](../../tests/source/book/ch08/digits.si) keeps the instances. Its divider also shows its count:

```si ch08/digits.si#divider
module Divider(comptime N: Nat) {
    input enable: Bool;
    output value: UInt[4];
    output tick: Bool;
    reg count: UInt[4] = 0;
    let last = count == N - 1;
    count := if (enable) {
        if (last) { 0 } else { count +% 1 }
    } else { count };
    value := count;
    tick := enable && last;
}
```

```si ch08/digits.si#digits
module Digits(comptime N: Nat) {
    input enable: Bool;
    output value: [UInt[4]; N];
    output overflow: Bool;
    let mut digits = list(Instance[Divider, 10]);
    comptime for i in 0..N {
        instance digit = Divider(10);
        digits.push(digit);
    }
    overflow := chain(digits, enable);
    let mut shown = [UInt[4]; N]();
    comptime for i in 0..N {
        shown[i] = digits[i].value;
    }
    value := shown;
}
```

`Instance[Divider, 10]` is the type of a handle of an instance. The brackets hold the module and then its arguments, so an instance of `Divider(10)` and an instance of `Divider(16)` have two different types. The first loop declares the instances and puts them into the list. The second loop reads the output `value` of each. A function binds the inputs:

```si ch08/digits.si#chain
fn chain(digits: List[Instance[Divider, 10]], enable: Bool) -> Bool {
    let mut carry = enable;
    comptime for i in 0..digits.len() {
        digits[i].enable := carry;
        carry = digits[i].tick;
    }
    return carry;
}
```

`digits[i].enable := carry;` binds an input of a child through the list, and `digits[i].tick` reads an output. The function works for each number of digits.

```sh
silicon elab tests/source/book/ch08/digits.si --top 'Digits(2)' | grep inst
```

```text
    (inst i$0$digit Divider$10 (clock$0clk clock$0clk) (clock$0rst clock$0rst) (enable chain$2c$carry))
    (inst i$1$digit Divider$10 (clock$0clk clock$0clk) (clock$0rst clock$0rst) (enable chain$2c$i$0$carry))
```

The instances have the names of their declarations in the loop of the module. The values at their inputs have names of the call of `chain`, where the bindings are.

The source vectors use `Digits(2)`. The digit 0 counts in each cycle, and the digit 1 counts when the digit 0 goes from 9 to 0:

```si ch08/digits.si#steps
// STEP in=(clock$0rst true enable false) out=(overflow false value.0 0 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 0 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 1 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 2 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 3 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 4 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 5 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 6 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 7 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 8 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 9 value.1 0)
// STEP in=(clock$0rst false enable true) out=(overflow false value.0 0 value.1 1)
```

## Ports in a helper

A helper can declare a port. The port belongs to the module that calls the helper, as a register does. [`bus.si`](../../tests/source/book/ch08/bus.si) has the functions `slot` and `slots` of the bank, and two functions that bring their own ports:

```si ch08/bus.si#bus
fn write_bus(all: List[Reg[UInt[8]]]) -> () {
    input write_address: UInt[8];
    input write_data: UInt[8];
    input write_enable: Bool;
    comptime for i in 0..all.len() {
        all[i] := if (write_enable && write_address == i) { write_data } else { all[i] };
    }
    return ();
}
fn read_bus(all: List[Reg[UInt[8]]]) -> () {
    input read_address: UInt[8];
    output read_data: UInt[8];
    let mut result = read(all[0]);
    comptime for i in 1..all.len() {
        result = if (read_address == i) { all[i] } else { result };
    }
    read_data := result;
    return ();
}
```

```si ch08/bus.si#bank
module Bank(comptime N: Nat) {
    let all = slots(N);
    write_bus(all);
    read_bus(all);
}
```

The body of `Bank` declares no port, and the module still has the interface of the bank of step 3:

```sh
silicon elab tests/source/book/ch08/bus.si --top 'Bank(3)' | grep -E 'input|output'
```

```text
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input read_address (bits 8))
    (input write_address (bits 8))
    (input write_data (bits 8))
    (input write_enable (bits 1))
    (output read_data (bits 8))
```

The name of a register of a helper holds its call, but a port keeps the name that the helper gives it. A port name is a part of the interface, and a parent must not depend on the number of a call.

```si ch08/bus.si#steps
// STEP in=(clock$0rst true read_address 0 write_address 0 write_data 0 write_enable false) out=(read_data 0)
// STEP in=(clock$0rst false read_address 2 write_address 1 write_data 50 write_enable true) out=(read_data 2)
// STEP in=(clock$0rst false read_address 1 write_address 2 write_data 60 write_enable false) out=(read_data 50)
```

`read_bus` declares the output and binds it. A helper cannot bind an output that its caller declared: an output is not a handle, so no parameter can hold it. The caller binds such an output with the result of the helper, as `Bank` of step 3 does.

A fixed port name has a cost. [`bus_twice.si`](../../tests/source/book/ch08/bus_twice.si) calls a helper with a port two times:

```si ch08/bus_twice.si
// Chapter 8: a port of a helper keeps its name, so a second call declares the same port again.
// TOP Sum()
fn sample() -> UInt[8] {
    // expected-error S019 @+2
    // expected-message: `sample` declares the port `x` again in a second call; give each call its own port name, for example from a parameter in the `as` key
    input x: UInt[8];
    return x;
}
module Sum() domains() {
    output total: UInt[8];
    total := sample() +% sample();
}
```

Two registers of two calls get two names, but two ports `x` are one name two times. `S019` is the code of the identity rule. The message speaks of an `as` key, which gives a port a name that the program computes. Chapter 9 shows it.

Use a port in a helper with care. The body of `Bank` above does not show its interface, and the reader must look into two functions to find it.

## A larger example

[`queue.si`](../../tests/source/book/ch08/queue.si) is a queue of `N` stages. An item enters at the stage 0 and moves one stage in each cycle, until the stage after it is full. The queue thus closes each gap between two items.

Each stage is two registers, and a struct holds their handles:

```si ch08/queue.si#stage
struct Stage {
    full: Reg[Bool],
    data: Reg[UInt[8]],
}
fn stage() -> Stage {
    reg full: Bool = false;
    reg data: UInt[8] = 0;
    return Stage(full, data);
}
```

The fields of `Stage` have handle types, so `Stage(full, data)` keeps the two handles. Such a struct is not hardware data. It is a group of parts for the program, as the list of step 2 is.

```si ch08/queue.si#advance
fn advance(stages: List[Stage], push: Bool, x: UInt[8], pop: Bool) -> Bool {
    let mut free = pop;
    comptime for k in 0..stages.len() {
        let i = stages.len() - 1 - k;
        let current = stages[i];
        let takes = free || !current.full;
        let next_full: Bool = if (i == 0) { push } else { stages[i - 1].full };
        let next_data: UInt[8] = if (i == 0) { x } else { stages[i - 1].data };
        current.full := if (takes) { next_full } else { current.full };
        current.data := if (takes) { next_data } else { current.data };
        free = takes;
    }
    return free;
}
```

```si ch08/queue.si#queue
module Queue(comptime N: Nat) {
    input push: Bool;
    input x: UInt[8];
    input pop: Bool;
    output ready: Bool;
    output valid: Bool;
    output y: UInt[8];
    static_assert(N >= 1, "a queue has at least one stage");
    let mut stages = list(Stage);
    comptime for i in 0..N {
        stages.push(stage());
    }
    ready := advance(stages, push, x, pop);
    let last = stages[N - 1];
    valid := last.full;
    y := last.data;
}
```

Read the design in five steps:

1. **The parts.** The loop of the module calls `stage` one time for each stage and keeps the structs in a list. After the loop, each register of the queue exists, and none has a binding.
2. **The direction.** `advance` goes from the last stage to the first. A stage takes the content of the stage before it when it is empty or when the place after it is free. `free` carries this answer to the stage before. For the last stage, the place after it is the output, and `pop` makes it free.
3. **The source.** The stage 0 takes its item from the inputs, and each other stage takes it from the stage before. The condition `i == 0` is static, so each `if` selects one arm in elaboration. The types `Bool` and `UInt[8]` on the two `let` statements read the registers of the stage before.
4. **The bindings.** `current.full := ...;` binds a register through a field of the struct. `!current.full` and the last arm read the same register.
5. **The outputs.** `advance` returns the answer of the stage 0, and it is the output `ready`. The module reads the two registers of the last stage for `valid` and `y`.

Each stage reads the stage before it and an answer that starts at the stage after it. A loop that declares and binds one stage in each pass thus always needs a part that does not exist yet. Without handles, a wire for each answer solves this. With handles, the program declares each part first. Then it binds the parts in the order that the logic gives.

The source vectors use `Queue(3)`:

```si ch08/queue.si#steps
// STEP in=(clock$0rst true pop false push false x 0) out=(ready true valid false y 0)
// STEP in=(clock$0rst false pop false push true x 1) out=(ready true valid false y 0)
// STEP in=(clock$0rst false pop false push false x 0) out=(ready true valid false y 0)
// STEP in=(clock$0rst false pop false push true x 2) out=(ready true valid false y 0)
// STEP in=(clock$0rst false pop false push true x 3) out=(ready true valid true y 1)
// STEP in=(clock$0rst false pop false push true x 4) out=(ready false valid true y 1)
// STEP in=(clock$0rst false pop true push true x 5) out=(ready true valid true y 1)
// STEP in=(clock$0rst false pop true push false x 0) out=(ready true valid true y 2)
// STEP in=(clock$0rst false pop true push false x 0) out=(ready true valid true y 3)
// STEP in=(clock$0rst false pop true push false x 0) out=(ready true valid true y 5)
// STEP in=(clock$0rst false pop true push false x 0) out=(ready true valid false y 0)
```

The second step pushes the item 1, and the third step pushes nothing. The items 2 and 3 follow. In the fifth step, the item 1 is at the output. In the sixth step, the queue holds 1, 2, and 3 without the gap, and `ready` is false. The queue does not take the item 4. The seventh step has `pop` true, so each stage moves, and the queue takes the item 5. The items come out as 1, 2, 3, and 5.

Compare the design with its SystemVerilog form: a `generate` loop, arrays of registers, and an array of wires for the answers. Here, the parts are values of the program. A function makes them, a list holds them, and a function binds them. The rules of the circuit still hold for each part: one binding, no part in an arm, and no part that leaves its module.

## The errors of this chapter

| Code   | Rule                                                          | Example                            |
| ------ | ------------------------------------------------------------- | ---------------------------------- |
| `S005` | An argument of a `comptime fn` does not name a register       | `comptime_argument.si`             |
| `S010` | A handle type is not hardware data, and data is not a handle  | `handle_port.si`, `bank_result.si` |
| `S011` | A module argument holds no handle                             | `handle_argument.si`               |
| `S016` | A helper that an arm calls declares no hardware               | `helper_arm.si`                    |
| `S017` | A `:=` target is a part of the circuit, not a value           | `select_register.si`               |
| `S018` | A register has exactly one binding, through each of its names | `bank_twice.si`                    |
| `S019` | Two ports of one module have different names                  | `bus_twice.si`                     |

Chapter 9 gives a port a name that the program computes: port families and keys.
