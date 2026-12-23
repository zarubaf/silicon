# Modules and hierarchy

A design is a tree of modules. This chapter puts one module into another, passes static arguments to it, and reads the names that the compiler gives to the results. It compares a module with a function. It also gives the budgets, which stop an elaboration that does not end by itself. A larger example ends the chapter.

The examples are in [`tests/source/book/ch04/`](../../tests/source/book/ch04). The link above an example names its file.

## An instance

[`cascade.si`](../../tests/source/book/ch04/cascade.si) has a divider. It counts the cycles in which `enable` is true, and it gives one pulse on `tick` for each `N` of them:

```si ch04/cascade.si#divider
comptime fn bits_for(n: Nat) -> Nat {
    return if (n < 2) { 1 } else { 1 + bits_for(n / 2) };
}
module Divider(comptime N: Nat) {
    input enable: Bool;
    output tick: Bool;
    reg count: UInt[bits_for(N - 1)] = 0;
    let last = count == N - 1;
    count := if (enable) {
        if (last) { 0 } else { count +% 1 }
    } else { count };
    tick := enable && last;
}
```

The module `Cascade` in the same file uses the divider two times:

```si ch04/cascade.si#cascade
module Cascade() {
    input enable: Bool;
    output fast: Bool;
    output slow: Bool;
    instance first = Divider(3);
    instance second = Divider(4);
    first.enable := enable;
    second.enable := first.tick;
    fast := first.tick;
    slow := second.tick;
}
```

An `instance` statement declares one use of a module. It has a name for the instance, the name of the module, and the arguments in parentheses. The statement is a declaration, as `reg` and `wire` are. It is not an expression, and it gives no value.

The ports of the child have the name of the instance, a dot, and the name of the port:

- An input of the child is a target. `first.enable := enable;` binds it, as a `:=` binds a wire.
- An output of the child is a value. `first.tick` stands in an expression, as the name of a wire does.

SystemVerilog connects the ports in the instance statement itself. Silicon connects them with the same `:=` that connects each other part. A connection of a child thus follows the rules that you know: one binding for each target, and an expression on the right side.

The second divider counts the pulses of the first. The source vectors show one pulse on `fast` for each 3 cycles and one pulse on `slow` for each 12 cycles:

```si ch04/cascade.si#steps
// STEP in=(clock$0rst true enable false) out=(fast false slow false)
// STEP in=(clock$0rst false enable true) out=(fast false slow false)
// STEP in=(clock$0rst false enable true) out=(fast false slow false)
// STEP in=(clock$0rst false enable true) out=(fast true slow false)
// STEP in=(clock$0rst false enable true) out=(fast false slow false)
// STEP in=(clock$0rst false enable true) out=(fast false slow false)
// STEP in=(clock$0rst false enable true) out=(fast true slow false)
// STEP in=(clock$0rst false enable true) out=(fast false slow false)
// STEP in=(clock$0rst false enable true) out=(fast false slow false)
// STEP in=(clock$0rst false enable true) out=(fast true slow false)
// STEP in=(clock$0rst false enable true) out=(fast false slow false)
// STEP in=(clock$0rst false enable true) out=(fast false slow false)
// STEP in=(clock$0rst false enable true) out=(fast true slow true)
// STEP in=(clock$0rst false enable false) out=(fast false slow false)
```

`tick` depends on `enable` in the same cycle, so the path from `enable` to `slow` goes through both children without a register. The check for a combinational cycle of chapter 2 follows such a path through each module of the design.

### The clock of a child

`Cascade` and `Divider` name no clock. Each of them has the one clock domain `clock`. A child with one clock domain takes the clock domain of its parent. The core IR shows the two connections that the compiler adds to each instance:

```sh
silicon elab tests/source/book/ch04/cascade.si --top 'Cascade()'
```

```text
(design Cascade
  (module Cascade
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output fast (bits 1))
    (output slow (bits 1))
    (inst first Divider$3 (clock$0clk clock$0clk) (clock$0rst clock$0rst) (enable enable))
    (inst second Divider$4 (clock$0clk clock$0clk) (clock$0rst clock$0rst) (enable first.tick))
    (assign fast first.tick)
    (assign slow second.tick))
  (module Divider$3
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output tick (bits 1))
    (reg count (bits 2) clock$0clk (reset sync clock$0rst (const 2 0)))
    (let last (bits 1) (icmp eq count (const 2 2)))
    (next count (mux enable (mux last (const 2 0) (add count (const 2 1))) count))
    (assign tick (and enable last)))
  (module Divider$4
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output tick (bits 1))
    (reg count (bits 2) clock$0clk (reset sync clock$0rst (const 2 0)))
    (let last (bits 1) (icmp eq count (const 2 3)))
    (next count (mux enable (mux last (const 2 0) (add count (const 2 1))) count))
    (assign tick (and enable last))))
```

Each `inst` line connects `clock$0clk` and `clock$0rst` of the child to those of the parent. A combinational module has no clock, so it cannot hold a child that has one. Chapter 11 shows a parent that gives a child another clock domain.

The design holds three modules. `Cascade` is the top, and each of the two dividers has its own module with its own name. The section on emitted names below explains them.

## What the parent sees

A parent sees the ports of a child and no other part. Three errors show the border.

**An input without a binding.** Each input of a child needs exactly one binding. [`child_input.si`](../../tests/source/book/ch04/child_input.si) forgets `enable`:

```si ch04/child_input.si
// Chapter 4: each input of a child needs one binding.
// TOP Top()
module Divider(comptime N: Nat) {
    input enable: Bool;
    output tick: Bool;
    reg count: UInt[8] = 0;
    let last = count == N - 1;
    count := if (enable) {
        if (last) { 0 } else { count +% 1 }
    } else { count };
    tick := enable && last;
}
module Top() {
    output tick: Bool;
    // expected-error S018 @+2
    // expected-message: the input `enable` of the instance `d` has no binding; bind it with `d.enable := ...;`
    instance d = Divider(3);
    tick := d.tick;
}
```

`S018` is the code of the binding rule of chapter 2. SystemVerilog accepts an open input and gives it the value `Z`. Silicon has no such value, so an open input has no meaning. The inputs of the top are the one exception: the environment of the design drives them.

**An output as a target.** [`child_output.si`](../../tests/source/book/ch04/child_output.si) binds an output of a child:

```si ch04/child_output.si
// Chapter 4: an output of a child is a value, not a target.
// TOP Top()
module Pass() domains() {
    input x: Bool;
    output y: Bool;
    y := x;
}
module Top() domains() {
    input x: Bool;
    output y: Bool;
    instance p = Pass();
    p.x := x;
    // expected-error S017 @+2
    // expected-message: `y` is an output of the child, not a target; the child drives its outputs, so bind an input of the child
    p.y := x;
    y := p.y;
}
```

The child binds each of its outputs, and a second binding from the parent is a second driver. `S017` is the code of the resource rule: a `:=` target is a wire, a register, an output of the module, or an input of a child. An input of a child goes only one way too. The parent binds it and cannot read it.

**A part that is not a port.** [`child_private.si`](../../tests/source/book/ch04/child_private.si) reads the register of a child:

```si ch04/child_private.si
// Chapter 4: a parent sees only the ports of a child.
// TOP Top()
module Count() {
    output value: UInt[8];
    reg count: UInt[8] = 0;
    count := count +% 1;
    value := count;
}
module Top() {
    output y: UInt[8];
    instance c = Count();
    // expected-error S010 @+2
    // expected-message: `Instance[Count]` has no public port `count`; select a port that `Instance[Count]` declares
    y := c.count;
}
```

`Instance[Count]` in the message is the type of the name `c`: an instance of the module `Count`. A register, a wire, or a local of a child has no name in the parent. SystemVerilog lets a testbench reach into a module with a hierarchical name. Silicon has no hierarchical name, so the ports of a module are its full interface. You can thus change the inside of a module, and no parent can break.

## Static arguments

The arguments of an `instance` statement follow the rules of the top selection, with one difference: an argument is an expression, not only a literal. `Divider(N * 2)` and `Divider(bits_for(Limit))` are valid. The expression must give a static value.

[`argument_hw.si`](../../tests/source/book/ch04/argument_hw.si) passes an input as the period:

```si ch04/argument_hw.si
// Chapter 4: a module argument is a static value.
// TOP Top()
module Divider(comptime N: Nat) {
    input enable: Bool;
    output tick: Bool;
    reg count: UInt[8] = 0;
    let last = count == N - 1;
    count := if (enable) {
        if (last) { 0 } else { count +% 1 }
    } else { count };
    tick := enable && last;
}
module Top() {
    input period: UInt[8];
    output tick: Bool;
    // expected-error S005 @+2
    // expected-message: `period` is a port; a static position needs a static value, for example a constant or a `comptime` parameter; use the hardware value in a hardware `if` or `match`, or pass it through a port
    instance d = Divider(period);
    d.enable := true;
    tick := d.tick;
}
```

A module argument is a static position, so this is the stage rule of chapter 3. The argument decides the width of a register in the child. A signal cannot decide it, because the circuit exists before the signal has a value. A period that changes in operation is an input of the child, not a parameter. `S005` reports the name of a port here. A hardware value that comes through a local gives `S011`.

Each argument gets the type of its parameter, and it must fit. A parameter type can use an earlier parameter. [`names.si`](../../tests/source/book/ch04/names.si) has a counter with four parameters:

```si ch04/names.si#counter
module Counter(comptime W: Nat, comptime Start: SInt[W], comptime Step: Int, comptime Gated: Bool) {
    input enable: Bool;
    output value: SInt[W];
    reg count: SInt[W] = Start;
    let sum = count +% Step;
    comptime if (Gated) {
        count := if (enable) { sum } else { count };
    } else {
        count := sum;
    }
    value := count;
}
```

`Start` has the type `SInt[W]`, so the first argument gives the width of the second. `Step` is an `Int` with a sign, and `Gated` is a `Bool` that selects one of two circuits.

## Instantiations and emitted names

Two words are easy to confuse:

- An **instance** is one use of a module in a parent. Each `instance` statement makes one, and each has its own state.
- An **instantiation** is a module with one set of arguments. `Divider(3)` and `Divider(4)` are two instantiations of one module.

Elaboration executes the body of a module one time for each instantiation, not for each instance. The first `instance` statement with new arguments stops the parent, elaborates the child, and then continues the parent. A later statement with equal arguments uses the result again.

Each instantiation becomes one module of the output. Its name is the **emitted name**. The core IR of `Cascade` above shows two of them: `Divider$3` and `Divider$4`. The command `names` prints the name map, one line for each emitted module:

```sh
silicon names tests/source/book/ch04/cascade.si --top 'Cascade()'
```

```text
(module Cascade root Cascade () root 19 1)
(module Divider$3 root Divider ((int 3)) root 7 1)
(module Divider$4 root Divider ((int 4)) root 7 1)
```

A line holds the emitted name, the word `root`, the name of the module in the source, and its arguments. It ends with the position of the module in the source: `root` for the file of the top, a line, and a column. A debug tool reads this map to find the source of a module of the output. Chapter 10 explains the two `root` fields. The command `build` writes the same lines to the file with the extension `.names`.

The SystemVerilog keeps the emitted names. Build the design as in chapter 1:

```sh
mkdir -p out
silicon build tests/source/book/ch04/cascade.si --top 'Cascade()' --out out/cascade
```

```text
validated
```

`out/cascade.sv` holds one module for each line of the name map. This is the last of them, the top:

```systemverilog
module Cascade(
  input  clock$0clk,
         clock$0rst,
         enable,
  output fast,
         slow
);

  wire _first_tick;
  Divider$3 first (
    .clock$0clk (clock$0clk),
    .clock$0rst (clock$0rst),
    .enable     (enable),
    .tick       (_first_tick)
  );
  Divider$4 second (
    .clock$0clk (clock$0clk),
    .clock$0rst (clock$0rst),
    .enable     (_first_tick),
    .tick       (slow)
  );
  assign fast = _first_tick;
endmodule
```

### Equal arguments, one module

[`twins.si`](../../tests/source/book/ch04/twins.si) has two instances with equal arguments:

```si ch04/twins.si#twins
module Twins() {
    input left_enable: Bool;
    input right_enable: Bool;
    output left: Bool;
    output right: Bool;
    instance a = Divider(2);
    instance b = Divider(2);
    a.enable := left_enable;
    b.enable := right_enable;
    left := a.tick;
    right := b.tick;
}
```

```sh
silicon names tests/source/book/ch04/twins.si --top 'Twins()'
```

```text
(module Divider$2 root Divider ((int 2)) root 3 1)
(module Twins root Twins () root 14 1)
```

The design has one module `Divider$2` and two instances of it. The instances share the module and nothing else. Each has its own register, as the source vectors show:

```si ch04/twins.si#steps
// STEP in=(clock$0rst true left_enable false right_enable false) out=(left false right false)
// STEP in=(clock$0rst false left_enable true right_enable false) out=(left false right false)
// STEP in=(clock$0rst false left_enable true right_enable true) out=(left true right false)
// STEP in=(clock$0rst false left_enable true right_enable true) out=(left false right true)
```

In the second step, only the left divider counts. The left pulse thus comes in the third step, and the right pulse comes one step later.

### The form of an emitted name

An emitted name is the name of the module, then one field for each argument. The character `$` separates the fields:

| Argument                           | Field                         | Example                    |
| ---------------------------------- | ----------------------------- | -------------------------- |
| An integer that is 0 or more       | Its decimal digits            | `8` gives `8`              |
| A negative integer                 | Its digits and the letter `n` | `-5` gives `5n`            |
| A value of a `UInt` or `SInt` type | As for an integer             | `SInt[8](100)` gives `100` |
| A `Bool`                           | `1b` or `0b`                  | `true` gives `1b`          |

A module without parameters keeps its name. The top follows the same rule, so chapter 3 showed designs with the names `Tick$6` and `Stage$1b`.

The top of `names.si` makes three instances of the counter:

```si ch04/names.si#top
module Top() {
    input enable: Bool;
    output a: SInt[8];
    output b: SInt[8];
    output c: SInt[8];
    instance first = Counter(8, 100, -5, true);
    instance second = Counter(8, SInt[8](100), 0 - 5, 1 < 2);
    instance third = Counter(8, 0, 3, false);
    first.enable := enable;
    second.enable := true;
    third.enable := enable;
    a := first.value;
    b := second.value;
    c := third.value;
}
```

```sh
silicon names tests/source/book/ch04/names.si --top 'Top()'
```

```text
(module Counter$8$0$3$0b root Counter ((int 8) (sint 8 0) (int 3) (bool false)) root 4 1)
(module Counter$8$100$5n$1b root Counter ((int 8) (sint 8 100) (int -5) (bool true)) root 4 1)
(module Top root Top () root 18 1)
```

The design has two counters, not three. The arguments of `first` and `second` look different in the source, but they have equal values after elaboration. `0 - 5` is -5, `1 < 2` is `true`, and the literal `100` becomes an `SInt[8]` at the parameter `Start`. The identity of an instantiation is the module and the values of its arguments after this conversion. The way that you write an argument does not count.

```si ch04/names.si#steps
// STEP in=(clock$0rst true enable false) out=(a 0 b 0 c 0)
// STEP in=(clock$0rst false enable false) out=(a 100 b 100 c 0)
// STEP in=(clock$0rst false enable true) out=(a 100 b 95 c 3)
// STEP in=(clock$0rst false enable false) out=(a 95 b 90 c 6)
```

`a` and `b` come from two instances of one module. They start equal. They differ from the third step on, because `second` counts in each cycle and `first` counts only with `enable`. `c` counts up by 3 from 0.

The readable form has limits. It applies only when each argument is an integer or a `Bool` and the name has at most 64 bytes. Each other instantiation gets a second form: the name of the module, then `$0h` and 16 hexadecimal digits. The digits are a digest of the instantiation. Chapter 5 shows this form for a module that takes a type. In both forms, the name map gives the arguments in full.

No name of your source holds a `$`, so an emitted name never collides with a name that you write.

## Instances in a loop

An `instance` statement can stand in a `comptime for`. Each pass then makes one instance. [`digits.si`](../../tests/source/book/ch04/digits.si) is a decimal counter with `N` digits. The file holds a divider like the one above. Each digit is a divider by 10, and its pulse is the enable of the next digit:

```si ch04/digits.si#digits
module Digits(comptime N: Nat) {
    input enable: Bool;
    output overflow: Bool;
    let mut carry = enable;
    comptime for i in 0..N {
        instance digit = Divider(10);
        digit.enable := carry;
        carry = digit.tick;
    }
    overflow := carry;
}
```

The local `carry` has the role that `value` has in the delay line of chapter 3. It carries the pulse from one pass to the next. The core IR for two digits shows two instances of one module:

```sh
silicon elab tests/source/book/ch04/digits.si --top 'Digits(2)'
```

```text
(design Digits$2
  (module Digits$2
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output overflow (bits 1))
    (inst i$0$digit Divider$10 (clock$0clk clock$0clk) (clock$0rst clock$0rst) (enable carry))
    (inst i$1$digit Divider$10 (clock$0clk clock$0clk) (clock$0rst clock$0rst) (enable i$0$carry))
    (let carry (bits 1) enable)
    (let i$0$carry (bits 1) i$0$digit.tick)
    (let i$1$carry (bits 1) i$1$digit.tick)
    (assign overflow i$1$carry))
  (module Divider$10
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output tick (bits 1))
    (reg count (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (let last (bits 1) (icmp eq count (const 8 9)))
    (next count (mux enable (mux last (const 8 0) (add count (const 8 1))) count))
    (assign tick (and enable last))))
```

The name of an instance in a loop holds the loop variable and its value: `i$0$digit` and `i$1$digit`. The source has one name `digit`, and it exists only inside one pass. To use the instances after the loop, you carry values out of the loop, as `carry` does. Chapter 8 shows how a container keeps the instances themselves.

## A module that instantiates itself

A module can have an instance of itself, if the arguments differ. [`chain.si`](../../tests/source/book/ch04/chain.si) is the delay line of chapter 3 in this form:

```si ch04/chain.si#chain
module Chain(comptime N: Nat) {
    input x: UInt[8];
    output y: UInt[8];
    comptime if (N == 0) {
        y := x;
    } else {
        reg stage: UInt[8] = 0;
        instance rest = Chain(N - 1);
        stage := x;
        rest.x := stage;
        y := rest.y;
    }
}
```

`Chain(3)` holds one register and `Chain(2)`. The `comptime if` ends the recursion at `Chain(0)`, which has no register and no child. The name map shows four instantiations of the one module:

```sh
silicon names tests/source/book/ch04/chain.si --top 'Chain(3)'
```

```text
(module Chain$0 root Chain ((int 0)) root 4 1)
(module Chain$1 root Chain ((int 1)) root 4 1)
(module Chain$2 root Chain ((int 2)) root 4 1)
(module Chain$3 root Chain ((int 3)) root 4 1)
```

The loop of chapter 3 is the better form for a line. The recursion pays off for a tree, where a module splits its work between two smaller copies of itself.

[`chain_self.si`](../../tests/source/book/ch04/chain_self.si) passes `N` in place of `N - 1`:

```si ch04/chain_self.si
// Chapter 4: an instantiation cannot hold itself.
// TOP Chain(3)
module Chain(comptime N: Nat) {
    input x: UInt[8];
    output y: UInt[8];
    comptime if (N == 0) {
        y := x;
    } else {
        reg stage: UInt[8] = 0;
        // expected-error S019 @+2
        // expected-message: the instantiation of `Chain` depends on itself, with the same arguments; change an argument at each level, and end the recursion with a `comptime if`
        instance rest = Chain(N);
        stage := x;
        rest.x := stage;
        y := rest.y;
    }
}
```

`Chain(3)` needs `Chain(3)`, which is still in progress. A module that holds itself has no end, and no hardware has this form. `S019` is the code of the identity rule: an instantiation does not depend on itself.

## A module or a function

A module is close to a function that makes an instance. Chapter 3 gave a second way to use hardware again: a `fn` that builds hardware in the module that calls it. [`rise.si`](../../tests/source/book/ch04/rise.si) has one circuit in both forms. Its output is true in the first cycle of each run of cycles in which its input is true. The function comes first:

```si ch04/rise.si#fn
fn rise(x: Bool) -> Bool {
    reg last: Bool = false;
    last := x;
    return x && !last;
}
```

The function declares a register. Chapter 8 teaches such functions, and this section needs only the two statements above. The module has the same register and the same expression:

```si ch04/rise.si#module
module Rise() {
    input x: Bool;
    output y: Bool;
    reg last: Bool = false;
    last := x;
    y := x && !last;
}
```

`Edges` uses each form one time:

```si ch04/rise.si#edges
module Edges() {
    input a: Bool;
    input b: Bool;
    output by_fn: Bool;
    output by_module: Bool;
    by_fn := rise(a);
    instance detect = Rise();
    detect.x := b;
    by_module := detect.y;
}
```

```si ch04/rise.si#steps
// STEP in=(clock$0rst true a false b false) out=(by_fn false by_module false)
// STEP in=(clock$0rst false a true b true) out=(by_fn true by_module true)
// STEP in=(clock$0rst false a true b true) out=(by_fn false by_module false)
// STEP in=(clock$0rst false a false b false) out=(by_fn false by_module false)
// STEP in=(clock$0rst false a true b true) out=(by_fn true by_module true)
```

The steps give `a` and `b` equal values, and the two outputs agree in each step. The hardware is the same. The core IR shows where it is:

```sh
silicon elab tests/source/book/ch04/rise.si --top 'Edges()'
```

```text
(design Edges
  (module Edges
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input a (bits 1))
    (input b (bits 1))
    (output by_fn (bits 1))
    (output by_module (bits 1))
    (reg rise$0c$last (bits 1) clock$0clk (reset sync clock$0rst (const 1 0)))
    (inst detect Rise (clock$0clk clock$0clk) (clock$0rst clock$0rst) (x b))
    (let rise$0c$0ret (bits 1) (and rise$0c$x (xor rise$0c$last (const 1 1))))
    (let rise$0c$x (bits 1) a)
    (next rise$0c$last rise$0c$x)
    (assign by_fn rise$0c$0ret)
    (assign by_module detect.y))
  (module Rise
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input x (bits 1))
    (output y (bits 1))
    (reg last (bits 1) clock$0clk (reset sync clock$0rst (const 1 0)))
    (next last x)
    (assign y (and x (xor last (const 1 1))))))
```

The call left the register `rise$0c$last` in the module `Edges`. Its name holds the name of the function and the number of the call. The instance left one `inst` line in `Edges`, and its register `last` is in the module `Rise`. The SystemVerilog has the same two places:

```sh
mkdir -p out
silicon build tests/source/book/ch04/rise.si --top 'Edges()' --out out/rise
grep -E '^module|^  reg|^  Rise' out/rise.sv
```

```text
validated
module Rise(
  reg reg$$last;
module Edges(
  reg reg$$rise$0c$last;
  Rise detect (
```

A function has a scope of its own, as a module has: the body of `rise` sees no local of `Edges`. A module is a border in four more ways, and a function is a border in none of them:

- **Names.** A parent sees only the ports of a child. The parts of a child have their names in the module of the child, so `last` of `Rise` cannot collide with a name of `Edges`. The parts of a function get names in the module that calls it. Chapter 8 shows a port of a function, which becomes a port of that module. A second port with the same name there is the error `S019`. Chapter 8 also shows a handle, which goes into a function and comes back from it. A handle is not a module argument, so it does not cross to a child.
- **The hierarchy of the output.** Each instantiation is one module of the output, with an emitted name and a line in the name map. Each instance is one `inst` line in its parent. A call leaves no module and no instance, so the hardware of a function belongs to its caller.
- **Clock domains.** A module names its clock domains, and a parent gives each instance a domain map. Chapter 11 shows both. A child thus never knows which clock of the parent it gets. A function has no clock domains of its own and takes no map. Its register is in a clock domain of the module that calls it.
- **Contracts.** [Chapter 12](12-contracts.md) attaches a contract to a module, and the contract binds the ports of that module. A function takes no attachment. A certificate has a limit today: it covers one top with each child unfolded, so only the top is a border of a proof. [The limits of chapter 12](12-contracts.md#limits) give this point.

Two more differences follow from the earlier sections. A module argument is static, and hardware goes into a child only through a port. A function takes a hardware value as an argument. Elaboration executes the body of a module one time for each instantiation, and it executes the body of a function one time for each call.

Use a function for logic that is a part of one module. Use a module when a reader, a tool, or a proof needs the border. The border gives a name in the hierarchy, a fixed list of ports, own clock domains, and a place for a contract.

## Budgets and `cost`

Elaboration executes a program, and a program can run without an end. A recursion with a wrong end condition is the usual cause. [`bits_depth.si`](../../tests/source/book/ch04/bits_depth.si) has the function `bits_for` with such a condition:

```si ch04/bits_depth.si
// Chapter 4: a function without an end goes above the nesting depth.
// TOP Divider(10)
comptime fn bits_for(n: Nat) -> Nat {
    // expected-error S015 @+2
    // expected-message: the nesting depth goes above 1000; raise --depth
    return if (n < 0) { 1 } else { 1 + bits_for(n / 2) };
}
module Divider(comptime N: Nat) {
    input enable: Bool;
    output tick: Bool;
    reg count: UInt[bits_for(N - 1)] = 0;
    let last = count == N - 1;
    count := if (enable) {
        if (last) { 0 } else { count +% 1 }
    } else { count };
    tick := enable && last;
}
```

`n` is a `Nat`, so `n < 0` is never true. `bits_for(9)` calls `bits_for(4)`, then 2, 1, 0, and then 0 again without an end. Without a limit, such a program runs until the memory of the machine ends. Silicon stops with an error at a fixed place.

One elaboration has two budgets:

| Budget        | Limit                                            | Default   | Flag      |
| ------------- | ------------------------------------------------ | --------- | --------- |
| Nesting depth | Calls, instantiations, and constants in progress | 1000      | `--depth` |
| Fuel          | The work of the elaboration, in cost units       | 100000000 | `--fuel`  |

The nesting depth counts some more kinds of work in progress. [The cost spec of the front end](../design/2026-12-22-frontend-cost.md), section C2, gives the full list.

`S015` is the code for both. The function above goes above the nesting depth. A module that instantiates itself with an argument that grows goes above it too. A loop with too many passes uses up the fuel.

The fuel counts work in cost units. Each statement and each node of an expression costs units. A static value costs its size, and each node of the circuit costs units too. The command `cost` prints what a design uses. [`clock.si`](../../tests/source/book/ch04/clock.si) is the larger example of the next section:

```sh
silicon cost tests/source/book/ch04/clock.si --top 'Clock(2, 3)'
```

```text
total 1432
Clock$2$3 605
Divider$2 353
Divider$3 403
```

The first line is the fuel of the whole elaboration. Each other line gives the units of one instantiation, without the units of its children. The parent pays for an `instance` statement and its arguments. The total is above the sum of the lines, because the top selection has a cost of its own.

The default fuel is far above the cost of a usual design. With a small `--fuel`, the same design fails:

```sh
silicon elab tests/source/book/ch04/clock.si --top 'Clock(2, 3)' --fuel 600
```

```text
error[S015]: 12:5: the fuel cannot pay 38 unit(s); 18 remain; raise --fuel
```

The message tells you what the next step costs and what remains. The position is the statement that the fuel cannot pay.

The cost of a construct is a part of the definition of the language. It does not depend on the machine, the time, or the compiler. A design that is in its budgets today is in its budgets on each machine, and both front ends report an `S015` at the same place. When a correct design needs more, raise the flag. When `cost` shows a number that you do not expect, look for a loop or a recursion that does more than you want.

## A larger example

[`clock.si`](../../tests/source/book/ch04/clock.si) builds a clock from three dividers. The divider of this file also shows its count:

```si ch04/clock.si#divider
comptime fn bits_for(n: Nat) -> Nat {
    return if (n < 2) { 1 } else { 1 + bits_for(n / 2) };
}

module Divider(comptime N: Nat) {
    input enable: Bool;
    output value: UInt[bits_for(N - 1)];
    output tick: Bool;
    static_assert(N >= 2, "a divider counts at least two cycles");
    reg count: UInt[bits_for(N - 1)] = 0;
    let last = count == N - 1;
    count := if (enable) {
        if (last) { 0 } else { count +% 1 }
    } else { count };
    value := count;
    tick := enable && last;
}
```

```si ch04/clock.si#clock
module Clock(comptime Rate: Nat, comptime Base: Nat) {
    output seconds: UInt[bits_for(Base - 1)];
    output minutes: UInt[bits_for(Base - 1)];
    output overflow: Bool;
    instance prescale = Divider(Rate);
    instance second = Divider(Base);
    instance minute = Divider(Base);
    prescale.enable := true;
    second.enable := prescale.tick;
    minute.enable := second.tick;
    seconds := second.value;
    minutes := minute.value;
    overflow := minute.tick;
}
```

Read the design in four steps:

1. **The parameters.** `Rate` is the number of clock cycles in one second. `Base` is the number of seconds in a minute. A real clock has a large `Rate` and a `Base` of 60. The test uses small values, and the source is the same.
2. **The widths.** The outputs of `Clock` have the type of the output `value` of a divider. Both come from `bits_for(Base - 1)`, so they agree for each `Base`.
3. **The chain.** `prescale` runs in each cycle, because its `enable` is the static value `true`. Its pulse enables `second`, and the pulse of `second` enables `minute`.
4. **The limit.** A divider by 1 divides nothing, so the `static_assert` rejects it. The check is in the child, where the limit comes from. `Clock(2, 1)` thus fails in `Divider`.

The source vectors use `Clock(2, 3)`: two cycles in a second, and three seconds in a minute:

```si ch04/clock.si#steps
// STEP in=(clock$0rst true) out=(minutes 0 overflow false seconds 0)
// STEP in=(clock$0rst false) out=(minutes 0 overflow false seconds 0)
// STEP in=(clock$0rst false) out=(minutes 0 overflow false seconds 0)
// STEP in=(clock$0rst false) out=(minutes 0 overflow false seconds 1)
// STEP in=(clock$0rst false) out=(minutes 0 overflow false seconds 1)
// STEP in=(clock$0rst false) out=(minutes 0 overflow false seconds 2)
// STEP in=(clock$0rst false) out=(minutes 0 overflow false seconds 2)
// STEP in=(clock$0rst false) out=(minutes 1 overflow false seconds 0)
// STEP in=(clock$0rst false) out=(minutes 1 overflow false seconds 0)
// STEP in=(clock$0rst false) out=(minutes 1 overflow false seconds 1)
// STEP in=(clock$0rst false) out=(minutes 1 overflow false seconds 1)
// STEP in=(clock$0rst false) out=(minutes 1 overflow false seconds 2)
// STEP in=(clock$0rst false) out=(minutes 1 overflow false seconds 2)
// STEP in=(clock$0rst false) out=(minutes 2 overflow false seconds 0)
// STEP in=(clock$0rst false) out=(minutes 2 overflow false seconds 0)
// STEP in=(clock$0rst false) out=(minutes 2 overflow false seconds 1)
// STEP in=(clock$0rst false) out=(minutes 2 overflow false seconds 1)
// STEP in=(clock$0rst false) out=(minutes 2 overflow false seconds 2)
// STEP in=(clock$0rst false) out=(minutes 2 overflow true seconds 2)
```

`seconds` changes each second cycle. After three seconds, it goes back to 0, and `minutes` goes up. The last line shows `overflow` in the last cycle of the last minute.

`Clock(2, 3)` has three instances and two instantiations of `Divider`, because `second` and `minute` have equal arguments. With `Clock(3, 3)`, the three instances share one module:

```sh
silicon names tests/source/book/ch04/clock.si --top 'Clock(2, 3)'
silicon names tests/source/book/ch04/clock.si --top 'Clock(3, 3)'
```

```text
(module Clock$2$3 root Clock ((int 2) (int 3)) root 23 1)
(module Divider$2 root Divider ((int 2)) root 8 1)
(module Divider$3 root Divider ((int 3)) root 8 1)
(module Clock$3$3 root Clock ((int 3) (int 3)) root 23 1)
(module Divider$3 root Divider ((int 3)) root 8 1)
```

Compare the design with its SystemVerilog form. A SystemVerilog tool also makes one module for each set of parameter values, but each tool selects its own names for them. Silicon defines the name in the language, so each tool after the compiler sees the same names. The connections of a child are usual `:=` statements, and no input can stay open.

## The errors of this chapter

| Code   | Rule                                                          | Example            |
| ------ | ------------------------------------------------------------- | ------------------ |
| `S005` | A module argument does not name a port, a register, or a wire | `argument_hw.si`   |
| `S010` | A parent selects only a port of a child                       | `child_private.si` |
| `S015` | Elaboration stays in its fuel and in its nesting depth        | `bits_depth.si`    |
| `S017` | An output of a child is not a `:=` target                     | `child_output.si`  |
| `S018` | Each input of a child has exactly one binding                 | `child_input.si`   |
| `S019` | An instantiation does not depend on itself                    | `chain_self.si`    |

Chapter 5 gives a port more than one value: tuples, arrays, and structs. It also makes a type an argument of a module.
