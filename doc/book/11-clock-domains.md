# Clock domains

Each clocked module of the earlier chapters has one clock, and the source never names it. A chip has more than one clock, and the place where two clocks meet is a classic source of defects. This chapter gives a module more than one clock domain, and it shows how the language keeps the domains apart.

The chapter first declares two domains in one module and steps them with events. Then it gives the reset of a domain, the domain map of a child, and a helper that takes a domain. The second half is about a value that goes from one domain to another. The tag check rejects it, a section explains why, and an extern with a crossing input permits it. The last section states what the language guarantees about a crossing, and what it does not.

The examples are in [`tests/source/book/ch11/`](../../tests/source/book/ch11). The link above an example names its file.

## The domains of a module

A **clock domain** is the set of registers and memories that one clock drives. In the source, a domain is a name of the `domains` clause of a module. Each domain gives the module two inputs: a clock and a reset. The reset is synchronous and active high, as chapter 1 said.

| Clause                | Domains of the module             |
| --------------------- | --------------------------------- |
| No clause             | One domain with the name `clock`  |
| `domains()`           | None. The module is combinational |
| `domains(sys)`        | One domain with the name `sys`    |
| `domains(fast, slow)` | Two domains                       |

A module with exactly one domain has a **default domain**. Each port, register, and memory of the module is in it, and the source names no domain. This is the reason that no earlier chapter wrote a clock.

## Two domains

[`two.si`](../../tests/source/book/ch11/two.si) has two counters, each with its own clock:

```si ch11/two.si#pair
module Pair() domains(fast, slow) {
    input step: UInt[4] in fast;
    output fast_count: UInt[4] in fast;
    output slow_count: UInt[4] in slow;
    reg a: UInt[4] in fast = 0;
    reg b: UInt[4] in slow = 0;
    a := a +% step;
    b := b +% 1;
    fast_count := a;
    slow_count := b;
}
```

A module with two domains has no default domain. Each declaration thus names its domain with `in`, after the type. `in fast` on a register gives the register the clock and the reset of `fast`. `in fast` on a port is a statement about the port. An input with it changes only with the clock `fast`: the parent must drive it from that domain. An output with it has a value of that domain, and the tag check of a later section verifies this.

```sh
silicon elab tests/source/book/ch11/two.si --top 'Pair()'
```

```text
(design Pair
  (module Pair
    (input fast$0clk clock)
    (input fast$0rst (bits 1))
    (input slow$0clk clock)
    (input slow$0rst (bits 1))
    (input step (bits 4))
    (output fast_count (bits 4))
    (output slow_count (bits 4))
    (reg a (bits 4) fast$0clk (reset sync fast$0rst (const 4 0)))
    (reg b (bits 4) slow$0clk (reset sync slow$0rst (const 4 0)))
    (next a (add a step))
    (next b (add b (const 4 1)))
    (assign fast_count a)
    (assign slow_count b)))
```

The domain ports come first, in the order of the clause: the clock and the reset of `fast`, then those of `slow`. Each register names the clock and the reset of its domain. The domain of a port is not in the core IR. The core IR has no domain check, so each check of this chapter is a check of the source.

These declarations take `in`:

- An `input` and an `output`. The annotation comes before an `as` key.
- A `reg`. The annotation comes before the `=` of the reset value.
- A `mem`. The annotation comes after the `]` of its type.
- A `wire`. In a module without a default domain, a wire without an annotation takes its domain from its value.

A `let` takes no annotation. It is a name for a value, and the value has the domain of the parts that it reads.

[`undeclared.si`](../../tests/source/book/ch11/undeclared.si) leaves the annotation of a register out:

```si ch11/undeclared.si
// Chapter 11: a module with two domains has no default domain, so each declaration names its domain.
// TOP Pair()
module Pair() domains(fast, slow) {
    input step: UInt[4] in fast;
    output fast_count: UInt[4] in fast;
    // expected-error S024 @+2
    // expected-message: the module `Pair` has 2 domains and no default, so the register `a` needs a domain; add `in d` with a domain `d` of the `domains` clause
    reg a: UInt[4] = 0;
    a := a +% step;
    fast_count := a;
}
```

`S024` is the code of the domain rule. Each error of this chapter has this code. The compiler does not guess a domain from the value of the register. The annotation is the statement of the author, and the check compares it with the value.

## Events: one clock at a time

In the earlier chapters, a line of `run` was one cycle of the one clock. With two clocks, a line is one **event**: a set of clocks that have an edge at the same time. The field `ev=(...)` after the inputs names these clocks. The source vectors of [`two.si`](../../tests/source/book/ch11/two.si) use each form:

```si ch11/two.si#steps
// STEP in=(fast$0rst true slow$0rst true step 0) out=(fast_count 0 slow_count 0)
// STEP in=(fast$0rst false slow$0rst false step 3) out=(fast_count 0 slow_count 0)
// STEP in=(fast$0rst false slow$0rst false step 3) ev=(fast$0clk) out=(fast_count 3 slow_count 1)
// STEP in=(fast$0rst false slow$0rst false step 3) ev=(fast$0clk) out=(fast_count 6 slow_count 1)
// STEP in=(fast$0rst false slow$0rst false step 3) ev=(slow$0clk) out=(fast_count 9 slow_count 1)
// STEP in=(fast$0rst false slow$0rst false step 3) ev=() out=(fast_count 9 slow_count 2)
// STEP in=(fast$0rst false slow$0rst false step 3) out=(fast_count 9 slow_count 2)
```

An input line lists the reset of each domain, in the order of the clause, and then the inputs. The event has three forms:

- **No field.** Each clock has an edge. The first two lines have this form, so both counters reset and then count one time.
- **`ev=(fast$0clk)`.** Only the clock `fast` has an edge. The lines 3 and 4 have this form. After them, `fast_count` is 9, and `slow_count` is still 1.
- **`ev=()`.** No clock has an edge. The line 6 changes no register.

An output line still shows the outputs before the edges of its line. The line 5 gives `slow` an edge, and the line 6 shows the result, 2.

`run` has no time and no frequency. The names `fast` and `slow` are only names: the sequence of events decides which clock is faster. The meaning of a design with two domains covers each sequence of events, and the vectors try one of them.

## `reset(d)`: the reset of a domain

A module sometimes needs its reset as a value, for example to hold an output low while the reset is active. `reset(d)` gives the reset input of the domain `d` as a `Bool`. [`reset.si`](../../tests/source/book/ch11/reset.si) makes a ready flag for each domain:

```si ch11/reset.si#ready
module Ready() domains(fast, slow) {
    output fast_ready: Bool in fast;
    output slow_ready: Bool in slow;
    fast_ready := !reset(fast);
    slow_ready := !reset(slow);
}
```

```si ch11/reset.si#steps
// STEP in=(fast$0rst true slow$0rst true) out=(fast_ready false slow_ready false)
// STEP in=(fast$0rst false slow$0rst true) out=(fast_ready true slow_ready false)
// STEP in=(fast$0rst false slow$0rst false) out=(fast_ready true slow_ready true)
```

The second step ends the reset of `fast` only, and only `fast_ready` becomes true. Each output follows its reset in the same line, because no register is between the two.

The value `reset(d)` is in the domain `d`, as an input with `in d` is. In a module with one domain, `reset()` without an argument gives the reset of the default domain. In a module with two domains, `reset()` is an error, because no default domain exists.

A module without a `domains` clause has the name of its domain too. The name is `clock`, and the module can write it. [`implicit.si`](../../tests/source/book/ch11/implicit.si) has no clause, and it names `clock` in an annotation and in `reset`:

```si ch11/implicit.si#count
module Count() {
    output value: UInt[4] in clock;
    output ready: Bool;
    reg count: UInt[4] in clock = 0;
    count := count +% 1;
    value := count;
    ready := !reset(clock);
}
```

```si ch11/implicit.si#steps
// STEP in=(clock$0rst true) out=(ready false value 0)
// STEP in=(clock$0rst false) out=(ready true value 0)
// STEP in=(clock$0rst false) out=(ready true value 1)
```

The annotations change nothing here, because `clock` is the default domain. The name is a name of the module body. Thus a parameter, a port, or a local of the module body with the name `clock` is a second declaration (`S002`) in a module without a clause. A local of a nested block shadows the name. A helper `fn` does not see the name. It takes the domain as a parameter, as a later section shows.

## Domain maps: the domains of a child

A child has its own `domains` clause. The parent decides which of its domains each domain of the child gets. [`map.si`](../../tests/source/book/ch11/map.si) uses a counter with the one domain `clock` two times:

```si ch11/map.si#counter
module Counter() {
    input step: UInt[4];
    output value: UInt[4];
    reg count: UInt[4] = 0;
    count := count +% step;
    value := count;
}
```

```si ch11/map.si#pair
module Pair() domains(fast, slow) {
    input step: UInt[4] in fast;
    output fast_count: UInt[4] in fast;
    output slow_count: UInt[4] in slow;
    instance a = Counter() with { clock = fast };
    instance b = Counter() with { clock = slow };
    a.step := step;
    b.step := 1;
    fast_count := a.value;
    slow_count := b.value;
}
```

The clause `with { clock = fast }` is a **domain map**. The left side of an entry is a domain of the child, and the right side is a domain of the parent. `Counter` has no clause, so its one domain has the name `clock`.

```sh
silicon elab tests/source/book/ch11/map.si --top 'Pair()' | grep -E '\(module|\(inst'
```

```text
  (module Counter
  (module Pair
    (inst a Counter (clock$0clk fast$0clk) (clock$0rst fast$0rst) (step step))
    (inst b Counter (clock$0clk slow$0clk) (clock$0rst slow$0rst) (step (const 4 1)))
```

The map becomes the clock and the reset connections of the instance. The design has one module `Counter` for the two instances. A map is not an argument: it does not change the child, so it makes no new instantiation and no new emitted name. `Counter` is written for one clock, and it never learns which clock of the chip that is.

```si ch11/map.si#steps
// STEP in=(fast$0rst true slow$0rst true step 0) out=(fast_count 0 slow_count 0)
// STEP in=(fast$0rst false slow$0rst false step 3) ev=(fast$0clk) out=(fast_count 0 slow_count 0)
// STEP in=(fast$0rst false slow$0rst false step 3) ev=(slow$0clk) out=(fast_count 3 slow_count 0)
// STEP in=(fast$0rst false slow$0rst false step 3) out=(fast_count 3 slow_count 1)
```

The parent sees the ports of the child through the map. The input `a.step` is in the domain `fast` of the parent, because `Counter` declares it in `clock`, and the map gives `clock` the domain `fast`. The constant 1 at `b.step` has no domain, so it fits each input.

A child needs a map in these cases:

| Child               | Parent with one domain                           | Parent with two or more domains                  |
| ------------------- | ------------------------------------------------ | ------------------------------------------------ |
| No domain           | No map                                           | No map                                           |
| One domain          | No map: the child takes the domain of the parent | A map with one entry                             |
| Two or more domains | A map with an entry for each domain of the child | A map with an entry for each domain of the child |

The instances of chapter 4 are in the cell of a child with one domain and a parent with one domain. [`map_missing.si`](../../tests/source/book/ch11/map_missing.si) has a child with one domain and a parent with two domains, without the map:

```si ch11/map_missing.si
// Chapter 11: a parent with two domains has no default domain, so the child needs a domain map.
// TOP Pair()
module Counter() {
    input step: UInt[4];
    output value: UInt[4];
    reg count: UInt[4] = 0;
    count := count +% step;
    value := count;
}
module Pair() domains(fast, slow) {
    input step: UInt[4] in fast;
    output fast_count: UInt[4] in fast;
    // expected-error S024 @+2
    // expected-message: the domain `clock` of `Counter` gets no domain of this module; add `clock = d` to `with { ... }`, with a domain `d` of this module
    instance a = Counter();
    a.step := step;
    fast_count := a.value;
}
```

## A domain is a value

The names `fast` and `slow` are values of elaboration, as a handle of chapter 8 is. Their type is `Domain`. A `let` can hold a domain, and a helper can take one as a parameter. [`domain_value.si`](../../tests/source/book/ch11/domain_value.si) has a helper that declares a counter in the domain of its caller:

```si ch11/domain_value.si#counter
fn counter(d: Domain, step: UInt[4]) -> UInt[4] {
    reg count: UInt[4] in d = 0;
    count := count +% step;
    return count;
}
```

```si ch11/domain_value.si#pair
module Pair() domains(fast, slow) {
    input step: UInt[4] in fast;
    output fast_count: UInt[4] in fast;
    output slow_count: UInt[4] in slow;
    fast_count := counter(fast, step);
    slow_count := counter(slow, 1);
}
```

```sh
silicon elab tests/source/book/ch11/domain_value.si --top 'Pair()' | grep reg
```

```text
    (reg counter$0c$count (bits 4) fast$0clk (reset sync fast$0rst (const 4 0)))
    (reg counter$1c$count (bits 4) slow$0clk (reset sync slow$0rst (const 4 0)))
```

```si ch11/domain_value.si#steps
// STEP in=(fast$0rst true slow$0rst true step 0) out=(fast_count 0 slow_count 0)
// STEP in=(fast$0rst false slow$0rst false step 3) out=(fast_count 0 slow_count 0)
// STEP in=(fast$0rst false slow$0rst false step 3) ev=(slow$0clk) out=(fast_count 3 slow_count 1)
// STEP in=(fast$0rst false slow$0rst false step 3) out=(fast_count 3 slow_count 2)
```

A domain has the limits of a handle. It is not a static value, so it is not a module argument: a child gets its domains only through a domain map. It is not hardware data, so no port and no register holds one. It also goes into no container: no array, no list, no tuple, and no struct has a part of the type `Domain`.

## The tag check

The domains exist for one rule: a value of one domain does not go into logic of another domain. [`crossing.si`](../../tests/source/book/ch11/crossing.si) breaks it in the most direct way:

```si ch11/crossing.si
// Chapter 11: a register of the domain `slow` does not take a value of the domain `fast`.
// TOP Pair()
module Pair() domains(fast, slow) {
    input step: UInt[4] in fast;
    output slow_count: UInt[4] in slow;
    reg a: UInt[4] in fast = 0;
    reg b: UInt[4] in slow = 0;
    a := a +% step;
    // expected-error S024 @+2
    // expected-message: the register `b` is in the domain `slow`, but its value is in the domain `fast`; compute the value in `slow`, or cross through an extern input with a `crossing` entry
    b := a;
    slow_count := b;
}
```

In SystemVerilog, this module compiles, and it simulates without a warning. The defect shows on the chip, and not in each run.

### Why the language rejects a crossing

The register `b` takes its input at an edge of the clock `slow`. A real register needs a stable input for a short time around that edge. The value of `a` changes after each edge of the clock `fast`, and the language knows no relation between the two clocks. Thus `a` can change at the moment when `b` takes it. Two things then go wrong in the real circuit:

- A bit of `b` can stay between 0 and 1 for some time. The register is metastable, and the logic after it can read the bit as 0 in one place and as 1 in another.
- Each bit of `b` settles on its own. When `a` goes from 7 to 8, four bits change. `b` can take some old bits and some new bits, and then it holds a number that `a` never had.

The meaning of a Silicon design has neither effect. Chapter 0 said that each value has two states, and the step of a design is a function with one result. The command `run` would give `b` the value of `a` at each edge of `slow`, without a fault. A simulation thus cannot find the defect, and a rule of the language must. The language does not give a meaning to a circuit that it cannot describe. It rejects the source.

### What the check does

The check gives each hardware value a **domain tag**: the set of domains that the value reads through combinational logic. The walk stops at a register, because a register starts a new value in its own domain.

| Value                              | Tag                                                         |
| ---------------------------------- | ----------------------------------------------------------- |
| An input with `in d`               | `d`                                                         |
| A register with `in d`             | `d`                                                         |
| `reset(d)`                         | `d`                                                         |
| An output of a child with a domain | The domain of the parent that the map gives for that output |
| A constant                         | Empty                                                       |
| An operation                       | The tags of its operands together                           |

Two rules use the tag:

- **A target takes a value of its own domain.** A target is a register, an output, a wire with an annotation, or a port of a memory. An input of a child with a domain is a target too. A value with an empty tag fits each target. `crossing.si` breaks this rule.
- **An operation does not mix two domains.** [`mixed.si`](../../tests/source/book/ch11/mixed.si) breaks this one.

```si ch11/mixed.si
// Chapter 11: an operator does not join values of two domains.
// TOP Pair()
module Pair() domains(fast, slow) {
    input step: UInt[4] in fast;
    output total: UInt[4] in slow;
    reg a: UInt[4] in fast = 0;
    reg b: UInt[4] in slow = 0;
    a := a +% step;
    b := b +% 1;
    // expected-error S024 @+2
    // expected-message: this operation mixes the domain `fast` and the domain `slow`; compute it in one domain, or cross through an extern input with a `crossing` entry
    total := a +% b;
}
```

The sum has no domain in which it is stable, so no annotation of `total` can make the module valid.

A combinational child, a module with `domains()`, has no domain, so its inputs are no targets. The check looks at each output of such a child in the place of its inputs. The inputs that the output depends on must have values of one domain, and the output then has the tag of these values. If they have two domains, the `instance` statement of the child is the error `S024`.

The check runs on each module with two or more domains. A module with one domain needs no check, because each of its values is in that domain or in none.

## A crossing at an extern

Real designs pass values between domains, with a circuit that is made for it: a synchronizer. The usual form is two registers in a row in the domain that receives. The first register can be metastable, and the second register gives it one clock period to settle. Such a circuit works by a physical argument and not by the rules of two-state logic. The language thus does not let you build it from `reg` statements. It asks you to bring it as an `extern module`, and to mark the input where the value crosses.

[`flag.si`](../../tests/source/book/ch11/flag.si) sends one flag from the domain `fast` to the domain `slow`:

```si ch11/flag.si
// Chapter 11: a flag crosses from the domain `fast` to the domain `slow` through a synchronizer, an `extern module`.
// TOP Flag()
// DEPS flag.deps
extern module Sync() domains(sender, receiver) = "vendor::sync2" {
    input d: Bool in receiver;
    output q: Bool in receiver;
}
module Flag() domains(fast, slow) {
    input set: Bool in fast;
    output seen: Bool in slow;
    reg level: Bool in fast = false;
    reg held: Bool in slow = false;
    instance bridge = Sync() with { sender = fast, receiver = slow };
    level := level || set;
    bridge.d := level;
    held := bridge.q;
    seen := held;
}
```

The extern has two domains. Both of its ports are in the domain `receiver`: the input `d` too, because the clock of `receiver` takes it. The map of the instance gives `sender` the domain `fast` and `receiver` the domain `slow`. By the rules above, `bridge.d` is thus an input in the domain `slow`, and the register `level` of the domain `fast` cannot drive it.

The dependency map permits it. [`flag.deps`](../../tests/source/book/ch11/flag.deps) holds the entry of the extern:

```si ch11/flag.deps
(deps
  (root (aliases))
  (extern "vendor::sync2" sync2
    (domain sender (clock CLK_IN) (reset))
    (domain receiver (clock CLK_OUT) (reset RST_OUT))
    (deps (q ()))
    (crossing d sender receiver)))
```

The entry has the fields of chapter 10, with two changes:

- An extern with two or more domains has one `domain` field for each domain, in the order of its clause. Each field gives the clock port and the reset port of that domain. Here `sender` has no reset port.
- The field `(crossing d sender receiver)` makes `d` a **crossing input**. It tells the compiler that the input `d` takes a value of the domain `sender`, and that the part moves it to the domain `receiver`.

With that field, the target `bridge.d` has the domain that the map gives `sender`, which is `fast`. The check still runs: a value of the domain `slow` at `bridge.d` is now the error. The compiler also enforces a rule on the entry: a crossing input stands in the `deps` list of no output. No combinational path then leads from it to an output, and the value can only go into state of the extern. An output without a `deps` list depends on each input, so each output of such an extern needs its list, as `(q ())` here. An entry that breaks the rule is the error `S024` at the `instance` statement.

```sh
silicon elab tests/source/book/ch11/flag.si --top 'Flag()' --deps tests/source/book/ch11/flag.deps
```

```text
(design Flag
  (module Flag
    (input fast$0clk clock)
    (input fast$0rst (bits 1))
    (input slow$0clk clock)
    (input slow$0rst (bits 1))
    (input set (bits 1))
    (output seen (bits 1))
    (reg held (bits 1) slow$0clk (reset sync slow$0rst (const 1 0)))
    (reg level (bits 1) fast$0clk (reset sync fast$0rst (const 1 0)))
    (inst bridge sync2 (CLK_IN fast$0clk) (CLK_OUT slow$0clk) (RST_OUT slow$0rst) (d level))
    (next held bridge.q)
    (next level (or level set))
    (assign seen held))
  (extern sync2
    (input CLK_IN clock)
    (input CLK_OUT clock)
    (input RST_OUT (bits 1))
    (input d (bits 1))
    (output q (bits 1))
    (deps q ())))
```

The instance connects each clock port of the part to the clock that the domain map gives it. The connection `(d level)` is the crossing: the one place of this design where a value of `fast` goes to a port of `slow`.

Each domain of an extern has a clock port. The real module `sync2` thus has the port `CLK_IN`, also if a synchronizer of two registers does not use it.

The design builds as each design with an extern does:

```sh
mkdir -p out
silicon build tests/source/book/ch11/flag.si --top 'Flag()' --deps tests/source/book/ch11/flag.deps --out out/flag
```

```text
validated
```

The example has no `STEP` line, because `run` does not simulate an extern, as chapter 10 said.

### The map qualifies the crossing

The `crossing` field is the permission for this input, and it is in the map, not in the source. [`flag_unqualified.si`](../../tests/source/book/ch11/flag_unqualified.si) is the same design with the map [`flag_unqualified.deps`](../../tests/source/book/ch11/flag_unqualified.deps), which has no such field:

```si ch11/flag_unqualified.deps
(deps
  (root (aliases))
  (extern "vendor::sync2" sync2
    (domain sender (clock CLK_IN) (reset))
    (domain receiver (clock CLK_OUT) (reset RST_OUT))
    (deps (q ()))))
```

```si ch11/flag_unqualified.si
// Chapter 11: without a `crossing` field in the map, the input `d` takes only a value of the domain `slow`.
// TOP Flag()
// DEPS flag_unqualified.deps
extern module Sync() domains(sender, receiver) = "vendor::sync2" {
    input d: Bool in receiver;
    output q: Bool in receiver;
}
module Flag() domains(fast, slow) {
    input set: Bool in fast;
    output seen: Bool in slow;
    reg level: Bool in fast = false;
    reg held: Bool in slow = false;
    instance bridge = Sync() with { sender = fast, receiver = slow };
    level := level || set;
    // expected-error S024 @+2
    // expected-message: the input `d` of `bridge` is in the domain `slow`, but its value is in the domain `fast`; compute the value in `slow`, or cross through an extern input with a `crossing` entry
    bridge.d := level;
    held := bridge.q;
    seen := held;
}
```

The declaration of `d` and the map must agree. The source says that the clock of `receiver` takes `d`, and only the `crossing` field lets a value of another domain reach such an input. The person who writes the entry states that the part synchronizes that input.

The field is not the only way for a value to cross inside an extern. Take an extern that declares `d` with `in sender` and `q` with `in receiver`. The compiler accepts it without a `crossing` field, if its `deps` entry gives `q` no input of another domain. The value then moves through state of the part, for example through the memory of a queue with two clocks. The compiler does not see that state, and it trusts the part. Each extern with two domains is thus a place where a value can cross. Review each of them, with or without the field.

## What the language guarantees

The intent of the rules is this. In a design that the compiler accepts, a value goes from one domain to another only inside an extern. Outside of an extern, only a connection to a crossing input joins two domains. Be exact about how far you can rely on it. [The trust boundary](../trust.md) gives a status to each part:

| Part                                              | Status                        |
| ------------------------------------------------- | ----------------------------- |
| Domains, annotations, domain maps, and `reset(d)` | Validated                     |
| The tag check                                     | Validated for the first error |
| Crossing inputs of an extern                      | Trusted                       |
| CDC verification and timing                       | Out of scope                  |

**Tests cover the tag check, and no proof does.** No theorem shows that an accepted design has no crossing. [Issue #639](https://github.com/zarubaf/silicon/issues/639) tracks that gap. The tests compare the first error of the two front ends on files with a crossing and with a mix. Both front ends come from one text of the rules, so they can agree on a wrong tag.

**The compiler trusts the inside of the extern.** A value crosses only inside the black box, and the compiler does not see what the box does. No check of the project covers these points:

- The synchronizer of the part, and its mean time between failures.
- The reset of the part, and how the resets of the two domains relate.
- A path through state of the part from one domain to another, also without a `crossing` field.
- The `deps` field of the entry, as for each extern.

**The check reads domains, not circuits.** At a crossing input, the check asks only for a value of the right domain. It does not ask if the value comes from a register without logic after it. It does not ask if a value of more than one bit changes one bit at a time. These are tasks of CDC verification, which Silicon leaves to the dedicated tools. Run such a tool on the SystemVerilog of a design with more than one domain.

**The core IR has no domains.** The file with the extension `.sil` holds the clocks of each register, and no annotation. A tool that reads only the core IR cannot repeat the tag check.

The guarantee is thus narrow. The intent of the tag check is to reject each crossing in Silicon logic, which is the usual defect of a design with two clocks. Tests support that intent, and no proof does, as issue #639 records. Each crossing that the check permits is at an instance of an extern, and the map lists each extern.

## Departures from the proposal

Note: the v0.1 language proposal has the domains, the annotations, the domain maps, and `reset(d)` of this chapter. [The front-end spec](../design/2026-10-09-frontend.md), section 1, lists what the compiler leaves out:

- The CDC library of the standard library. The compiler has only the crossing input of an extern, so you bring your own synchronizer.
- A model of an extern for the simulation. A design with a crossing thus does not run in `run`.
- Asynchronous reset, and a domain from a generated or a gated clock. The proposal moves both to a later version too.

## The errors of this chapter

Each error of this chapter has the code `S024`, the domain rule. The table gives the cases:

| Case                                                                               | Example               |
| ---------------------------------------------------------------------------------- | --------------------- |
| A declaration in a module with two domains names its domain                        | `undeclared.si`       |
| A child with a domain gets a domain of the parent                                  | `map_missing.si`      |
| A target takes a value of its own domain                                           | `crossing.si`         |
| An operation does not mix two domains                                              | `mixed.si`            |
| An input of a child takes a value of another domain only if it is a crossing input | `flag_unqualified.si` |

Chapter 12 attaches a contract to a module and lets the Lean kernel check a proof about it.
