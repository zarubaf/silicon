# Port families and builtins

Chapter 8 ended with a limit. A helper can declare a port, but the port keeps the name that the helper gives it. A second call thus declares the same port again. A port name is a part of the interface, so the compiler does not make one up. This chapter lets the program compute the name.

The chapter first gives a port a name from a string, with an `as` key. Then it builds one bus in three steps: a port family in a module, a helper with a `PortKey`, and the public names of the result. A section shows why a family is not an array, and the next section tells you when to use each of the two. The last sections give two builtins, `@TypeOf` and `@field`, and one generic helper that uses both on the bus.

The examples are in [`tests/source/book/ch09/`](../../tests/source/book/ch09). The link above an example names its file.

## A name from the program

[`keyed.si`](../../tests/source/book/ch09/keyed.si) repairs the last error of chapter 8. The helper `sample` takes the name of its port as a parameter:

```si ch09/keyed.si#sum
fn sample(comptime Name: String) -> UInt[8] {
    input x: UInt[8] as Name;
    return x;
}
module Sum() domains() {
    output total: UInt[8];
    total := sample("left") +% sample("right");
}
```

The clause `as Name` comes after the type. It is an **`as` key**: a static value that gives the port its **public name**. The port now has two names:

- `x` is the binder. It is the name of the port in the body that declares it, and only there.
- The value of `Name` is the public name. The parent, the core IR, and the source vectors use it.

```sh
silicon elab tests/source/book/ch09/keyed.si --top 'Sum()'
```

```text
(design Sum
  (module Sum
    (input left (bits 8))
    (input right (bits 8))
    (output total (bits 8))
    (let sample$0c$0ret (bits 8) left)
    (let sample$1c$0ret (bits 8) right)
    (assign total (add sample$0c$0ret sample$1c$0ret))))
```

The module has the inputs `left` and `right`, and no port `x`. The source vectors name the ports in the same way:

```si ch09/keyed.si#steps
// STEP in=(left 3 right 4) out=(total 7)
// STEP in=(left 250 right 10) out=(total 4)
```

A port without a key has its binder as its public name. Each port of the earlier chapters is such a port. A key also works in a module body, for example `input x: UInt[8] as "left";`. It is most useful where one declaration runs more than one time: in a helper and in a loop.

A public name becomes a name of the interface, so it must be a name that the source can write. [`keyed_name.si`](../../tests/source/book/ch09/keyed_name.si) passes a name with a `-`:

```si ch09/keyed_name.si
// Chapter 9: a public name is an identifier of Silicon. A name with a `-` breaks the name rule.
// TOP Sum()
fn sample(comptime Name: String) -> UInt[8] {
    // expected-error S022 @+2
    // expected-message: `lane-0` is not a valid port name; use an ASCII letter or `_`, then letters, digits, or `_`
    input x: UInt[8] as Name;
    return x;
}
module Sum() domains() {
    output total: UInt[8];
    total := sample("lane-0") +% sample("lane-1");
}
```

`S022` is the code of the name rule. A public name is an identifier, and it is not a keyword of Silicon. The error is at the key in the helper, because the declaration makes the name.

Two calls with one name still collide. `sample("left") +% sample("left")` is the error `S019` of chapter 8, because one module cannot have two ports `left`.

## A bus, step by step

The goal is a bus that merges lanes. Each lane brings a word and a flag `valid`. The bus sends the word of the first valid lane on, and it tells each lane if the bus took its word.

### Step 1: a port family

The number of lanes is a parameter, so the module needs one set of ports for each lane. A string key can make the names `valid0`, `valid1`, and so on. The number is then only a part of a text, and a parent cannot select the port of the lane `k` with that number. A **port family** keeps the number as a key. [`merge.si`](../../tests/source/book/ch09/merge.si) declares three families in a loop:

```si ch09/merge.si#merge
module Merge(comptime N: Nat) domains() {
    output any: Bool;
    output merged: UInt[8];
    let mut free = true;
    let mut chosen: UInt[8] = 0;
    comptime for k in 0..N {
        input valid[k]: Bool;
        input word[k]: UInt[8];
        output taken[k]: Bool;
        let wins = valid[k] && free;
        taken[k] := wins;
        chosen = if (wins) { word[k] } else { chosen };
        free = free && !valid[k];
    }
    any := !free;
    merged := chosen;
}
```

`input valid[k]: Bool;` declares one port: the entry with the key `k` of the family `valid`. The key is a static value of the type `Nat`. In the body, `valid[k]` reads an input entry, and `taken[k] := wins;` binds an output entry. Each entry is one whole port with its own declaration.

`free` tells if no earlier lane was valid. The lane `k` wins if it is valid and the bus is still free.

```sh
silicon elab tests/source/book/ch09/merge.si --top 'Merge(3)' | grep -E 'input|output'
```

```text
    (input valid$0f (bits 1))
    (input valid$1f (bits 1))
    (input valid$2f (bits 1))
    (input word$0f (bits 8))
    (input word$1f (bits 8))
    (input word$2f (bits 8))
    (output any (bits 1))
    (output merged (bits 8))
    (output taken$0f (bits 1))
    (output taken$1f (bits 1))
    (output taken$2f (bits 1))
```

The core name of an entry is the name of the family, then the key with the letter `f`: `valid$0f`. No source name holds a `$`, so an entry cannot collide with a port of another name. The inputs come first, in the order of their names and then of their keys, and the outputs follow in the same order. A source vector names an entry as the source does:

```si ch09/merge.si#steps
// STEP in=(valid[0] false valid[1] false valid[2] false word[0] 10 word[1] 20 word[2] 30) out=(any false merged 0 taken[0] false taken[1] false taken[2] false)
// STEP in=(valid[0] false valid[1] true valid[2] true word[0] 10 word[1] 20 word[2] 30) out=(any true merged 20 taken[0] false taken[1] true taken[2] false)
// STEP in=(valid[0] true valid[1] false valid[2] true word[0] 10 word[1] 20 word[2] 30) out=(any true merged 10 taken[0] true taken[1] false taken[2] false)
```

In the second step, the lanes 1 and 2 are valid. The lane 1 comes first, so the bus takes its word, 20.

These rules hold for a family:

- The name of a family is visible in the whole module body. A second loop can thus read the entries that a first loop declared.
- Each entry has its own type. `input lane[0]: Bool;` and `input lane[7]: UInt[8];` are one family.
- The keys need no order and no full range. A family with the keys 0 and 7 has two ports.
- A family has one direction. An input entry and an output entry of one family are the error `S002`.
- A key occurs one time. A second declaration of `valid[0]` is the error `S019`.

### Step 2: a helper with a `PortKey`

The three ports of a lane belong together. A helper can declare them, and then each module with such lanes calls it. A helper that serves only `Merge` can declare `input valid[k]: Bool;`, as the module does. A helper for more than one module must also take the name of the family from its caller. A string key cannot do this, because it names a port without a number.

The prelude has a struct for this case, and an `as` key takes its value:

```text
struct PortKey { name: String, indexed: Bool, index: Nat }
```

- `PortKey(n, false, 0)` is the port with the public name `n`. It is the same key as the string `n`.
- `PortKey(n, true, k)` is the entry `k` of the family `n`.

[`bus.si`](../../tests/source/book/ch09/bus.si) has a helper that declares one lane of one side of a bus:

```si ch09/bus.si#lane
fn lane(comptime Side: String, comptime k: Nat, free: Bool) -> (Bool, UInt[8]) {
    input valid: Bool as PortKey(Side + "_valid", true, k);
    input word: UInt[8] as PortKey(Side + "_word", true, k);
    output taken: Bool as PortKey(Side + "_taken", true, k);
    let wins = valid && free;
    taken := wins;
    return (wins, word);
}
```

The call `lane("fast", 1, free)` declares the entries `fast_valid[1]`, `fast_word[1]`, and `fast_taken[1]`. In the body, the binders `valid`, `word`, and `taken` name the three ports. The helper binds its output, and it returns a tuple: the answer for this lane and its word.

### Step 3: the bus and its public names

The bus has two sides. A lane of the side `fast` comes before each lane of the side `slow`:

```si ch09/bus.si#bus
module Bus(comptime N: Nat) domains() {
    output any: Bool;
    output merged: UInt[8];
    let sides = ["fast", "slow"];
    let mut free = true;
    let mut chosen: UInt[8] = 0;
    comptime for s in 0..2 {
        comptime for k in 0..N {
            let source = lane(sides[s], k, free);
            chosen = if (source.0) { source.1 } else { chosen };
            free = free && !source.0;
        }
    }
    any := !free;
    merged := chosen;
}
```

The body declares two ports. The helper declares the other ports, three for each call, and the strings of `sides` give their names. The core IR shows the public names of `Bus(2)`:

```sh
silicon elab tests/source/book/ch09/bus.si --top 'Bus(2)' | grep -E 'input|output'
```

```text
    (input fast_valid$0f (bits 1))
    (input fast_valid$1f (bits 1))
    (input fast_word$0f (bits 8))
    (input fast_word$1f (bits 8))
    (input slow_valid$0f (bits 1))
    (input slow_valid$1f (bits 1))
    (input slow_word$0f (bits 8))
    (input slow_word$1f (bits 8))
    (output any (bits 1))
    (output fast_taken$0f (bits 1))
    (output fast_taken$1f (bits 1))
    (output merged (bits 8))
    (output slow_taken$0f (bits 1))
    (output slow_taken$1f (bits 1))
```

The module has six families with two entries each, and the two ports of its body. A register of a helper has the call in its name, as chapter 8 showed. A port of a helper has only its public name. The interface thus does not change when a call moves in the source.

```si ch09/bus.si#steps
// STEP in=(fast_valid[0] false fast_valid[1] true fast_word[0] 1 fast_word[1] 2 slow_valid[0] true slow_valid[1] true slow_word[0] 3 slow_word[1] 4) out=(any true fast_taken[0] false fast_taken[1] true merged 2 slow_taken[0] false slow_taken[1] false)
// STEP in=(fast_valid[0] false fast_valid[1] false fast_word[0] 1 fast_word[1] 2 slow_valid[0] false slow_valid[1] true slow_word[0] 3 slow_word[1] 4) out=(any true fast_taken[0] false fast_taken[1] false merged 4 slow_taken[0] false slow_taken[1] true)
```

In the first step, a fast lane and both slow lanes are valid, and the fast lane wins. In the second step, only the slow lane 1 is valid.

An entry from a `PortKey` joins the family of that name. The entry `PortKey("fast_valid", true, 0)` and a declaration `input fast_valid[0]: Bool;` in one module are thus one key two times, which is the error `S019`.

The body of `Bus` cannot write `fast_valid[0]`. The name of a family is in scope only in a body that holds an indexed declaration with that name. Here, no such declaration exists: the helper made the entries from a string. The helper returns what the module needs. A parent has no such limit, as a later section shows.

## A family is not an array

A family looks like an array of ports, but it is a set of separate ports with one name. Two errors show the difference.

**A signal does not select an entry.** [`family_index.si`](../../tests/source/book/ch09/family_index.si) uses an input as the key:

```si ch09/family_index.si
// Chapter 9: a family is not an array. A signal does not select an entry.
// TOP Pick()
module Pick() domains() {
    input which: UInt[2];
    output merged: UInt[8];
    comptime for k in 0..4 {
        input word[k]: UInt[8];
    }
    // expected-error S005 @+2
    // expected-message: `which` is a port; write a static value at a static position, for example a literal, a `const`, or a `comptime` parameter
    merged := word[which];
}
```

`S005` is the code of the context rule of chapter 3. A key is a static position, as a width is. An index of an array is a static position too, as chapter 5 showed. The key only names one port, and a name is a matter of elaboration. For a selection by a signal, build the multiplexer in a loop over the keys. The function `select` of chapter 5 shows such a loop for an array. [The package `base`](10-packages.md#the-package-base) has it as a library function.

**A key exists only after its declaration.** [`family_key.si`](../../tests/source/book/ch09/family_key.si) reads one entry too many:

```si ch09/family_key.si
// Chapter 9: a selection names a key that the body declared before it.
// TOP Last(4)
module Last(comptime N: Nat) domains() {
    output merged: UInt[8];
    comptime for k in 0..N {
        input word[k]: UInt[8];
    }
    // expected-error S013 @+2
    // expected-message: the port family `word` has no key 4 here; declare `word[4]` before this use
    merged := word[N];
}
```

`S013` is the code of the range rule. A family has no length, so the check is not a compare with a length. The selection needs a declaration of that key, and elaboration must reach the declaration first.

A family is also not a value. `len(word)`, a `let` with the bare name `word`, and a family as an argument are the error `S010`. The message tells you to select one port.

[The next section](#an-array-port-or-a-port-family) compares the two forms of a group of ports.

## An array port or a port family

A port of an array type and a port family both give the body a name with an index, `word[k]`. The index is static in both forms. [`group.si`](../../tests/source/book/ch09/group.si) has one function and two modules that call it. The function adds the `N` words of an array:

```si ch09/group.si#total
fn total(comptime N: Nat, words: [UInt[8]; N]) -> UInt[8] {
    let mut sum = UInt[8](0);
    comptime for k in 0..N {
        sum = sum +% words[k];
    }
    return sum;
}
```

`ArraySum` gets the words through one port of an array type:

```si ch09/group.si#array
module ArraySum(comptime N: Nat) domains() {
    input word: [UInt[8]; N];
    output sum: UInt[8];
    sum := total(N, word);
}
```

The port `word` is one value, so the call passes it whole. `FamilySum` gets the words through a family:

```si ch09/group.si#family
module FamilySum(comptime N: Nat) domains() {
    output sum: UInt[8];
    let mut words = [UInt[8]; N]();
    comptime for k in 0..N {
        input word[k]: UInt[8];
        words[k] = word[k];
    }
    sum := total(N, words);
}
```

A family is not a value. The loop that declares the entries thus also collects them in the array `words`, and the call passes that array. The parent of the two modules shows the same difference:

```si ch09/group.si#both
module Both() domains() {
    input x: [UInt[8]; 3];
    output by_array: UInt[8];
    output by_family: UInt[8];
    instance a = ArraySum(3);
    instance f = FamilySum(3);
    a.word := x;
    comptime for k in 0..3 {
        f.word[k] := x[k];
    }
    by_array := a.sum;
    by_family := f.sum;
}
```

One `:=` binds the array input of `a`. Each entry of the family of `f` is an input of its own, and it gets its own `:=`.

```si ch09/group.si#steps
// STEP in=(x.0 1 x.1 2 x.2 3) out=(by_array 6 by_family 6)
// STEP in=(x.0 100 x.1 100 x.2 100) out=(by_array 44 by_family 44)
```

The two sums are equal in each step. The sum of the second step is 300, which wraps to 44.

```sh
silicon elab tests/source/book/ch09/group.si --top 'Both()' | grep -E 'module|input|inst'
```

```text
  (module ArraySum$3
    (input word$0e (bits 8))
    (input word$1e (bits 8))
    (input word$2e (bits 8))
  (module Both
    (input x$0e (bits 8))
    (input x$1e (bits 8))
    (input x$2e (bits 8))
    (inst a ArraySum$3 (word$0e x$0e) (word$1e x$1e) (word$2e x$2e))
    (inst f FamilySum$3 (word$0f x$0e) (word$1f x$1e) (word$2f x$2e))
  (module FamilySum$3
    (input word$0f (bits 8))
    (input word$1f (bits 8))
    (input word$2f (bits 8))
```

The core IR has one input for each element of the array port, with the letter `e` after the index: `word$0e`. An entry of the family has the letter `f`: `word$0f`. The SystemVerilog keeps these ports. Build the design, and `out/group.sv` starts with the two modules:

```sh
silicon build tests/source/book/ch09/group.si --top 'Both()' --out out/group
```

```systemverilog
// Generated by CIRCT refs/tags/firtool-1.160.0
module ArraySum$3(
  input  [7:0] word$0e,
               word$1e,
               word$2e,
  output [7:0] sum
);

  assign sum = word$0e + word$1e + word$2e;
endmodule

module FamilySum$3(
  input  [7:0] word$0f,
               word$1f,
               word$2f,
  output [7:0] sum
);

  assign sum = word$0f + word$1f + word$2f;
endmodule
```

Neither module has an array port in the SystemVerilog. Here, the two forms give the same circuit and the same kind of ports, so the circuit does not decide between them. The names differ. A change from one form to the other changes each port name of the SystemVerilog: `word$0e` becomes `word$0f`. It also changes each name of a source vector: `word.0` becomes `word[0]`. A user of the SystemVerilog thus sees a new interface, so select the form before another design uses the module. The table compares the two forms:

| Question                                              | A port of an array type, `input w: [T; N];`                                         | A port family, `input w[k]: T;`                          |
| ----------------------------------------------------- | ----------------------------------------------------------------------------------- | -------------------------------------------------------- |
| How many ports does the source declare?               | One, with `N` elements                                                              | One for each declared key                                |
| Which types do the parts have?                        | One element type                                                                    | A type for each entry                                    |
| Which keys exist?                                     | 0 to `N - 1`                                                                        | The keys of the declarations, in any order and with gaps |
| Is the whole a value?                                 | Yes: a `let` and a register can hold it, and a function can take it as an argument  | No: the error `S010`                                     |
| How many `:=` bind an output or an input of a child?  | One for the whole port. A `:=` to one element is the error `S017` (`group_part.si`) | One for each entry                                       |
| What does `len(w)` give?                              | `N`. For a static position, hold it in a `let` first (`group_len_fixed.si`)         | The error `S010`                                         |
| What does `@ports(u)` give for a child `u`?           | One `PortInfo` with the type `[T; N]` (`group_ports.si`)                            | One `PortInfo` for each entry, with its key              |
| Can a signal select a part?                           | No: an index is static                                                              | No: a key is static                                      |
| Can a helper add a part in each call?                 | No                                                                                  | Yes, with an indexed declaration or a `PortKey`          |
| Which name does a source vector use?                  | `w.0`                                                                               | `w[0]`                                                   |
| Which port do the core IR and the SystemVerilog have? | `w$0e`                                                                              | `w$0f`                                                   |

Use a port of an array type when the parts have one type and the logic uses them as one value. Use a port family when a generator makes the interface. Each pass of a loop or each call of a helper then adds its own ports, with its own types and keys. When both forms fit, use the array, because its type gives the number of the parts and one `:=` binds them.

The length of an array is static, and a parameter can give it. An array thus also fits a number of equal lines that changes with a parameter, for example the interrupt lines of a controller. Parts with names are a third case. A bank of registers with named fields is a port of a struct type, as [the structs of chapter 5](05-aggregates.md#structs) show.

### Three rows of the table as tests

**One `:=` for an array input.** [`group_part.si`](../../tests/source/book/ch09/group_part.si) binds the elements of an array input of a child one by one:

```si ch09/group_part.si
// Chapter 9: a `:=` binds the whole array input of a child, not one element.
// TOP Both()
module ArraySum() domains() {
    input word: [UInt[8]; 2];
    output sum: UInt[8];
    sum := word[0] +% word[1];
}
module Both() domains() {
    input x: UInt[8];
    output y: UInt[8];
    instance a = ArraySum();
    // expected-error S017 @+2
    // expected-message: a `:=` target is a whole resource, not a part of a value; bind the whole resource, for example `r := P(a, b);`
    a.word[0] := x;
    a.word[1] := x;
    y := a.sum;
}
```

`S017` is the code of the resource rule. Chapter 5 showed it for a register, and an input of a child follows the same rule. Build the array first, and bind the input one time: `a.word := [x, x];`.

**The length in a loop.** `len(word)` gives the length of an array port. The bound of a `comptime for` is a static position, and a static position does not name a port. [`group_len.si`](../../tests/source/book/ch09/group_len.si) has the call in the bound:

```si ch09/group_len.si
// Chapter 9: the bound of a loop is a static position, so it does not name an array port.
// TOP ArraySum(3)
module ArraySum(comptime N: Nat) domains() {
    input word: [UInt[8]; N];
    output sum: UInt[8];
    let mut acc = UInt[8](0);
    // expected-error S005 @+2
    // expected-message: `word` is a port; write a static value at a static position, for example a literal, a `const`, or a `comptime` parameter
    comptime for k in 0..len(word) {
        acc = acc +% word[k];
    }
    sum := acc;
}
```

[`group_len_fixed.si`](../../tests/source/book/ch09/group_len_fixed.si) holds the length in a `let` before the loop:

```si ch09/group_len_fixed.si#sum
module ArraySum(comptime N: Nat) domains() {
    input word: [UInt[8]; N];
    output sum: UInt[8];
    let n = len(word);
    let mut acc = UInt[8](0);
    comptime for k in 0..n {
        acc = acc +% word[k];
    }
    sum := acc;
}
```

The length is a part of the type, so it is static in both files. Only the place of the name `word` differs. [Issue #651](https://github.com/zarubaf/silicon/issues/651) tracks this limit.

**`@ports` and keys with gaps.** [`group_ports.si`](../../tests/source/book/ch09/group_ports.si) has a child with one array port and one family. The family has the keys 7 and 0, and its two entries have different types:

```si ch09/group_ports.si#mixed
module Mixed() domains() {
    input word: [UInt[8]; 2];
    input lane[7]: UInt[8];
    input lane[0]: Bool;
    output y: UInt[8];
    y := if (lane[0]) { lane[7] } else { word[0] +% word[1] };
}
```

The parent reads the ports of the child with `@ports`:

```si ch09/group_ports.si#count
module Count() domains() {
    input x: UInt[8];
    output y: UInt[8];
    instance m = Mixed();
    m.word := [x, x];
    m.lane[0] := x == 0;
    m.lane[7] := 7;
    y := m.y;
    let ports = @ports(m);
    static_assert(len(ports) == 4, "the array port, two entries, and the output");
    static_assert(ports[0].key.index == 0, "the entry `lane[0]`");
    static_assert(ports[0].ty == Bool, "an entry has its own type");
    static_assert(ports[1].key.index == 7, "the entry `lane[7]`");
    static_assert(ports[1].ty == UInt[8], "an entry has its own type");
    static_assert(!ports[2].key.indexed, "the array port has no key");
    static_assert(ports[2].ty == [UInt[8]; 2], "the array port is one port");
}
```

Each `static_assert` holds. The list has four records: the two entries, the array port, and the output. The inputs come first, in the order of their names and then of their keys. The array port is one record with the type `[UInt[8]; 2]`.

## `@TypeOf`: the type of a name

The functions of the earlier chapters take a type as a parameter when they must work for each type. Often the type is already in the source: it is the type of a port or of a register. The builtin `@TypeOf` gives it. A builtin is a function of the compiler, and its name starts with `@`. [`typeof.si`](../../tests/source/book/ch09/typeof.si) keeps the last value of an input:

```si ch09/typeof.si#shadow
struct Pixel {
    red: UInt[8],
    green: UInt[8],
}
module Shadow() {
    input x: Pixel;
    output y: @TypeOf(x);
    reg held: @TypeOf(x) = @TypeOf(x)();
    held := x;
    y := held;
    static_assert(@TypeOf(x) == Pixel, "an own port gives its data type");
    static_assert(@TypeOf(held) == Reg[Pixel], "a register gives its handle type");
    static_assert(@TypeOf(held.red) == UInt[8], "a field of a register gives the type of the field");
}
```

`@TypeOf(x)` is a static value of the type `Type`, so it stands where a type stands. The output and the register follow the type of `x`. `@TypeOf(x)()` is the zero of that type, as `T()` is in chapter 5. A change of the type of `x` is now a change of one line.

```si ch09/typeof.si#steps
// STEP in=(clock$0rst true x.red 1 x.green 2) out=(y.red 0 y.green 0)
// STEP in=(clock$0rst false x.red 3 x.green 4) out=(y.red 0 y.green 0)
// STEP in=(clock$0rst false x.red 5 x.green 6) out=(y.red 3 y.green 4)
```

The builtin never reads. Its operand is a position that keeps a handle, in the words of chapter 8. The three `static_assert` statements show the result for three operands, and the table gives the full list:

| Operand                                       | Result                           |
| --------------------------------------------- | -------------------------------- |
| An own port, or an entry of an own family     | Its data type `T`                |
| A register, a wire, a memory                  | `Reg[T]`, `Wire[T]`, `Mem[T, N]` |
| A field or an element of a register or a wire | The data type of that part       |
| An instance                                   | `Instance[M, args]`              |
| An input of a child                           | `Input[T]`                       |
| An output of a child                          | Its data type `T`                |
| A parameter, or a `let` with a type           | The declared type                |
| A `let` without a type                        | The type of its value            |

The operand is a name, or a selection that starts at a name. A selection is a field, a tuple element, a static index, or a key of a family. An expression such as `@TypeOf(a +% b)` is the error `S001`. Bind the value with `let` first, and pass the name.

The second row has a trap. [`typeof_register.si`](../../tests/source/book/ch09/typeof_register.si) declares a second register with the type of the first one:

```si ch09/typeof_register.si
// Chapter 9: `@TypeOf` of a register is a handle type, so it is not the type of a second register.
// TOP Twice()
module Twice() {
    input x: UInt[8];
    output y: UInt[8];
    reg first: UInt[8] = 0;
    // expected-error S010 @+2
    // expected-message: `Reg[UInt[8]]` is a handle type, not hardware data; use its data type `UInt[8]`
    reg second: @TypeOf(first) = 0;
    first := x;
    second := first;
    y := second;
}
```

`@TypeOf(first)` is `Reg[UInt[8]]`, and a register holds hardware data, not a handle. Take the type from a name that gives data, here `@TypeOf(x)`.

## `@field`: a part by a computed key

`x.red` selects a field with a name that the source fixes. The builtin `@field` selects with a key that elaboration computes. [`field.si`](../../tests/source/book/ch09/field.si) takes the name of the field as a parameter:

```si ch09/field.si#channel
struct Pixel {
    red: UInt[8],
    green: UInt[8],
}
module Channel(comptime Name: String) domains() {
    input x: Pixel;
    output y: UInt[8];
    y := @field(x, Name);
}
```

```si ch09/field.si#steps
// STEP in=(x.red 1 x.green 2) out=(y 2)
```

The top selection of the example is `Channel("green")`, so `@field(x, Name)` is `x.green`. After the key has its value, `@field` is the usual selection, with each rule of that selection. The kind of the base decides the type of the key:

| Base                         | Key         | The same as             |
| ---------------------------- | ----------- | ----------------------- |
| A struct value               | A `String`  | `x.name`                |
| An array, a list, or a tuple | A `Nat`     | `x[k]` or `x.k`         |
| An instance                  | A `String`  | `u.name`                |
| An instance                  | A `PortKey` | `u.name` or `u.name[k]` |

The key is static. A key that names nothing is an error at the key. [`field_missing.si`](../../tests/source/book/ch09/field_missing.si) has the top selection `Channel("alpha")`:

```si ch09/field_missing.si
// Chapter 9: the key of `@field` names a field that the record has.
// TOP Channel("alpha")
struct Pixel {
    red: UInt[8],
    green: UInt[8],
}
module Channel(comptime Name: String) domains() {
    input x: Pixel;
    output y: UInt[8];
    // expected-error S010 @+2
    // expected-message: `Pixel` has no field `alpha`; select a field that `Pixel` declares
    y := @field(x, Name);
}
```

A `@field` selection can be the target of `:=` where the usual selection can. `@field(u, "enable") := x;` binds the input `enable` of the child `u`.

## A generic helper

[`expose.si`](../../tests/source/book/ch09/expose.si) holds the bus of step 3 and a parent of it. The parent wants some outputs of the bus as its own outputs, with the same names and types. One helper does this for each of them:

```si ch09/expose.si#expose
fn expose(comptime T: Type, base: T, comptime Name: String) -> () {
    output port: @TypeOf(@field(base, Name)) as Name;
    port := @field(base, Name);
    return ();
}
```

The helper uses each tool of this chapter in two lines:

- `@field(base, Name)` selects the part with the name `Name`.
- `@TypeOf(...)` gives the type of that part, and it reads nothing.
- `as Name` gives the new output the same public name.

The helper knows no module and no struct. It takes the type of the base as the parameter `T`, as the generic functions of chapter 5 do.

```si ch09/expose.si#pair
struct Pixel {
    red: UInt[8],
    green: UInt[8],
}
module Pair() domains() {
    input x: Pixel;
    input send: Bool;
    instance bus = Bus(1);
    bus.fast_valid[0] := send;
    bus.fast_word[0] := x.red;
    bus.slow_valid[0] := true;
    bus.slow_word[0] := x.green;
    expose(@TypeOf(bus), bus, "merged");
    expose(@TypeOf(bus), bus, "any");
    expose(Pixel, x, "red");
}
```

The parent selects an entry of a family of its child with the key in brackets: `bus.fast_valid[0]`. Such an entry is an input of the child, and it has one `:=` as each input has. The parent can select each entry that the child declared, also an entry that a helper of the child made from a `PortKey`. The outputs `fast_taken[0]` and `slow_taken[0]` stay without a reader, which is valid for an output of a child.

The three calls of `expose` have two kinds of base. `bus` is an instance, and `@TypeOf(bus)` gives its handle type, `Instance[Bus, 1]`. The call thus does not repeat the arguments of the instance. `x` is a struct value, and the same helper makes an output from its field `red`.

```sh
silicon elab tests/source/book/ch09/expose.si --top 'Pair()' | sed -n '/module Pair/,$p'
```

```text
  (module Pair
    (input send (bits 1))
    (input x$red (bits 8))
    (input x$green (bits 8))
    (output any (bits 1))
    (output merged (bits 8))
    (output red (bits 8))
    (inst bus Bus$1 (fast_valid$0f send) (fast_word$0f x$red) (slow_valid$0f (const 1 1)) (slow_word$0f x$green))
    (let expose$2c$base$green (bits 8) x$green)
    (let expose$2c$base$red (bits 8) x$red)
    (assign any bus.any)
    (assign merged bus.merged)
    (assign red expose$2c$base$red)))
```

`Pair` has the outputs `any`, `merged`, and `red`, and its body declares none of them. The two `let` lines are the argument `x` of the third call: a hardware argument is a node of the circuit.

```si ch09/expose.si#steps
// STEP in=(send true x.red 1 x.green 2) out=(any true merged 1 red 1)
// STEP in=(send false x.red 1 x.green 2) out=(any true merged 2 red 1)
```

`expose` serves an output of a child and a field of a value. For an input of a child, `@TypeOf` gives the handle type `Input[T]`, which is not the type of a port. The builtin `@ports` of the next section gives the data type of each port of a child.

## The other builtins

The compiler has five builtins, and no program can add one. This chapter taught two of them. The other three are for a generator that reads a type or a child as data:

- `@typeInfo(T)` gives a description of the type `T`: its kind, its fields, its element type, and its width.
- `@Struct(fields)` makes a struct type from a list of names and types.
- `@ports(u)` gives one `PortInfo` for each port of the instance `u`: its `PortKey`, its data type, and its direction.

A wrapper that forwards each port of a child is a loop over `@ports(u)`, with `@field(u, p.key)` for each port. [The front-end spec](../design/2026-10-09-frontend.md), section 9.3, defines the five builtins. A name with `@` that is not one of the five is the error `S001`.

Note: the v0.1 language proposal has the port families, the keys, and the five builtins of this chapter. The front-end spec gives two departures that a reader of the proposal can meet. `@typeInfo` also describes an enum and its variants, because the compiler adds enums (decision F33 in [the history of the front end](../design/2026-12-23-frontend-history.md), section H2). A port of an `extern module` takes no family key (section 1) and no `as` key (section 5.6), as chapter 10 tells.

## The errors of this chapter

| Code   | Rule                                                                   | Example                                  |
| ------ | ---------------------------------------------------------------------- | ---------------------------------------- |
| `S005` | A key of a family and the bound of a loop are static positions         | `family_index.si`, `group_len.si`        |
| `S010` | A handle type is not hardware data, and a key names a part that exists | `typeof_register.si`, `field_missing.si` |
| `S013` | A selection names a key that the body declared before it               | `family_key.si`                          |
| `S017` | A `:=` binds the whole array input of a child                          | `group_part.si`                          |
| `S022` | A public name is an identifier, and it is not a keyword                | `keyed_name.si`                          |

Chapter 10 puts modules into packages, and it brings a module that has no Silicon body: the `extern module`.
