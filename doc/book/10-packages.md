# Packages and externs

Each design of the earlier chapters is one file. A real design uses modules that other people wrote, and some of its parts are not Silicon: a memory macro, a PLL, or vendor IP. This chapter brings both into a design.

The chapter first writes a package and the dependency map that names it. Then a root file imports the package, and a section explains the emitted names of a package. The next sections give the rule of `pub`, a design from two packages with its name map, and two errors of the map. A section then uses the package `base` of the standard library. The last part wraps an `extern module`, a module without a Silicon body.

The examples are in [`tests/source/book/ch10/`](../../tests/source/book/ch10). The link above an example names its file.

## A package

A **package** is a unit of source with a name and a version. In this compiler, a package is one file. [`counters/lib.si`](../../tests/source/book/ch10/counters/lib.si) is the file of the package `counters`. It holds the divider of chapter 8, with a check of its parameter:

```si ch10/counters/lib.si
// Chapter 10: the package `counters`. A path of another package names only an item with `pub`.
pub const MAX: Nat = 16;
comptime fn fits(N: Nat) -> Bool {
    return N >= 1 && N <= MAX;
}
pub module Divider(comptime N: Nat) {
    input enable: Bool;
    output value: UInt[4];
    output tick: Bool;
    static_assert(fits(N), "a divider counts 1 to 16 steps");
    reg count: UInt[4] = 0;
    let last = count == N - 1;
    count := if (enable) {
        if (last) { 0 } else { count +% 1 }
    } else { count };
    value := count;
    tick := enable && last;
}
```

The file has one new word. `pub` makes an item public: a file of another package can name it. The constant `MAX` and the module `Divider` are public. The function `fits` has no `pub`, so it is private to the package. `pub` stands before `const`, `type`, `struct`, `enum`, `fn`, `comptime fn`, `module`, and `extern module`. The fields of a `pub struct` and the variants of a `pub enum` are public with their item.

Nothing in the file gives the name or the version of the package. The dependency map gives them.

## The dependency map

The compiler does not search for a package. It reads one file that lists each package of the design: the **dependency map**. [`blink.deps`](../../tests/source/book/ch10/blink.deps) is the map of the first example:

```si ch10/blink.deps
(deps
  (root (aliases (counters 0)))
  (package 0 "counters" "1.0.0" "path+counters" 7dae6572817d538bc3fa35513090f55e1452e39b80616816add91963bb89d0ce "counters/lib.si" (aliases)))
```

The map has one `package` entry for each package. The fields of an entry are these, in order:

| Field | Example | Meaning |
| -- | -- | -- |
| The index | `0` | The number of the entry. The entries count from 0, in the order of the map |
| The name | `"counters"` | The name of the package in an emitted name and in a message |
| The version | `"1.0.0"` | Three numbers with dots. A suffix such as `-rc1` can follow |
| The source | `"path+counters"` | A text that tells where the package comes from |
| The digest | 64 hexadecimal digits | The SHA-256 of the bytes of the file |
| The path | `"counters/lib.si"` | The file of the package, relative to the directory of the map |
| The alias table | `(aliases)` | The packages that this package can import. `counters` imports none |

The entry `root` comes first. It has only an alias table, for the **root package**: the package of the file on the command line. `(counters 0)` lets the root import the package with the index 0 under the name `counters`.

The digest is the output of a usual tool:

```sh
sha256sum tests/source/book/ch10/counters/lib.si
```

```text
7dae6572817d538bc3fa35513090f55e1452e39b80616816add91963bb89d0ce  tests/source/book/ch10/counters/lib.si
```

The map fixes the files of a design. A search path gives the file that it finds first, and that file can differ from one computer to the next. The map names each file, and the digest names its bytes. A file that changed after the author wrote the map thus stops the build.

The four values name, version, source, and digest are the identity of a package. The compiler checks the digest against the file. It does not check the source text: it trusts it.

You write the map by hand today. The project plans a package tool with the name Lattice. It will read a manifest, resolve the versions, and write the map.

## `import` and paths

[`blink.si`](../../tests/source/book/ch10/blink.si) is a root file that uses the package:

```si ch10/blink.si#blink
import counters as c;
module Blink() {
    input enable: Bool;
    output on: Bool;
    instance phase = c::Divider(4);
    phase.enable := enable;
    on := phase.value >= 2;
}
```

`import counters as c;` has two names. `counters` is a name of the alias table of the root in the map. `c` is the **import alias**: the name of the package in this file. A **path** with `::` then names a public item of the package. A path stands where the name of an item stands:

- In an `instance` statement and in the type of a handle: `c::Divider(4)` and `Instance[c::Divider, 4]`.
- In an expression: `c::MAX`, or a call `c::f(x)` of a public function.
- In a type: `c::T` for a struct, an enum, or a type alias `T`.

Each command takes the map with the flag `--deps`:

```sh
silicon elab tests/source/book/ch10/blink.si --top 'Blink()' --deps tests/source/book/ch10/blink.deps
```

```text
(design Blink
  (module Blink
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output on (bits 1))
    (inst phase counters$1_0_0r$0hc13fe6aa3bff53ef$Divider$4 (clock$0clk clock$0clk) (clock$0rst clock$0rst) (enable enable))
    (assign on (icmp uge phase.value (const 4 2))))
  (module counters$1_0_0r$0hc13fe6aa3bff53ef$Divider$4
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output tick (bits 1))
    (output value (bits 4))
    (reg count (bits 4) clock$0clk (reset sync clock$0rst (const 4 0)))
    (let last (bits 1) (icmp eq count (const 4 3)))
    (next count (mux enable (mux last (const 4 0) (add count (const 4 1))) count))
    (assign tick (and enable last))
    (assign value count)))
```

The test of an example gets its map from a directive. The file `blink.si` has the comment line `// DEPS blink.deps`, with a path relative to the file. The source vectors then work as before:

```si ch10/blink.si#steps
// STEP in=(clock$0rst true enable false) out=(on false)
// STEP in=(clock$0rst false enable true) out=(on false)
// STEP in=(clock$0rst false enable true) out=(on false)
// STEP in=(clock$0rst false enable true) out=(on true)
// STEP in=(clock$0rst false enable true) out=(on true)
// STEP in=(clock$0rst false enable true) out=(on false)
```

Without the flag, the map is empty, and the root has no alias:

```sh
silicon elab tests/source/book/ch10/blink.si --top 'Blink()'
```

```text
error[S003]: 5:8: `counters` is not a dependency of this package; add it to the aliases of the package in the dependency map
```

`S003` is the code of the rule that each name resolves to a declaration.

Each file resolves its names on its own. The module `Divider` calls `fits` and reads `MAX` without a path, because they are items of its file. The root file does not see them without a path, and it can declare its own `fits`. Only the prelude is common to each file.

## The emitted names of a package

Chapter 4 said that each instantiation becomes one module of the output, and that its name is the emitted name. `Blink` is a module of the root, so it keeps its bare name. The divider has a longer name, `counters$1_0_0r$0hc13fe6aa3bff53ef$Divider$4`. The three fields before `Divider` are the **package prefix**:

- `counters` is the name of the package.
- `1_0_0r` is the version `1.0.0`.
- `0hc13fe6aa3bff53ef` is a digest of the identity of the package: its name, its version, its source, and the digest of its file.

SystemVerilog has one namespace for all modules of a design. A design can hold two packages that each have a module `Fifo`. It can also hold two versions of one package, when two of its dependencies need different versions. The prefix keeps each of these modules apart, and the compiler adds it to each module of a dependency. This step is **uniquification**.

The digest of the file is a part of the identity. A change of one byte of `counters/lib.si` thus changes the prefix of each of its modules. Do not write an emitted name of a dependency into a script. Read it from the name map, which a later section shows.

## `pub` and private items

[`private.si`](../../tests/source/book/ch10/private.si) calls the function `fits` of the package:

```si ch10/private.si
// Chapter 10: an item without `pub` is private to its package.
// TOP Check()
// DEPS blink.deps
import counters as c;
module Check() domains() {
    output ok: Bool;
    // expected-error S003 @+2
    // expected-message: `fits` is private to the package `counters`; mark it `pub` in `counters`, or use a `pub` item
    ok := c::fits(4);
}
```

The author of a package decides what the package offers. A private item can change or go away in the next version, and no user of the package breaks. In SystemVerilog, each module of each file is visible to each other file, so nothing separates the interface of a library from its parts.

`pub` has no effect in the root file, because no package imports the root. The top selection can name each module of the root file.

## A design from two packages

A package can have dependencies of its own. [`timer/lib.si`](../../tests/source/book/ch10/timer/lib.si) is the package `timer`. It builds a counter of seconds from two dividers of `counters`:

```si ch10/timer/lib.si
// Chapter 10: the package `timer`. It has its own dependency, the package `counters`.
import counters as c;
pub struct Time {
    ones: UInt[4],
    tens: UInt[4],
}
pub module Seconds() {
    input enable: Bool;
    output now: Time;
    output minute: Bool;
    instance ones = c::Divider(10);
    instance tens = c::Divider(6);
    ones.enable := enable;
    tens.enable := ones.tick;
    now := Time(ones.value, tens.value);
    minute := tens.tick;
}
```

[`watch.deps`](../../tests/source/book/ch10/watch.deps) has an entry for each of the two packages:

```si ch10/watch.deps
(deps
  (root (aliases (counters 0) (timer 1)))
  (package 0 "counters" "1.0.0" "path+counters" 7dae6572817d538bc3fa35513090f55e1452e39b80616816add91963bb89d0ce "counters/lib.si" (aliases))
  (package 1 "timer" "0.3.0" "path+timer" aa3c9f79987fe6b22643684ec41fb34aca0fabd656141b568978931f16d218c1 "timer/lib.si" (aliases (counters 0))))
```

Each package has its own alias table. The entry of `timer` ends with `(aliases (counters 0))`, so the `import` in `timer/lib.si` resolves to the package 0. The table of the root names both packages, because the root file imports both. A package sees only the packages of its own table. If the root table had no `counters`, `timer` could still import it, and the root could not.

[`watch.si`](../../tests/source/book/ch10/watch.si) is the root file:

```si ch10/watch.si
// Chapter 10: a root file that uses two packages. Both the root and the package `timer` use the package `counters`.
// TOP Watch()
// DEPS watch.deps
import counters as c;
import timer as t;
module Watch() {
    input enable: Bool;
    output seconds: t::Time;
    output minutes: UInt[4];
    instance low = t::Seconds();
    instance high = c::Divider(10);
    low.enable := enable;
    high.enable := low.minute;
    seconds := low.now;
    minutes := high.value;
}
// STEP in=(clock$0rst true enable false) out=(minutes 0 seconds.ones 0 seconds.tens 0)
// STEP in=(clock$0rst false enable true) out=(minutes 0 seconds.ones 0 seconds.tens 0)
// STEP in=(clock$0rst false enable true) out=(minutes 0 seconds.ones 1 seconds.tens 0)
```

The output `seconds` has the type `t::Time`, a struct of the package `timer`. The module `Watch` reaches the package `counters` on two ways: through `timer`, and with its own `import`. Both ways lead to the same entry of the map, so they name the same package.

### The name map

The command `names` prints the name map of chapter 4:

```sh
silicon names tests/source/book/ch10/watch.si --top 'Watch()' --deps tests/source/book/ch10/watch.deps
```

```text
(module Watch root Watch () root 6 1)
(module counters$1_0_0r$0hc13fe6aa3bff53ef$Divider$10 (package "counters" "1.0.0" "path+counters" 7dae6572817d538bc3fa35513090f55e1452e39b80616816add91963bb89d0ce) Divider ((int 10)) "counters/lib.si" 6 5)
(module counters$1_0_0r$0hc13fe6aa3bff53ef$Divider$6 (package "counters" "1.0.0" "path+counters" 7dae6572817d538bc3fa35513090f55e1452e39b80616816add91963bb89d0ce) Divider ((int 6)) "counters/lib.si" 6 5)
(module timer$0_3_0r$0h8e8104c56038f3f1$Seconds (package "timer" "0.3.0" "path+timer" aa3c9f79987fe6b22643684ec41fb34aca0fabd656141b568978931f16d218c1) Seconds () "timer/lib.si" 7 5)
```

A line starts with the word `module`, and seven fields follow. Chapter 4 left two of them without an explanation, because each was the word `root` there:

1. The emitted name.
2. The package of the module: `root` for the root package, or the full identity of a package of the map.
3. The name of the module in the source.
4. The arguments of the instantiation.
5. The file of the module: `root` for the root file, or the path of the package file as the map gives it.
6. The line of the word `module`.
7. Its column. `pub module` puts the word in the column 5.

The map has one line for `Divider$10`, and two instances use that module: `high` in `Watch` and `ones` in `Seconds`. An instantiation is a module of one package with one set of arguments. It does not depend on the file that asks for it.

The command `build` takes the map too, and it writes the name map next to the SystemVerilog:

```sh
silicon build tests/source/book/ch10/watch.si --top 'Watch()' --deps tests/source/book/ch10/watch.deps --out out/watch
grep '^module' out/watch.sv
```

```text
validated
module counters$1_0_0r$0hc13fe6aa3bff53ef$Divider$10(
module counters$1_0_0r$0hc13fe6aa3bff53ef$Divider$6(
module timer$0_3_0r$0h8e8104c56038f3f1$Seconds(
module Watch(
```

The SystemVerilog has the four modules of the name map, with the same names. `out/watch.names` holds the lines that `names` printed. A debug tool or a constraint script reads that file to find the module `Divider` of the package `counters`.

## Two errors of the map

**A package that the table does not name.** [`unknown.si`](../../tests/source/book/ch10/unknown.si) imports `timer`, but its map is `blink.deps`, which gives the root only `counters`:

```si ch10/unknown.si
// Chapter 10: an `import` names an alias of the alias table of its package. This map gives the root only `counters`.
// TOP Watch()
// DEPS blink.deps
// expected-error S003 @+2
// expected-message: `timer` is not a dependency of this package; add it to the aliases of the package in the dependency map
import timer as t;
module Watch() {
    input enable: Bool;
    output minute: Bool;
    instance seconds = t::Seconds();
    seconds.enable := enable;
    minute := seconds.minute;
}
```

This is the error that a missing `--deps` gives. The file `timer/lib.si` exists, but a file on the disk is not a dependency. Only the map makes it one.

**A file that changed.** [`stale.si`](../../tests/source/book/ch10/stale.si) is the first example with another map, [`stale.deps`](../../tests/source/book/ch10/stale.deps). That map has a digest of zeros in the place of the digest of the file:

```si ch10/stale.deps
(deps
  (root (aliases (counters 0)))
  (package 0 "counters" "1.0.0" "path+counters" 0000000000000000000000000000000000000000000000000000000000000000 "counters/lib.si" (aliases)))
```

```si ch10/stale.si
// Chapter 10: the map holds the digest of each package file. This map has a wrong digest for `counters/lib.si`.
// TOP Blink()
// DEPS stale.deps
// expected-error S023 @-1
// expected-message: the bytes of `counters/lib.si` have the digest 7dae6572817d538bc3fa35513090f55e1452e39b80616816add91963bb89d0ce, but the map gives 0000000000000000000000000000000000000000000000000000000000000000; lock the packages again, or restore the file
import counters as c;
module Blink() {
    input enable: Bool;
    output on: Bool;
    instance phase = c::Divider(4);
    phase.enable := enable;
    on := phase.value >= 2;
}
```

```sh
silicon elab tests/source/book/ch10/stale.si --top 'Blink()' --deps tests/source/book/ch10/stale.deps
```

```text
error[S023]: 3:49: the bytes of `counters/lib.si` have the digest 7dae6572817d538bc3fa35513090f55e1452e39b80616816add91963bb89d0ce, but the map gives 0000000000000000000000000000000000000000000000000000000000000000; lock the packages again, or restore the file
```

`S023` is the code of the rule of the dependency map. The position `3:49` is a line and a column of the map, not of the source file: it is the place of the digest. The directive of the test thus names the line 3, one line above itself. The compiler checks the map and each file of the map before it parses the source. You get this error each time you edit a package file. Compute the digest again, and put it into the map.

## The package `base`

The repository holds the first package of a standard library, [`lib/base/`](../../lib/base/README.md). Its name is `base`. It is a usual package: one file of Silicon source, and a design gets it only when its dependency map names it. The compiler does not add it to a design.

The package has the helpers that most designs need. [`file.si`](../../tests/source/book/ch10/file.si) uses two of them for a register file, which is a small store with a read in the same cycle:

```si ch10/file.si#file
import base as b;
module File() {
    input write: Bool;
    input write_index: UInt[2];
    input write_data: UInt[8];
    input read_index: UInt[2];
    output read_data: UInt[8];
    reg words: [UInt[8]; 4] = [UInt[8]; 4]();
    words := b::update(words, write_index, write_data, write);
    read_data := b::select(words, read_index);
}
```

`b::select` gives the element of `words` that `read_index` names. Its static parameters are the element type and the width `W` of the index. The calls use the short form of [chapter 3](03-comptime.md#the-short-form-of-a-call): the types of `words` and `read_index` fix both parameters. It does the work of the function `select` of [chapter 5](05-aggregates.md#the-index-is-static), with two differences. It takes each element type, and it builds a balanced tree of multiplexers. The array has exactly `2^W` elements, so each value of the index names an element. An array with another length is a type error at the call.

`b::update` gives the next value of the whole array. A `:=` binds a whole register, as chapter 5 showed, so a write of one element is a function from the array to the array. The result has `write_data` in the place of the element `write_index` when `write` is true.

The `DEPS` line of the example names [`lib/base.deps`](../../lib/base.deps), the map of the package in the repository. That map lists `base/lib.si` with its digest. A design of your own needs such an entry in its own map.

```si ch10/file.si#steps
// STEP in=(clock$0rst true read_index 0 write false write_data 0 write_index 0) out=(read_data 0)
// STEP in=(clock$0rst false read_index 0 write true write_data 7 write_index 3) out=(read_data 0)
// STEP in=(clock$0rst false read_index 3 write true write_data 9 write_index 0) out=(read_data 7)
// STEP in=(clock$0rst false read_index 0 write false write_data 5 write_index 0) out=(read_data 9)
// STEP in=(clock$0rst false read_index 3 write false write_data 5 write_index 3) out=(read_data 7)
```

The third step reads the element 3 one cycle after its write, and no cycle passes between `read_index` and `read_data`. A `mem` of chapter 6 needs one cycle for a read.

[`grant.si`](../../tests/source/book/ch10/grant.si) has three requests and one word for each request:

```si ch10/grant.si#grant
import base as b;
module Grant() domains() {
    input requests: [Bool; 3];
    input words: [UInt[8]; 3];
    output grant: b::Valid[UInt[2]];
    output word: UInt[8];
    let first = b::priority_encode(requests);
    grant := first;
    word := b::select_or(words, first.data, 0);
}
```

`b::priority_encode` gives the index of the lowest request that is true. Its result is a `b::Valid`, a struct of the package with the fields `data` and `valid`. Without a request, `valid` is false and `data` is 0.

The length 3 is no power of two, so `b::select` does not accept `words`. `b::select_or` accepts each length from 1 to `2^W`, and its last argument is the result for an index out of range. The index 3 names no element, and the result for it is 0.

```si ch10/grant.si#steps
// STEP in=(requests.0 false requests.1 false requests.2 false words.0 10 words.1 20 words.2 30) out=(grant.data 0 grant.valid false word 10)
// STEP in=(requests.0 false requests.1 true requests.2 true words.0 10 words.1 20 words.2 30) out=(grant.data 1 grant.valid true word 20)
// STEP in=(requests.0 false requests.1 false requests.2 true words.0 10 words.1 20 words.2 30) out=(grant.data 2 grant.valid true word 30)
```

A receiver call names a function of the package by a path. [`fields.si`](../../tests/source/book/ch10/fields.si) takes fields of an instruction word:

```si ch10/fields.si#fields
import base as b;
module Fields() domains() {
    input insn: UInt[32];
    output rd: UInt[5];
    output funct3: UInt[3];
    output low: UInt[2];
    rd := insn.b::bits(7, 5);
    funct3 := insn.b::bits(12, 3);
    low := insn.b::bits(15, 5).b::bits(0, 2);
}
```

`insn.b::bits(7, 5)` is `b::bits(7, 5, insn)`, the short call that leaves out the width of `insn`. A chain reads from left to right: `low` takes the 5 bits from the bit 15, then the 2 low bits of that field. The nested form `b::bits(0, 2, b::bits(15, 5, insn))` reads from the inside out.

[The README of the package](../../lib/base/README.md) gives the signature of each function, with its result for each input.

## An `extern module`

Some parts of a chip are not Silicon. A memory macro comes from a foundry as a layout and a simulation model. The language still needs its ports, so that a module can instantiate it. An `extern module` declares such a part. The glossary term is **black box**: a primitive with an assumed contract and no Silicon body.

[`ram.si`](../../tests/source/book/ch10/ram.si) wraps a memory macro with 16 words of 8 bits:

```si ch10/ram.si
// Chapter 10: a wrapper of a black box. The dependency map gives the external name and the clock port of the macro.
// TOP Ram()
// DEPS ram.deps
extern module Sram() = "vendor::sram_16x8" {
    input address: UInt[4];
    input data_in: UInt[8];
    input store: Bool;
    output data_out: UInt[8];
}
module Ram() {
    input address: UInt[4];
    input write_data: UInt[8];
    input write_enable: Bool;
    output read_data: UInt[8];
    reg last: UInt[8] = 0;
    instance macro = Sram();
    macro.address := address;
    macro.data_in := write_data;
    macro.store := write_enable;
    last := macro.data_out;
    read_data := last;
}
```

The declaration has the form of a module with three differences:

- The parentheses are empty. An extern takes no parameter.
- A string follows the `=`. It is the key of the extern: a name for the real part, which the dependency map resolves.
- The body declares ports and makes no hardware. A port has the type `Bool`, `UInt[N]`, or `SInt[N]`.

The extern has no `domains` clause, so it has the one domain `clock`, as a module has. The body names no clock port, as a module body names none.

The map is [`ram.deps`](../../tests/source/book/ch10/ram.deps). It has no package, and one `extern` entry:

```si ch10/ram.deps
(deps
  (root (aliases))
  (extern "vendor::sram_16x8" sram_16x8 (clock CLK) (reset) (deps (data_out ()))))
```

The entry gives what the source does not know about the real part:

| Field | Meaning |
| -- | -- |
| `"vendor::sram_16x8"` | The key, as the source writes it |
| `sram_16x8` | The **external name**: the name of the module in the SystemVerilog |
| `(clock CLK)` | The name of the clock port of the part |
| `(reset)` | The name of the reset port. This part has none, so the field is empty |
| `(deps (data_out ()))` | The inputs that each output depends on in the same cycle. `data_out` depends on no input |

The wrapper `Ram` is a usual module, and it uses the extern as it uses each child. Each input of the extern needs its one binding, and the outputs are values. The wrapper gives the macro the port names of the design, and it keeps the read data in a register.

```sh
silicon elab tests/source/book/ch10/ram.si --top 'Ram()' --deps tests/source/book/ch10/ram.deps
```

```text
(design Ram
  (module Ram
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input address (bits 4))
    (input write_data (bits 8))
    (input write_enable (bits 1))
    (output read_data (bits 8))
    (reg last (bits 8) clock$0clk (reset sync clock$0rst (const 8 0)))
    (inst macro sram_16x8 (CLK clock$0clk) (address address) (data_in write_data) (store write_enable))
    (next last macro.data_out)
    (assign read_data last))
  (extern sram_16x8
    (input CLK clock)
    (input address (bits 4))
    (input data_in (bits 8))
    (input store (bits 1))
    (output data_out (bits 8))
    (deps data_out ())))
```

The core IR has an `extern` item with the ports and no body. Three facts are in this output:

- **The clock has the name of the map.** The instance connects `CLK` to the clock of `Ram`. The extern has no reset port, because the map gives no name for one.
- **The name has no prefix.** `sram_16x8` is the name that the vendor gave the part, and the compiler must not change it. This also holds for an extern of a package.
- **The dependencies come from the map.** The line `(deps data_out ())` tells the compiler that no combinational path goes from an input to `data_out`.

The third fact matters for the check of combinational cycles, the code `S020` of chapter 2. The compiler cannot look into the part, so it reads the map. An output without an entry in `deps` depends on each input. A parent that then connects such an output to an input of the same instance has a cycle, and the compiler rejects it. With the wrong entry, the compiler accepts a cycle that the real part has. The map is thus a part of what you must review.

The name map lists the extern with its own kind of line. It holds the external name, the name in the source, and the key:

```sh
silicon names tests/source/book/ch10/ram.si --top 'Ram()' --deps tests/source/book/ch10/ram.deps
```

```text
(module Ram root Ram () root 10 1)
(extern sram_16x8 root Sram "vendor::sram_16x8" root 4 1)
```

`build` validates the design and writes the wrapper. The SystemVerilog instantiates `sram_16x8` and does not define it:

```sh
silicon build tests/source/book/ch10/ram.si --top 'Ram()' --deps tests/source/book/ch10/ram.deps --out out/ram
```

```text
validated
```

`out/ram.sv` holds this module:

```systemverilog
// Generated by CIRCT refs/tags/firtool-1.160.0
module Ram(
  input        clock$0clk,
               clock$0rst,
  input  [3:0] address,
  input  [7:0] write_data,
  input        write_enable,
  output [7:0] read_data
);

  wire [7:0] _macro_data_out;
  reg  [7:0] reg$$last;
  always_ff @(posedge clock$0clk) begin
    if (clock$0rst)
      reg$$last <= 8'h0;
    else
      reg$$last <= _macro_data_out;
  end // always_ff @(posedge)
  sram_16x8 macro (
    .CLK      (clock$0clk),
    .address  (address),
    .data_in  (write_data),
    .store    (write_enable),
    .data_out (_macro_data_out)
  );
  assign read_data = reg$$last;
endmodule

```

You give the definition of `sram_16x8` to the next tool, as you do for each macro.

### What an extern costs

A design with an extern loses two things that each earlier design had.

**No simulation in `run`.** The interpreters have no model of a black box, so they reject a design with an extern with the code `E014`. The example `ram.si` thus has no `STEP` line. Its test only elaborates the file in both front ends and compares the two results.

**No check of the part.** The word `validated` means that both front ends made the same core IR. It says nothing about the macro. The project assumes the contract of each black box, and no check covers it. [The trust boundary](../trust.md#black-boxes) gives the details. Keep an extern small, so that the part that no tool checks stays small too.

### A key without an entry

[`ram_key.si`](../../tests/source/book/ch10/ram_key.si) has an extern, and its test gives no map:

```si ch10/ram_key.si
// Chapter 10: the key of an extern needs an entry in the dependency map. This file has no map.
// TOP Ram()
// expected-error S003 @+2
// expected-message: the dependency map has no extern `"vendor::sram_16x8"`; add the key to the map, or use a key that the map lists
extern module Sram() = "vendor::sram_16x8" {
    input address: UInt[4];
    output data_out: UInt[8];
}
module Ram() {
    input address: UInt[4];
    output read_data: UInt[8];
    instance macro = Sram();
    macro.address := address;
    read_data := macro.data_out;
}
```

The key resolves to an entry of the map, as each name resolves to a declaration. A key alone tells the compiler no external name and no clock port, so it cannot write the instance.

## Departures from the proposal

Note: the v0.1 language proposal describes more than this chapter. [The front-end spec](../design/2026-10-09-frontend.md), section 1, lists the departures, and its section 5.6 gives the rule for each. A reader of the proposal can expect these features, and the compiler does not have them:

- The tool Lattice with its manifest, its resolver, and its registry. The compiler reads only the dependency map.
- A package with more than one file or more than one namespace, and an `import` inside one package. An `import` with a path of more than one part is the error `S004` (section 5.6).
- Wildcard imports, exports of an import, and editions.
- A check of the source text of a package entry, and a rule against a private type in a public signature.
- An extern with parameters, and an extern port of an aggregate type or with a family key. Section 5.6 also rejects an `as` key on an extern port.
- A file with the implementation of an extern, and a model of an extern for the simulation.

## The errors of this chapter

| Code | Rule | Example |
| -- | -- | -- |
| `S003` | A path names a public item, an `import` names an alias, and a key names an entry | `private.si`, `unknown.si`, `ram_key.si` |
| `S023` | The dependency map agrees with the files that it names | `stale.si` |

Chapter 11 gives a module more than one clock, and it uses an extern for the one place where two clocks meet.
