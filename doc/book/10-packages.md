# Packages and externs

Each design of the earlier chapters is one file. A real design uses modules that other people wrote, and some of its parts are not Silicon: a memory macro, a PLL, or vendor IP. This chapter brings both into a design.

The chapter first writes a package and the dependency map that names it. Then a root file imports the package, and a section explains the emitted names of a package. The next sections give the rule of `pub`, a package with more than one file, and a design from two packages. Then the chapter compiles a directory as the root, and it shows the errors of packages and the layout of a package. A section then uses the package `base` of the standard library. The last part wraps an `extern module`, a module without a Silicon body.

The examples are in [`tests/source/book/ch10/`](../../tests/source/book/ch10). The link above an example names its file.

## A package

A **package** is a unit of source with a name and a version. A package is a file or a directory of Silicon files. The usual form is a directory, and this chapter uses it. Each `.si` file of a **package directory** is a **member** of the package. The directory [`counters/`](../../tests/source/book/ch10/counters) is the package `counters`. It has one member, [`divider.si`](../../tests/source/book/ch10/counters/divider.si). The member holds the divider of chapter 8, with a check of its parameter:

```si ch10/counters/divider.si
// Chapter 10: the package `counters`, a directory with one file. A path of another package names only an item with `pub`.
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

The file has one new word. `pub` makes an item public: another package can name it. The constant `MAX` and the module `Divider` are public. The function `fits` has no `pub`, so it is private to the package. `pub` stands before `const`, `type`, `struct`, `enum`, `fn`, `comptime fn`, `module`, and `extern module`. The fields of a `pub struct` and the variants of a `pub enum` are public with their item.

Nothing in the directory gives the name or the version of the package. The dependency map gives them.

## The dependency map

The compiler does not search for a package. It reads one file that lists each package of the design: the **dependency map**. [`blink.deps`](../../tests/source/book/ch10/blink.deps) is the map of the first example:

```si ch10/blink.deps
(deps
  (root (aliases (counters 0)))
  (package 0 "counters" "1.0.0" "path+counters" 05ac3ba607dc833864c0dc0939f67a8c7811f69d4d93732f91f08b3c46b9dcc5 "counters/" (aliases)))
```

The map has one `package` entry for each package. The fields of an entry are these, in order:

| Field | Example | Meaning |
| -- | -- | -- |
| The index | `0` | The number of the entry. The entries count from 0, in the order of the map |
| The name | `"counters"` | The name of the package in an emitted name and in a message |
| The version | `"1.0.0"` | Three numbers with dots. A suffix such as `-rc1` can follow |
| The source | `"path+counters"` | A text that tells where the package comes from |
| The digest | 64 hexadecimal digits | The SHA-256 of the members of the package. The next section shows how to compute it |
| The path | `"counters/"` | The directory of the package, relative to the directory of the map. The last `/` marks a directory |
| The alias table | `(aliases)` | The packages that this package can import. `counters` imports none |

The entry `root` comes first. It has only an alias table, for the **root package**: the package of the file on the command line. A later section gives a directory as the root. `(counters 0)` lets the root import the package with the index 0 under the name `counters`.

### The digest of a directory

The digest covers the names and the bytes of each member. Its input is the **listing** of the directory: one line for each member, sorted by the bytes of the names. A line holds the SHA-256 of the member, two spaces, and the name of the member. The digest is the SHA-256 of the listing. A POSIX shell computes both:

```sh
(cd tests/source/book/ch10/counters && export LC_ALL=C && sha256sum -- [a-z]*.si)
(cd tests/source/book/ch10/counters && export LC_ALL=C && sha256sum -- [a-z]*.si) | sha256sum
```

```text
59eef123f38d1365d29602b3654b0b71d7b94cd59b055b81e1584bef40da988c  divider.si
05ac3ba607dc833864c0dc0939f67a8c7811f69d4d93732f91f08b3c46b9dcc5  -
```

The first command prints the listing, and the second command prints the digest. Each command runs in a subshell, so your shell stays in its directory. `LC_ALL=C` makes the shell sort the names by their bytes, as the compiler does. Without it, the shell sorts the names in the rules of your language, and the digest can differ.

The map fixes the files of a design. A search path gives the file that it finds first, and that file can differ from one computer to the next. The map names each package, and the digest names the bytes of each member. Thus an edit of a member, a new member, a member that you delete, and a new name of a member each change the digest. A package that changed after the author wrote the map stops the build.

The other form is a **package file**: a package of exactly one file. A path without the last `/` names it. Its digest is the SHA-256 of the bytes of the file, as `sha256sum` prints it. The package `base` of a later section and the contract package of chapter 12 have this form. A package file has no members, so the rules of the next sections for members do not apply to it.

The four values name, version, source, and digest are the identity of a package. The compiler checks the digest against the files. It does not check the source text: it trusts it.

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

The path does not name the member `divider.si`. A user of a package names a public item directly below the package, whichever member declares it. A later section gives the reason.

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
    (inst phase counters$1_0_0r$0ha2463defc54d7ecd$Divider$4 (clock$0clk clock$0clk) (clock$0rst clock$0rst) (enable enable))
    (assign on (icmp uge phase.value (const 4 2))))
  (module counters$1_0_0r$0ha2463defc54d7ecd$Divider$4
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

Each file resolves its names on its own. The module `Divider` calls `fits` and reads `MAX` without a path, because they are items of its own file. The root file does not see them without a path, and it can declare its own `fits`. Only the prelude is common to each file.

## The emitted names of a package

Chapter 4 said that each instantiation becomes one module of the output, and that its name is the emitted name. `Blink` is a module of the root, so it keeps its bare name. The divider has a longer name, `counters$1_0_0r$0ha2463defc54d7ecd$Divider$4`. The three fields before `Divider` are the **package prefix**:

- `counters` is the name of the package.
- `1_0_0r` is the version `1.0.0`.
- `0ha2463defc54d7ecd` is a digest of the identity of the package: its name, its version, its source, and the digest of its members.

SystemVerilog has one namespace for all modules of a design. A design can hold two packages that each have a module `Fifo`. It can also hold two versions of one package, when two of its dependencies need different versions. The prefix keeps each of these modules apart, and the compiler adds it to each module of a dependency. This step is **uniquification**.

The digest of the members is a part of the identity. A change of one byte of `counters/divider.si` thus changes the prefix of each module of the package. Do not write an emitted name of a dependency into a script. Read it from the name map, which a later section shows.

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

## A package with more than one file

One file is enough for a small package. A real package grows. The first port of the Rocket core into the library was one file with about 3,000 lines and ten modules. In one file, three problems grow with the size:

- All items share one namespace. Each name must be unique in the whole file, so names get prefixes, as `pmp_hit` and `csr_exists` in that file.
- A reader cannot see from a name where its item is.
- A ported module cannot keep the license of its own upstream file.

Thus each member of a package directory is a namespace of its own. The package `timer` builds a counter of seconds from two dividers of `counters`. It has two members. [`timer/time.si`](../../tests/source/book/ch10/timer/time.si) holds the value of the time and the bound of each digit:

```si ch10/timer/time.si
// Chapter 10: a file of the package `timer`. It holds the time value and the bound of each digit.
pub struct Time {
    ones: UInt[4],
    tens: UInt[4],
}
const ONES: Nat = 10;
const TENS: Nat = 6;
```

[`timer/seconds.si`](../../tests/source/book/ch10/timer/seconds.si) holds the module:

```si ch10/timer/seconds.si
// Chapter 10: a file of the package `timer`. It counts the seconds with two dividers of the package `counters`.
import counters as c;
pub module Seconds() {
    input enable: Bool;
    output now: time::Time;
    output minute: Bool;
    instance ones = c::Divider(time::ONES);
    instance tens = c::Divider(time::TENS);
    ones.enable := enable;
    tens.enable := ones.tick;
    now := time::Time { ones: ones.value, tens: tens.value };
    minute := tens.tick;
}
```

### Each file is a namespace

A **namespace** is a set of item names in which each name is unique. Each member is a namespace, and the **stem** of the member is its name: the file name without `.si`. Thus `time.si` gives the namespace `time`. These rules apply in a package directory:

- An item of the own member needs no path. `seconds.si` names `Seconds` without a path.
- An item of another member needs the path `stem::x`. `seconds.si` writes `time::Time` and `time::ONES`. It needs no `import` for them.
- `pub` does not matter inside the package. `ONES` has no `pub`, and `seconds.si` names it.
- Two members can each declare an item with one name. `seconds.si` can declare its own `ONES`, and `ONES` and `time::ONES` are then two items. Two modules and two `pub` items are the exceptions, as the next section shows.
- An enum of another member gives a path of three parts. An enum `Phase` of a member `muldiv.si` has the variant path `muldiv::Phase::Ready`.

The struct `Time` has two fields of one type, so `seconds.si` builds its value with the record literal of chapter 5. A path can stand before the braces, as in `time::Time { ones: ones.value, tens: tens.value }`.

The first part of a path is its **head**. The head names an import alias, a stem of the package, an enum of the file, or the built-in package `std`, in this order. It never names a local, a parameter, a port, or an instance, because these have no items. Thus an instance with the name `time` and the path `time::Time` can stand in one module.

### `pub` exports a flat name

`pub` puts an item at the top of its package. A user of `timer` writes `t::Time` and `t::Seconds`, and never the member: [`member.si`](../../tests/source/book/ch10/member.si) tries `t::time::Time`.

```si ch10/member.si
// Chapter 10: a user of a package names a `pub` item without the file of the item.
// TOP Clock()
// DEPS watch.deps
import timer as t;
module Clock() {
    input enable: Bool;
    // expected-error S003 @+2
    // expected-message: `time` is a file of the package `timer`; an importer names a `pub` item without its file, as in `t::Name`
    output now: t::time::Time;
    instance seconds = t::Seconds();
    seconds.enable := enable;
    now := seconds.now;
}
```

The message says that `time` is a file of `timer`, and it shows the path that a user writes.

For a user, the package has items and no members. Thus the author can move an item to another member, and no user of the package breaks. The flat names give two rules:

- Each `pub` name is unique in the package.
- Each module name is unique in the package, with or without `pub`. The emitted name of a module has no field for the member, so two modules of one name would get one emitted name.

Give a `pub` item a name that is clear alone, because its user does not see the member.

### Each file has its own imports

An `import` binds its alias only in its own member. `seconds.si` imports `counters` as `c`, and `time.si` imports nothing. If `time.si` needs `counters`, it has its own `import` line. The `import` names a dependency of the alias table of the package, as for a root file. Two members can use one alias name for two different dependencies, because each member shows its imports at its top.

An `import` does not export the package that it names. An import alias is not an item, so no path names it. A user of `timer` cannot name `counters` through `t`: the path `t::c::Divider` gets the message that `timer` has no item `c`. If the user needs `counters`, the user imports it, and the map gives the user an alias for it.

## A design from two packages

A package can have dependencies of its own. The package `timer` imports `counters`. [`watch.deps`](../../tests/source/book/ch10/watch.deps) has an entry for each of the two packages:

```si ch10/watch.deps
(deps
  (root (aliases (counters 0) (timer 1)))
  (package 0 "counters" "1.0.0" "path+counters" 05ac3ba607dc833864c0dc0939f67a8c7811f69d4d93732f91f08b3c46b9dcc5 "counters/" (aliases))
  (package 1 "timer" "0.3.0" "path+timer" 17909c9da7f3af16a4b22805e3e7420b923ebae600af67f44666a9333278c2a8 "timer/" (aliases (counters 0))))
```

Each package has its own alias table. The entry of `timer` ends with `(aliases (counters 0))`, so the `import` in `timer/seconds.si` resolves to the package 0. The table of the root names both packages, because the root file imports both. A package sees only the packages of its own table. If the root table had no `counters`, `timer` could still import it, and the root could not.

The digest of `timer` covers both members:

```sh
(cd tests/source/book/ch10/timer && export LC_ALL=C && sha256sum -- [a-z]*.si)
(cd tests/source/book/ch10/timer && export LC_ALL=C && sha256sum -- [a-z]*.si) | sha256sum
```

```text
1d9f1291b3ab8d0c350ae8fd0daa589411311074cb50210743c08e3969d00c4f  seconds.si
ffc5c6f8338f0d384a01997fad80369b94a601c251c9708765bb69b5ab337649  time.si
17909c9da7f3af16a4b22805e3e7420b923ebae600af67f44666a9333278c2a8  -
```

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

The output `seconds` has the type `t::Time`, a struct of the package `timer`. The package `counters` is in the design two times: `Watch` imports it, and `timer/seconds.si` imports it too. Both imports lead to the same entry of the map, so they name the same package. `Watch` names `counters` only through its own alias `c`, never through `t`.

### The name map

The command `names` prints the name map of chapter 4:

```sh
silicon names tests/source/book/ch10/watch.si --top 'Watch()' --deps tests/source/book/ch10/watch.deps
```

```text
(module Watch root Watch () root 6 1)
(module counters$1_0_0r$0ha2463defc54d7ecd$Divider$10 (package "counters" "1.0.0" "path+counters" 05ac3ba607dc833864c0dc0939f67a8c7811f69d4d93732f91f08b3c46b9dcc5) Divider ((int 10)) "counters/divider.si" 6 5)
(module counters$1_0_0r$0ha2463defc54d7ecd$Divider$6 (package "counters" "1.0.0" "path+counters" 05ac3ba607dc833864c0dc0939f67a8c7811f69d4d93732f91f08b3c46b9dcc5) Divider ((int 6)) "counters/divider.si" 6 5)
(module timer$0_3_0r$0h95956741fe0dc408$Seconds (package "timer" "0.3.0" "path+timer" 17909c9da7f3af16a4b22805e3e7420b923ebae600af67f44666a9333278c2a8) Seconds () "timer/seconds.si" 3 5)
```

A line starts with the word `module`, and seven fields follow. Chapter 4 left two of them without an explanation, because each was the word `root` there:

1. The emitted name.
2. The package of the module: `root` for the root package, or the full identity of a package of the map.
3. The name of the module in the source.
4. The arguments of the instantiation.
5. The file of the module: `root` for the root file, or the path of its file. For a member, the path is the path of the directory in the map, then the name of the member, as in `"timer/seconds.si"`.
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
module counters$1_0_0r$0ha2463defc54d7ecd$Divider$10(
module counters$1_0_0r$0ha2463defc54d7ecd$Divider$6(
module timer$0_3_0r$0h95956741fe0dc408$Seconds(
module Watch(
```

The SystemVerilog has the four modules of the name map, with the same names. `out/watch.names` holds the lines that `names` printed. A debug tool or a constraint script reads that file to find the module `Divider` of the package `counters`.

## A directory as the root

The root of a command can be a directory too: a **root directory**. Its members are the members of the root package. A path that ends with `/` names the directory. With a root directory, you can compile and test a package alone, without a root file that imports it. This command compiles `timer` as the root:

```sh
silicon elab tests/source/book/ch10/timer/ --top 'Seconds()' --deps tests/source/book/ch10/watch.deps
```

```text
(design Seconds
  (module Seconds
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output minute (bits 1))
    (output now$ones (bits 4))
    (output now$tens (bits 4))
    (inst ones counters$1_0_0r$0ha2463defc54d7ecd$Divider$10 (clock$0clk clock$0clk) (clock$0rst clock$0rst) (enable enable))
    (inst tens counters$1_0_0r$0ha2463defc54d7ecd$Divider$6 (clock$0clk clock$0clk) (clock$0rst clock$0rst) (enable ones.tick))
    (assign minute tens.tick)
    (assign now$ones ones.value)
    (assign now$tens tens.value))
  (module counters$1_0_0r$0ha2463defc54d7ecd$Divider$10
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output tick (bits 1))
    (output value (bits 4))
    (reg count (bits 4) clock$0clk (reset sync clock$0rst (const 4 0)))
    (let last (bits 1) (icmp eq count (const 4 9)))
    (next count (mux enable (mux last (const 4 0) (add count (const 4 1))) count))
    (assign tick (and enable last))
    (assign value count))
  (module counters$1_0_0r$0ha2463defc54d7ecd$Divider$6
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output tick (bits 1))
    (output value (bits 4))
    (reg count (bits 4) clock$0clk (reset sync clock$0rst (const 4 0)))
    (let last (bits 1) (icmp eq count (const 4 5)))
    (next count (mux enable (mux last (const 4 0) (add count (const 4 1))) count))
    (assign tick (and enable last))
    (assign value count)))
```

`Seconds` is now a module of the root, so it has a bare emitted name. The member `seconds.si` imports `counters`, so the root needs that alias. The `root` entry of `watch.deps` gives it. The root has no entry in the map, so no digest covers the root directory. `watch.deps` still lists `timer/` as the package 1, and the command checks the digest of that entry, as it does for each entry of the map.

`pub` has no effect in a root directory, as in a root file. Thus the rule of unique `pub` names does not apply there, but the rule of unique module names does. The top selection names a module by its name, whichever member declares it. Another name is a usage error. For the top `Nope()`, its text is "`Nope` is not a module of the root directory".

The command `eval` takes a root directory too. A root directory has no flat names, so the expression names an item of a member with its stem:

```sh
silicon eval tests/source/book/ch10/timer/ 'time::Time { ones: 1, tens: 2 }' --deps tests/source/book/ch10/watch.deps
```

```text
(record (struct root time::Time ()) ((uint 4 1) (uint 4 2)))
```

The serialization of an item of a member holds its stem, here `time::Time`. A name without the stem is not declared:

```sh
silicon eval tests/source/book/ch10/timer/ 'ONES' --deps tests/source/book/ch10/watch.deps
```

```text
error[S003]: 1:1: `ONES` is not declared
```

The expression is text of the command line, not of a file. Thus the error line has no file, only the line and the column in the expression.

## The errors of packages

An error line in a root file has no file name, as in each earlier chapter. An error line in any other file names that file. A member of a root directory gives its name, for example `seconds.si:8:38`. A member of a package directory gives the path of the directory in the map, then the name of the member, for example `timer/seconds.si:8:38`.

### A message names an item as you write it

When the error is in a member of the root, a message names an item in the form that this member can write. A file of a dependency reads each name as a file outside the package. [`package_name.si`](../../tests/source/book/ch10/package_name.si) binds the time to a count of minutes:

```si ch10/package_name.si
// Chapter 10: a message names an item of a package with the name of the package in the map, not with the import alias.
// TOP Watch()
// DEPS watch.deps
import timer as t;
module Watch() {
    input enable: Bool;
    output minutes: UInt[4];
    instance low = t::Seconds();
    low.enable := enable;
    // expected-error S010 @+2
    // expected-message: expected UInt[4], but the value is hardware timer::Time
    minutes := low.now;
}
```

The message says `timer::Time`, not `t::Time`. The alias `t` belongs to one file, and the name of the package in the map is the same in each file. These are the forms:

| The error is in | The item is in | The message writes |
| -- | -- | -- |
| A member of the root | The same member | `Time` |
| A member of the root | Another member of the root | `time::Time` |
| Any file | A package of the map | `timer::Time`, with the name of the package and no member |
| Any file | Two items of one package that print one text | `timer::clock::Time` and `timer::time::Time` |

The last row adds the member only when two different items would print one text. An error in a file of a dependency also prints the items of its own package with the package name. Thus an error in `timer/seconds.si` prints `timer::Time`, not `time::Time`.

### A changed member

[`stale.si`](../../tests/source/book/ch10/stale.si) is the first example with another map, [`stale.deps`](../../tests/source/book/ch10/stale.deps). That map has a digest of zeros in the place of the digest of `counters/`:

```si ch10/stale.deps
(deps
  (root (aliases (counters 0)))
  (package 0 "counters" "1.0.0" "path+counters" 0000000000000000000000000000000000000000000000000000000000000000 "counters/" (aliases)))
```

```si ch10/stale.si
// Chapter 10: the map holds the digest of each package. This map has a wrong digest for the directory `counters/`.
// TOP Blink()
// DEPS stale.deps
// expected-error S023 @-1
// expected-message: the files of `counters/` have the digest 05ac3ba607dc833864c0dc0939f67a8c7811f69d4d93732f91f08b3c46b9dcc5, but the map gives 0000000000000000000000000000000000000000000000000000000000000000; lock the packages again, or restore the files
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
error[S023]: 3:49: the files of `counters/` have the digest 05ac3ba607dc833864c0dc0939f67a8c7811f69d4d93732f91f08b3c46b9dcc5, but the map gives 0000000000000000000000000000000000000000000000000000000000000000; lock the packages again, or restore the files
```

`S023` is the code of the rule of the dependency map. The position `3:49` is a line and a column of the map, not of the source file: it is the place of the digest. The directive of the test thus names the line 3, one line above itself. The compiler checks the map and each package of the map before it parses the source. You get this error each time you edit, add, delete, or rename a member. Compute the digest again, and put it into the map.

### A package that the table does not name

[`unknown.si`](../../tests/source/book/ch10/unknown.si) imports `timer`, but its map is `blink.deps`, which gives the root only `counters`:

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

A command without `--deps` gives this error too. The directory `timer/` exists, but a directory on the disk is not a dependency. Only the map makes it one.

### Errors in the files of a package

A package with an error cannot be an example of this book, because each package of the examples must compile. Thus the next errors show an edit of `timer` and the error line. For each edit, compute the digest of `timer/` again and put it into the map. Else the error is `S023`.

**No item in the file.** `seconds.si` writes `time::TEN` in place of `time::TENS`:

```text
error[S003]: timer/seconds.si:8:38: the file `timer/time.si` has no item `TEN`; use an item that `timer/time.si` declares
```

**An alias of another member.** The last line of `time.si` is `const LIMIT: Nat = c::MAX;`. The alias `c` belongs to `seconds.si`, so `time.si` has no `c`:

```text
error[S003]: timer/time.si:8:20: `c` is not an enum, an import, or a file of this package, so `c::MAX` names nothing; use the name of an enum, an import, or a file
```

**A namespace name taken.** `seconds.si` gets the line `import counters as time;` as its line 2. The alias `time` hides no member: it is an error, because the head `time` then has two meanings.

```text
error[S002]: timer/seconds.si:2:20: `time` is the name of the file `timer/time.si` of this package; rename the import alias or the enum
```

**A module name twice.** A third member `clock.si` declares a module `Seconds` without `pub`:

```text
// A second module with the name of a module of `seconds.si`.
module Seconds() {
    output minute: Bool;
    minute := false;
}
```

The error is at the later of the two modules in member order, the order of the bytes of the file names. `2:8` is the name `Seconds` in `clock.si`:

```text
error[S002]: timer/seconds.si:3:12: the module `Seconds` is declared here and in `timer/clock.si` at 2:8; a package has one module of each name, so rename one module
```

**An exported name twice.** The member `clock.si` has this text in place of the module:

```text
// A second time type and a second bound.
pub struct Time {
    hours: UInt[5],
}
const TENS: Nat = 6;
```

The two constants `TENS` are valid, because they have no `pub`. The two structs `Time` are not:

```text
error[S002]: timer/time.si:2:12: `Time` is `pub` here and in `timer/clock.si` at 2:12; a package exports each name once, so rename one of the two items
```

The error is again at the later of the two items in member order.

**A file name that is no member name.** A member has the name `Clock.si`. A member name has lowercase letters, digits, and `_`, so the command stops before it parses a file. This is a usage error with the exit code 2, as for a file that does not exist. The two front ends can print different texts for it. The command runs in the directory `tests/source/book/ch10`, so the path in the text is relative to it:

```sh
cd tests/source/book/ch10
silicon elab watch.si --top 'Watch()' --deps watch.deps
```

```text
silicon: timer/Clock.si: `Clock.si` is not a member name: use lowercase letters, digits, `_`, and `.si`, and no keyword, `std`, or `lib` (rule 3)
```

## How to lay out a package

These rules agree with [the hardware style guide](../guide/hardware-style.md#file-and-section-structure-of-a-package):

- Give each module its own member, with the records, the constants, and the functions that only it uses. A ported module keeps the license of its upstream file in its first line.
- Put the records and the constants that two or more members use into a member of their own, as `time.si` does.
- Name a member with lowercase letters, digits, and `_`, for example `csr.si`. The stem is not a keyword, `std`, or `lib`, and it has at most 64 bytes. The name `lib` stays free for a later file of the package surface.
- Mark only the interface with `pub`. Give each `pub` item a name that is clear without its member.
- Do not give an import alias or an enum the name of a member.

The compiler reads only some files of the directory:

- A file whose name starts with `.` or `_` is no member, for example `_draft.si` or `.#csr.si` of an editor.
- Each other file whose name ends with `.si`, in any case, is a member. Thus `Clock.SI` is a member, and its name is an error. Other files, such as `README.md`, do not count.
- A member is a regular file. Each link in the directory is an error, except a link whose name starts with `.` or `_`.
- The directory has at least one member.
- A subdirectory with a `.si` file is an error. Nested namespaces are not a part of the language today.

## The package `base`

The repository holds the first package of a standard library, [`lib/base/`](../../lib/base/README.md). Its name is `base`. It is a package file: one file of Silicon source, `lib/base/lib.si`. A design gets it only when its dependency map names it. The compiler does not add it to a design.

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

A receiver call names a function of the package by a path. [`fields.si`](../../tests/source/book/ch10/fields.si) reverses the bits of an instruction word and of one field of it:

```si ch10/fields.si#fields
import base as b;
module Fields() domains() {
    input insn: UInt[32];
    output mirrored: UInt[32];
    output rd_mirrored: UInt[5];
    mirrored := insn.b::reverse();
    rd_mirrored := insn[11:7].b::reverse();
}
```

`insn.b::reverse()` is `b::reverse(insn)`, the short call that leaves out the width of `insn`. A chain reads from left to right: `rd_mirrored` takes the bits 11 to 7 of `insn`, then reverses that field. The nested form `b::reverse(insn[11:7])` reads from the inside out.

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
- A manifest that lists the exported namespaces of a package, and an `import` of one namespace, such as `import pkg::m as x;`. Here, a package exports its `pub` items flat, and an `import` with a path of more than one part is the error `S004` (section 5.6).
- A private item of the proposal is private to its file. Here, an item without `pub` is visible in each member of its package.
- Wildcard imports, exports of an import, and editions.
- A check of the source text of a package entry, and a rule against a private type in a public signature.
- An extern with parameters, and an extern port of an aggregate type or with a family key. Section 5.6 also rejects an `as` key on an extern port.
- A file with the implementation of an extern, and a model of an extern for the simulation.

## The errors of this chapter

| Code | Rule | Example |
| -- | -- | -- |
| `S002` | A module name and a `pub` name are unique in a package, and no import alias or enum has the name of a member | None: the section [Errors in the files of a package](#errors-in-the-files-of-a-package) shows the messages |
| `S003` | A path names a public item, an `import` names an alias, and a key names an entry | `private.si`, `member.si`, `unknown.si`, `ram_key.si` |
| `S010` | The type rule of chapter 2. Its message names an item of a package with the name of the package | `package_name.si` |
| `S023` | The dependency map agrees with the files and the directories that it names | `stale.si` |

Chapter 11 gives a module more than one clock, and it uses an extern for the one place where two clocks meet.
