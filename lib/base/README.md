# The package `base`

`base` is the first package of the Silicon standard library. It holds the helpers that most designs need:

- The selection of an array element by a signal.
- The update of one element of a register array.
- Priority helpers and one-hot helpers.
- Static helpers for widths.

The package is one file of Silicon source, [`lib.si`](lib.si). It adds nothing to the language. Each function is a helper that builds its hardware in the module that calls it.

The version is 0.1.0. The contract of a function can change until the version 1.0.

## Use

The compiler does not ship the package. Name it in the dependency map of your design, as you name each other package. [`../base.deps`](../base.deps) is the map that the tests of the package use:

```text
(deps
  (root (aliases (base 0)))
  (package 0 "base" "0.1.0" "path+base" DIGEST "base/lib.si" (aliases)))
```

`DIGEST` is the SHA-256 of `lib.si`, as `sha256sum lib/base/lib.si` prints it. The path of the file is relative to the directory of the map, and it cannot leave that directory. Thus keep your map in a directory above the file, or copy the directory `base` into your project.

A root file imports the package and names a function with a path:

```text
import base as b;
module Pick() domains() {
    input taps: [UInt[8]; 4];
    input index: UInt[2];
    output y: UInt[8];
    y := b::select(UInt[8], 2, taps, index);
}
```

[Chapter 10 of the book](../../doc/book/10-packages.md#the-package-base) has tested examples.

## Conventions

- The static parameters come first: the element type `T`, then the length `N`, then the width `W` of the index. The language does not infer a static argument, so each call gives them.
- A function has `N` and `W` only when both carry information. Where one follows from the other, the type of a parameter or of the result computes it.
- A set of flags has the type `[Bool; N]`. The flag `i` belongs to the element `i`.
- Each function has a defined result for each input. This file states the result for an index out of range and for each value of the flags.
- A tuple type is not an argument: `b::select((Bool, UInt[8]), 1, pairs, bit)` is `S010` with the message `expected Type, but the value is (Type, Type)`. Give the tuple type a name with `type Pair = (Bool, UInt[8]);` and pass `Pair`.
- `select`, `select_or`, `priority_select`, and `priority_encode` declare wires in the module that calls them. A `const` and a type thus cannot call them: that call is the error `S016`. A static index selects an element without a function, as `items[2]` does.

## Static helpers

| Function | Result |
| -- | -- |
| `comptime fn log2_ceil(n: Nat) -> Nat` | The smallest `k` with `2^k >= n`. `n` is at least 1, and 0 is `S014` |
| `comptime fn is_power_of_two(n: Nat) -> Bool` | True when `n` is 1, 2, 4, 8, and so on. It is false for 0 |
| `comptime fn index_width(n: Nat) -> Nat` | The width of an index of `n` elements: `log2_ceil(n)`, but 1 for `n` at 1 |

A width is at least 1, so an array of one element has an index of one bit. `UInt[b::index_width(N)]` is the type of an index of a module with the length `N` as a parameter.

## `Valid`

```text
struct Valid(comptime T: Type) { data: T, valid: Bool }
```

`Valid[T]` is a value of the type `T` with a flag. `data` has a meaning only when `valid` is true. The fields have the names of the prelude struct `ReadResponse`.

## Selection by an index

```text
fn select(comptime T: Type, comptime W: Nat, items: [T; 1 << W], index: UInt[W]) -> T
fn select_or(comptime T: Type, comptime N: Nat, comptime W: Nat, items: [T; N], index: UInt[W], default: T) -> T
```

Each function gives `items[index]`. The two names are the two policies for an index out of range:

| Function | Lengths | An index of `N` or more |
| -- | -- | -- |
| `select` | `2^W`, from the type of `items` | Not possible: each value of the index names an element |
| `select_or` | 1 to `2^W` | The result is `default` |

Use `select` when the length is a power of two. It needs no policy and no length argument. An array with another length cannot use `select`. The call is then a type error with the code `S010`, and the message names the two types: `expected [UInt[8]; 4], but the value is hardware [UInt[8]; 3]`. Use `select_or` for such an array, and also for an array of one element.

`select_or(T, N, W, items, index, items[0])` gives the element 0 for an index out of range.

`select_or` keeps `N` and `W`. An index that is wider than the length needs is a usual case. For a length of `2^k`, only such an index is out of range.

Each function builds a balanced tree of multiplexers with `log2_ceil(N)` levels. The level `k` uses the bit `k` of the index. When `W` is larger than the tree needs, one compare of the high bits selects the default.

## Update of one element

```text
fn update(comptime T: Type, comptime N: Nat, comptime W: Nat, items: [T; N], index: UInt[W], value: T, enable: Bool) -> [T; N]
```

`update` gives a copy of `items` with `value` in the place of the element `index` when `enable` is true. When `enable` is false, or when the index is `N` or more, the result is `items`. `N` is 1 to `2^W`.

A `:=` binds a whole register, so a write of one element is a function that gives the next value of the whole array:

```text
reg words: [UInt[8]; 4] = [UInt[8]; 4]();
words := b::update(UInt[8], 4, 2, words, write_index, write_data, write_enable);
read_data := b::select(UInt[8], 2, words, read_index);
```

This is a register file with a combinational read. A `mem` has a registered read.

`update` builds its result in a `let mut` local, element by element. The core IR of such a loop has `N * N` nodes. Use `update` for `N` up to 256. At 256 elements of 8 bits, the core IR has 67,338 lines, and the Lean front end needs 1.1 seconds. The function `index_to_onehot` has the same form, with 33,668 lines at `N` of 256. The emitted SystemVerilog does not have this cost: it has one line for each element.

## Priority helpers and one-hot helpers

```text
fn priority_select(comptime T: Type, comptime N: Nat, items: [T; N], flags: [Bool; N]) -> T
fn priority_encode(comptime N: Nat, flags: [Bool; N]) -> Valid[UInt[index_width(N)]]
fn onehot_to_index(comptime N: Nat, onehot: [Bool; N]) -> UInt[index_width(N)]
fn index_to_onehot(comptime N: Nat, comptime W: Nat, index: UInt[W]) -> [Bool; N]
```

`N` is at least 1.

| Function | Exactly one flag is true | No flag is true | More than one flag is true |
| -- | -- | -- | -- |
| `priority_select` | The element of the flag | The zero of the type, `T()` | The element of the lowest true flag |
| `priority_encode` | Its index, and `valid` is true | The index 0, and `valid` is false | The index of the lowest true flag |
| `onehot_to_index` | Its index | The index 0 | The OR of the indices of the flags |

`index_to_onehot` gives the flag `i` the value `index == i`. An index of `N` or more gives no true flag. `N` is 1 to `2^W`.

The widths:

- `priority_encode` and `onehot_to_index` give an index of `index_width(N)` bits. The width follows from `N`, and `resize` makes the result wider without a loss.
- `index_to_onehot` keeps `W`. A `resize` of a wide index to `index_width(N)` bits drops bits, so an index out of range then names a flag.

`priority_select` is a priority multiplexer, not a one-hot multiplexer. With a one-hot value of the flags, the two give the same result. The priority costs logic. For 64 elements of 8 bits, `priority_select` has 575 cells and a depth of 22 in Yosys. `select` has 504 cells and a depth of 6. The name `onehot_select` stays free for the cheap form, a network of AND gates and OR gates. The language cannot express that form for each element type today, because it has no OR of two values of a struct.

For an enum, the zero `T()` has the tag 0 and the payload 0. This holds also when no variant has the tag 0.

`priority_select` and `priority_encode` build a balanced tree with `log2_ceil(N)` levels. `onehot_to_index` is one OR for each bit of the index, so it is the cheap form for a value that is one-hot. Use `priority_encode` when more than one flag can be true.

## Tests

The tests of the package are the files of [`tests/source/lib/base/`](../../tests/source/lib/base). The suite `lib` runs each file in both front ends, and `cargo xtask svsim` simulates the emitted SystemVerilog of each file with a `STEP` line. A file with `expected-error` pins the error of a wrong length.

Each file names the map `lib/base.deps` in its `DEPS` line. A change of `lib.si` needs the new digest in that map.
