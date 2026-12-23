# The package `base`

`base` is the first package of the Silicon standard library. It holds the helpers that most designs need:

- The selection of an array element by a signal.
- The update of one element of a register array.
- One-hot helpers.
- Static helpers for widths.

The package is one file of Silicon source, [`lib.si`](lib.si). It adds nothing to the language. Each function is a helper that builds its hardware in the module that calls it.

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
    y := b::select(UInt[8], 4, 2, taps, index);
}
```

[Chapter 10 of the book](../../doc/book/10-packages.md#the-package-base) has a tested example of a root file. [Appendix C of the book](../../doc/book/C-base.md) has a tested example for each function.

## Conventions

- The static parameters come first, in this order: the element type `T`, the length `N`, and the width `W` of the index. The language does not infer a static argument, so each call gives them.
- An index has the type `UInt[W]`. Each function checks `N` against `W` with a `static_assert`, and the message gives the two values.
- A one-hot value has the type `[Bool; N]`. The flag `i` belongs to the element `i`.
- Each function is correct for each input. This file states the result for an index out of range and for a value that is not one-hot.
- `select`, `select_or`, `select_or_first`, `onehot_select`, and `priority_encode` declare wires in the module that calls them. A `const` and a type thus cannot call them: that call is the error `S016`. A static index selects an element without a function, as `items[2]` does.

## Static helpers

| Function                                      | Result                                                                    |
| --------------------------------------------- | ------------------------------------------------------------------------- |
| `comptime fn log2_ceil(n: Nat) -> Nat`        | The smallest `k` with `2^k >= n`. `n` is at least 1, and 0 is `S014`      |
| `comptime fn is_power_of_two(n: Nat) -> Bool` | True when `n` is 1, 2, 4, 8, and so on. It is false for 0                 |
| `comptime fn index_width(n: Nat) -> Nat`      | The width of an index of `n` elements: `log2_ceil(n)`, but 1 for `n` at 1 |

A width is at least 1, so an array of one element has an index of one bit. `UInt[b::index_width(N)]` is the type of an index of a module with the length `N` as a parameter.

## Selection by an index

```text
fn select(comptime T: Type, comptime N: Nat, comptime W: Nat, items: [T; N], index: UInt[W]) -> T
fn select_or(comptime T: Type, comptime N: Nat, comptime W: Nat, items: [T; N], index: UInt[W], default: T) -> T
fn select_or_first(comptime T: Type, comptime N: Nat, comptime W: Nat, items: [T; N], index: UInt[W]) -> T
```

Each function gives `items[index]`. The three names are the three policies for an index out of range:

| Function          | Lengths            | An index of `N` or more                                |
| ----------------- | ------------------ | ------------------------------------------------------ |
| `select`          | `N` equal to `2^W` | Not possible: each value of the index names an element |
| `select_or`       | 1 to `2^W`         | The result is `default`                                |
| `select_or_first` | 1 to `2^W`         | The result is `items[0]`                               |

Use `select` when the length is a power of two. It needs no policy, and a wrong length is the error `S014`. An array of one element has no index type without a value out of range, so it needs one of the other two functions.

Each function builds a balanced tree of multiplexers with `log2_ceil(N)` levels. The level `k` uses the bit `k` of the index. When `W` is larger than the tree needs, one compare of the high bits selects the default. The tree is thus as small for an index of 16 bits as for an index of the smallest width.

## Update of one element

```text
fn update(comptime T: Type, comptime N: Nat, comptime W: Nat, items: [T; N], index: UInt[W], value: T, enable: Bool) -> [T; N]
```

`update` gives a copy of `items` with `value` in the place of the element `index` when `enable` is true. When `enable` is false, or when the index is `N` or more, the result is `items`. `N` is at most `2^W`.

A `:=` binds a whole register, so a write of one element is a function that gives the next value of the whole array:

```text
reg words: [UInt[8]; 4] = [UInt[8]; 4]();
words := b::update(UInt[8], 4, 2, words, write_index, write_data, write_enable);
read_data := b::select(UInt[8], 4, 2, words, read_index);
```

This is a register file with a combinational read. A `mem` has a registered read.

`update` builds its result in a `let mut` local, element by element. The core IR of such a loop has `N * N` nodes, so use `update` for a small array. `index_to_onehot` has the same cost. The emitted SystemVerilog does not have it: it has one line for each element.

## One-hot helpers

```text
fn onehot_select(comptime T: Type, comptime N: Nat, items: [T; N], onehot: [Bool; N]) -> T
fn priority_encode(comptime N: Nat, comptime W: Nat, flags: [Bool; N]) -> Encoded[W]
fn onehot_to_index(comptime N: Nat, comptime W: Nat, onehot: [Bool; N]) -> UInt[W]
fn index_to_onehot(comptime N: Nat, comptime W: Nat, index: UInt[W]) -> [Bool; N]
struct Encoded(comptime W: Nat) { index: UInt[W], valid: Bool }
```

`N` is 1 to `2^W` where a function has a `W`.

| Function          | Exactly one flag is true       | No flag is true                   | More than one flag is true          |
| ----------------- | ------------------------------ | --------------------------------- | ----------------------------------- |
| `onehot_select`   | The element of the flag        | The zero of the type, `T()`       | The element of the lowest true flag |
| `priority_encode` | Its index, and `valid` is true | The index 0, and `valid` is false | The index of the lowest true flag   |
| `onehot_to_index` | Its index                      | The index 0                       | The OR of the indices of the flags  |

`index_to_onehot` gives the flag `i` the value `index == i`. An index of `N` or more gives no true flag.

`onehot_select` and `priority_encode` build a balanced tree with `log2_ceil(N)` levels. `onehot_select` works for each element type, so it is a tree of multiplexers. It cannot be a network of AND gates and OR gates, because the language has no OR of two values of a struct. `onehot_to_index` is one OR for each bit of the index, so it is the cheap form for a value that is one-hot. Use `priority_encode` when more than one flag can be true.

## Tests

The tests of the package are the examples of appendix C, the files of [`tests/source/book/base/`](../../tests/source/book/base). The suite `book` runs each file in both front ends, and `cargo xtask svsim` simulates its emitted SystemVerilog. The files `base_*.si` of [`tests/source/check/`](../../tests/source/check) pin the message of each `static_assert`.

Each file names the map `lib/base.deps` in its `DEPS` line. A change of `lib.si` needs the new digest in that map.
