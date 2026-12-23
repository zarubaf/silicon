# Appendix C: The package `base`

This appendix shows each function of the package `base` in a tested example. [Chapter 10](10-packages.md#the-package-base) tells you what the package is and how a dependency map names it. [The README of the package](../../lib/base/README.md) gives the signature and the contract of each function.

The examples are in [`tests/source/book/base/`](../../tests/source/book/base). Each example is also a test of the package. Its source vectors cover the edges of a function, for example the last index and an index out of range. The text below gives the results of some of these vectors.

Each call starts with the static arguments. `T` is the element type, `N` is the length, and `W` is the width of the index. The language does not infer them.

## Static helpers

[`static.si`](../../tests/source/book/base/static.si) uses the three static helpers in a module with the length `N` as a parameter:

```si base/static.si#static
import base as b;
module Static(comptime N: Nat) domains() {
    input items: [UInt[8]; N];
    input index: UInt[b::index_width(N)];
    output y: UInt[8];
    output levels: UInt[8];
    output exact: Bool;
    y := b::select_or_first(UInt[8], N, b::index_width(N), items, index);
    levels := b::log2_ceil(N);
    exact := b::is_power_of_two(N);
    static_assert(b::log2_ceil(1) == 0, "log2_ceil(1)");
    static_assert(b::log2_ceil(2) == 1, "log2_ceil(2)");
    static_assert(b::log2_ceil(5) == 3, "log2_ceil(5)");
    static_assert(b::log2_ceil(8) == 3, "log2_ceil(8)");
    static_assert(b::log2_ceil(9) == 4, "log2_ceil(9)");
    static_assert(b::log2_ceil(256) == 8, "log2_ceil(256)");
    static_assert(b::log2_ceil(257) == 9, "log2_ceil(257)");
    static_assert(b::log2_ceil((1 << 100) + 1) == 101, "log2_ceil above 64 bits");
    static_assert(b::is_power_of_two(1), "is_power_of_two(1)");
    static_assert(b::is_power_of_two(8), "is_power_of_two(8)");
    static_assert(b::is_power_of_two(1024), "is_power_of_two(1024)");
    static_assert(!b::is_power_of_two(0), "is_power_of_two(0)");
    static_assert(!b::is_power_of_two(6), "is_power_of_two(6)");
    static_assert(!b::is_power_of_two(1023), "is_power_of_two(1023)");
    static_assert(b::index_width(1) == 1, "index_width(1)");
    static_assert(b::index_width(2) == 1, "index_width(2)");
    static_assert(b::index_width(3) == 2, "index_width(3)");
    static_assert(b::index_width(5) == 3, "index_width(5)");
    static_assert(b::index_width(16) == 4, "index_width(16)");
    static_assert(b::index_width(17) == 5, "index_width(17)");
}
```

- `log2_ceil(n)` gives the smallest `k` with `2^k >= n`. It works on integers of each size.
- `is_power_of_two(n)` is true for 1, 2, 4, and so on.
- `index_width(n)` gives the width of an index of `n` elements. It is `log2_ceil(n)`, but 1 for one element, because a width is at least 1.

The top selection of the example is `Static(5)`. The index then has 3 bits, and the indices 5 to 7 name no element. `select_or_first` gives the element 0 for them.

## `select`

`select(T, N, W, items, index)` gives `items[index]`. [`select.si`](../../tests/source/book/base/select.si) selects from arrays of 4, 2, and 16 elements:

```si base/select.si#select
import base as b;
module Select() domains() {
    input bytes: [UInt[8]; 4];
    input index: UInt[2];
    input pair: [Bool; 2];
    input bit: UInt[1];
    input table: [UInt[8]; 16];
    input deep: UInt[4];
    output byte: UInt[8];
    output flag: Bool;
    output entry: UInt[8];
    byte := b::select(UInt[8], 4, 2, bytes, index);
    flag := b::select(Bool, 2, 1, pair, bit);
    entry := b::select(UInt[8], 16, 4, table, deep);
}
```

`select` accepts only a length of `2^W`. Each value of the index then names an element, so the function needs no rule for an index out of range. The function builds a balanced tree of multiplexers: the 16 elements of `table` give 4 levels.

The element type is the first argument. [`select_types.si`](../../tests/source/book/base/select_types.si) selects a number of 100 bits, a struct, an array, and an enum:

```si base/select_types.si#types
import base as b;
struct Pixel {
    red: UInt[8],
    green: UInt[8],
}
enum Op: UInt[2] {
    Nop = 0,
    Load(UInt[8]) = 1,
    Add = 2,
}
module Types() domains() {
    input wide: [UInt[100]; 4];
    input colors: [Pixel; 2];
    input grid: [[UInt[4]; 2]; 4];
    input ops: [Op; 4];
    input index: UInt[2];
    input bit: UInt[1];
    output word: UInt[100];
    output color: Pixel;
    output row: [UInt[4]; 2];
    output picked: Op;
    word := b::select(UInt[100], 4, 2, wide, index);
    color := b::select(Pixel, 2, 1, colors, bit);
    row := b::select([UInt[4]; 2], 4, 2, grid, index);
    picked := b::select(Op, 4, 2, ops, index);
}
```

## `select_or` and `select_or_first`

The other lengths need a rule for an index of `N` or more. Each of the two functions names its rule. [`select_or.si`](../../tests/source/book/base/select_or.si) uses both:

```si base/select_or.si#or
import base as b;
struct Pixel {
    red: UInt[8],
    green: UInt[8],
}
module Or() domains() {
    input five: [UInt[8]; 5];
    input index: UInt[3];
    input default: UInt[8];
    input one: [UInt[8]; 1];
    input bit: UInt[1];
    input three: [Pixel; 3];
    input far: UInt[16];
    input six: [Bool; 6];
    output y: UInt[8];
    output single: UInt[8];
    output color: Pixel;
    output first: UInt[8];
    output flag: Bool;
    output only: UInt[8];
    y := b::select_or(UInt[8], 5, 3, five, index, default);
    single := b::select_or(UInt[8], 1, 1, one, bit, default);
    color := b::select_or(Pixel, 3, 16, three, far, Pixel(255, 254));
    first := b::select_or_first(UInt[8], 5, 3, five, index);
    flag := b::select_or_first(Bool, 6, 3, six, index);
    only := b::select_or_first(UInt[8], 1, 1, one, bit);
}
```

- `select_or` has one more argument, the default. The index 5 of `five` gives the default 99.
- `select_or_first` gives the element 0. The index 5 of `five` gives 11.
- An array of one element uses one of these two functions, because the index 1 of its index of one bit names no element.
- `far` has 16 bits for 3 elements. The tree uses 2 of the bits, and one compare of the other 14 bits selects the default.

Each of the two functions accepts 1 to `2^W` elements.

## `update`

A `:=` binds a whole register, as chapter 5 showed. The write of one element is thus a function from the array to the array. `update(T, N, W, items, index, value, enable)` gives `items` with `value` in the place of the element `index`. [`update.si`](../../tests/source/book/base/update.si) keeps three arrays in registers:

```si base/update.si#file
import base as b;
struct Pixel {
    red: UInt[8],
    green: UInt[8],
}
module File() {
    input index: UInt[2];
    input value: UInt[8];
    input enable: Bool;
    input read_index: UInt[2];
    input color: Pixel;
    output store: [UInt[8]; 3];
    output read: UInt[8];
    output colors: [Pixel; 2];
    output flag: Bool;
    reg words: [UInt[8]; 3] = [UInt[8]; 3]();
    words := b::update(UInt[8], 3, 2, words, index, value, enable);
    store := words;
    read := b::select_or_first(UInt[8], 3, 2, words, read_index);
    reg pixels: [Pixel; 2] = [Pixel; 2]();
    pixels := b::update(Pixel, 2, 1, pixels, resize(UInt[1], index), color, enable);
    colors := pixels;
    reg flags: [Bool; 1] = [false];
    flags := b::update(Bool, 1, 1, flags, resize(UInt[1], index), value >= 8, enable);
    flag := flags[0];
}
```

The result is `items` when `enable` is false, and also when the index is `N` or more. `words` has 3 elements and an index of 2 bits: a write with the index 3 changes no element. `words` with `select_or_first` is a register file with a read in the same cycle.

`update` builds its result in a loop, and the core IR of that loop has `N * N` nodes. Use it for a small array, and use a `mem` for a large one.

## `onehot_select`

A one-hot value is an array of `Bool` with the same length as the items. The flag `i` belongs to the element `i`. [`onehot_select.si`](../../tests/source/book/base/onehot_select.si) selects with such flags:

```si base/onehot_select.si#hot
import base as b;
struct Pixel {
    red: UInt[8],
    green: UInt[8],
}
enum Op: UInt[2] {
    Nop = 0,
    Load(UInt[8]) = 1,
    Add = 2,
}
module Hot() domains() {
    input five: [UInt[8]; 5];
    input flags: [Bool; 5];
    input colors: [Pixel; 3];
    input big: [UInt[72]; 2];
    input one: [Bool; 1];
    input ops: [Op; 2];
    output y: UInt[8];
    output color: Pixel;
    output word: UInt[72];
    output single: Bool;
    output picked: Op;
    y := b::onehot_select(UInt[8], 5, five, flags);
    color := b::onehot_select(Pixel, 3, colors, [flags[0], flags[1], flags[2]]);
    word := b::onehot_select(UInt[72], 2, big, [flags[3], flags[4]]);
    single := b::onehot_select(Bool, 1, one, [flags[0]]);
    picked := b::onehot_select(Op, 2, ops, [flags[1], flags[2]]);
}
```

The function has a result for each value of the flags:

- One true flag gives its element.
- No true flag gives the zero of the type, `T()`.
- More than one true flag gives the element of the lowest true flag.

## `priority_encode`

`priority_encode(N, W, flags)` gives the index of the lowest true flag. [`priority_encode.si`](../../tests/source/book/base/priority_encode.si) encodes 7, 4, and 1 flags:

```si base/priority_encode.si#encode
import base as b;
module Encode() domains() {
    input flags: [Bool; 7];
    output first: b::Encoded[3];
    output wide: b::Encoded[8];
    output single: b::Encoded[1];
    first := b::priority_encode(7, 3, flags);
    wide := b::priority_encode(4, 8, [flags[0], flags[1], flags[2], flags[3]]);
    single := b::priority_encode(1, 1, [flags[0]]);
}
```

The result has the type `Encoded[W]`, a struct of the package with the fields `index` and `valid`. `valid` tells that a flag is true. Without a true flag, `valid` is false and `index` is 0.

## `onehot_to_index` and `index_to_onehot`

[`onehot_index.si`](../../tests/source/book/base/onehot_index.si) converts in both directions:

```si base/onehot_index.si#convert
import base as b;
module Convert() domains() {
    input flags: [Bool; 5];
    input index: UInt[3];
    output binary: UInt[3];
    output single: UInt[1];
    output onehot: [Bool; 5];
    output pair: [Bool; 2];
    output back: UInt[3];
    binary := b::onehot_to_index(5, 3, flags);
    single := b::onehot_to_index(1, 1, [flags[0]]);
    onehot := b::index_to_onehot(5, 3, index);
    pair := b::index_to_onehot(2, 1, resize(UInt[1], index));
    back := b::onehot_to_index(5, 3, onehot);
}
```

- `onehot_to_index` gives the index of the true flag. It is the cheap form for a value that is one-hot. No flag gives 0, and more than one flag gives the OR of the indices. Use `priority_encode` when more than one flag can be true.
- `index_to_onehot` gives the flag `i` the value `index == i`. An index of `N` or more gives no true flag.

## A wrong length

Each function checks its length with a `static_assert`. The message names the function and gives the two values:

```text
error[S014]: base/lib.si:41:5: static assertion failed: select needs N = 2^W, not N = 3 and W = 2
```

The position is a line of the package file. The files `base_*.si` of [`tests/source/check/`](../../tests/source/check) pin the message of each function.
