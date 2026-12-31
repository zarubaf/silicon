# The package `base`

`base` is the first package of the Silicon standard library. It holds the helpers that most designs need:

- The selection of an array element by a signal.
- The update of one element of a register array.
- Priority helpers, one of them with the flag of its result, and one-hot helpers.
- The OR and the AND of a set of flags.
- The concatenation of an array and the reverse of `UInt` values.
- Static helpers for widths, and the larger and the smaller of two integers.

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
    y := b::select(taps, index);
}
```

[Chapter 10 of the book](../../doc/book/10-packages.md#the-package-base) has tested examples.

## Conventions

- The static parameters come first: the element type `T`, then the length `N`, then the width `W` of the index.
- A call can leave out each static parameter that the type of an argument fixes. This is the short form of [chapter 3 of the book](../../doc/book/03-comptime.md#the-short-form-of-a-call). `b::select(taps, index)` is the short form of `b::select(UInt[8], 2, taps, index)`. The section [Short calls](#short-calls) lists the short form of each function.
- A function has `N` and `W` only when both carry information. Where one follows from the other, the type of a parameter or of the result computes it.
- A set of flags has the type `[Bool; N]`. The flag `i` belongs to the element `i`.
- Each function has a defined result for each input. This file states the result for an index out of range and for each value of the flags.
- A tuple type is not an argument: `b::select((Bool, UInt[8]), 1, pairs, bit)` is `S010` with the message `expected Type, but the value is (Type, Type)`. Use the short form `b::select(pairs, bit)`, which takes no type argument. Or give the tuple type a name with `type Pair = (Bool, UInt[8]);` and pass `Pair`.
- A `const` and an arm of a hardware `if` can call `select`, `select_or`, `priority_select`, and `priority_encode`. These functions declare no wire, so such a call is not the error `S016`.

## Static helpers

| Function | Result |
| -- | -- |
| `comptime fn log2_ceil(n: Nat) -> Nat` | The smallest `k` with `2^k >= n`. `n` is at least 1, and 0 is `S014` |
| `comptime fn is_power_of_two(n: Nat) -> Bool` | True when `n` is 1, 2, 4, 8, and so on. It is false for 0 |
| `comptime fn index_width(n: Nat) -> Nat` | The width of an index of `n` elements: `log2_ceil(n)`, but 1 for `n` at 1 |
| `comptime fn max(a: Nat, b: Nat) -> Nat` | The larger of `a` and `b` |
| `comptime fn min(a: Nat, b: Nat) -> Nat` | The smaller of `a` and `b` |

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

A loop builds the tree in a `let mut` array, one level after the other, so the fuel grows linearly with `N`. At 1024 elements of 8 bits, a module with one `select` uses 358,889 units of fuel.

## Update of one element

```text
fn update(comptime T: Type, comptime N: Nat, comptime W: Nat, items: [T; N], index: UInt[W], value: T, enable: Bool) -> [T; N]
```

`update` gives a copy of `items` with `value` in the place of the element `index` when `enable` is true. When `enable` is false, or when the index is `N` or more, the result is `items`. `N` is 1 to `2^W`.

A `:=` binds a whole register, so a write of one element is a function that gives the next value of the whole array:

```text
reg words: [UInt[8]; 4] = [UInt[8]; 4]();
words := b::update(words, write_index, write_data, write_enable);
read_data := b::select(words, read_index);
```

This is a register file with a combinational read. A `mem` has a registered read.

`update` builds its result in a `let mut` local, element by element. Each write binds only the new element, so the fuel of the elaboration grows linearly with `N`. At 1024 elements of 8 bits, a module with one `update` uses 267,121 units of fuel, and the Lean front end needs 0.07 seconds. The function `index_to_onehot` has the same form.

## Priority helpers and one-hot helpers

```text
fn priority_select(comptime T: Type, comptime N: Nat, items: [T; N], flags: [Bool; N]) -> T
fn onehot_select(comptime T: Type, comptime N: Nat, items: [T; N], flags: [Bool; N]) -> T
fn priority_encode(comptime N: Nat, flags: [Bool; N]) -> Valid[UInt[index_width(N)]]
fn onehot_to_index(comptime N: Nat, onehot: [Bool; N]) -> UInt[index_width(N)]
fn index_to_onehot(comptime N: Nat, comptime W: Nat, index: UInt[W]) -> [Bool; N]
```

`N` is at least 1.

| Function | Exactly one flag is true | No flag is true | More than one flag is true |
| -- | -- | -- | -- |
| `priority_select` | The element of the flag | The zero of the type, `T()` | The element of the lowest true flag |
| `onehot_select` | The element of the flag | The zero of the type, `T()` | The OR of the bits of the elements of the true flags |
| `priority_encode` | Its index, and `valid` is true | The index 0, and `valid` is false | The index of the lowest true flag |
| `onehot_to_index` | Its index | The index 0 | The OR of the indices of the flags |

`index_to_onehot` gives the flag `i` the value `index == i`. An index of `N` or more gives no true flag. `N` is 1 to `2^W`.

The widths:

- `priority_encode` and `onehot_to_index` give an index of `index_width(N)` bits. The width follows from `N`, and `resize` makes the result wider without a loss.
- `index_to_onehot` keeps `W`. A `resize` of a wide index to `index_width(N)` bits drops bits, so an index out of range then names a flag.

`priority_select` is a priority multiplexer. `onehot_select` is a one-hot multiplexer with the meaning of the Chisel `Mux1H`. The Chisel call `Mux1H(sel, in)` has the flags first, and `onehot_select(items, flags)` has the data first, as `priority_select` has. Its result is the OR of the bits of each element whose flag is true. `reinterpret` gives these bits, so each hardware data type is an element type.

With a one-hot value of the flags, the two functions give the same result. They are different when more than one flag is true. Then `priority_select` gives the element of the lowest true flag, and `onehot_select` gives the OR of the elements. For a struct or an enum, this OR can be a value that no constructor gives. Use `onehot_select` when at most one flag is true, or when the OR is the result that you need.

The SystemVerilog of `onehot_select` is one OR of `N` terms, with the term `flags[i] ? items[i] : 0` for each element. Yosys with ABC (`synth -noabc`, then `abc -g AND`) maps elements of 32 bits to graphs of AND cells with NOT cells:

| `N` | `onehot_select` cells | `onehot_select` depth | `priority_select` cells | `priority_select` depth |
| -- | -- | -- | -- | -- |
| 8 | 768 | 6 | 1,182 | 10 |
| 64 | 6,144 | 9 | 10,151 | 25 |

The depth is the longest path in cells. These numbers come from Yosys 0.69 and have no cell library, so they compare the two forms only.

For an enum, the zero `T()` has the tag 0 and the payload 0. This holds also when no variant has the tag 0.

`priority_select` and `priority_encode` build a balanced tree with `log2_ceil(N)` levels. A loop builds the tree in a `let mut` array, so the fuel grows almost linearly with `N`. At 1024 flags, a module with one `priority_encode` uses 1,085,593 units of fuel. `onehot_to_index` is one OR for each bit of the index, so it is the cheap form for a value that is one-hot. Use `priority_encode` when more than one flag can be true.

## The first valid item

```text
fn first_valid(comptime T: Type, comptime N: Nat, items: [Valid[T]; N]) -> Valid[T]
```

`first_valid` takes the flags in the items, and it gives the flag of the result: the OR of the flags of the items. With one or more valid items, its `data` is the result of `priority_select`. With no valid item, the two functions differ: `priority_select` gives `T()`, but `first_valid` gives the data of the last item with a false flag:

| Items | `data` | `valid` |
| -- | -- | -- |
| One or more valid items | The data of the valid item with the lowest index | True |
| No valid item | The data of the last item, as the Chisel `PriorityMux` gives it | False |
| No item: `N` is 0 | The zero of the type, `T()` | False |

The data of an item that is not valid thus shows when no item is valid. A port from Chisel: `PriorityMux(valids, datas)` is the `data` of `first_valid`, and `valids.reduce(_ || _)` is its `valid`. `first_valid` builds the tree of `priority_select`.

## The OR and the AND of flags

```text
fn any(comptime N: Nat, flags: [Bool; N]) -> Bool
fn all(comptime N: Nat, flags: [Bool; N]) -> Bool
```

`any` is true when one or more flags are true. `all` is true when no flag is false. A port from Chisel: `flags.reduce(_ || _)` is `any(flags)`, and `flags.reduce(_ && _)` is `all(flags)`.

`N` can be 0. Then `any` is false and `all` is true: the result of each operation for no operands. A Chisel `reduce` of no elements is an error, but a module with a length as a parameter needs no special case for the length 0.

## Concatenation of an array, and reverse

The language has the bit range `x[hi:lo]`, the bit index `x[i]`, and the concatenation `a ## b` ([ADR 0049](../../doc/adr/0049-a-uint-takes-a-bit-range-and-a-bit-index.md)). The package adds two functions on the bits of a value:

```text
fn cat_array(comptime W: Nat, comptime N: Nat, parts: [UInt[W]; N]) -> UInt[W * N]
fn reverse(comptime W: Nat, x: UInt[W]) -> UInt[W]
```

| Function | Result | SystemVerilog |
| -- | -- | -- |
| `cat_array(parts)` | The element 0 in the high bits | `{parts[0], parts[1], parts[2]}` |
| `reverse(x)` | The bits of `x` in the opposite order: the bit 0 goes to the bit `W - 1` | `{<<{x}}` |

A port from Chisel: `x(hi, lo)` is `x[hi:lo]`, `Cat(a, b)` is `a ## b`, and `Reverse(x)` is `reverse(x)`.

`cat_array` needs `N` of at least 1, and `W * N` of at most 65536. A call outside these bounds is `S012`: the width is not 1 to 65536. The error points at a line of `lib.si`, not at the call. [#719](https://github.com/zarubaf/silicon/issues/719) row 10 tracks this.

For a bit at a hardware index `i`, write `(x >> i)[0]`.

The order rule: the first operand of `##` and the element 0 of `cat_array` take the high bits, as in a SystemVerilog concatenation. `reinterpret` has the opposite order: the element 0 of an array and the first element of a tuple take the low bits. `reinterpret(UInt[12], parts)` thus gives `{parts[2], parts[1], parts[0]}`.

A struct gives a view of all the fields of a word at one time. The first field takes the low bits:

```text
struct IType { opcode: UInt[7], rd: UInt[5], funct3: UInt[3], rs1: UInt[5], imm: UInt[12] }
let fields = reinterpret(IType, insn);
```

## Short calls

| Function | Short call | The call leaves out |
| -- | -- | -- |
| `select` | `select(items, index)` | `T`, `W` |
| `select_or` | `select_or(items, index, default)` | `T`, `N`, `W` |
| `update` | `update(items, index, value, enable)` | `T`, `N`, `W` |
| `priority_select` | `priority_select(items, flags)` | `T`, `N` |
| `onehot_select` | `onehot_select(items, flags)` | `T`, `N` |
| `priority_encode` | `priority_encode(flags)` | `N` |
| `first_valid` | `first_valid(items)` | `T`, `N` |
| `onehot_to_index` | `onehot_to_index(onehot)` | `N` |
| `any` | `any(flags)` | `N` |
| `all` | `all(flags)` | `N` |
| `index_to_onehot` | `index_to_onehot(N, index)` | `W` |
| `cat_array` | `cat_array(parts)` | `W`, `N` |
| `reverse` | `reverse(x)` | `W` |

A call gives all of the parameters in the last column or none of them. The other static parameters stay:

- `N` of `index_to_onehot` is only in the result type, so no argument fixes it.

A static integer has no width, so it fixes no parameter. `b::select_or([1, 2, 3], index, 0)` is `S007`. Give the type of one element, as in `[UInt[8](1), 2, 3]`, or use the full form.

## Receiver calls

A receiver call names a function of the package by a path. The receiver goes to the first parameter without `comptime`, and the short call leaves out the width:

```text
let mirrored = insn.b::reverse();
let rd_mirrored = insn[11:7].b::reverse();
let word = words.b::select_or(index, 0);
```

`insn.b::reverse()` is `b::reverse(insn)`.

## Tests

The tests of the package are the files of [`tests/source/lib/base/`](../../tests/source/lib/base). The suite `lib` runs each file in both front ends, and `cargo xtask svsim` simulates the emitted SystemVerilog of each file with a `STEP` line. A file with `expected-error` pins the error of a wrong length.

Each file names the map `lib/base.deps` in its `DEPS` line. A change of `lib.si` needs the new digest in that map.
