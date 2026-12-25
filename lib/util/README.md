# The package `util`

`util` is the second package of the Silicon library. It holds sequential helpers for designs with ready and valid channels:

- A counter with a static bound.
- A delay line with an enable.
- A priority arbiter and a round-robin arbiter.
- A queue with a static depth and a type parameter.

The package is one file of Silicon source, [`lib.si`](lib.si). It uses the package [`base`](../base/README.md). The Chisel standard library and the `util` package of Rocket Chip have helpers with the same behavior. This file states the contract of each helper, so you do not need those sources.

The version is 0.1.0. The contract of an item can change until the version 1.0.

## Use

The compiler does not ship the package. Name it and the package `base` in the dependency map of your design. [`../util.deps`](../util.deps) is the map that the tests of the package use:

```text
(deps
  (root (aliases (base 0) (util 1)))
  (package 0 "base" "0.1.0" "path+base" DIGEST "base/lib.si" (aliases))
  (package 1 "util" "0.1.0" "path+util" DIGEST "util/lib.si" (aliases (base 0))))
```

Each `DIGEST` is the SHA-256 of its file, as `sha256sum` prints it. The root imports `base` too, because the channels use the struct `Valid` of `base`.

```text
import base as b;
import util as u;
module Buffer() {
    input enq: b::Valid[UInt[8]];
    input deq_ready: Bool;
    output deq: b::Valid[UInt[8]];
    output enq_ready: Bool;
    instance q = u::Queue(UInt[8], 4, false, false);
    q.enq := enq;
    q.deq_ready := deq_ready;
    deq := q.deq;
    enq_ready := q.enq_ready;
}
```

## Ready and valid channels

A channel moves values of the type `T` from a source to a sink. It has two halves:

| Half | Type | Direction | Meaning |
| -- | -- | -- | -- |
| Forward | `b::Valid[T]` | From the source to the sink | `data` is the value, and `valid` tells that `data` has a meaning |
| Backward | `Bool`, with the name `ready` | From the sink to the source | The sink can take a value in this cycle |

A transfer occurs in each cycle with `valid` and `ready` both true. This is the `Decoupled` interface of Chisel.

A port has one direction, and a struct has no field with the opposite direction. Thus no single type holds a channel. A module has two ports for each channel, for example `enq: b::Valid[T]` and `enq_ready: Bool`. A function takes the forward half and the `ready` as two arguments.

## `counter`

```text
struct Count(comptime W: Nat) { value: UInt[W], wrap: Bool }
fn counter(comptime N: Nat, enable: Bool) -> Count[b::index_width(N)]
```

`counter` declares a register in the module that calls it. The register counts from 0 to `N - 1`:

- `value` is the count in this cycle.
- A cycle with `enable` true adds 1 to the count. After `N - 1`, the count goes back to 0.
- `wrap` is true in a cycle with `enable` true and the count at `N - 1`.
- The reset sets the count to 0.

`N` is at least 1. A counter to 1 has no register: `value` is always 0, and `wrap` is `enable`. The type of `value` has `b::index_width(N)` bits. This is the `Counter` of Chisel with the result of `inc` as `wrap`.

Call `counter` once for each counter. A loop with a call in each pass makes one counter in each pass.

## `delay`

```text
fn delay(comptime T: Type, comptime N: Nat, x: T, enable: Bool) -> T
```

`delay` gives `x` after `N` cycles with `enable` true. It declares `N` registers of the type `T`. A cycle with `enable` false keeps each register. The reset sets each register to the zero of the type, `T()`. With `N` at 0, the result is `x`. Give `true` as `enable` for a delay of `N` clock cycles.

This is the `ShiftRegister` of Chisel with an enable and a reset value of zero.

The short call is `u::delay(N, x, enable)`: the type of `x` gives `T`.

## Arbiters

```text
struct Arbitration(comptime T: Type, comptime N: Nat) {
    out: b::Valid[T],
    ready: [Bool; N],
    chosen: UInt[b::index_width(N)],
}
fn priority_arbiter(comptime T: Type, comptime N: Nat, inputs: [b::Valid[T]; N], out_ready: Bool) -> Arbitration[T, N]
fn round_robin_arbiter(comptime T: Type, comptime N: Nat, inputs: [b::Valid[T]; N], out_ready: Bool) -> Arbitration[T, N]
```

An arbiter connects `N` input channels to one output channel. `inputs` holds the forward halves of the inputs, and `out_ready` is the backward half of the output. The result holds the other halves:

- `out` is the forward half of the output.
- `ready[i]` is the backward half of the input `i`.
- `chosen` is the index of the input that `out` shows.

The two arbiters have the same rules for the output:

- `out.valid` is true when at least one input is valid.
- `out.data` is the data of the input `chosen`.
- With no valid input, `chosen` is `N - 1`, and `out.data` is the data of the input `N - 1`.
- The input `i` is ready when `out_ready` is true and no valid input comes before `i` in the order of the arbiter. The ready of an input does not read the `valid` of that input. Thus each input before the first valid input is ready too.

`N` is at least 1. The short calls are `u::priority_arbiter(inputs, out_ready)` and `u::round_robin_arbiter(inputs, out_ready)`.

### `priority_arbiter`

The order is the order of the indices. The valid input with the lowest index wins. The arbiter has no register. This is the `Arbiter` of Chisel.

### `round_robin_arbiter`

The arbiter declares a register with the index of the input of the last transfer. The reset sets it to 0. The order starts at the input after the last transfer and goes round to the input 0. Thus inputs that stay valid get the output in turn. A cycle with no transfer keeps the register. This is the `RRArbiter` of Chisel.

## `Queue`

```text
module Queue(comptime T: Type, comptime Depth: Nat, comptime Flow: Bool, comptime Pipe: Bool) {
    input enq: b::Valid[T];
    output enq_ready: Bool;
    output deq: b::Valid[T];
    input deq_ready: Bool;
    output count: UInt[b::index_width(Depth + 1)];
}
```

`Queue` is a module, so each instance has its own hierarchy level and its own ports. It holds at most `Depth` entries, and it gives them in the order that they came. `enq` and `enq_ready` are the input channel. `deq` and `deq_ready` are the output channel. `count` is the number of entries, from 0 to `Depth`. `Depth` is at least 1.

Without options, these rules hold:

- `enq_ready` is true when the queue is not full.
- `deq.valid` is true when the queue is not empty. `deq.data` is the oldest entry.
- A transfer at the input adds an entry, and a transfer at the output removes one. Both can occur in one cycle.
- The reset empties the queue.

The two options change the rules:

| Option | Rule |
| -- | -- |
| `Flow` | When the queue is empty, `deq` is `enq`. The value then passes through the queue in the cycle that it comes. When `deq_ready` is also true, the value does not enter the queue |
| `Pipe` | `enq_ready` is also true when `deq_ready` is true. A full queue then takes an entry in the cycle in which it gives one |

The options give the usual forms of a buffer:

| Instance | Form |
| -- | -- |
| `Queue(T, 1, false, true)` | A pipeline stage with a register on the data path and full throughput |
| `Queue(T, 2, false, false)` | A buffer with a register on each path and full throughput |
| `Queue(T, 1, true, true)` | A stage that adds no cycle when its output is ready |

This is the `Queue` of Chisel, with the same names `flow`, `pipe`, and `count`.

The queue keeps its entries in a register array, not in a `mem`. A `mem` gives the read data one cycle late, and the output of the queue needs it in the same cycle. The register array has a reset value, so the reset clears the entries too. A Chisel queue keeps its entries in a memory with no reset. [Issue #696](https://github.com/zarubaf/silicon/issues/696) tracks a register with no reset value.

## Tests

The tests of the package are the files of [`tests/source/lib/util/`](../../tests/source/lib/util). The suite `lib` runs each file in both front ends, and `cargo xtask svsim` simulates the emitted SystemVerilog of each file with a `STEP` line. A file with `expected-error` pins the error for a bound of 0.

Each file names the map `lib/util.deps` in its `DEPS` line. A change of `lib.si` needs the new digest in that map.
