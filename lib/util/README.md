# The package `util`

`util` is the second package of the Silicon library. It holds sequential helpers for designs with ready and valid channels:

- A counter with a static bound.
- A delay line with an enable.
- A priority arbiter and a round-robin arbiter.
- A queue with a static depth and a type parameter.
- A queue whose entries shift to the head, with a flush.
- A repeater, which sends one value again.

The package is one file of Silicon source, [`lib.si`](lib.si). It uses the package [`base`](../base/README.md). The Chisel standard library and the `util` package of Rocket Chip have helpers with the same behavior. This file states the contract of each helper, so you do not need those sources. `ShiftQueue` and `Repeater` are ports of the algorithm of `src/main/scala/util/ShiftQueue.scala` and `src/main/scala/util/Repeater.scala` of [Rocket Chip](https://github.com/chipsalliance/rocket-chip), at commit `ece7b9ad544b07df39cd13b6fd7236562a26355d`. The license of both upstream files is `Apache-2.0` (`LICENSE.SiFive`), the expression of the SPDX line of `lib.si`. [`../NOTICE`](../NOTICE) holds the license text.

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
import util as util;
module Buffer() {
    input enq: b::Valid[UInt[8]];
    input deq_ready: Bool;
    output deq: b::Valid[UInt[8]];
    output enq_ready: Bool;
    instance q = util::Queue(UInt[8], 4, false, false);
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

`delay` gives `x` after `N` cycles with `enable` true. It declares `N` registers of the type `T`. A cycle with `enable` false keeps each register. The registers have no reset value (`= _`), so the reset does not change them. Before the first cycles with `enable` true, the result is the free start value of a register. With `N` at 0, the result is `x`. Give `true` as `enable` for a delay of `N` clock cycles.

This is the `ShiftRegister` of Chisel with an enable and without a reset value. The Chisel form with a reset value is `delay_init`:

```text
fn delay_init(comptime T: Type, comptime N: Nat, comptime Init: T, x: T, enable: Bool) -> T
```

`delay_init` is `delay` with the reset value `Init` in each register. A static flag cannot select `= _`, because `_` is no value. Thus each form is a function of its own.

The short call is `util::delay(N, x, enable)`: the type of `x` gives `T`.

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

`N` is at least 1. The short calls are `util::priority_arbiter(inputs, out_ready)` and `util::round_robin_arbiter(inputs, out_ready)`.

### `priority_arbiter`

The order is the order of the indices. The valid input with the lowest index wins. The arbiter has no register. This is the `Arbiter` of Chisel.

### `round_robin_arbiter`

The arbiter declares a register with the index of the input of the last transfer. The register has no reset value, as in Chisel, so the reset does not change it. Its start value is free, and a value of `N` or more is no input. Such a value gives the order of `priority_arbiter` until the first transfer. The order starts at the input after the last transfer and goes round to the input 0. Thus inputs that stay valid get the output in turn. A cycle with no transfer keeps the register. This is the `RRArbiter` of Chisel.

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
- The reset empties the queue. It does not clear the entries, and a transfer at the input still writes an entry in a cycle with the reset at 1.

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

The queue keeps its entries in a register array, not in a `mem`. A `mem` gives the read data one cycle late, and the output of the queue needs it in the same cycle. The register array has no reset value (`= _`), as the memory of a Chisel queue. Thus `deq.data` of an empty queue shows the word at the head, also after a reset, as in Chisel.

## `ShiftQueue`

```text
module ShiftQueue(comptime T: Type, comptime Depth: Nat, comptime Flow: Bool, comptime Pipe: Bool) {
    input enq: b::Valid[T];
    output enq_ready: Bool;
    output deq: b::Valid[T];
    input deq_ready: Bool;
    output count: UInt[b::index_width(Depth + 1)];
    output mask: UInt[Depth];
    input flush: Bool;
}
```

`ShiftQueue` is a queue of `Depth` slots with the channels, the options, and the count of `Queue`. Its slots shift: the slot 0 holds the oldest value, and the slots with a value come first. A transfer at the output moves each slot one place to the head. A transfer at the input writes the first empty slot. `mask` has the bit `i` set when the slot `i` holds a value, so its set bits are always the low bits. `Depth` is at least 1.

This is the `ShiftQueue` of Rocket Chip, with the same names `flow`, `pipe`, `mask`, and `count`. The front end of Rocket has one for its fetch responses, with 5 slots and `flow`. `Queue` reads its head through a multiplexer of the slots. `ShiftQueue` reads the slot 0 only, so its output has no multiplexer. It has more writes: each slot takes the slot after it at each transfer at the output.

`flush` empties the queue in the next cycle, as the reset does: it clears each valid flag, and it clears no value. The front end of Rocket resets its queue for a redirect, with a reset that the module computes. A Silicon module cannot compute the reset of a child, so the port has the input `flush` in place of that reset. A user with no flush ties it to `false`.

The register `slots` is an array of `b::Valid[T]`, the registers `valid` and `elts` upstream. Each flag has the reset value `false`, and each value has no reset value (ADR 0056), as in Chisel.

## `Repeater`

```text
module Repeater(comptime T: Type) {
    input repeat: Bool;
    output full: Bool;
    input enq: b::Valid[T];
    output enq_ready: Bool;
    output deq: b::Valid[T];
    input deq_ready: Bool;
}
```

`Repeater` is a stage of a channel that can send one value again. These rules hold:

- With `full` false, the repeater passes the channel through: `deq` is `enq`, and `enq_ready` is `deq_ready`.
- A transfer at the input with `repeat` true keeps the value, and `full` becomes true.
- With `full` true, `deq` holds the kept value, and `enq_ready` is false. A transfer at the output with `repeat` false makes `full` false.
- The reset makes `full` false. It does not clear the kept value.

This is the `Repeater` of Rocket Chip. The TileLink fragmenter uses it to send one request in many fragments. The register `held` is a `b::Valid[T]`, the registers `full` and `saved` upstream. Its flag has a reset value, and its value has none (ADR 0056), as in Chisel.

## Differences from Chisel

These differences remain:

| Item | Chisel | `util` |
| -- | -- | -- |
| `Queue` port names | `io.enq.bits`, `io.deq.valid`, and the other fields of `Decoupled` | `enq.data`, `enq.valid`, `enq_ready`, and the others. The Verilog of a struct port has a `$` in its name |
| `Queue` storage | A `Mem` or a `SyncReadMem` | A register array. The output has registers in place of a memory |
| `Queue` options | `useSyncReadMem`, `hasFlush`, and a depth of 0 | None of them. A depth of 0 is an error |
| `Queue` count | Present, and `firtool` removes it when nothing reads it | Always a port |
| A read of `Queue` outside the depth | A depth that is no power of two has an index value with no entry. A read there gives `x` | The read gives the slot 0. Only a start value of an index before the first reset can be such a value |
| A word of `Queue` packs a `Bundle` | One word of memory with the fields in one order | One register for each field of a struct `T`. A port that must pair with a packed word uses an integer `T` |
| `counter` | `Counter`, with `inc()` as the result | `wrap` is the result of `inc()` |
| `delay` with a reset value | `ShiftRegister(in, n, resetData, en)` | `delay_init`, a function of its own |
| Arbiter inputs | `Decoupled` ports with `ready` inside | The forward halves and `out_ready`, with `ready` in the result |
| Locking arbiter | `LockingArbiter` and `LockingRRArbiter` | None |
| The flush of `ShiftQueue` | A reset of the instance | The input `flush`. A reset of the instance is the reset of its domain |

## Tests

The tests of the package are the files of [`tests/source/lib/util/`](../../tests/source/lib/util). The suite `lib` runs each file in both front ends, and `cargo xtask svsim` simulates the emitted SystemVerilog of each file with a `STEP` line. A file with `expected-error` pins the error for a bound of 0. A model of a queue as a list of values gives the vectors of the three files `shift_queue*.si`. One file has the depth and the option of the front end of Rocket, and the two others have other values. A model of the channel gives the vectors of `repeater.si`.

Each file names the map `lib/util.deps` in its `DEPS` line. A change of `lib.si` needs the new digest in that map.

The queue, the delay line, and the round-robin arbiter have registers without a reset value. Their tests thus depend on the zero start of `run` (ADR 0047). `tests/sec/` also compares the queue and the arbiters with queues and arbiters in SystemVerilog that have the rules of Chisel (`util_*` pairs). Scratch runs compared the library with each queue and arbiter of the Chipyard reference of `TinyRocketConfig` ([issue #666](https://github.com/zarubaf/silicon/issues/666)). The 27 queues pass. The 2 arbiters of the reference are degenerate after `firtool`, so they test only the arbitration that is left. The reference has no `RRArbiter`, so `round_robin_arbiter` is compared only with the SystemVerilog of `tests/sec/`. `just sec-chipyard` compares `ShiftQueue` with the fetch queue of the reference in the pair `shift_queue` of `tests/sec/chipyard/`. The pair `repeater` compares `Repeater` with the repeater of the fragmenter of the scratchpad port. A top selection takes no type, so the subject of each pair is a wrapper in a root directory of `tests/sec/designs/` that names the type. An edit reaches only that root directory, so each mutant pair changes the wrapper. It shows that the pair can fail, not that the pair guards the package ([issue #1048](https://github.com/zarubaf/silicon/issues/1048)). The pair `shift_queue` ties `flush` to 0, and the reference has no `count`, so only the vectors test these two. The repeater of the reference has no field `data` and no field `corrupt`, so the pair leaves them out of its claim.
