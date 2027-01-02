# The package `tilelink`

`tilelink` is the third package of the Silicon library. It holds the messages and the first widgets of the TileLink bus:

- A struct for the message of each of the five channels A to E, with a static parameter for the widths.
- An enum for the opcodes of each channel, and a function that tells if an opcode has data.
- Helpers for the beats of a message.
- A buffer with a queue on each channel.
- A crossbar of TL-UH from one client to more than one manager.
- A crossbar of TL-UH from more than one client to one manager.
- A manager that denies each request, for the addresses that no other manager has.
- A fragmenter that splits each request of TL-UH into requests of one beat.
- A helper that binds the manager side of one widget to the client side of the next.

The package is one file of Silicon source, [`lib.si`](lib.si). It uses the packages [`base`](../base/README.md) and [`util`](../util/README.md). This file states the contract of each item from the public TileLink specification, so you do not need the Rocket Chip sources. `Fragmenter` is a port of `src/main/scala/tilelink/Fragmenter.scala` of Rocket Chip, under Apache-2.0, as [`../NOTICE`](../NOTICE) gives. `ClientXbar` is a port of `src/main/scala/tilelink/Xbar.scala` and `src/main/scala/tilelink/Arbiter.scala` of Rocket Chip, under the same license.

The version is 0.1.0. The contract of an item can change until the version 1.0.

## Use

The compiler does not ship the package. Name it, `base`, and `util` in the dependency map of your design. [`../tilelink.deps`](../tilelink.deps) is the map that the tests of the package use:

```text
(deps
  (root (aliases (base 0) (util 1) (tilelink 2)))
  (package 0 "base" "0.1.0" "path+base" DIGEST "base/lib.si" (aliases))
  (package 1 "util" "0.1.0" "path+util" DIGEST "util/lib.si" (aliases (base 0)))
  (package 2 "tilelink" "0.1.0" "path+tilelink" DIGEST "tilelink/lib.si" (aliases (base 0) (util 1))))
```

Each `DIGEST` is the SHA-256 of its file, as `sha256sum` prints it. The root imports `base` too, because a channel uses the struct `Valid` of `base`.

```text
import base as b;
import tilelink as tl;
const P: tl::Params = tl::Params(32, 64, 4, 1, 3, false);
module Edge() {
    input in_a: b::Valid[tl::A[P]];
    output in_a_ready: Bool;
    output in_d: b::Valid[tl::D[P]];
    input in_d_ready: Bool;
    output out_a: b::Valid[tl::A[P]];
    input out_a_ready: Bool;
    input out_d: b::Valid[tl::D[P]];
    output out_d_ready: Bool;
    instance buffer = tl::Buffer(P, tl::uniform(tl::DEFAULT));
    buffer.in_a := in_a;
    in_a_ready := buffer.in_a_ready;
    in_d := buffer.in_d;
    buffer.in_d_ready := in_d_ready;
    out_a := buffer.out_a;
    buffer.out_a_ready := out_a_ready;
    buffer.out_d := out_d;
    out_d_ready := buffer.out_d_ready;
}
```

## Channels

A TileLink link connects a client and a manager. Each channel is a ready and valid channel, as [the README of `util`](../util/README.md#ready-and-valid-channels) tells. A port of this package has two parts for each channel: the forward half `b::Valid[M]` with the message `M`, and a `Bool` with the name `ready`. The language has no type that holds both directions ([issue #785](https://github.com/zarubaf/silicon/issues/785)).

| Channel | Direction | Message | Use |
| -- | -- | -- | -- |
| A | From the client to the manager | `A[P]` | A request |
| B | From the manager to the client | `B[P]` | A probe, or a request to a client (TL-C) |
| C | From the client to the manager | `C[P]` | A response to B, or a release (TL-C) |
| D | From the manager to the client | `D[P]` | A response to A or C, or a grant |
| E | From the client to the manager | `E[P]` | The acknowledge of a grant (TL-C) |

A link of TL-UL or TL-UH has only A and D. A link of TL-C has the five channels.

## `Params`

```text
pub struct Params { address: Nat, data: Nat, source: Nat, sink: Nat, size: Nat, cached: Bool }
pub comptime fn valid_params(P: Params) -> Bool
```

A value of `Params` gives the widths of the fields of one link, in bits:

- `address` is the width of an address.
- `data` is the width of the data of one beat. It is a power of two times 8, so a mask has one bit for each byte.
- `source` and `sink` are the widths of the identifiers of a client and of a manager.
- `size` is the width of the field `size`. That field holds the base-2 logarithm of the number of bytes of a message. Thus a message has at most `2^(2^size - 1)` bytes.
- `cached` is true for a link of TL-C, with the channels B, C, and E.

`valid_params(P)` is true when each width is at least 1 and `data` has whole bytes in a power of two. Each widget of the package rejects other values with a `static_assert`.

## Messages

```text
pub struct A(comptime P: Params) { opcode: OpA, param: UInt[3], size: UInt[P.size], source: UInt[P.source], address: UInt[P.address], mask: UInt[P.data / 8], data: UInt[P.data], corrupt: Bool }
pub struct B(comptime P: Params) { opcode: OpB, param: UInt[3], size: UInt[P.size], source: UInt[P.source], address: UInt[P.address], mask: UInt[P.data / 8], data: UInt[P.data], corrupt: Bool }
pub struct C(comptime P: Params) { opcode: OpC, param: UInt[3], size: UInt[P.size], source: UInt[P.source], address: UInt[P.address], data: UInt[P.data], corrupt: Bool }
pub struct D(comptime P: Params) { opcode: OpD, param: UInt[2], size: UInt[P.size], source: UInt[P.source], sink: UInt[P.sink], denied: Bool, data: UInt[P.data], corrupt: Bool }
pub struct E(comptime P: Params) { sink: UInt[P.sink] }
```

The fields have the meaning of the TileLink specification. `source` names the client of a request, and `sink` names the manager of a grant. `mask` has one bit for each byte of `data`. `corrupt` tells that the data of the beat has an error. `denied` tells that the manager did not do the operation.

`param` of B has 3 bits, as the specification gives it, because a forwarded `ArithmeticData` carries a value up to 4. The B channel of Rocket Chip has a `param` of 2 bits. A wrapper for an equivalence proof against Rocket Chip thus drops the high bit.

The order of the fields is the order of the specification. The emitted ports of a field have the name of the port, the field, and a `$` between them, for example `in_a$data$size`.

## Opcodes

Each channel has an enum of its opcodes, with the tag type `UInt[3]` and the encoding of the specification:

| Enum | Variants and tags |
| -- | -- |
| `OpA` | `PutFullData` 0, `PutPartialData` 1, `ArithmeticData` 2, `LogicalData` 3, `Get` 4, `Intent` 5, `AcquireBlock` 6, `AcquirePerm` 7 |
| `OpB` | `PutFullData` 0, `PutPartialData` 1, `ArithmeticData` 2, `LogicalData` 3, `Get` 4, `Intent` 5, `ProbeBlock` 6, `ProbePerm` 7 |
| `OpC` | `AccessAck` 0, `AccessAckData` 1, `HintAck` 2, `ProbeAck` 4, `ProbeAckData` 5, `Release` 6, `ReleaseData` 7 |
| `OpD` | `AccessAck` 0, `AccessAckData` 1, `HintAck` 2, `Grant` 4, `GrantData` 5, `ReleaseAck` 6 |
| `ArithmeticParam` | The `param` of `ArithmeticData`: `Min` 0, `Max` 1, `Minu` 2, `Maxu` 3, `Add` 4 |
| `LogicalParam` | The `param` of `LogicalData`: `Xor` 0, `Or` 1, `And` 2, `Swap` 3 |

An enum has no `==`, so compare an opcode with `match`. A port can bring a tag with no variant, for example the tag 3 on D. A `match` on `OpC` or `OpD` thus needs the arm `_`.

```text
pub fn has_data_a(op: OpA) -> Bool
pub fn has_data_b(op: OpB) -> Bool
pub fn has_data_c(op: OpC) -> Bool
pub fn has_data_d(op: OpD) -> Bool
```

Each function is true for the opcodes whose message has a data payload. On A and B, these are the four opcodes with a tag below 4. On C, they are `AccessAckData`, `ProbeAckData`, and `ReleaseData`. On D, they are `AccessAckData` and `GrantData`. A tag with no variant gives false. The language has no overloading, so each channel has its own function.

## Beats

A message with data and more bytes than one beat holds goes over the channel in more than one beat. Each beat of a message has the same `opcode`, `size`, `source`, and `address`.

```text
pub comptime fn beat_width(P: Params) -> Nat
pub fn last_beat(comptime P: Params, size: UInt[P.size], data: Bool) -> UInt[beat_width(P)]
pub struct Beat(comptime W: Nat) { first: Bool, last: Bool, index: UInt[W] }
pub fn beat(comptime P: Params, fire: Bool, size: UInt[P.size], data: Bool) -> Beat[beat_width(P)]
```

- `beat_width(P)` is the width of the index of a beat. A width is at least 1.
- `last_beat(P, size, data)` is the number of beats minus 1. With `data` false, it is 0. With `data` true, it is `2^size` bytes divided by the bytes of a beat, minus 1, and 0 for a message that fits one beat.
- `beat` declares a register in the module that calls it. The register holds the index of the current beat. `fire` is a transfer on the channel. `size` and `data` describe the message of the current beat.

The rules of `beat`:

- `index` is the index of the current beat, from 0 to `last_beat(P, size, data)`.
- `first` is true when `index` is 0.
- `last` is true when `index` is `last_beat(P, size, data)`. A message of one beat is first and last.
- A cycle with `fire` true goes to the next beat. After the last beat, the index goes back to 0.
- The reset sets the index to 0.

This is the `firstlast` helper of the TileLink edge of Rocket Chip, with an index that counts up.

## `Buffer`

```text
pub struct Stage { depth: Nat, flow: Bool, pipe: Bool }
pub const NONE: Stage = Stage(0, false, false);
pub const DEFAULT: Stage = Stage(2, false, false);
pub const FLOW: Stage = Stage(1, true, false);
pub const PIPE: Stage = Stage(1, false, true);
pub struct Stages { a: Stage, b: Stage, c: Stage, d: Stage, e: Stage }
pub comptime fn uniform(s: Stage) -> Stages
pub module Buffer(comptime P: Params, comptime S: Stages)
```

`Buffer` puts a stage on each channel between a client side `in` and a manager side `out`. A stage of depth 1 or more is a `u::Queue` with the depth and the two options of the stage. A stage of depth 0 is a wire, and it has no option. `uniform(s)` gives the stage `s` to each channel. The constants are the four usual stages, with the names of `BufferParams` of Rocket Chip.

Each channel has two ports on each side:

| Channel | Ports at `in` | Ports at `out` |
| -- | -- | -- |
| A | `input in_a`, `output in_a_ready` | `output out_a`, `input out_a_ready` |
| B | `output in_b`, `input in_b_ready` | `input out_b`, `output out_b_ready` |
| C | `input in_c`, `output in_c_ready` | `output out_c`, `input out_c_ready` |
| D | `output in_d`, `input in_d_ready` | `input out_d`, `output out_d_ready` |
| E | `input in_e`, `output in_e_ready` | `output out_e`, `input out_e_ready` |

The ports of B, C, and E exist only when `P.cached` is true. Thus one module serves TL-UL and TL-C, and an instance of TL-UL binds 4 inputs. Each channel behaves as its stage: a queue gives the rules of `Queue` in [the README of `util`](../util/README.md#queue). The queue keeps its entries in registers without a reset value, as a queue of Chisel keeps them in a memory with no reset. Thus a data output of an empty queue shows the word at the head, as in Chisel.

```text
pub struct Hop(comptime T: Type) { deq: b::Valid[T], enq_ready: Bool }
pub fn stage(comptime T: Type, comptime S: Stage, enq: b::Valid[T], deq_ready: Bool) -> Hop[T]
```

`stage` is the stage of one channel, for any message type `T`. It takes the forward half at the input and the ready at the output. It gives the forward half at the output and the ready at the input. A stage with a queue declares an instance of `u::Queue` in the module that calls it.

## `connect`

```text
pub fn connect(comptime U: Type, comptime V: Type, up: U, down: V) -> ()
```

`connect` binds the manager side of the instance `up` to the client side of the instance `down`. It reads each port `in_x` of `down`, with `x` from `a` to `e_ready`. It binds that port and the port `out_x` of `up`. The direction of `in_x` gives the direction of the binding. Thus one call binds each channel of a link of TL-UL or TL-C.

`U` and `V` are the types of the two handles. This example binds two buffers:

```text
instance first = tl::Buffer(P, tl::uniform(tl::DEFAULT));
instance second = tl::Buffer(P, tl::uniform(tl::PIPE));
tl::connect(@TypeOf(first), @TypeOf(second), first, second);
```

The helper reads the ports of `down` with `@ports`, and it selects the ports by their names with `@field`. A port `in_x` of `down` without a port `out_x` of `up` is an error of `@field`. The ports of a family, for example `out_a[i]` of `Xbar`, have other names, so `connect` does not bind them.

## `Xbar`

```text
pub struct Range { base: Nat, size: Nat }
pub comptime fn ranges(N: Nat, R: [Range; N]) -> List[Range]
pub module Xbar(comptime P: Params, comptime R: List[Range])
```

`Xbar` connects one client of TL-UL or TL-UH to `N` managers, with `N` the length of `R`. A function can build the list from a table of managers. The language has no list literal, so `ranges(N, R)` makes the list from an array literal:

```text
instance xbar = tl::Xbar(P, tl::ranges(2, [tl::Range(0, 64), tl::Range(128, 128)]));
```

TL-UH adds messages of more than one beat, and the crossbar keeps the beats of each message together. The manager `i` has the addresses from `R[i].base` to `R[i].base + R[i].size - 1`. Each `size` is a power of two, each `base` is a multiple of its `size`, and two ranges do not overlap. A `static_assert` rejects other ranges and a link of TL-C. The message of a bad range gives its index, its base, and its size.

The ports are `in_a`, `in_a_ready`, `in_d`, and `in_d_ready` at the client, and four port families at the managers: `out_a[i]`, `out_a_ready[i]`, `out_d[i]`, and `out_d_ready[i]`. A parent selects the entry `i` with `x.out_a[i]`.

- **A.** A request goes to the manager whose range holds its address. `in_a_ready` is the ready of that manager. A request outside each range goes to an instance of `Error`.
- **The gap.** The instance of `Error` exists only when the ranges do not cover each address. When they cover the address space, the crossbar has no logic for it. This is a static decision.
- **D.** A round-robin arbiter of `util` selects between the responses. `Error` is the input `N` of the arbiter. A response of more than one beat keeps D until its last beat, and the other managers wait. `beat` counts the beats at the output of the arbiter.

The crossbar has one client, so it does not change the field `source`. It has no queue. Put a `Buffer` before or after it for a register stage.

## `ClientXbar`

```text
pub comptime fn merged(P: Params, S: List[Range]) -> Params
pub module ClientXbar(comptime P: Params, comptime MaxSize: Nat, comptime S: List[Range])
```

`ClientXbar` is the port of the `TLXbar` of Rocket Chip, in the form with one manager. It connects `N` clients of TL-UL or TL-UH to one manager, with `N` the length of `S`. The tile of the Chipyard `TinyRocketConfig` has this form as its master crossbar. It joins the data cache and the instruction cache. `MaxSize` is the largest message of the manager in bytes.

The ports at the clients are the arrays `in_a`, `in_a_ready`, `in_d`, and `in_d_ready`, with the entry `i` for the client `i`. A parent binds each entry, because `connect` binds only single ports. The ports at the manager are `out_a`, `out_a_ready`, `out_d`, and `out_d_ready`. The client side has the `Params` `P`, and the manager side has `merged(P, S)`.

- **Sources.** `S[i]` is the range of the source ids of the client `i` at the manager. A range is a `Range` of ids, as `Xbar` has a `Range` of addresses. The manager side has a `source` field that holds each id of each range. A request of the client `i` gets the id in `S[i]` that has the low bits of its own `source`.
- **A.** The requests share the channel to the manager. In an idle cycle, a round-robin arbiter selects a winner. The winner keeps A until the last beat of its message, and the other clients wait. The search goes from the highest index down. It starts below the last winner, and it goes round to the highest client. After the reset, the highest client comes first.
- **D.** A response goes to the client whose range holds its `source`, with the low bits of that `source`. `out_d_ready` is the ready of that client. A response whose `source` is in no range stays on D.

A `static_assert` rejects a link of TL-C and fewer than two clients. It also rejects a range that is not aligned or that has more ids than `P` can name, and two ranges that overlap. A `MaxSize` must be a power of two above one beat, and the field `size` must name it.

The arbiter is the arbiter of Rocket Chip, with its three registers. `beats_left` counts the beats of the message on A, and `mask` holds the last winner and each client above it. `state` is the one-hot winner of the message. `Xbar` has another arbiter on D: the round-robin arbiter of `util`, which searches up from the last winner. The two crossbars share the ranges, their checks, and `decode`.

`just sec-chipyard` compares the crossbar with the master crossbar of the tile of the reference, in the pair `master_xbar` of [`tests/sec/chipyard/`](../../tests/sec/chipyard). `P` has 32 address bits, 64 data bits, 1 source bit, and 4 size bits. `MaxSize` is 4096, and the ranges are `(1, 1)` and `(0, 1)`. A top selection takes no list, so the subject is a wrapper in [`tests/sec/designs/tile_leaves/`](../../tests/sec/designs/tile_leaves). The wrapper also stands in for the instruction cache: it sends a `Get` of one block of 64 bytes. The two monitors of the reference are flat in the pair, and their registers have no line. The vectors test three clients too.

## `Error`

```text
pub module Error(comptime P: Params)
```

`Error` is a manager of TL-UL or TL-UH that denies each request, as the TileLink specification requires for an address with no manager. It has the ports `in_a`, `in_a_ready`, `in_d`, and `in_d_ready`. `Xbar` uses it for its gap, and a design can use it alone.

- It takes each beat of a request. A `PutFullData` of more than one beat thus ends before the response.
- After the last beat of the request, it gives the response on D, and `in_a_ready` is false until the last beat of the response.
- The response has the `size` and the `source` of the request, `denied` true, and `param`, `sink`, and `data` at 0.
- The response opcode follows the request opcode: `AccessAck` for a `Put`, `AccessAckData` for a `Get` and for an atomic operation, `HintAck` for an `Intent`, and `Grant` for an `Acquire`.
- A response with data has each beat that its `size` gives, and each beat has `corrupt` true.

The registers of the response have a reset value, so the data outputs are known after the reset also when `valid` is false.

## `Fragmenter`

```text
pub enum EarlyAck: UInt[2] { None = 0, AllPuts = 1, PutFulls = 2 }
pub comptime fn fragmented(P: Params, MaxSize: Nat, Early: EarlyAck) -> Params
pub module Fragmenter(comptime P: Params, comptime MaxSize: Nat, comptime Early: EarlyAck)
```

`Fragmenter` is the port of the `TLFragmenter` of Rocket Chip, in the form that each fragmenter of the Chipyard `TinyRocketConfig` has. It connects a client of TL-UH to a manager that takes messages of one beat. It splits each request of more than one beat into fragments of one beat. It joins the responses of the fragments into the response of the request. `MaxSize` is the largest message in bytes. The ports at the client are `in_a`, `in_a_ready`, `in_d`, and `in_d_ready`. The ports at the manager are `out_a`, `out_a_ready`, `out_d`, and `out_d_ready`. The client side has the `Params` `P`, and the manager side has `fragmented(P, MaxSize, Early)`.

- **Sizes.** A fragment has at most one beat, so the manager side has a `size` field that holds the size of one beat. A request of one beat or less goes through as one fragment with its own size.
- **Sources.** The manager side has a wider `source`. Below the source of the client, each fragment carries its number, a toggle, and with `PutFulls` a flag of a `PutFullData`. The number has `log2(MaxSize / B)` bits, with `B` the bytes of a beat. The fragments of a request count down to the number 0. The client can use a source again after the first beat of its response. The toggle thus tells the fragments of two requests with one source apart.
- **A.** A request with data sends its beats as its fragments. A request without data, for example a `Get`, goes through a `Repeater` of `util`, which sends it once for each fragment. The address of a fragment is the address of the request plus the bytes before the fragment. A repeated request has a full mask.
- **D.** Each beat of a response goes to the client with the size of the request and the source of the client. The manager acknowledges each fragment of a put, and the client gets one acknowledge. For the puts of `Early`, it is the first one. For each other put, it is the last one. `None` names no put, and `AllPuts` names each put.

A `static_assert` rejects a link of TL-C, a beat of one byte, and a `MaxSize` that is not a power of two above one beat.

The port has these limits against the Rocket Chip class. Each fragmenter of `TinyRocketConfig` is in them:

- A fragment is one beat. The minimum size of the class, `minSize`, is the bytes of a beat.
- The manager takes each operation at the size of one beat, so each fragment of each opcode has one beat.
- The manager denies no request. The class then passes `denied` and `corrupt` of D through, and so does the port.

`just sec-chipyard` compares the fragmenter with the `TLFragmenter_1` of the reference, the fragmenter of the scratchpad port, in the pair `fragmenter` of [`tests/sec/chipyard/`](../../tests/sec/chipyard). The parameters are `P` with 32 address bits, 32 data bits, 7 source bits, and 3 size bits, `MaxSize` 64, and `PutFulls`. A top selection takes only literals, so the subject is a wrapper in [`tests/sec/designs/fragmenter/`](../../tests/sec/designs/fragmenter). The repeater is flat in the pair. A child with its own proof must have the text of the top of that proof. The subject of the pair `repeater` is a wrapper of `Repeater`, not `Repeater` itself ([issue #1059](https://github.com/zarubaf/silicon/issues/1059)). The pair `fragmenter_clint` compares the fragmenter with the `TLFragmenter_CLINT` of the reference, the fragmenter of the CLINT. Its parameters are beats of 8 bytes, 26 address bits, `MaxSize` 64, and `None`. The vectors test two more shapes: beats of 8 bytes with `None`, and beats of 2 bytes with `AllPuts`. Some responses and requests of the vectors have `param`, `denied`, or `corrupt` set, because no pair compares these fields on D.

## Tests

The tests of the package are the files of [`tests/source/lib/tilelink/`](../../tests/source/lib/tilelink). The suite `lib` runs each file in both front ends, and `cargo xtask svsim` simulates the emitted SystemVerilog of each file with a `STEP` line. A file with `expected-error` pins the error of a parameter that a widget rejects.

Each file names the map `lib/tilelink.deps` in its `DEPS` line. A change of `lib.si` needs the new digest in that map.
