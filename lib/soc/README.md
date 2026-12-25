# The package `soc`

`soc` is the fifth package of the Silicon library. It does the work of diplomacy for TileLink with static values only, and it needs no change of the language:

- A description of each node of a TileLink graph: a client, a manager, a crossbar, and four adapters.
- `negotiate`, which computes one table with the parameters of each edge of the graph.
- Two functions that take the parameters of `tl::Buffer` and `tl::Xbar` from the table.
- Configuration fragments with a final view, a check for a cycle, and a check for a missing key.

The package is one file of Silicon source, [`lib.si`](lib.si). It uses the packages [`base`](../base/README.md) and [`tilelink`](../tilelink/README.md). [The design of the gaps of diplomacy](../../doc/design/2026-12-25-diplomacy-gap.md) is its source, sections 3, 5, and 6. The package states its model from the public TileLink specification and from the public sources of rocket-chip and Chipyard. It is no port of an upstream file.

The version is 0.1.0. The contract of an item can change until the version 1.0.

## Use

The compiler does not ship the package. Name it, `base`, `util`, and `tilelink` in the dependency map of your design. [`../soc.deps`](../soc.deps) is the map that the tests of the package use:

```text
(deps
  (root (aliases (base 0) (tilelink 2) (soc 3)))
  (package 0 "base" "0.1.0" "path+base" DIGEST "base/lib.si" (aliases))
  (package 1 "util" "0.1.0" "path+util" DIGEST "util/lib.si" (aliases (base 0)))
  (package 2 "tilelink" "0.1.0" "path+tilelink" DIGEST "tilelink/lib.si" (aliases (base 0) (util 1)))
  (package 3 "soc" "0.1.0" "path+soc" DIGEST "soc/lib.si" (aliases (base 0) (tilelink 2))))
```

Each `DIGEST` is the SHA-256 of its file, as `sha256sum` prints it. A design with a client, a crossbar, and two managers:

```text
import tilelink as tl;
import soc as soc;
comptime fn described() -> soc::Graph {
    let mut g = soc::graph();
    let cpu = soc::add(g, soc::source("cpu", 4, soc::reads(8)));
    let xbar = soc::add(g, soc::xbar("xbar"));
    let rom = soc::add(g, soc::device("rom", 0x10000, 0x10000, 8, soc::reads(8)));
    let ram = soc::add(g, soc::device("ram", 0x80000000, 0x4000, 8, soc::accesses(64)));
    soc::link(g, cpu, xbar);
    soc::link(g, xbar, rom);
    soc::link(g, xbar, ram);
    return g;
}
const G: soc::Graph = described();
const T: List[soc::Link] = soc::negotiate(G);
const P: tl::Params = soc::params(T[0]);
```

`P` holds the bundle of the edge from `cpu` to `xbar`: 32 address bits, 64 data bits, 2 source bits, 1 sink bit, and 3 size bits.

## The model

A Silicon module cannot add a node to a graph from its body. Its body runs when its parent declares the instance, and its arguments do not change after that point. Thus each component has two parts:

- **A description.** A `comptime fn` gives the node of the component as a static record. The graph holds the records before any instance exists.
- **A builder.** A module of `tilelink` or of your design takes the parameters of its edges from the table. It runs after the negotiation.

The graph has nodes and edges. An edge goes from a client side to a manager side, as the requests go. Each edge has two parameter sets:

- **Down, from the clients.** The end of the source identifiers, the operations that the clients send on A, and the operations that they take on B.
- **Up, from the managers.** The address ranges, the bytes of a beat, the end of the sink identifiers, and the operations that the managers take on A.

`negotiate` goes once through the nodes in an order in which each edge goes forward. Each node computes the down set of its edges out from the down sets of its edges in. Then the walk goes back once in the reverse order. Each node computes the up set of its edges in from the up sets of its edges out. No function negotiates a second time, so the work grows with the size of the graph and not with the number of paths.

The bundle of an edge follows from its two sets, as in rocket-chip:

| Field | Width |
| -- | -- |
| `address` | The bits of the highest address of the managers that the edge reaches |
| `data` | 8 times the bytes of a beat of the manager side |
| `source` | The bits of the largest source identifier of the client side |
| `sink` | The bits of the largest sink identifier of the manager side |
| `size` | The bits of the base-2 logarithm of the largest transfer: a `Probe` that the clients take, or an operation that the managers take |
| `cached` | True when the clients take a `Probe` and the managers take an `Acquire` |

Each width is at least 1. The size field does not read what the clients send. A request on A never has more bytes than the manager side takes, so the manager side bounds it.

## Descriptions

```text
pub struct Sizes { get: Nat, put_full: Nat, put_partial: Nat, arithmetic: Nat, logical: Nat, intent: Nat, block: Nat }
pub const NO_SIZES: Sizes
pub comptime fn reads(n: Nat) -> Sizes
pub comptime fn accesses(n: Nat) -> Sizes
pub comptime fn atomic(n: Nat) -> Sizes
pub comptime fn largest(s: Sizes) -> Nat
pub struct Ids { start: Nat, end: Nat }
```

A value of `Sizes` gives the largest transfer in bytes of each operation, and 0 for an operation that a side does not do. `block` is an `Acquire` on A, or a `Probe` that a client takes on B. `reads(n)` gives `Get` only. `accesses(n)` adds `PutFullData` and `PutPartialData`. `atomic(n)` adds the two kinds of atomic operations. `Ids(start, end)` holds the source identifiers from `start` to `end - 1`.

```text
pub comptime fn client(name: String, ids: List[Ids], emits: Sizes, supports: Sizes) -> Node
pub comptime fn source(name: String, count: Nat, emits: Sizes) -> Node
pub comptime fn manager(name: String, ranges: List[tl::Range], beat: Nat, supports: Sizes) -> Node
pub comptime fn device(name: String, base: Nat, size: Nat, beat: Nat, supports: Sizes) -> Node
pub comptime fn xbar(name: String) -> Node
pub comptime fn identity(name: String) -> Node
pub comptime fn width(name: String, beat: Nat) -> Node
pub comptime fn fragmenter(name: String, min: Nat, max: Nat, early: Bool) -> Node
pub comptime fn atomics(name: String) -> Node
```

Each function gives the record `Node` of one kind. The name of a node is for the messages and for `find`. The kinds map the two sets as this table tells:

| Kind | Edges | Down | Up |
| -- | -- | -- | -- |
| `client` | Out only | Its own: the end of its identifiers, `emits`, and `supports` | None |
| `source` | Out only | A client with the identifiers 0 to `count - 1` that takes nothing on B | None |
| `manager` | In only | None | Its own: `ranges`, `beat`, no sink identifier, and `supports` |
| `device` | In only | None | A manager of one range |
| `xbar` | In and out | Each input gets a block of identifiers, and each output gets the union of the inputs | Each input gets the union of the outputs |
| `identity` | One in, one out | No change | No change |
| `width` | One in, one out | No change | The beat becomes `beat` |
| `fragmenter` | One in, one out | More source bits, and nothing on B | `Get`, the two `Put` operations, and `Intent` grow to `max` |
| `atomics` | One in, one out | No change | A manager with `Get` and `PutFullData` takes the atomic operations of one beat |

A buffer, a crossing, and a coupler are an `identity` node. They change no parameter.

**The blocks of a crossbar.** A crossbar does not add the identifiers of its inputs. It gives each input a block of a power of two, and the larger blocks come first. Inputs with 5 and 3 identifiers get the blocks from 0 and from 8. The outputs thus need 4 source bits, where a sum needs 3. Of two equal blocks, the later input gets the lower block.

**The union of a crossbar.** On the down side, an output gets the largest transfer of each operation of the inputs. On the up side, an input gets each address range of the outputs, the largest beat, and the largest transfer of each operation. The sink identifiers of the outputs get blocks as the source identifiers do.

**The fragmenter.** A fragmenter splits a request into fragments of `min` bytes, up to requests of `max` bytes. Its client side adds the bits of `max / min`, one bit for a toggle, and one more bit when `early` is true. `early` is the early acknowledge of a `PutFullData` in rocket-chip. A manager behind the fragmenter must take at least `min` bytes for each operation that grows.

## The graph

```text
pub struct Edge { from: Nat, to: Nat }
pub struct Graph { nodes: List[Node], edges: List[Edge] }
pub comptime fn graph() -> Graph
pub comptime fn add(mut g: Graph, n: Node) -> Nat
pub comptime fn link(mut g: Graph, from: Nat, to: Nat) -> ()
pub comptime fn find(G: Graph, name: String) -> Nat
pub comptime fn inward(G: Graph, i: Nat) -> List[Nat]
pub comptime fn outward(G: Graph, i: Nat) -> List[Nat]
```

`add` puts a node into the graph and gives its index. `link` adds an edge between two indices. The nodes can come in any order. The edges into a crossbar are its inputs, in the order of the list of edges. The edges out of it are its outputs, in the same order. `find` gives the index of the node with a name. `inward` and `outward` give the indices of the edges of a node, in the order of the list of edges.

`add` and `link` copy the graph in and out, as each `mut` parameter does. For a graph with some hundred nodes, push to `g.nodes` and `g.edges` directly.

## `negotiate`

```text
pub struct Down { end: Nat, emits: Sizes, supports: Sizes }
pub struct Up { ranges: List[tl::Range], beat: Nat, sinks: Nat, supports: Sizes }
pub struct Link { down: Down, up: Up }
pub comptime fn negotiate(G: Graph) -> List[Link]
pub comptime fn params(l: Link) -> tl::Params
pub comptime fn blocks(sizes: List[Nat]) -> List[Nat]
```

`negotiate(G)` gives one `Link` for each edge of `G`, in the order of the list of edges. `params` gives the bundle of one entry, with the rule of the model. `blocks` gives the first identifier of each size, with the rule of the crossbar.

`negotiate` stops elaboration with `S014` for a graph that has no valid table:

| Fault | Message |
| -- | -- |
| An edge names an index that is not a node | `edge K names no node` |
| A client has an edge in, or a manager has an edge out | `client N has an edge in`, `manager N has an edge out` |
| A crossbar has no edge in or no edge out | `xbar N needs an edge in and out` |
| An adapter has not exactly one edge in and one edge out | `adapter N needs one edge in and out` |
| The edges make a cycle | `the graph has a cycle through N` |
| Two source ranges of a client overlap | `client N: two source ranges overlap` |
| Two address ranges of a manager or of the outputs of a crossbar overlap | `manager N: two address ranges overlap`, `xbar N: two address ranges overlap` |
| A range of a manager is not a power of two at a multiple of its size | `manager N: a range is not aligned` |
| A fragmenter is in front of a manager that takes less than `min` bytes | `fragmenter N: a manager takes less than min` |
| The clients of an edge send no operation that its managers take | `no operation in common on the edge into N` |

The message names the node `N` or the edge `K`. The node of a cycle is a node on the cycle.

## Builders from the table

```text
pub comptime fn params(l: Link) -> tl::Params
pub comptime fn xbar_ranges(G: Graph, T: List[Link], node: Nat) -> List[tl::Range]
```

A builder declares a module of `tilelink` with the parameters of its edge:

```text
instance buffer = tl::Buffer(soc::params(T[k]), tl::uniform(tl::DEFAULT));
instance xbar = tl::Xbar(soc::params(T[k]), soc::xbar_ranges(G, T, soc::find(G, "xbar")));
```

`xbar_ranges` gives one range for each output of a crossbar, in the order of its outputs. An output that reaches more than one range stops elaboration, because `tl::Xbar` decodes one range for each output.

`tl::Xbar` takes one parameter set for each of its ports. An output edge of the table can have fewer address bits or fewer size bits than the input edge. Thus a parent converts the messages between the crossbar and a manager with a narrower edge, as the worked example of the design does.

## Configuration

```text
pub struct Key(comptime T: Type) { set: Bool, v: T }
pub comptime fn some(T: Type, v: T) -> Key[T]
pub comptime fn from(T: Type, U: Type, a: Key[T], v: U) -> Key[U]
pub comptime fn from2(T: Type, U: Type, V: Type, a: Key[T], c: Key[U], v: V) -> Key[V]
pub comptime fn apply(C: Type, F: List[fn (C, C) -> C], none: C, site: C) -> C
pub comptime fn resolve(C: Type, F: List[fn (C, C) -> C], none: C) -> C
pub comptime fn alter(C: Type, F: List[fn (C, C) -> C], here: fn (C, C) -> C, none: C) -> C
```

A configuration is a struct `C` of your design, and each field of `C` is a `Key`. The keys are thus a closed set. `none` holds each key with `set` false. A fragment is a function `fn (site: C, up: C) -> C`:

- `up` is the answer of the fragments to its right. A fragment returns `up` with its own keys changed.
- `site` is the final configuration. A fragment reads it for a value that a fragment to its left can change.

The fragment 0 of the list is the leftmost one, and it wins. A fragment reads `site` only through `from` or `from2`. These give a key that is set only when the keys that they read are set. `some(T, v)` gives a key with the value `v`.

```text
comptime fn base(site: Keys, up: Keys) -> Keys {
    let mut c = up;
    c.xlen = soc::some(Nat, 64);
    c.beat = soc::from(Nat, Nat, site.xlen, site.xlen.v / 8);
    return c;
}
```

`resolve` applies the fragments in rounds. The first round has each key unset in `site`, and each later round reads the result of the round before. A chain of `site` reads gets one step longer in each round, so the keys + 1 rounds end each chain. Then `resolve` stops elaboration with `S014` for a key that is still unset:

- `key K has no value`: no fragment writes `K`, also when each key of `site` has a value.
- `key K waits on a cycle of site reads`: a fragment writes `K`, but the chain of its reads comes back to itself.

`alter` gives the view at one place, for example of one tile. It puts the fragment `here` in front of `F`, so `here` wins, and each `site` read of `F` sees its values. Two tiles thus see two values of one key, and each key that reads it follows.

A direct read of the field `v` of `site` hides an unset key, and the checks then cannot find a cycle. A key with no value has the value of `none`, so a division by it needs a guard.

## Cost

These are the fuel units of `cost` in both front ends. The graph alone is the cost of `add` and `link`.

| Graph | Graph alone | Graph and table |
| -- | -- | -- |
| A chain of 20 crossbars | 44,911 | 132,585 |
| A chain of 40 crossbars | 147,291 | 299,485 |
| 5 clients and 20 managers on one crossbar | 70,835 | 206,718 |
| `TinyRocketConfig`, 51 nodes and 49 edges | 318,141 | 495,041 |

The table grows with the edges: 88 thousand units for 20 levels and 152 thousand for 40 levels. A negotiation that reads each input two times doubles its work for each level. The default fuel of 100 million units then ends at 18 levels.

## What the package does not model

- The FIFO domains of the managers and the FIFO requests of the clients. A FIFO fixer is an `identity` node.
- The visibility of a manager to a client. Each input of a crossbar reaches each output.
- The minimum latency of a manager, and the user and echo fields of a bundle.
- The smallest transfer of each operation. A size range of rocket-chip has a smallest and a largest size, and `Sizes` keeps the largest one.
- The address decode of a crossbar of rocket-chip. `tl::Xbar` has its own decode.
- An address set with a mask that is not contiguous. Each range is a power of two at a multiple of its size.
- The interrupt graph, the clock and reset graph, and the wires between modules.
- The names of the modules and of the instances of the reference.

## Tests

The tests of the package are the files of [`tests/source/lib/soc/`](../../tests/source/lib/soc). The suite `lib` runs each file in both front ends, and `cargo xtask svsim` simulates the emitted SystemVerilog of each file with a `STEP` line. A file with `expected-error` pins a message of `negotiate` or of `resolve`.

[`tiny_rocket.si`](../../tests/source/lib/soc/tiny_rocket.si) describes the TileLink graph of the Chipyard configuration `TinyRocketConfig`. It compares the table with three kinds of facts of the reference. These are the bundles of the 59 module names that carry one, the size fields of 27 crossbar ports, and the ports of 9 devices.

Each file names the map `lib/soc.deps` in its `DEPS` line. A change of `lib.si` needs the new digest in that map.
