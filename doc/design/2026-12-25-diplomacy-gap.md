# Diplomacy and the configuration system: the gaps

- Status: draft
- Date: 2026-12-25

## 1. Purpose and scope

Issue #669 asks what the language lacks for diplomacy and for the configuration system of Chipyard, before a port starts.
Goal c of the tracking issue #678 is "diplomacy and the high configurability", proven equivalent for a set of Rocket SoCs.
This document gives the answer as a design with measurements.

The document has these parts:

- Section 3 gives a model of what diplomacy and the configuration system do.
- Section 4 gives what diplomacy produced for `TinyRocketConfig`, from the reference text of #673.
- Section 5 gives what Silicon can express today, with experiments in both front ends.
- Section 6 gives the architecture of a library that does the work of diplomacy.
- Section 7 gives the gaps, each with its evidence, its size, and a recommendation.
- Section 8 gives a staged plan, a drafted issue for each gap, and the decisions for the owner.
- Section 9 lists what this document does not know.

The document reads the reference text only for its structure: the module names, the instance tree, and the port widths.
It copies no line of that text.
It describes rocket-chip and Chipyard from the public sources, in its own words.
Section 9 lists each such claim that no experiment checked.

The [design of the Chipyard equivalence](2026-12-22-chipyard-equivalence.md) is the frame of this document.
Its decision 5 of section 13.5 applies here.
Step 1 of the port keeps the module borders, the instance names, and the registers of the reference.
This document takes that decision as given.

## 2. Summary

**The model.**
The configuration is a partial map from typed keys to values.
Ordered fragments make it, and a fragment can read the final map.
A fragment also selects which modules exist and where they attach.
Diplomacy builds a graph of nodes first, and each node computes the parameters of its edges from its neighbors.
Then each module builds its hardware with the parameters of its own edges.

**The conclusion.**
A library in Silicon source can compute each negotiated parameter, because the parameters are static values before any instance exists.
A component cannot add its own node from inside its body, so each component splits into a description and a builder.
A top that serves many configurations needs two more things that the language lacks today.
These are stable instance names, and builders in one list for modules of different types and widths.

**What works today.**
Both front ends accept each experiment of section 5 and give the same output:

- A negotiation of a crossbar and its managers gives the widths of the PRCI bus of the reference.
- A memoized negotiation in topological order gives one table of edge parameters for a graph of 5 clients and 20 managers.
- Configuration fragments with a view of the final value resolve, and a cycle or a missing key stops elaboration.
- A top in the shape of section 6.3 elaborates.
  It has a configuration, a graph, one table, a loop over the tiles, and a loop over device builders.

**The central gaps.**
Gaps 2 and 3 of section 7 decide whether one top can serve many configurations.
Each of them has a candidate design with a language change and an ADR.
Stage 0 of the plan needs neither of them.

**The answers to the questions of #669.**

| Question | Answer |
| -- | -- |
| Do a struct and a `comptime fn` for each override express a configuration? | Yes, with a value "unset" for each key, so that a cycle or a missing key is an error (section 5.5). |
| Can a `comptime fn` compute the negotiated parameters of a graph? | Yes. The library computes one table in topological order (section 5.3). |
| What is the smallest language addition? | None for stage 0. A generic top needs a name key on an instance and a handle of any instance (section 7). |
| Which parts are essential? | The negotiation, the address decode, the source blocks, the module tree, and the boot ROM contents. The implicit `Parameters`, the cake pattern, and the lazy modules are artifacts of Scala. |
| How does a negotiated parameter set stay visible? | `diagnostic` writes the record of each edge, and `observe` prints it in both front ends (section 5.3). |

## 3. The model of the reference

This section describes the reference from the public sources of rocket-chip, of its library CDE, and of Chipyard.
Section 9 lists the claims that no experiment of this document checked.

### 3.1 The configuration

The configuration system of rocket-chip is the library CDE.
Its model has four parts:

- **A key.** A `Field[T]` is a key with a value type `T` and an optional default value.
- **A fragment.** A `Config` is a partial function from a key to a value.
  The function gets three views: `site`, `here`, and `up`.
- **Composition.** `A ++ B` makes one configuration from two.
  For a key, `A` wins when it holds the key, else `B` answers.
- **The views.** `up` is the answer of the fragments to the right.
  `here` is the answer of the current composition.
  `site` is the final configuration at the place of the lookup.

A lookup with `site` gives late binding.
A fragment on the right can read a key that a fragment on the left sets.
For example, a beat width can follow the final `xlen`, also when a later fragment changes `xlen`.
A lookup is lazy, so a cycle of `site` reads never ends, and a key with no value and no default is an error.

A view can also change by place.
A parent can give a child a changed configuration, for example with `alter`.
Each tile thus sees its own tile parameters under one key.

A fragment does more than set values.
It selects which modules exist and where they attach: the list of tiles, the devices, and the bus of each device.
Chipyard builds each configuration as a chain of such fragments, and `TinyRocketConfig` is one chain.

### 3.2 The graph and the negotiation

Diplomacy has a graph phase and a hardware phase.

**The graph.**
Each `LazyModule` is a Scala object.
Its constructor adds nodes and edges, but it makes no hardware.
An edge joins an outward port of one node to an inward port of another node, for example with `:=`.

**The negotiation.**
Each node computes the parameters of its edges on demand, from the parameters of its neighbors.
The evaluation is lazy and goes node by node, not in one pass down and one pass up.
For an acyclic graph, the result equals one pass in topological order for each direction.

**The hardware.**
After the negotiation, each `LazyModule` makes its module, a `LazyModuleImp`.
The body of the module reads the parameters of its edges and makes the hardware with them.

Each edge has two parameter sets:

- **Down, from the client.** A client port gives its source identifiers as a range, and the sizes that it emits for each operation.
- **Up, from the manager.** A manager port gives its address sets and the sizes that it supports for each operation.
  It also gives the beat width and the region type.

The bundle belongs to one edge, not to a node.
Its fields are five widths and a flag.
The widths are those of the address, the data, the source, the sink, and the size field.
The flag tells that the link has the channels B, C, and E.
The size width follows the larger of the largest transfers of the client and of the manager.
Two outputs of one crossbar can thus have different bundles (section 4.2).

Each node kind maps the parameters in its own way:

| Node kind | What it does with the parameters |
| -- | -- |
| Source | It starts the down flow. A client, for example a cache, has only outward edges. |
| Sink | It starts the up flow. A manager, for example a memory, has only inward edges. |
| Adapter | One inward and one outward edge for each connection. One function maps the down set, and one maps the up set. A fragmenter and a buffer are adapters. |
| Identity | An adapter that changes nothing. |
| Nexus | Many inward and many outward edges. A crossbar is a nexus. |
| Junction | It splits or joins edges in fixed groups. |
| Mixed | An adapter or a nexus between two protocols, for example from TileLink to an interrupt. |

A nexus does not add the identifiers of its inputs.
It gives each input a block of a power of two, the larger blocks first.
Inputs with 5 and 3 identifiers get the ranges `[0, 5)` and `[8, 11)`.
The output thus needs 4 source bits, and a sum would give 3.

### 3.3 Parameters that change the hardware

More parameters ride on the graph, and each of them changes the logic of a widget:

| Parameter | What it changes | Needed for the goal | Library or language |
| -- | -- | -- | -- |
| The sizes that a client emits and a manager supports, for each operation | The logic of the fragmenter, of the atomics, and of the error device | Yes | Library |
| The FIFO domain of a manager (`fifoId`) and the FIFO request of a client (`requestFifo`) | The logic of the FIFO fixer, `TLFIFOFixer` | Yes | Library |
| The visibility of a manager to a client | The paths of a crossbar. A crossbar has no path to a manager that the client cannot see. | Yes | Library |
| The minimum latency of a manager (`minLatency`) | The logic of some widgets that depend on a response in the same cycle | Yes | Library |
| The user and echo fields of a bundle | Extra fields of the messages | Yes, where the reference has them | Library, with `@Struct` for the fields |
| The address decode of a crossbar | The address bits that tell the managers apart | Yes | Library |
| The crossing type of an edge | The widgets of the crossing: none, rational, or asynchronous | Yes | Library, with externs |
| The selection of modules by a fragment | Which tiles and devices exist, and their bus | Yes | Library |

### 3.4 What else uses the graph

- **Interrupts.** A second protocol of nodes routes each interrupt from a device to a controller.
- **Clock and reset domains.** A `ClockSinkDomain` puts a group of modules into one clock domain.
  An asynchronous crossing adds a source widget and a sink widget with a queue between them.
- **Cross-module wires.** A `BundleBridge` carries a value, for example a hart identifier, between two places of the tree.
  Diplomacy adds the ports at each level between them.
- **Monitors.** Each TileLink edge can get a monitor, a module with assertions and no output.
- **Names.** Each module gets a name from its parameters, for example the widths of its bundle.
  Ports of a lazy module have the form `auto_<node>_in` and `auto_<node>_out`.
- **The device tree.** The graph gives the device tree, and the build puts its binary form into the boot ROM (section 4.4).
- **Other outputs.** The memory map, the register maps, and a graph file come from the same graph.
- **Chipyard binders.** IOBinders make the ports and the IO cells of `ChipTop`, and HarnessBinders connect them in the test harness.

### 3.5 What the equivalence goal needs

The goal compares the SystemVerilog of `ChipTop` with the Silicon port (the [equivalence design](2026-12-22-chipyard-equivalence.md), section 8).
Thus the port needs what the hardware shows:

| Item | Needed for the goal | Reason |
| -- | -- | -- |
| The bundle of each edge | Yes | It gives the port widths. |
| The parameters of section 3.3 | Yes | They are logic. |
| The source blocks of a crossbar with more clients | Yes | They are logic. |
| The interrupt routing | Yes | It is wires and synchronizers. |
| The module tree, the module borders, and the instance names | Yes | Decision 5 of the equivalence design and condition 1 of its section 6.1 need them. |
| The registers of each widget | Yes | The proof pairs them by name. |
| The device tree | Yes | Its binary form is data of the boot ROM (section 4.4). |
| The monitors | No | They have no output, and the claim leaves them out. |
| The memory map, the register maps, and the graph file | No | They are outputs beside the hardware. |
| The HarnessBinders | No | The harness is outside `ChipTop`. |
| The IOBinders | Partly | The ports and the IO cells of `ChipTop` are in the claim. The port can write them by hand. |

## 4. What diplomacy produced for `TinyRocketConfig`

The counts below come from the instance tree of the reference below `ChipTop`.
The equivalence design, section 3.2, gives the totals: 984 instances and 275 modules.

### 4.1 The tree

The tree from `ChipTop` to the tile and the buses has these levels.
The text gives each instance with its module, and it leaves out the monitors.

```text
ChipTop
  system : DigitalTop
    sbus : SystemBus                       crossbar 2 to 1
    pbus : PeripheryBus_pbus               crossbar 1 to 2, 2 buffers, atomics, 2 couplers
    fbus : FrontBus                        crossbar 2 to 1, 1 buffer, 2 couplers
    cbus : PeripheryBus_cbus               crossbars 2 to 1 and 1 to 8, buffer, atomics, error device, 6 couplers
    tile_prci_domain : TilePRCIDomain
      element_reset_domain_rockettile : RocketTile
        tlMasterXbar, intXbar, dcache, frontend, dtim_adapter, fragmenter_1, dcacheArb, ptw, core
      2 buffers, 3 interrupt sinks, 3 interrupt sources
    clint_domain, plic_domain, bootrom_domain, uartClockDomainWrapper : one ClockSinkDomain each
    tlDM : TLDebugModule                   with an asynchronous TileLink crossing inside
    chipyard_prcictrl_domain : ChipyardPRCICtrlClockSinkDomain
      xbar (1 to 2), 2 fragmenters, clock_gater, reset_setter, resetSynchronizer
  41 input IO cells and 37 output IO cells, reset synchronizers, a clock gate
```

Each bus wrapper holds its crossbars, its buffers, and a coupler for each attached device or port.
A coupler is a module of its own.
In the periphery bus, each coupler holds the fragmenter of its device.

### 4.2 The TileLink modules

The table counts the modules that diplomacy made for TileLink below `ChipTop`.
A "copy" is one module text of the reference.
One kind of widget has many copies, because the parameters differ.

| Kind | Copies | Instances | What differs between the copies |
| -- | -- | -- | -- |
| Monitor | 44 | 45 | The parameters of the edge. Each monitor is a child of the widget on its edge. |
| Queue of a TileLink channel | 19 | 21 | The bundle. The address has 14 to 64 bits, and the source has 1 to 8 bits. The data has 8, 32, or 64 bits. The size field has 3, 4, or 8 bits. |
| Coupler | 10 | 10 | The bus and the device in the name |
| Repeater | 10 | 11 | The channel, and the address width: 12, 13, 17, 21, 26, 28, 29, or 32 bits |
| Buffer | 9 | 9 | The bundle, and the ports that `firtool` removed |
| Fragmenter | 9 | 9 | The device in the name, and the bundle of its repeater |
| Crossbar | 8 | 8 | The bus name, the number of inputs and outputs, and the bundle |
| Error device, width adapter, atomics | 2 each | 2 each | The bundle and the bus |
| Asynchronous crossing | 2 widgets, 4 queue halves | 2 and 4 | The direction |
| Other TileLink modules | 19 | 19 | Devices and debug parts, for example the UART, the PLIC, the boot ROM, and the serial link |

The names of the copies show the bundle parameters.
A name such as `TLBuffer_a29d64s7k1z3u` holds the five widths of the bundle, then `u` or `c`.
The widths are those of the address, the data, the source, the sink, and the size field.
These are the six fields of `tl::Params`, in the same order.
59 modules below `ChipTop` carry such a bundle in their name, with 18 different bundles.

A name gives one bundle, but a module can have more than one.
The crossbar `TLXbar_cbus_out_i1_o8_a32d64s7k1z4u` has a size field of 4 bits at its input and at one output.
Its other seven outputs have a size field of 3 bits.
The port widths, not the name, give the bundle of each edge.

Two copies can have the same bundle and still differ.
`TLBuffer_a29d64s7k1z3u` and `TLBuffer_a29d64s7k1z3u_1` differ in four ports of the D channel: `param`, `sink`, `denied`, and `corrupt`.
The first copy lost them.
Its context probably drives constants there, and `firtool` removed the ports.
The suffix `_1` comes from `firtool`, not from diplomacy.

### 4.3 The smallest bus

The bus of `chipyard_prcictrl_domain` is the smallest real bus with a crossbar and its managers.
The reference shows these facts:

- **The crossbar.** `TLXbar_prcibus_i1_o2_a21d64s7k1z3u` has one client and two managers.
  Its bundle has 21 address bits, 64 data bits, 7 source bits, 1 sink bit, and 3 size bits.
- **The address map.** The memory map gives the clock gater 4,096 bytes at `0x100000`, and the tile reset setter 4,096 bytes at `0x110000`.
- **The decode.** The crossbar routes a request by the address bit 16 alone.
  The two bases differ only in that bit, so diplomacy needs no other bit.
  An address outside both ranges thus goes to one of the two managers, and the crossbar has no error path.
- **The state.** The crossbar has four registers.
  They are a count of the beats left, a round-robin mask, and two owner flags.
- **The ports.** The D inputs of the managers have no `param`, `sink`, `denied`, and `corrupt`.
  The manager at `0x110000` has no data on A and no data on D.
  The crossbar itself lacks four of its own outputs: its D channel to the client has no `param`, `sink`, `denied`, and `corrupt`.
  `firtool` removed these ports, because the context drives constants there or reads nothing.
- **The children.** The crossbar holds one monitor.
  Each manager is behind a fragmenter with a repeater.
  The clock gater holds a register vector with an asynchronous reset.

The 7 source bits come from outside the bus.
The module names suggest a chain.
The control bus has two clients, and its input crossbar has one source bit more than the system bus.
The system bus has 6 source bits, the front bus has 5, and the crossbar of the tile has 1 bit.
This chain is the down flow of section 3.2.

The debug crossbar `TLXbar_dmixbar_i1_o2_a9d32s1k1z2u` has 9 address bits.
Its decode reads 5 address bits in two comparisons.
Thus the decode bits are a function of the whole address map, not one bit in general.

### 4.4 The boot ROM

The module `TLROM` of the boot ROM holds a constant table of 512 words of 64 bits.
Its bytes hold the magic number of a flattened device tree and strings of the device tree, for example `riscv` and `sifive`.
The device tree is thus data of the hardware, and the claim of the equivalence covers it.
A configuration with another device or another address changes the table.

## 5. What Silicon can express today

Each experiment of this section is a source file that both front ends ran: `silicon` and `silicon-check`, built from `main` at `ba7c5366`.
Section 10 gives the method.
Each output below is the same in both front ends, unless the text says otherwise.

### 5.1 Static values as parameters

These features exist, and the book and `lib/tilelink` use them:

| Feature | Where | Use for diplomacy |
| -- | -- | -- |
| A struct of static fields as a module parameter | `tl::Params`, `tl::Buffer(P, S)` | The bundle parameters of an edge |
| A `comptime fn` that computes a value | `b::log2_ceil`, `tl::beat_width` | The negotiation functions |
| A generic module over a type | `u::Queue(T, depth, flow, pipe)` | A widget over any message |
| A port family | `out_a[i]` of `tl::Xbar` | A nexus with N managers |
| A list of ranges | `tl::Xbar(P, R)` | An address map |
| `@ports`, `@field`, `@TypeOf` | `tl::connect` | A link of two widgets by their port names |
| A function that builds hardware | `tl::stage`, `tl::beat` | A part of a widget |
| A function value | Front-end spec, section 5.1 | A node kind with its own map |
| `List[T]` of records | Section 5.3 below | A graph |
| `diagnostic` and `observe` | Book chapter 13 | A view of each negotiated edge |

A `List` of static records can also be a module parameter.
The experiment `list_param.si` builds a list of three ranges in a `comptime fn` and passes it to a module.
Both front ends give the module the name `Decoder$0he27e381244041ab7` and three outputs `hit$0f` to `hit$2f`.

### 5.2 A two-level negotiation

`negotiate.si` computes the bundle of a link from both of its ends.
The client gives its source count and its largest transfer.
The managers give their ranges and their largest transfers.
Both ends are static values before any instance exists:

```text
struct ClientP { sources: Nat, max_transfer: Nat }
struct ManagerP { base: Nat, size: Nat, max_transfer: Nat }

comptime fn negotiate(c: ClientP, N: Nat, M: [ManagerP; N], beat: Nat) -> tl::Params {
    let mut top = 1;
    let mut largest = 0;
    comptime for i in 0..N {
        top = max(top, M[i].base + M[i].size);
        largest = max(largest, M[i].max_transfer);
        static_assert(M[i].max_transfer >= beat, "manager " + str(i) + " cannot take one beat");
    }
    let transfer = max(c.max_transfer, largest);
    return tl::Params(b::log2_ceil(top), beat * 8, b::index_width(c.sources), 1,
                      b::index_width(b::log2_ceil(transfer) + 1), false);
}
// The link to one manager: its own address width and its own size width.
comptime fn narrow(P: tl::Params, c: ClientP, m: ManagerP) -> tl::Params { ... }

const CLIENT: ClientP = ClientP(4, 64);
const MANAGERS: [ManagerP; 2] = [ManagerP(0x100000, 0x1000, 8), ManagerP(0x110000, 0x1000, 8)];
```

The module `Soc` computes `P` first, then it declares the client, the crossbar, and the managers with it.
Each manager gets the parameters of its own edge, `narrow(P, CLIENT, MANAGERS[i])`.
The body converts the messages between the two links, also the field `size`.
Appendix A gives the full source.

The results:

- `observe` gives `(21, 64, 2, 1, 3, false)` for the crossbar link and for each manager link.
  The address width 21 and the size width 3 are those of the reference crossbar.
- A link to a manager of 4,096 bytes at address 0 gives `(12, 64, 2, 1, 4, false)`.
  Its address width and its size width differ from those of the crossbar link.
- `elab` gives the same core IR in both front ends, and `silicon build` validates the design.
- A manager with `max_transfer` 4 gives `S014` at 32:9 in both front ends, with the message "manager 1 cannot take one beat".
  A failed negotiation is thus an elaboration error at the check.

The experiment also shows two differences from the reference crossbar.
The ranges do not cover the 21-bit space, so `tl::Xbar` adds an instance `error` of `tl::Error`.
Its decode compares each address bit above the range, not bit 16 alone.
Gap 5 of section 7 gives the consequence.

### 5.3 A table of edge parameters

`graph.si` keeps a graph as a list of nodes and a list of edges.
The nodes are in topological order, so the source of each edge comes before its target.
The library computes each node once, and it reads the values of the earlier nodes from a list:

```text
// Down, once for each node in topological order: the end of the identifiers that leave it.
comptime fn down(G: Graph) -> List[Nat] {
    let mut out = list(Nat);
    comptime for i in 0..G.nodes.len() {
        let mut ins = list(Nat);
        comptime for k in 0..G.edges.len() {
            comptime if (G.edges[k].to == i) {
                ins.push(out[G.edges[k].from]);
            }
        }
        let n = G.nodes[i];
        out.push(if (n.kind == CLIENT) { n.ids } else { if (n.kind == NEXUS) { nexus_end(ins) } else { ins[0] } });
    }
    return out;
}
// One table: the parameters of each edge, from the down list and the up list.
comptime fn negotiate(G: Graph) -> List[tl::Params] { ... }
```

`nexus_end` gives each input a block of a power of two, the larger blocks first, and it returns the end of the last block.
`up` walks the nodes in reverse order and gives the highest address that each node reaches.

The results:

| Graph | Edge | Address bits | Source bits |
| -- | -- | -- | -- |
| Two clients with 5 and 3 identifiers, one crossbar, one manager | Client with 5 identifiers to the crossbar | 13 | 3 |
| The same | Client with 3 identifiers to the crossbar | 13 | 2 |
| The same | Crossbar to the manager | 13 | 4 |
| 5 clients with 5 identifiers each, one crossbar, 20 managers | Crossbar to the last manager | 18 | 6 |

The crossbar output of the first graph has 4 source bits, because its identifiers end at 11.

**The cost.**
Without the table, a function that reads its inputs two times doubles its work for each level of the graph.
`graph.si` measures a chain of levels in the `silicon` front end:

| Form | Levels | Charged fuel (`silicon cost`) | Result |
| -- | -- | -- | -- |
| Two reads for each level, no table | 12 | 3,980,534 | Elaborates |
| Two reads for each level, no table | 16 | 63,700,214 | Elaborates in 6.1 s |
| Two reads for each level, no table | 18 and 20 | Not paid | `S015` "the fuel cannot pay" in both front ends |
| One table | 16 | 15,122 | Elaborates |
| One table | 20 | 18,854 | Elaborates in both front ends |

The table form of the graph with 5 clients and 20 managers charges 151,223 units, and `silicon cost` takes 24 ms.
The review of this document measured 18.1 million units and less than 1 s for the same size with its own code.
The design rule of section 6.2 follows from these numbers.

### 5.4 The direction "up" and the order of elaboration

Elaboration executes the body of a module once, in source order.
`up_later.si` lets a client read a port type of a manager that comes later:

```text
module Top() domains() {
    output hit: Bool;
    instance c = Client(@typeInfo(@TypeOf(m.addr)).width);
    instance m = Mgr(12);
    ...
}
```

Both front ends give this error:

```text
error[S003]: 14:43: `m` is not declared
```

`up_earlier.si` declares the manager first.
The parent reads the port type of the child, `Input[UInt[12]]`, and gives its width to the client.
The width is in the field `element` of `@typeInfo`, because `Input[UInt[12]]` itself has no width.
A first form of the file read `width` directly and got `S012` for a width of zero.
Both front ends accept it, and the client becomes `Client$12`.
Thus a parent can read the port types of an earlier child, but not of a later child.

A parent cannot read the arguments of a child.
`up_args.si` prints `@typeInfo` of an instance type.
The record has the kind `instance` and no field, as the front-end spec says in section 9.3.

The language has no construct with two phases.
The only forward reference is a `wire`, and it carries hardware, not a static value.
A static value that two instances share must thus exist before both.
Sections 5.2 and 5.3 do exactly this: the parameters of the later instances are values, and the parent computes from them.

### 5.5 A configuration with fragments

`config.si` writes the configuration as a struct of keys and each fragment as a function of `site` and `up`.
Each key holds a flag `set` and a value, and the constant `UNSET` has the flag false:

```text
struct K { set: Bool, v: Nat }
const UNSET: K = K(false, 0);
comptime fn val(n: Nat) -> K { return K(true, n); }
// A fragment reads `site` only through these helpers, so an unset key stays unset.
comptime fn div(a: K, n: Nat) -> K { return K(a.set, if (a.set) { a.v / n } else { 0 }); }

struct Config { xlen: K, beat: K, uart_base: K, p: K, q: K, a: K, b: K, c: K }
type Fragment = fn (Config, Config) -> Config;

comptime fn beat_from_xlen(site: Config, up: Config) -> Config {
    let mut c = up;
    c.beat = div(site.xlen, 8);
    return c;
}
// The fragment 0 is the leftmost one, and it wins.
comptime fn apply(N: Nat, F: [Fragment; N], site: Config) -> Config {
    let mut up = DEFAULT;
    comptime for k in 0..N {
        up = F[N - 1 - k](site, up);
    }
    return up;
}
comptime fn resolve(N: Nat, F: [Fragment; N]) -> Config {
    let keys = @typeInfo(Config).fields;
    let mut site = NONE;
    comptime for r in 0..keys.len() + 1 {
        site = apply(N, F, site);
    }
    comptime for i in 0..keys.len() {
        static_assert(@field(site, keys[i].name).set, "key " + keys[i].name + " unset: a cycle or no value");
    }
    static_assert(apply(N, F, site) == site, "the fragments have no fixed point");
    return site;
}
```

The first round starts with each key unset in `site`.
Each round applies the fragments again with the result of the last round as `site`.
After K + 1 rounds for K keys, each chain of `site` reads has reached its end.
A key that is still unset then has no value, or it depends on itself through a cycle.

The results in both front ends:

| Fragments | Result |
| -- | -- |
| `rv32`, `with_uart`, `beat_from_xlen` | `xlen` 32, `beat` 4, and the UART at 268,566,528. `beat_from_xlen` is on the right, and it reads the final `xlen`. |
| One fragment with a chain of three `site` reads: `b` from `a`, `c` from `b`, `p` from `c` | `p` is 4 after 9 rounds. |
| `p` from `site.q` and `q` from `site.p` | `S014` "key p unset: a cycle or no value" |
| No fragment sets `uart_base`, and it has no default | `S014` "key uart_base unset: a cycle or no value" |

An earlier form of this experiment started `site` from the default values and ran N + 1 rounds for N fragments.
The review of this document found two faults in it.
It accepted the cycle of `p` and `q` and gave both keys a wrong value, where CDE never ends.
It also rejected the chain of three `site` reads, because 3 rounds were too few.
The form above fixes both faults.

The scheme has these properties:

- A fragment must read `site` only through the helpers.
  A direct read of the field `v` hides an unset key.
- The keys are a closed set: a new key changes the struct and the constant `NONE`.
- `@field(C, "xlen")` selects a key by a string, so a key can be a value of the program (`config.si` of the first form).

A view by place, as `alter` gives, can be a nested struct or a list of tile records in the same form.
No experiment ran such a view.

### 5.6 What the experiments did not reach

Four experiments failed with an error that is a limit of the language:

| File | Wanted | Code in both front ends |
| -- | -- | -- |
| `mixed_list.si` | A list that holds an instance of `A` and an instance of `B` | `S010` at 17:5 |
| `instance_key.si` | `instance a = A() as "buffer_1";`, a computed instance name | `S001` at 9:22 |
| `static_array.si` | `[Range; N]()` in a `comptime fn`, an array of static records of length `N` | `S010` at 8:17 |
| `builder_generic.si` | A builder with a static parameter for its edge, as a function value | `S010` at 10:21 |

The four error texts, shortened:

```text
error[S010]: 17:5: expected `Instance[A]`, but the value is a handle of `Instance[B]`; ...
error[S001]: 9:22: expected `;`
error[S010]: 8:17: a zero `T()` needs a hardware data type, not `[Range; 2]`; ...
error[S010]: 10:21: `rom` is generic; a generic function is not a value
```

`silicon build` gives these instance names in the emitted SystemVerilog:

- `i$0$manager` and `i$1$manager` for the instance `manager` in the loop of `negotiate.si`.
- `stage$2c$q` and `stage$3c$q` for the queues that the helper `tl::stage` declares in `tl::Buffer`.

The emitted module names of a struct argument have a digest, for example `tilelink$0_1_0r$0he4488e259c572a18$Xbar$0ha7ef46f1ee097b6f`.
The name map gives the arguments in full.

### 5.7 A top in the shape of the library

`top.si` has the shape of section 6.3.
A configuration holds the number of tiles and a list of devices.
Each device has a description, its name and its range, and a builder, a function value:

```text
// One wide parameter set for each device link: the type of a function value cannot depend on
// the negotiated parameters of an edge.
const WIDE: tl::Params = tl::Params(32, 64, 4, 1, 3, false);
struct Reply { a_ready: Bool, d: b::Valid[tl::D[WIDE]] }
type Builder = fn (b::Valid[tl::A[WIDE]], Bool) -> Reply;
struct Device { name: String, base: Nat, size: Nat, build: Builder }
struct Config { tiles: Nat, devices: List[Device] }

fn rom(a: b::Valid[tl::A[WIDE]], d_ready: Bool) -> Reply {
    instance device = Manager(WIDE);
    device.in_a := a;
    device.in_d_ready := d_ready;
    return Reply(device.in_a_ready, device.in_d);
}
comptime fn tiny() -> Config {
    let mut d = list(Device);
    d.push(Device("bootrom", 0x10000, 0x10000, rom));
    d.push(Device("uart", 0x10020000, 0x1000, uart));
    return Config(2, d);
}
module Soc() {
    let C = tiny();
    let G = graph(C);
    let T = negotiate(G);
    ...
    comptime for t in 0..C.tiles {
        instance tile = Tile(T[t]);
        output tile_address[t]: UInt[T[t].address];
        tile_address[t] := tile.address;
    }
    let R = [tl::Range(C.devices[0].base, C.devices[0].size), tl::Range(C.devices[1].base, C.devices[1].size)];
    instance xbar = tl::Xbar(WIDE, tl::ranges(2, R));
    ...
    comptime for i in 0..C.devices.len() {
        diagnostic(C.devices[i].name, T[C.tiles + i]);
        static_assert(fits(T[C.tiles + i]), "a device link is wider than WIDE");
        let r = (C.devices[i].build)(xbar.out_a[i], xbar.out_d_ready[i]);
        xbar.out_a_ready[i] := r.a_ready;
        xbar.out_d[i] := r.d;
    }
}
```

`graph` and `negotiate` are the functions of section 5.3 with a graph of tiles and devices.
Both front ends elaborate the top to the same core IR, and `silicon build` validates it.
The records of the two device edges are `(17, 64, 2, 1, 3, false)` for the boot ROM and `(29, 64, 2, 1, 3, false)` for the UART.

The core IR shows the limits of this form:

- The instances are `t$0$tile`, `t$1$tile`, `xbar`, `i$0$rom$11c$device`, and `i$1$uart$11c$device`.
  The loop and the call of the builder give the names, not the description.
- Both devices are instances of one module `Manager` with the parameters `WIDE`.
  The negotiated widths 17 and 29 do not reach the device, because the type `Builder` fixes its link.
- A builder with a static parameter for its edge is no value.
  `builder_generic.si` gives `S010` "`rom` is generic; a generic function is not a value".
- The crossbar takes an array of ranges, so the top writes one range for each device slot by hand (gap 12).
- The library has no crossbar with more than one client, so the tiles are not on the bus.

## 6. The architecture of the library

### 6.1 A description and a builder for each component

In diplomacy, the constructor of a lazy module adds its own nodes to the graph.
A Silicon module cannot do this.
Its body runs when the parent declares the instance, and its arguments are fixed at that point.
A parent cannot read a later instance (`S003`, section 5.4), and it cannot read the arguments of an earlier one.

Each component of the library thus has two parts:

- **A description.** A `comptime fn` gives the node of the component as a record.
  The record holds its kind, its own parameters, and the functions of its node kind.
  The description goes into the graph before any instance exists.
- **A builder.** A module, or a function that declares the instance, takes the parameters of its edges from the table.
  It runs after the negotiation.

The user writes the description of each component next to its module.
The graph is a value, and the negotiation is a function of that value.

### 6.2 One table, in topological order

**Rule.**
The library negotiates the graph once, in topological order, into one table of edge parameters.
A builder reads its edges from the table, and no function negotiates again.

Section 5.3 gives the reason.
A function that reads its inputs two times doubles its work for each level.
At 16 levels it charges 63.7 million units of fuel, and at 18 levels the default fuel is not enough (`S015`).
The table charges 18,854 units for 20 levels.

### 6.3 The shape of a top

A top has five steps:

1. A configuration constant, resolved from fragments (section 5.5).
2. `let G = graph(C);`: the descriptions of the tiles, the buses, and the devices that the configuration selects.
3. `let T = negotiate(G);`: one table.
4. A loop over the tiles: each tile is an instance with the parameters of its edge.
5. A loop over the devices: each device has a builder, a function value in the configuration.

`top.si` of section 5.7 has this shape, and both front ends accept it.

### 6.4 What a new configuration costs

| Change | Work |
| -- | -- |
| A number of tiles, a changed address map, or devices from a known set | A few lines of a configuration fragment |
| A different bus topology | An edit of the top and of `graph` |
| An accelerator on a new port | A new description, a new builder, and an edit of the top |

### 6.5 The limit of the builders

The type of a function value cannot depend on a static parameter (section 5.7).
A builder in a list thus has one fixed type for its link.
Two forms make builders reusable today or later:

- **A fixed link.** Each builder takes a link of one wide parameter set, as `WIDE` in section 5.7.
  The device then has the wide ports, not the negotiated ports.
  Such a device does not match the ports of its reference, so step 1 of the port cannot use this form.
- **A handle of any instance.** A builder returns the handle of its instance, and the top binds the ports with `@ports` and `@field`.
  This needs a language change (gap 3).

The instance names have the same problem.
The loop and the call give the names, for example `i$0$rom$11c$device`, and the description cannot give its own name (gap 2).

Thus gaps 2 and 3 decide whether one top serves many configurations.
Without them, each topology is a top by hand, with direct calls of the builders.
The direct calls work today, because a generic function can take the parameters of its edge.

## 7. The gaps

Each gap has a number, its evidence, a size, the candidate designs, and a recommendation.
"Library" means Silicon source in `lib/`.
"Tool" means `cargo xtask sec` or another command.
"Language" means a change of the spec, which needs an ADR.
The next free ADR number is 0049, because the parked channel type holds 0048.

The gaps are in the order of their weight for goal c.

### Gap 1: no library for descriptions, builders, and the table

**Evidence.**
Sections 5.2, 5.3, and 5.7 show the negotiation as static values.
No package holds it, and `lib/tilelink` takes `Params` as six numbers from the user.

**Size.**
Large.
The reference uses TileLink, interrupts, clocks, and cross-module wires as protocols of nodes.
Each protocol needs records for its two parameter sets, the parameters of section 3.3, and a function for each node kind.

**Candidate designs.**

1. **Hand-threaded parameters.**
   Each top computes each edge by hand.
   Each configuration is then a separate top.
2. **The library of section 6.**
   Descriptions, builders, and one table.
3. **A graph phase in the language.**
   A new construct runs a part of each module body first, as `LazyModule` does.
   It changes the evaluation order of the spec, so it needs an ADR.

**Recommendation.**
Design 2.
Design 3 adds encapsulation, because a module then describes its own node.
It gives no parameter that the library cannot compute.

### Gap 2: instance names

**Evidence.**
The reference names its instances `xbar`, `fragmenter_1`, `coupler_to_clint`, and `nodeOut_a_q`.
A Silicon instance gets its name from the loop and the call: `i$0$manager`, `stage$2c$q`, and `i$0$rom$11c$device` (sections 5.6 and 5.7).
An instance takes no name key (`instance_key.si`, `S001`).
Condition 1 of section 6.1 of the equivalence design pairs the child instances by name.

**Size.**
Medium, and central for a generic top (section 6.5).

**Candidate designs.**

1. **A name map that the library writes.**
   The descriptions hold the reference names, and the library writes a map from each Silicon path to its name for `cargo xtask sec`.
2. **A name key on an instance.**
   `instance device = Manager(Q) as Name;` gives the instance a computed name, as the `as` key of a port does.
   The emitted names then equal the reference names.
   This is a language change with an ADR.
3. **A map by hand.**
   It breaks at each change of a configuration.

**Recommendation.**
Design 2, with its ADR drafted early, because each builder of the library needs it.
Design 1 serves stage 0b until the ADR is decided.
Design 3 is rejected.

### Gap 3: one list of builders for modules of different types and widths

**Evidence.**
A list holds instances of one module with one set of arguments only (`mixed_list.si`, `S010`).
A builder over the parameters of its edge is no value (`builder_generic.si`, `S010`).
A builder of a fixed type gives each device the wide link, not its negotiated link (section 5.7).

**Size.**
Large, and central for a generic top.

**Candidate designs.**

1. **A top for each topology.**
   The top calls each builder directly, with the parameters of its edge.
   This works today.
2. **A fixed link with padding.**
   It works today, but the device ports differ from the reference, so step 1 cannot use it.
3. **A handle of any instance.**
   A type such as `Instance[_]` holds an instance of any module, with `@ports` and `@field` as its only access.
   A builder returns it, and the top binds the ports by the keys of the table.
   This is a language change with an ADR.
4. **A function value with static parameters.**
   A function type such as `fn (comptime P: tl::Params, b::Valid[tl::A[P]]) -> ...` depends on a parameter.
   This is a larger language change with an ADR.

**Recommendation.**
Design 1 for step 1 and for stage 0 of the plan.
Design 3 for the generic tops, with an ADR after stage 1 measures the count of builders.
Design 4 is the larger change, and design 3 covers the same need.

### Gap 4: the tool work for `cargo xtask sec`

**Evidence.**
`firtool` removed four outputs of the PRCI crossbar itself and some inputs at its manager ports (section 4.3).
`cargo xtask sec` pairs ports by their exact names, and the Silicon names differ (`in_a$data$size` against `auto_anon_in_a_bits_size`).
Each child of a bus is a Silicon module, never the text of the reference child.

**Size.**
Large, in the tool.

**The work, in order:**

1. A port map, or flat Silicon ports with the reference names from `as` keys.
2. Unpaired inputs of the unit, with the constant rule of section 6.3 of the equivalence design.
   Unpaired outputs of the unit, with the duty on the parent.
3. A rule for a monitor, or for any child with no output.
4. A module map: one Silicon module against the copies with the suffix `_1`.
5. A pairing of instance paths beyond the `child` lines of one text.
6. A child with its own proof, a stand-in by contract.
   Section 13 of the equivalence design does not build it, and each bus child needs it.
7. The composition check for a whole wrapper.

**Recommendation.**
Tool, in this order.
Stage 0b needs items 1 to 3.

### Gap 5: the widgets do not have the shape of the reference

**Evidence.**
The reference crossbar of section 4.3 decodes by bit 16, has no error path, and keeps four registers.
`tl::Xbar` decodes each bit above the range, adds `tl::Error` for the gap, and keeps an owner index and a beat index.
A free address outside both ranges shows the difference at the outputs.

**Size.**
Large: each widget of section 4.2 needs a version in the shape of its reference.

**Candidate designs.**

1. Change the widgets of `lib/tilelink` to the reference shape.
2. Keep `lib/tilelink` in the style of Silicon, and add a separate package for step 1.
3. Prove the widgets of `lib/tilelink` against the reference with a refinement map.

**Recommendation.**
Design 2.
The package of step 1 is throwaway code by decision 5, so it must not change the library of goal a.

### Gap 6: the decode of a crossbar

**Evidence.**
The PRCI crossbar reads only bit 16, and the debug crossbar reads 5 bits (section 4.3).
`decode.si` computes the mask of the PRCI bus: both front ends print 65,536, which is bit 16.

**Size.**
Medium.
The function must give the bits of the decoder of rocket-chip for each address map, because the proof reads each address.

**Recommendation.**
Library.
Test the function against the decode of each crossbar of the three configurations.

### Gap 7: the device tree in the boot ROM

**Evidence.**
The boot ROM holds the binary device tree (section 4.4).

**Size.**
Medium.

**Candidate designs.**

1. **A generator.**
   A `comptime fn` writes the device tree from the graph, byte for byte equal to the reference.
   The spec gives no conversion from a character to its code, so a library needs a table of characters.
2. **A copied table.**
   The port takes the 512 words from the reference text.
   The table is third-party content, so #673 must permit it, and each configuration needs its own table.

**Recommendation.**
Design 1 as the goal, because each configuration changes the table.
Design 2 only for the first configuration, and only after #673 permits it.

### Gap 8: the parameters of section 3.3

**Evidence.**
The emitted and supported sizes, the FIFO domains, the visibility, `minLatency`, and the user fields change the logic of widgets.
No experiment of this document modeled them.

**Size.**
Medium: they grow the records of the library.

**Recommendation.**
Library.
The user fields need a bundle type with extra fields, and `@Struct` can make one.

### Gap 9: the keys and the cycles of a configuration

**Evidence.**
In section 5.5, the scheme with an unset value detects a cycle and a missing key.
A struct gives a closed set of keys.

**Size.**
Small.

**Recommendation.**
Library, with the rule of section 5.5.
No map type in the language.

### Gap 10: clock and reset crossings on edges

**Evidence.**
The reference has an asynchronous TileLink crossing in the debug module, and interrupt crossings at the tile and at the devices.
A Silicon value crosses a domain only at an extern ([ADR 0040](../adr/0040-domains-are-values-and-cross-only-at-an-extern.md)).
The crossing widgets have an asynchronous reset, so the equivalence design, section 6.5, makes them `SAME` modules.

**Size.**
Small for the language.

**Recommendation.**
Library: the crossing type of an edge selects the extern.

### Gap 11: cross-module wires

**Evidence.**
`BundleBridgeNexus_UInt1_2` carries the hart identifier.
After `firtool`, each such wire is a chain of ports through the tree, and the port copies them.
The helper `expose` of book chapter 9 makes such ports from `@ports`.

**Size.**
Small.

**Recommendation.**
No change.

### Gap 12: small limits of the static values

**Evidence.**
A `comptime fn` cannot start an array of static records of length `N` (`static_array.si`, `S010`).
`tl::Xbar` takes `[Range; N]`, so a library cannot pass the ranges of a list of devices.
A record of `observe` repeats the full package tag at each struct.

**Size.**
Small.

**Recommendation.**
Library: give `tl::Xbar` a `List[Range]`, as `list_param.si` shows for a module parameter.
Issue #809 made this change, so the listings of this document call `tl::Xbar(P, R)`, with `tl::ranges` for an array literal.

### Outside the scope of this document

[Issue #785](https://github.com/zarubaf/silicon/issues/785) and the parked ADR 0048 cover the channel type.
The port continues with loose ports.

## 8. The plan

### 8.1 Stage 0

**Stage 0a: the whole graph, with no `sec`.**

- Content: the library of gap 1, and the graph of `TinyRocketConfig` as descriptions with the reference address map.
- Done: both front ends negotiate the graph.
  For each of the 59 modules below `ChipTop` with a bundle in its name, a test compares the computed edge with the name.
  The test also compares the size width of each port of the 8 crossbars with the reference.
  Each comparison is equal.

**Stage 0b: the PRCI crossbar with `sec`.**

- Content: a crossbar in the reference shape in the package of step 1, and the decode of gap 6.
  The tool gets items 1 to 3 of gap 4.
- Done: `cargo xtask sec` gives `PASS` for the crossbar against `TLXbar_prcibus_i1_o2_a21d64s7k1z3u`.
  A mutant with the decode bit 15 gives `FAIL`.
  The parameters come from the table of stage 0a.

**An adapter: a fragmenter with its repeater child.**

- Target: `TLFragmenter_TileClockGater` with its child of the module `Repeater_TLBundleA_a21d64s7k1z3u`.
- Done: `PASS` for the repeater, then for the fragmenter with the repeater as a stand-in by contract (gap 4, item 6).

**A width: a width adapter.**

- Target: `TLWidthWidget8_4`.
- Done: `PASS` against the reference, with the widths from the table of stage 0a.

### 8.2 Later stages

| Stage | Target | It measures |
| -- | -- | -- |
| 1 | The whole PRCI domain, with a stand-in for the register vector with an asynchronous reset | Gaps 2 and 4: the names and the composition |
| 2 | The periphery bus: two buffers, the atomics, two couplers, and the UART | Gap 3: the count of builders |
| 3 | The control bus with its crossbar of 8 managers and its error device | Gap 6 against a large map |
| 4 | The system bus and the front bus, with crossbars of 2 clients | The source blocks of section 3.2 |
| 5 | The debug crossing, the interrupt edges, and the boot ROM | Gaps 7 and 10 |
| 6 | `RocketConfig` from the same sources with a second configuration | The claim of "various configurations" |

### 8.3 A drafted issue for each gap

None of these issues exists yet.
Each title follows the commit convention.

- **Issue 1:** `lib: descriptions, builders, and one negotiation table` (`C-feature`, `A-tooling`)
  - Goal: the library of section 6 for TileLink, with the source blocks of a nexus and the size rule of section 3.2.
  - Done: stage 0a of section 8.1.
- **Issue 2:** `adr: an instance takes a computed name` (`C-design`, `A-spec`)
  - Goal: an ADR for a name key on an instance (gap 2, design 2).
  - Done: the owner accepts or rejects the ADR.
- **Issue 3:** `adr: a handle of any instance` (`C-design`, `A-spec`)
  - Goal: an ADR for gap 3, design 3, with the count of builders of stage 2.
  - Done: the owner accepts or rejects the ADR.
- **Issue 4:** `xtask: sec pairs the ports and the children of a bus unit` (`C-feature`, `A-validation`)
  - Goal: items 1 to 3 of gap 4, then items 4 to 7 in separate pull requests.
  - Done: a pair in `tests/sec/` for each item passes, and its mutant fails.
- **Issue 5:** `lib: TileLink widgets in the shape of the reference` (`C-feature`, `A-tooling`)
  - Goal: a package for step 1, with the crossbar first.
  - Done: stage 0b of section 8.1.
- **Issue 6:** `lib: the address decoder of a crossbar` (`C-feature`, `A-tooling`)
  - Goal: the decode bits of gap 6.
  - Done: the bits equal the decode of each of the 8 crossbars of `TinyRocketConfig`.
- **Issue 7:** `lib: the device tree of the boot ROM` (`C-feature`, `A-tooling`)
  - Goal: gap 7, design 1.
  - Done: the generated words equal the 512 words of the reference, compared by a test that reads the reference outside the repository.
- **Issue 8:** `lib: the parameters that change the widget logic` (`C-feature`, `A-tooling`)
  - Goal: the parameters of section 3.3 in the records of the library.
  - Done: the fragmenter of section 8.1 and the FIFO fixer elaborate from them.
- **Issue 9:** `lib: configuration fragments with a cycle check` (`C-feature`, `A-tooling`)
  - Goal: the scheme of section 5.5 as a library.
  - Done: test files for a chain, a cycle, and a missing key in both front ends.
- **Issue 10:** `lib: crossings on edges` (`C-feature`, `A-tooling`)
  - Goal: the crossing type of an edge selects an extern.
  - Done: the debug crossing of stage 5 elaborates with the reference text as `SAME` modules.
- **Issue 11:** `lib: forward a group of ports through one level` (`C-feature`, `A-tooling`, `P-low`)
  - Goal: a helper for the cross-module wires of gap 11.
  - Done: a test file forwards the ports of a child in both front ends.
- **Issue 12:** `lib: the crossbar takes a list of ranges` (`C-enhancement`, `A-tooling`, `P-low`)
  - Goal: `tl::Xbar` with a `List[Range]` parameter.
  - Done: `top.si` of section 5.7 builds the ranges from the list of devices.

Each issue goes into the milestone "Chipyard port".

### 8.4 Decisions for the owner

1. **The architecture.**
   Know: each component splits into a description and a builder, and each top has the shape of section 6.3.
   Recommendation: accept.
2. **One table.**
   Know: the library negotiates once, in topological order, and the user lists the nodes in that order or the library sorts them.
   Recommendation: accept.
3. **The configuration.**
   Know: the keys are a closed struct, and a fragment reads `site` only through helpers.
   An unset key after K + 1 rounds is an error.
   Recommendation: accept, with no map type in the language.
4. **The generic tops.**
   Know: one top for many configurations depends on gaps 2 and 3, which both need an ADR.
   Recommendation: draft the ADR for the instance name key now, and the ADR for a handle of any instance after stage 2.
5. **The name map.**
   Know: a map by hand breaks at each configuration.
   Recommendation: a map only if the library writes it.
6. **The order of stage 0.**
   Know: 0a tests the negotiation with no proof, and 0b needs the tool work.
   Recommendation: 0a, then 0b.
7. **The monitors.**
   Know: a rule that skips a child with no output is tool work (gap 4, item 3).
   Recommendation: accept the rule.
8. **The package for step 1.**
   Know: two crossbars exist until step 2 replaces the copy.
   Recommendation: a separate package.
9. **The boot ROM.**
   Know: a copied table is third-party content under #673.
   Recommendation: a generator, and a copied table only for the first configuration after #673 permits it.

## 9. What we do not know

These claims about rocket-chip and Chipyard come from memory of the public sources or from the review.
No experiment of this document checked them against the sources:

- The names and the semantics of the CDE views `site`, `here`, and `up`, and the rule that the left fragment of `++` wins.
- The list of the node kinds and the order of the lazy evaluation of section 3.2.
- The rule of the source blocks of a nexus for blocks of equal size.
- The effect of each parameter of section 3.3 on the logic of each widget.
- The algorithm of the address decoder of rocket-chip.
  Section 4.3 gives only its result for two crossbars.
- The reason for 7 source bits on the PRCI bus.
  Section 4.3 infers the chain from the module names.
- The layout of the boot ROM: where the boot program ends and the device tree starts.
- The rule of the port names `auto_<node>_in` and `auto_<node>_out` beyond the names of the reference.
- The roles of IOBinders and HarnessBinders in Chipyard.

These experiments did not run:

- A proof of any Silicon module against a reference module with `cargo xtask sec`.
- The negotiation of the whole graph of `TinyRocketConfig` (stage 0a).
- A second configuration from the same sources.
- A decoder against the crossbar of the control bus with 8 managers.
- A view by place of a configuration.

## 10. Evidence

The experiments ran on 2026-12-25 in five LSF jobs.
Each job cloned the repository to a local disk and built `silicon` and `silicon-check` from `main` at `ba7c5366`.
Then it ran each file in both front ends, and it deleted the clone.

| File | Command | Result in both front ends |
| -- | -- | -- |
| `negotiate.si` | `observe`, `names`, `elab`, `build` | Exit 0. Equal core IR. The records of section 5.2. |
| `negotiate_error.si` | `elab` | `S014` at 32:9 |
| `graph.si` | `observe`, `elab`, `cost` | Exit 0 for the table forms. `S015` for the chain of 18 and of 20 levels with no table. |
| `up_later.si` | `elab` | `S003` at 14:43 |
| `up_earlier.si` | `elab` | Exit 0. `Client$12`. |
| `up_args.si` | `observe` | Exit 0. The kind `instance` with no field. |
| `config.si` | `observe`, `elab` | Exit 0 for the first two rows of section 5.5. `S014` at 79:9 for the cycle and for the missing key. |
| `config_update.si` | `observe` | Exit 0. A fragment with a place update. |
| `decode.si` | `observe`, `elab` | Exit 0. Mask 65,536. |
| `list_param.si` | `names`, `elab` | Exit 0. Three outputs of a family. |
| `top.si` | `observe`, `elab`, `build` | Exit 0. Equal core IR. The records of section 5.7. |
| `mixed_list.si` | `elab` | `S010` at 17:5 |
| `instance_key.si` | `elab` | `S001` at 9:22 |
| `static_array.si` | `elab` | `S010` at 8:17 |
| `builder_generic.si` | `elab` | `S010` at 10:21 |

The `cost` figures and the times come from the `silicon` front end.
The files are not in the repository, except `negotiate.si` in appendix A.
Each excerpt of this document is from them.
A short script read the counts of section 4 from the instance tree, the port widths, and the memory map of the reference.

## Appendix A. The worked example

This is the full source of `negotiate.si`, the worked example that the done criteria of #669 ask for.
A client and two managers negotiate the widths of their links, and a crossbar joins them.
Run it with the dependency map of the package `tilelink`:

```sh
silicon observe negotiate.si --top 'Soc()' --deps lib/tilelink.deps
silicon-check observe negotiate.si --top 'Soc()' --deps lib/tilelink.deps
```

```text
// Experiment of #669: a two-level negotiation with static values only.
// TOP Soc()
import base as b;
import tilelink as tl;

// What a client tells: the number of its source identifiers and its largest transfer in bytes.
struct ClientP {
    sources: Nat,
    max_transfer: Nat,
}
// What a manager tells: its address range and its largest transfer in bytes.
struct ManagerP {
    base: Nat,
    size: Nat,
    max_transfer: Nat,
}

comptime fn max(a: Nat, c: Nat) -> Nat {
    return if (a > c) { a } else { c };
}
comptime fn min(a: Nat, c: Nat) -> Nat {
    return if (a < c) { a } else { c };
}
// The parameters of the link from one client to the managers `M`, from both ends.
comptime fn negotiate(c: ClientP, N: Nat, M: [ManagerP; N], beat: Nat) -> tl::Params {
    let mut top = 1;
    let mut largest = 0;
    comptime for i in 0..N {
        top = max(top, M[i].base + M[i].size);
        largest = max(largest, M[i].max_transfer);
        static_assert(M[i].max_transfer >= beat, "manager " + str(i) + " cannot take one beat");
    }
    let transfer = max(c.max_transfer, largest);
    return tl::Params(b::log2_ceil(top), beat * 8, b::index_width(c.sources), 1, b::index_width(b::log2_ceil(transfer) + 1), false);
}
// The parameters of the link to one manager: its own address width and its own size width.
comptime fn narrow(P: tl::Params, c: ClientP, m: ManagerP) -> tl::Params {
    let transfer = max(c.max_transfer, m.max_transfer);
    return tl::Params(b::log2_ceil(m.base + m.size), P.data, P.source, P.sink, b::index_width(b::log2_ceil(transfer) + 1), P.cached);
}
// The ranges of the crossbar must equal the ranges of the managers.
comptime fn same_ranges(N: Nat, M: [ManagerP; N], R: [tl::Range; N]) -> Bool {
    let mut ok = true;
    comptime for i in 0..N {
        ok = ok && R[i].base == M[i].base && R[i].size == M[i].size;
    }
    return ok;
}

// A client that sends a `Get` of one beat to `address` while `go` is true.
module Client(comptime P: tl::Params) {
    input go: Bool;
    input address: UInt[P.address];
    output out_a: b::Valid[tl::A[P]];
    input out_a_ready: Bool;
    input out_d: b::Valid[tl::D[P]];
    output out_d_ready: Bool;
    output got: Bool;
    out_a := b::Valid[tl::A[P]](tl::A[P](tl::OpA::Get, 0, 3, 0, address, 255, 0, false), go);
    out_d_ready := true;
    got := out_d.valid;
}
// A manager that answers each request at once with `AccessAckData` and the data 0.
module Manager(comptime Q: tl::Params) {
    input in_a: b::Valid[tl::A[Q]];
    output in_a_ready: Bool;
    output in_d: b::Valid[tl::D[Q]];
    input in_d_ready: Bool;
    in_a_ready := in_d_ready;
    in_d := b::Valid[tl::D[Q]](tl::D[Q](tl::OpD::AccessAckData, 0, in_a.data.size, in_a.data.source, 0, false, 0, false), in_a.valid);
}

const RANGES: [tl::Range; 2] = [tl::Range(0x100000, 0x1000), tl::Range(0x110000, 0x1000)];
const CLIENT: ClientP = ClientP(4, 64);
const MANAGERS: [ManagerP; 2] = [ManagerP(0x100000, 0x1000, 8), ManagerP(0x110000, 0x1000, 8)];

module Soc() {
    let P = negotiate(CLIENT, 2, MANAGERS, 8);
    diagnostic("crossbar link", P);
    diagnostic("a link to a manager of 4096 bytes", narrow(P, CLIENT, ManagerP(0, 0x1000, 4096)));
    input go: Bool;
    input address: UInt[P.address];
    output got: Bool;
    instance client = Client(P);
    static_assert(same_ranges(2, MANAGERS, RANGES), "the ranges differ");
    instance xbar = tl::Xbar(P, tl::ranges(2, RANGES));
    client.go := go;
    client.address := address;
    got := client.got;
    xbar.in_a := client.out_a;
    client.out_a_ready := xbar.in_a_ready;
    client.out_d := xbar.in_d;
    xbar.in_d_ready := client.out_d_ready;
    comptime for i in 0..2 {
        let Q = narrow(P, CLIENT, MANAGERS[i]);
        diagnostic("manager link", Q);
        instance manager = Manager(Q);
        let a = xbar.out_a[i];
        manager.in_a := b::Valid[tl::A[Q]](tl::A[Q](a.data.opcode, a.data.param, resize(UInt[Q.size], a.data.size), a.data.source, resize(UInt[Q.address], a.data.address), a.data.mask, a.data.data, a.data.corrupt), a.valid);
        xbar.out_a_ready[i] := manager.in_a_ready;
        let d = manager.in_d;
        xbar.out_d[i] := b::Valid[tl::D[P]](tl::D[P](d.data.opcode, d.data.param, resize(UInt[P.size], d.data.size), d.data.source, d.data.sink, d.data.denied, d.data.data, d.data.corrupt), d.valid);
        manager.in_d_ready := xbar.out_d_ready[i];
    }
}
```
