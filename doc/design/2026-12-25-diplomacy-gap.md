# Diplomacy and the configuration system: the gaps

- Status: draft
- Date: 2026-12-25

## 1. Purpose and scope

Issue #669 asks what the language lacks for diplomacy and for the configuration system of Chipyard, before a port starts.
Goal c of the tracking issue #678 is "diplomacy and the high configurability", proven equivalent for a set of Rocket SoCs.
This document gives the answer as a design with measurements.

The document has six parts:

- Section 3 gives a model of what diplomacy and the configuration system do.
- Section 4 gives what diplomacy produced for `TinyRocketConfig`, from the reference text of #673.
- Section 5 gives what Silicon can express today, with experiments in both front ends.
- Section 6 gives the gaps, each with its evidence, its size, and a recommendation.
- Section 7 gives a staged plan, the first three issues, and the decisions for the owner.
- Section 8 lists what this document does not know.

The document reads the reference text only for its structure: the module names, the instance tree, and the port widths.
It copies no line of that text.
It describes rocket-chip and Chipyard from the public sources, in its own words.
Section 8 lists each such claim that no experiment checked.

The [design of the Chipyard equivalence](2026-12-22-chipyard-equivalence.md) is the frame of this document.
Its decision 5 of section 13.5 applies here.
Step 1 of the port keeps the module borders, the instance names, and the registers of the reference.
This document takes that decision as given.

## 2. Summary

**The model.**
The configuration is a partial map from typed keys to values.
Ordered fragments make it, and a fragment can read the final map.
Diplomacy builds a graph of nodes first.
Parameters flow down from the clients and up from the managers along each edge.
Then each module builds its hardware with the parameters of its edges.

**What works today.**
A graph of nodes is a static value of Silicon.
A `comptime fn` negotiates its edges in both directions before any instance exists (section 5.3).
Configuration fragments are function values with a view of the final value, and a fixed point resolves them (section 5.5).
Both front ends accept each such source and give the same output.

**The main finding.**
Silicon has no second phase, and it needs none for the port.
Elaboration runs once, in source order, so a parent cannot read a child that comes later (section 5.4).
The negotiation thus runs on descriptions, before the instances.
This is "description first, hardware second", and a library in Silicon source can give it.

**The gaps.**
The largest gaps are not in the language:

- The widgets of `lib/tilelink` do not have the registers and the decode of the reference widgets.
- `cargo xtask sec` cannot yet pair a reference module whose ports `firtool` removed.
- The instance names of a generator differ from the reference names.

Section 6 gives nine gaps.
Gaps 1, 5, 6, and 9 have a language change among their candidate designs.
No recommendation for stage 0 needs a language change.

**The answers to the questions of #669.**

| Question | Answer |
| -- | -- |
| Do a struct with defaults and a `comptime fn` for each override express a configuration? | Yes. A fragment is a function value of the type `fn (Config, Config) -> Config`. Section 5.5 has the views `site` and `up`. |
| Can a `comptime fn` compute the negotiated parameters of a graph? | Yes, with the graph as a `List` of records and recursion over the edges (section 5.3). |
| What is the smallest language addition? | None for stage 0. Later candidates are a name key for an instance, a handle of any instance, and a static array from a list (section 6). |
| Which parts are essential? | The negotiation functions, the address decode, the source maps, and the module tree. The implicit `Parameters`, the cake pattern, and the lazy modules are artifacts of Scala. |
| How does a negotiated parameter set stay visible? | `diagnostic` writes the record of each edge, and `observe` prints it in both front ends (section 5.3). |

## 3. The model of the reference

This section describes the reference from the public sources of rocket-chip, of its library CDE, and of Chipyard.
Section 8 lists the claims that no experiment of this document checked.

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

A view can also change by place.
A parent can give a child a changed configuration, for example with `alter`.
Each tile thus sees its own tile parameters under one key.

Chipyard builds each configuration as a chain of fragments.
For example, one fragment sets the core count, and another fragment sets the bus widths.
`TinyRocketConfig` is one such chain.

### 3.2 The graph phase and the negotiation

Diplomacy runs in two phases.

**Phase 1: the graph.**
Each `LazyModule` is a Scala object.
Its constructor adds nodes and edges, but it makes no hardware.
An edge joins an outward port of one node to an inward port of another node, for example with `:=`.

**Phase 2: the hardware.**
After the graph is complete, each `LazyModule` makes its module, a `LazyModuleImp`.
The body of the module reads the parameters of its edges and makes the hardware with them.

Between the two phases, each edge negotiates two parameter sets:

- **Down, from the client.** A client port gives its source identifiers as ranges, the operations that it emits, and its transfer sizes.
- **Up, from the manager.** A manager port gives its address sets and its transfer sizes for each operation.
  It also gives the beat width, the FIFO domains, and the region type.

The bundle of an edge is a function of both sets.
Its fields are five widths and a flag.
The widths are those of the address, the data, the source, the sink, and the size field.
The flag tells that the link has the channels B, C, and E.

Each node kind maps the parameters in its own way:

| Node kind | What it does with the parameters |
| -- | -- |
| Source | It starts the down flow. A client, for example a cache, has only outward edges. |
| Sink | It starts the up flow. A manager, for example a memory, has only inward edges. |
| Adapter | One inward and one outward edge for each connection. A function maps the down set and a second function maps the up set. A fragmenter and a buffer are adapters. |
| Identity | An adapter that changes nothing. |
| Nexus | Many inward and many outward edges. A crossbar is a nexus. It joins the client sets with new source ranges, and it joins the manager sets. |
| Junction | It splits or joins edges in fixed groups. |
| Mixed | An adapter or a nexus between two protocols, for example from TileLink to an interrupt. |

The order of the two flows matters.
Rocket-chip computes the down flow from the sources, and the up flow from the sinks, along the order of the graph.
A cycle in the graph is an error.

### 3.3 What else uses the graph

The same graph carries more than TileLink:

- **Address maps and decode.** A crossbar finds the address bits that tell its managers apart, from all address sets of its edges.
- **Interrupts.** A second protocol of nodes routes each interrupt from a device to a controller.
- **Clock and reset domains.** A `ClockSinkDomain` puts a group of modules into one clock domain.
  A crossing between two domains is an edge with a crossing type: synchronous, rational, or asynchronous.
  An asynchronous crossing adds a source widget and a sink widget with a queue between them.
- **Cross-module wires.** A `BundleBridge` carries a value, for example a hart identifier, between two places of the tree.
  Diplomacy adds the ports at each level between them.
- **Monitors.** Each TileLink edge can get a monitor, a module with assertions and no output.
- **Names.** Each module gets a name from its parameters, for example the widths of its bundle.
  Ports of a lazy module have the form `auto_<node>_in` and `auto_<node>_out`.
- **Outputs beside the hardware.** The device tree, the memory map, the register maps, and a graph file come from the same graph.
- **Chipyard binders.** IOBinders make the ports and the IO cells of `ChipTop`, and HarnessBinders connect them in the test harness.

### 3.4 What the equivalence goal needs

The goal compares the SystemVerilog of `ChipTop` with the Silicon port (the [equivalence design](2026-12-22-chipyard-equivalence.md), section 8).
Thus the port needs only what the hardware shows:

| Item | Needed for the goal | Reason |
| -- | -- | -- |
| The negotiated widths of each edge | Yes | They are the port widths. |
| The address decode of each crossbar | Yes | It is logic. An address outside each range is a free input of the proof. |
| The source maps of a crossbar with more clients | Yes | They are logic. |
| The crossing type of each edge | Yes | It selects the widgets of the crossing. |
| The interrupt routing | Yes | It is wires and synchronizers. |
| The module tree, the module borders, and the instance names | Yes | Decision 5 of the equivalence design and condition 1 of its section 6.1 need them. |
| The registers of each widget | Yes | The proof pairs them by name. |
| The monitors | No | They have no output, and the claim leaves them out. |
| The device tree, the memory map, the register maps, and the graph file | No | They are outputs beside the hardware. |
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
  `firtool` removed these ports, because the context drives constants there or reads nothing.
- **The children.** The crossbar holds one monitor.
  Each manager is behind a fragmenter with a repeater.
  The clock gater holds a register vector with an asynchronous reset.

The 7 source bits come from outside the bus.
The module names suggest a chain.
The control bus has two clients, and its input crossbar has one source bit more than the system bus.
The system bus has 6 source bits, the front bus 5, and the crossbar of the tile 1.
This chain is the down flow of section 3.2.

The debug crossbar `TLXbar_dmixbar_i1_o2_a9d32s1k1z2u` has 9 address bits.
Its decode reads 5 address bits in two comparisons.
Thus the decode bits are a function of the whole address map, not one bit in general.

## 5. What Silicon can express today

Each experiment of this section is a source file that both front ends ran: `silicon` and `silicon-check`, built from `main` at `ba7c5366`.
Section 9 gives the method.
Each output below is the same in both front ends, unless the text says otherwise.

### 5.1 Static values as parameters

These features exist, and the book and `lib/tilelink` use them:

| Feature | Where | Use for diplomacy |
| -- | -- | -- |
| A struct of static fields as a module parameter | `tl::Params`, `tl::Buffer(P, S)` | The bundle parameters of an edge |
| A `comptime fn` that computes a value | `b::log2_ceil`, `tl::beat_width` | The negotiation functions |
| A generic module over a type | `u::Queue(T, depth, flow, pipe)` | A widget over any message |
| A port family | `out_a[i]` of `tl::Xbar` | A nexus with N managers |
| A static array of ranges | `tl::Xbar(P, N, R)` | An address map |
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
    let transfer = min(c.max_transfer, largest);
    return tl::Params(b::log2_ceil(top), beat * 8, b::index_width(c.sources), 1,
                      b::index_width(b::log2_ceil(transfer) + 1), false);
}
// The link to one manager: its own address width, the rest from the crossbar.
comptime fn narrow(P: tl::Params, m: ManagerP) -> tl::Params { ... }

const CLIENT: ClientP = ClientP(4, 64);
const MANAGERS: [ManagerP; 2] = [ManagerP(0x100000, 0x1000, 8), ManagerP(0x110000, 0x1000, 8)];
```

The module `Soc` computes `P` first, then it declares the client, the crossbar, and the managers with it.
Each manager gets its own link parameters `narrow(P, MANAGERS[i])`, and the body converts the messages between the two links:

```text
module Soc() {
    let P = negotiate(CLIENT, 2, MANAGERS, 8);
    diagnostic("crossbar link", P);
    input go: Bool;
    input address: UInt[P.address];
    instance client = Client(P);
    instance xbar = tl::Xbar(P, 2, RANGES);
    ...
    comptime for i in 0..2 {
        let Q = narrow(P, MANAGERS[i]);
        diagnostic("manager link", Q);
        instance manager = Manager(Q);
        ...
    }
}
```

The results:

- `observe` gives the record `((int 21) (int 64) (int 2) (int 1) (int 2) (bool false))` for the crossbar link and for each manager link.
  The address width 21 is the width of the reference crossbar.
- `elab` gives the same core IR in both front ends.
  The top input `address` has 21 bits, and each port of the client has the computed widths.
- `silicon build` validates the design.
- A manager with `max_transfer` 4 gives `S014` at 32:9 in both front ends, with the message "manager 1 cannot take one beat".
  A failed negotiation is thus an elaboration error at the check.

The experiment also shows two differences from the reference crossbar.
The ranges do not cover the 21-bit space, so `tl::Xbar` adds an instance `error` of `tl::Error`.
Its decode compares each address bit above the range, not bit 16 alone.
Section 6, gap 3, gives the consequence.

### 5.3 A graph negotiated in two directions

`graph.si` keeps a graph of six nodes and five edges as two lists.
A node has a kind and a function value that maps the source count of an adapter:

```text
struct Node { name: String, kind: Nat, sources: Nat, base: Nat, size: Nat, map: fn (Nat) -> Nat }
struct Edge { from: Nat, to: Nat }

// Down: the source identifiers that leave node `i`. A nexus adds its inputs.
comptime fn ids_out(i: Nat, G: List[Node], E: List[Edge]) -> Nat {
    return if (G[i].kind == CLIENT) { G[i].sources } else { (G[i].map)(ids_in(i, G, E)) };
}
comptime fn ids_in(i: Nat, G: List[Node], E: List[Edge]) -> Nat {
    let mut total = 0;
    comptime for k in 0..E.len() {
        total = if (E[k].to == i) { total + ids_out(E[k].from, G, E) } else { total };
    }
    return total;
}
// Up: the end of the highest address that node `i` reaches.
comptime fn top(i: Nat, G: List[Node], E: List[Edge]) -> Nat { ... }
comptime fn edge(k: Nat, G: List[Node], E: List[Edge]) -> tl::Params {
    let ids = ids_out(E[k].from, G, E);
    return tl::Params(b::log2_ceil(top(E[k].to, G, E)), 64, b::index_width(ids), 1, 3, false);
}
```

The graph has two clients with 2 identifiers and 1 identifier, and a crossbar.
It also has a fragmenter that doubles the identifiers, and the two managers of section 4.3.
`observe` prints one record for each edge:

```text
core to xbar               address 21, source 1
debug to xbar              address 21, source 1
xbar to fragmenter         address 21, source 2
fragmenter to clock_gater  address 21, source 3
xbar to reset_setter       address 21, source 2
```

The text above is a summary of the records.
Each record has the six fields of `tl::Params`.
The top of the experiment declares two outputs with the widths of the edge 3.
Both front ends give the outputs `address (bits 21)` and `source (bits 3)`.

Thus a `comptime fn` computes the down flow and the up flow over a graph.
The recursion follows the edges in both directions, and an `if` with a static condition stops it.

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
The width is in the field `element` of `@typeInfo`, because `Input[UInt[12]]` itself has the width 0.
A first form of the file read `width` directly and got `S012` for the width 0.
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

`config.si` writes the configuration as a struct and each fragment as a function of `site` and `up`:

```text
struct Config { xlen: Nat, beat_bytes: Nat, sources: Nat, uart: Bool, uart_base: Nat }
const DEFAULT: Config = Config(64, 8, 4, false, 0);
type Fragment = fn (Config, Config) -> Config;

comptime fn rv32(site: Config, up: Config) -> Config { ... xlen 32 ... }
comptime fn with_uart(site: Config, up: Config) -> Config { ... uart at 0x10020000 ... }
comptime fn beat_from_xlen(site: Config, up: Config) -> Config {
    return Config(up.xlen, site.xlen / 8, up.sources, up.uart, up.uart_base);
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
    let mut site = DEFAULT;
    comptime for k in 0..N + 1 {
        site = apply(N, F, site);
    }
    static_assert(apply(N, F, site) == site, "the fragments have no fixed point");
    return site;
}
const TINY: [Fragment; 3] = [rv32, with_uart, beat_from_xlen];
```

The results:

- `resolve(3, TINY)` gives `xlen` 32, `beat_bytes` 4, and the UART at 268,566,528.
  The fragment `beat_from_xlen` is on the right, and it still reads the final `xlen` through `site`.
- A port `UInt[C.beat_bytes * 8]` gets 32 bits.
- `@field(C, XLEN)` with the constant string `"xlen"` gives 32.
  A key can thus be a value.
- Two fragments that read each other through `site` give `S014` at 41:5 with the message "the fragments have no fixed point".
- `config_update.si` writes a fragment as a copy with a place update, `let mut c = up; c.xlen = 32; return c;`.
  A fragment thus names only the keys that it changes.

`resolve` runs N + 1 rounds.
A longer chain of `site` reads fails the `static_assert`, so the check can reject a valid chain, but it never accepts a wrong value.
The number of keys plus 1 is a bound that always suffices.
A view by place, as `alter` gives, can be a nested struct or a list of tile records in the same form.

### 5.6 What the experiments did not reach

Three experiments failed with an error that is a limit of the language:

| File | Wanted | Code in both front ends |
| -- | -- | -- |
| `mixed_list.si` | A list that holds an instance of `A` and an instance of `B` | `S010` at 17:5 |
| `instance_key.si` | `instance a = A() as "buffer_1";`, a computed instance name | `S001` at 9:22 |
| `static_array.si` | `[Range; N]()` in a `comptime fn`, an array of static records of length `N` | `S010` at 8:17 |

The three error texts, shortened:

```text
error[S010]: 17:5: expected `Instance[A]`, but the value is a handle of `Instance[B]`; ...
error[S001]: 9:22: expected `;`
error[S010]: 8:17: a zero `T()` needs a hardware data type, not `[Range; 2]`; ...
```

`silicon build` gives these instance names in the emitted SystemVerilog:

- `i$0$manager` and `i$1$manager` for the instance `manager` in the loop of `negotiate.si`.
- `stage$2c$q` and `stage$3c$q` for the queues that the helper `tl::stage` declares in `tl::Buffer`.

The emitted module names of a struct argument have a digest, for example `tilelink$0_1_0r$0he4488e259c572a18$Xbar$0ha7ef46f1ee097b6f`.
The name map gives the arguments in full.

## 6. The gaps

Each gap has a number, its evidence, a size, the candidate designs, and a recommendation.
"Library" means Silicon source in `lib/`.
"Tool" means `cargo xtask sec` or another command.
"Language" means a change of the spec, which needs an ADR.
The next free ADR number is 0049, because the parked channel type holds 0048.

The gaps are in the order of their size.

### Gap 1: no library for the negotiation

**Evidence.**
Sections 5.2 and 5.3 show that the negotiation is possible as static values.
No package holds it, and `lib/tilelink` takes `Params` as six numbers from the user.

**Size.**
Large.
The reference uses TileLink, interrupts, clocks, and cross-module wires as protocols of nodes (section 3.3).
Each protocol needs records for its two parameter sets, a function for each node kind, and a function for the bundle.

**Candidate designs.**

1. **Hand-threaded parameters.**
   Each top computes each edge by hand and passes the numbers.
   No new code, but each configuration is a separate top.
2. **Description first, hardware second (a library).**
   Each widget has a description function and a module.
   The description function gives the node of the widget: its kind, its parameter maps, and its own parameters.
   A top builds the graph of descriptions, negotiates it with library functions, and then declares each module with the parameters of its edges.
3. **A graph phase in the language.**
   A new construct runs a part of each module body first, as `LazyModule` does.
   The hardware of each module comes after it.
   This needs a language change with an ADR, and the evaluation order of the spec changes.

**Recommendation.**
Design 2.
Section 5.4 shows that the language already orders static values before instances, and sections 5.2 and 5.3 show that the functions work.
A language phase adds encapsulation, because a module then describes its own node.
It gives no parameter that the library cannot compute.

**What the port loses if the gap stays.**
Each SoC is a separate top with threaded numbers.
"Various configurations" then means several tops by hand, and a change of one address moves widths in many files.

### Gap 2: the widgets do not have the shape of the reference

**Evidence.**
The reference crossbar of section 4.3 decodes by bit 16, has no error path, and keeps four registers.
`tl::Xbar` decodes each bit above the range, adds `tl::Error` for the gap, and keeps an owner index and a beat index (section 5.2).
The proof of the equivalence design pairs the registers by name.
A free address outside both ranges shows the difference at the outputs.
Thus `tl::Xbar` cannot pass against `TLXbar_prcibus_i1_o2_a21d64s7k1z3u`.

**Size.**
Large: each widget of section 4.2 needs a version in the shape of its reference.
This is the "faithful copy" of section 9 of the equivalence design.

**Candidate designs.**

1. Change the widgets of `lib/tilelink` to the reference shape.
2. Keep `lib/tilelink` in the style of Silicon, and add a separate package with the reference shapes for step 1 of the port.
3. Prove the widgets of `lib/tilelink` against the reference with a refinement map.

**Recommendation.**
Design 2.
The package of step 1 is throwaway code by decision 5, so it must not change the library of goal a.
Design 3 waits for question 13 of the equivalence design.

**What the port loses if the gap stays.**
No widget of the reference has a proof.

### Gap 3: the decode of a crossbar is a function of the whole address map

**Evidence.**
The reference crossbar of the PRCI bus reads only bit 16, and the debug crossbar reads 5 bits (section 4.3).
`decode.si` computes the mask of the PRCI bus in Silicon source: both front ends print `(int 65536)`, which is bit 16.
Its hardware decode is one bit extraction of the address.

**Size.**
Medium.
The function must give the same bits as the decoder of rocket-chip for each address map of the port.
An address outside each range is a free input of the proof, so a different choice of bits fails.
The experiment uses a greedy choice from the top bit down.
It is not known if this choice equals the choice of rocket-chip for the crossbar of the control bus with 8 managers.

**Recommendation.**
Library.
Write the decoder as a `comptime fn` and test it against the decode of each crossbar of the three configurations.

### Gap 4: `cargo xtask sec` cannot pair a pruned reference module

**Evidence.**
`firtool` removed 4 D ports at each manager port of the PRCI crossbar, and the data ports of the manager at `0x110000` (section 4.3).
A Silicon widget keeps its full interface.
Section 6.3 of the equivalence design gives the constant rule for an input with no partner.
Its section 10 says that the tool has no port with no partner yet.

**Size.**
Medium, in the tool.

**Recommendation.**
Tool.
Implement the constant rule of section 6.3 of the equivalence design before stage 0.
The rule also covers the copies of section 4.2 with the suffix `_1`.
One Silicon instantiation is then the partner of more than one reference module.

### Gap 5: instance names and module names

**Evidence.**
The reference names its instances `xbar`, `fragmenter_1`, `coupler_to_clint`, and `nodeOut_a_q`.
A Silicon instance in a loop gets `i$0$manager`, and an instance in a helper gets `stage$2c$q` (section 5.6).
An instance takes no name key (`instance_key.si`, `S001`).
A module name of Silicon has a digest when an argument is a struct.
Condition 1 of section 6.1 of the equivalence design pairs the child instances by name.

**Size.**
Medium.
The reference names are not regular: they mix the names of nodes, of buses, and of devices.

**Candidate designs.**

1. **A name map in the tool.**
   `cargo xtask sec` reads a map from each Silicon instance path to its reference name.
   The module names already come from a module map (the equivalence design, section 6.3).
2. **A name key on an instance.**
   `instance q = Queue(...) as Name;` gives the instance a computed public name, as the `as` key of a port does.
   This is a language change with an ADR.
3. **Each instance by hand.**
   Each module body declares each instance by hand, and no instance is in a loop or in a helper.

**Recommendation.**
Design 1 for stage 0, because it changes no language and it measures the size of the map.
Design 2 needs an ADR only if the map of stage 1 holds more than a few names for each module.

### Gap 6: no container holds instances of different modules

**Evidence.**
`mixed_list.si` gives `S010`: a handle type takes only an instance of one module with one set of arguments.

**Size.**
Medium, and only for a generic generator.
A loop over the nodes of a graph cannot keep the handles of different widgets in one list.
It must bind the edges of each node in the same branch that declares the node, or by hand.

**Candidate designs.**

1. Write the module tree by hand, and use the library only for the parameters.
2. A handle type of any instance, with `@ports` and `@field` as its only access.
   This is a language change with an ADR.

**Recommendation.**
Design 1 for step 1 of the port.
Step 1 keeps the module tree of the reference, so a generic generator of the tree gives no benefit there.
Measure the need again in step 2.

### Gap 7: clock and reset crossings on edges

**Evidence.**
The reference has an asynchronous TileLink crossing in the debug module, and interrupt crossings at the tile and at the devices (section 4.1).
A Silicon value crosses a domain only at an extern ([ADR 0040](../adr/0040-domains-are-values-and-cross-only-at-an-extern.md)).
The crossing widgets of the reference have an asynchronous reset, and Silicon has none.
The equivalence design, section 6.5, makes each such module a `SAME` module: an extern with the reference text on both sides.

**Size.**
Small for the language, because ADR 0040 and the `SAME` modules cover step 1.
The crossing type of an edge is a static value of the negotiation library, and it selects the extern.

**Recommendation.**
Library, with the externs of the equivalence design.
No ADR.

### Gap 8: cross-module wires

**Evidence.**
`BundleBridgeNexus_UInt1_2` carries the hart identifier in the reference.
After `firtool`, each such wire is a chain of ports through the tree.
Silicon has no hierarchical name (book chapter 4), so each level of the port declares the ports.
The helper `expose` of book chapter 9 makes such ports from `@ports`.

**Size.**
Small for step 1: the reference text already has a port at each level, and the port must copy them.

**Recommendation.**
No change.
A library helper can forward a group of ports through one level.

### Gap 9: small limits of the static values

**Evidence.**

- `static_array.si`: a `comptime fn` cannot start an array of static records of length `N`, because `[Range; N]()` needs hardware data (`S010`).
  `tl::Xbar` takes `[Range; N]`, so a library cannot compute its ranges from a list of managers.
  The experiment passes a second literal and checks that the two agree.
- The record of `observe` repeats the full package tag at each struct, so a record of `tl::Params` has about 200 characters.

**Size.**
Small.

**Candidate designs.**
A prelude function from a list to an array, or a parameter of the type `List[Range]` on `tl::Xbar`.
The second one needs no language change: `list_param.si` shows a list parameter of a module.

**Recommendation.**
Library: give `tl::Xbar` a `List[Range]`.

### Gaps outside the scope of this document

- **The channel type.**
  [Issue #785](https://github.com/zarubaf/silicon/issues/785) and the parked ADR 0048 cover it.
  The port continues with loose ports.
- **The monitors.**
  Each widget of the reference holds a monitor child with no output.
  The tree condition of the equivalence design needs a rule for a child with no output.
  The other choice is an extern stand-in on the Silicon side.
  Decision 6 of section 7.4 asks for it.

## 7. The plan

### 7.1 Stage 0: one bus, no language change

The target is the bus of the PRCI control domain of section 4.3.

**Content.**

1. A parameter library in Silicon source.
   It holds the records of the client and the manager, the negotiation of section 5.2, and the decode of gap 3.
2. The reference address map of the bus as a constant: the clock gater and the tile reset setter.
   The client side is an input of the library: 7 source bits and the transfer sizes of the control bus.
3. A crossbar in the shape of the reference, in a package for step 1 (gap 2).
4. A top that computes the parameters and declares the crossbar.

**Done criteria.**

- Both front ends elaborate the top, and `silicon build` validates it.
- `observe` shows the edge record `(21, 64, 7, 1, 3, false)`, which equals the name of the reference module.
- `observe` shows the decode mask 65,536.
- `cargo xtask sec` gives `PASS` for the crossbar against `TLXbar_prcibus_i1_o2_a21d64s7k1z3u`, with the constant rule of gap 4 and a name map.
- A mutant with the decode bit 15 gives `FAIL`.

### 7.2 Later stages

Each stage measures a gap of section 6:

| Stage | Target | It measures |
| -- | -- | -- |
| 1 | The whole PRCI domain: the two fragmenters with their repeaters and the two managers. A stand-in replaces the register vector with an asynchronous reset. | Gap 5: the size of the name map. The fragmenter in the reference shape. |
| 2 | The periphery bus: two buffers, the atomics, two couplers, and the UART | Gap 6 and the channel type: the count of bindings by hand |
| 3 | The control bus with its crossbar of 8 managers and its error device | Gap 3: the decoder against a large map |
| 4 | The system bus and the front bus, with crossbars of 2 clients | The source remap of a nexus, and the down flow of section 4.3 |
| 5 | The debug crossing and the interrupt edges | Gap 7: crossings as externs |
| 6 | `RocketConfig` from the same sources with a second configuration constant | The claim of "various configurations" |

### 7.3 The first three issues

1. **`lib: a parameter library for TileLink edges`**
   - Goal: the records of a client and a manager, the negotiation of an edge, and the decode mask, in Silicon source.
   - Done: both front ends accept a test file for each function.
     The PRCI bus gives `(21, 64, 7, 1, 3, false)` and the mask 65,536.
     A manager that cannot take one beat gives `S014`.
2. **`xtask: sec pairs a pruned reference module and maps instance names`**
   - Goal: the constant rule of section 6.3 of the equivalence design, and a map of instance names.
   - Done: a pair in `tests/sec/` with a reference input that has no Silicon partner passes, and its mutant with another constant fails.
     A pair with a mapped instance name passes, and a pair with a wrong map fails.
3. **`lib: a TileLink crossbar in the shape of the reference`**
   - Goal: stage 0 of section 7.1.
   - Done: `cargo xtask sec` gives `PASS` for the PRCI crossbar, and the decode mutant gives `FAIL`.
     It runs by hand until #673 permits the reference text in the repository.

### 7.4 Decisions for the owner

1. **The form of diplomacy.**
   Is diplomacy a library of static values in Silicon source, with no graph phase in the language?
   Recommendation: yes.
   Consequence: each widget has a description function and a module, and the user writes the module tree.
2. **The package for step 1.**
   Do the widgets in the shape of the reference go into their own package, not into `lib/tilelink`?
   Recommendation: yes.
   Consequence: two crossbars exist until step 2 replaces the copy.
3. **The configuration.**
   Is a configuration a struct with fragment functions and a fixed point, as section 5.5 shows?
   Recommendation: yes, with no map type in the language.
   Consequence: a new key changes the struct, and each configuration is a constant of Silicon.
4. **Instance names.**
   Does the tool map the instance names (gap 5, design 1) before an ADR for a name key?
   Recommendation: yes.
   Consequence: stage 1 measures the size of the map, and the ADR waits for that number.
5. **The target of stage 0.**
   Is the PRCI crossbar the first target?
   Recommendation: yes, because it is the smallest real bus with a crossbar and two managers.
6. **The monitors.**
   Does the tree check of `cargo xtask sec` skip a reference child with no output?
   Recommendation: yes.
   Consequence: the Silicon side has no monitor, and the claim already leaves the monitors out.

## 8. What we do not know

These claims about rocket-chip and Chipyard come from memory of the public sources.
No experiment of this document checked them:

- The names and the semantics of the CDE views `site`, `here`, and `up`, and the rule that the left fragment of `++` wins.
- The list of the node kinds and their maps in section 3.2.
- The order in which diplomacy computes the two flows, and the error for a cycle.
- The fields of the two parameter sets of a TileLink port, for example the FIFO domains and the region type.
- The formula of the size width of a bundle.
  The PRCI bus has 3 size bits, and `negotiate.si` gives 2 bits for a largest transfer of 8 bytes.
  The reference thus uses a larger transfer than the managers of the experiment.
- The algorithm of the address decoder of rocket-chip.
  Section 4.3 gives only its result for two crossbars.
- The reason for 7 source bits on the PRCI bus.
  Section 4.3 infers the chain from the module names, not from the generator.
- The rule of the port names `auto_<node>_in` and `auto_<node>_out`.
  The reference ports have this form, but the rule for other names is not known.
- The roles of IOBinders and HarnessBinders in Chipyard.

These experiments did not run:

- A proof of any Silicon module against a reference module with `cargo xtask sec`.
- The cost of a negotiation over a graph of the size of a full SoC, with the default fuel and depth.
- A second configuration from the same sources.
- A decoder against the crossbar of the control bus with 8 managers.
- A function value that declares an instance, called from a loop over the nodes of a graph.

## 9. Evidence

The experiments ran on 2026-12-25 in three LSF jobs.
Each job cloned the repository to a local disk and built `silicon` and `silicon-check` from `main` at `ba7c5366`.
Then it ran each file in both front ends.
The job then deleted the clone.

| File | Command | Result in both front ends |
| -- | -- | -- |
| `negotiate.si` | `observe`, `names`, `elab`, `build` | Exit 0. Equal core IR. The records of section 5.2. |
| `negotiate_error.si` | `elab` | `S014` at 32:9 |
| `graph.si` | `observe`, `elab` | Exit 0. Five edge records. |
| `up_later.si` | `elab` | `S003` at 14:43 |
| `up_earlier.si` | `elab` | Exit 0. `Client$12`. |
| `up_args.si` | `observe` | Exit 0. The kind `instance` with no field. |
| `config.si` | `observe`, `elab` | Exit 0. `xlen` 32, `beat_bytes` 4. |
| `config_cycle.si` | `elab` | `S014` at 41:5 |
| `config_update.si` | `observe` | Exit 0. `xlen` 32, `beat_bytes` 4. |
| `decode.si` | `observe`, `elab` | Exit 0. Mask 65,536. |
| `list_param.si` | `names`, `elab` | Exit 0. Three outputs of a family. |
| `mixed_list.si` | `elab` | `S010` at 17:5 |
| `instance_key.si` | `elab` | `S001` at 9:22 |
| `static_array.si` | `elab` | `S010` at 8:17 |

The files are not in the repository, except `negotiate.si` in appendix A.
Each excerpt of this document is from them.
The counts of section 4 come from the instance tree and the memory map of the reference, read with a short script.

## Appendix A. The worked example

This is the full source of `negotiate.si`, the example of the done criteria of #669.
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
    let transfer = min(c.max_transfer, largest);
    return tl::Params(b::log2_ceil(top), beat * 8, b::index_width(c.sources), 1, b::index_width(b::log2_ceil(transfer) + 1), false);
}
// The parameters of the link to one manager: its own address width, the rest from the crossbar.
comptime fn narrow(P: tl::Params, m: ManagerP) -> tl::Params {
    return tl::Params(b::log2_ceil(m.base + m.size), P.data, P.source, P.sink, P.size, P.cached);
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
    input go: Bool;
    input address: UInt[P.address];
    output got: Bool;
    instance client = Client(P);
    static_assert(same_ranges(2, MANAGERS, RANGES), "the ranges differ");
    instance xbar = tl::Xbar(P, 2, RANGES);
    client.go := go;
    client.address := address;
    got := client.got;
    xbar.in_a := client.out_a;
    client.out_a_ready := xbar.in_a_ready;
    client.out_d := xbar.in_d;
    xbar.in_d_ready := client.out_d_ready;
    comptime for i in 0..2 {
        let Q = narrow(P, MANAGERS[i]);
        diagnostic("manager link", Q);
        instance manager = Manager(Q);
        let a = xbar.out_a[i];
        manager.in_a := b::Valid[tl::A[Q]](tl::A[Q](a.data.opcode, a.data.param, a.data.size, a.data.source, resize(UInt[Q.address], a.data.address), a.data.mask, a.data.data, a.data.corrupt), a.valid);
        xbar.out_a_ready[i] := manager.in_a_ready;
        let d = manager.in_d;
        xbar.out_d[i] := b::Valid[tl::D[P]](tl::D[P](d.data.opcode, d.data.param, d.data.size, d.data.source, d.data.sink, d.data.denied, d.data.data, d.data.corrupt), d.valid);
        manager.in_d_ready := xbar.out_d_ready[i];
    }
}
```
