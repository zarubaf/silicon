# 48. A channel item composes forward and backward members, and a port takes one side

- Status: proposed
- Date: 2026-12-25

## Context

A ready/valid channel moves values from a source to a sink. The `valid` flag and the payload go forward, from the source to the sink. The `ready` flag goes backward, from the sink to the source. No Silicon type holds both directions (#785, finding 1 of #719).

The owner took the decision of #785 on 2026-12-25:

- The language gets a type for a channel.
- The form is option B: a channel item that composes a forward type and a backward type, and that has two sides.
- The owner rejects option A, a direction on a struct field (the `Flipped` of Chisel). It is not clear which direction counts, and a struct stays plain data.

The owner also gave the direction of the language. Build orthogonal concepts, merge concepts that are not orthogonal, add few keywords, and keep the language usable beyond one design.

This ADR designs option B in full. It compares the forms inside option B, recommends one, and gives its exact semantics and its slices. It also decides two related findings of #719: a `type` item with parameters, and a default value of a static parameter.

### What exists today

Each fact below comes from `main` at `55e76662`. A fact with "run" comes from a run of both front ends on a small source of this ADR. Both front ends gave the same output for each such source.

| Part                   | Fact                                                                                                                                                                                                                                                                                      |
| ---------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Port                   | A port has one direction: `Stmt.input` or `Stmt.output` (`lean/Silicon/Source/Syntax.lean`). `Eval.PortDecl` has one field `input : Bool` (`Source/Eval/Basic.lean`). Rust `PortDecl` has the same field (`crates/elab/src/eval/inst/design.rs`).                                         |
| Struct                 | A struct is nominal hardware data. A struct field has no direction. A `:=` binds a whole resource, so `enq.ready := e;` on an input `enq` is `S017` (#719, finding 1).                                                                                                                    |
| Lowering of a port     | `Flatten.lowerInst` reads each `PortDecl` of the body, takes its direction from `q.input`, and expands its leaves with `Layout.foldLeaves`. `Layout.arrange` puts the inputs before the outputs. Rust has the same steps in `crates/elab/src/flatten.rs` and `crates/elab/src/layout.rs`. |
| Leaf names             | The field `data` of the port `enq` has the core name `enq$data` (front-end spec, section 7.3). The emitted SystemVerilog keeps it (run: `input [7:0] enq$data`). The `.svnames` row is `input enq$data enq$data 8` (run).                                                                 |
| Handles                | A function can bind a `Wire[T]` and an `Input[T]` (a child input) through a parameter (run). A function is thus a generator, not a pure expression (book, chapter 8).                                                                                                                     |
| An own output          | An own output has no handle type. A call `drive(ready, x)` with a parameter `Wire[Bool]` gives `` S010: `ready` is an output, and an output has no handle type; use `ready` directly as data `` (run). A module can read its own output (front-end spec, section 5.1).                    |
| A call as a type       | A `comptime fn` that returns a `Type` can stand in a type position (F64). `input x: Chan(UInt[8]);` with `comptime fn Chan(T: Type) -> Type` elaborates (run).                                                                                                                            |
| `type` item            | `type Channel(comptime T: Type) = Valid[T];` is `` S001: expected `=` `` (#719, finding 3).                                                                                                                                                                                               |
| Default of a parameter | `comptime Pipe: Bool = false` is `` S001: expected `,` or `)` `` (run, #719, finding 2).                                                                                                                                                                                                  |
| Keywords               | The lexers have 31 keywords: `Lex.keywords` in Lean and `SyntaxKind::keyword` in `crates/syntax/src/kind.rs`. The test `every_keyword_of_the_grammar` of `crates/syntax/src/lexer.rs` counts them. ADR 0041 keeps the 31 with contextual words.                                           |
| Free words             | `channel`, `forward`, and `backward` are identifiers today. A port with each of these names elaborates (run). No file of `lib/` and `tests/` declares an item with the name `channel`.                                                                                                    |
| Item position          | `Parse.declItem` gives `unexpected ... an item` for each token that is not an item keyword. Thus an identifier never starts an item today.                                                                                                                                                |
| Prelude names          | `Reg`, `Wire`, `Input`, `Mem`, and `Instance` are prelude names (`Resolve.lean`). A user item can shadow a prelude name (front-end spec, section 5.6).                                                                                                                                    |
| `cargo xtask sec`      | Each port needs a partner with the same name, width, and direction (`xtask/src/sec.rs`). `emitted` runs `silicon build` without `--deps`, and it refuses a design with a memory (#719, finding 6).                                                                                        |
| Extern ports           | A port of an `extern module` has the type `Bool`, `UInt[w]`, or `SInt[w]` (`S010`, front-end spec, section 6.1).                                                                                                                                                                          |

### The cost today

The library holds a channel in two parts: `b::Valid[T]` for the forward part and a `Bool` port for `ready` (`lib/util/README.md`).

**The queue.** `u::Queue` of `lib/util/lib.si` has five ports. Four of them are its two channels:

```text
pub module Queue(comptime T: Type, comptime Depth: Nat, comptime Flow: Bool, comptime Pipe: Bool) {
    input enq: b::Valid[T];
    output enq_ready: Bool;
    output deq: b::Valid[T];
    input deq_ready: Bool;
    output count: UInt[b::index_width(Depth + 1)];
    ...
}
```

The call site of `lib/util/README.md` needs four ports and four bindings for one queue:

```text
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

**The arbiter.** `u::priority_arbiter` takes the forward parts of the inputs and the `ready` of the output. It returns the other parts in the struct `Arbitration`. A module that puts an arbiter between `N` input channels and one output channel needs four ports and three statements:

```text
module Merge(comptime N: Nat) {
    input req: [b::Valid[UInt[8]]; N];
    output req_ready: [Bool; N];
    output out: b::Valid[UInt[8]];
    input out_ready: Bool;
    let a = u::priority_arbiter(req, out_ready);
    out := a.out;
    req_ready := a.ready;
}
```

**A TileLink link.** A TileLink link has five ready/valid channels. A, C, and E go from the client to the manager. B and D go from the manager to the client. Today each channel needs one `b::Valid` port for its payload and one `Bool` port for its `ready`. Thus one link needs 10 port declarations. A widget with a link on each side needs 20. A widget that passes each channel through a child needs 20 bindings: 10 to the child and 10 from it. The pairing of each `ready` with its `valid` lives only in the names.

## Decision

### 1. The forms inside option B

Each form below has the same three examples:

- **E1.** A ready/valid channel that is generic in its payload.
- **E2.** The queue and its call site `Buffer`.
- **E3.** A TileLink link with the channels A to E, and a widget that connects two links.

The forms share one rule for the port. The word `input` or `output` of a channel port gives the direction of the forward part. The backward part goes the other way. Section 3 says this in full.

#### Form 0: no language change (the baseline)

The library keeps a pair of types for each channel, as `lib/util` does today. A helper can declare the ports of one channel with `as` keys (book, chapter 9). It can return a `Wire[Bool]` for the `ready`, because an own output has no handle.

- E1: no type. `b::Valid[T]` and a `Bool` port.
- E2: the code of "The cost today", with four ports and four bindings at each call site.
- E3: 10 ports for each link, and 10 bindings to pass a link through a child.

The case for the form: it adds nothing. A helper hides the port pairs of an own module. It cannot hide the bindings of a child, because a child has no helper.

#### Form (i): a channel item with exactly one forward part and one backward part

This is the strict reading of the owner decision. A `channel` item has one `forward` part and one `backward` part. Each part is a hardware data type.

```text
channel Decoupled(comptime T: Type) {
    forward bits: b::Valid[T],
    backward ready: Bool,
}
```

E2: each port of a channel is one declaration, and one `:=` connects two channels.

```text
pub module Queue(comptime T: Type, comptime Depth: Nat, comptime Flow: Bool, comptime Pipe: Bool) {
    input enq: Decoupled[T];
    output deq: Decoupled[T];
    output count: UInt[b::index_width(Depth + 1)];
    ...
    push := enq.bits.valid && ready && !(passes && deq.ready);
    enq.ready := ready;
    deq.bits := if (passes) { enq.bits } else { stored };
}
module Buffer() {
    input enq: Decoupled[UInt[8]];
    output deq: Decoupled[UInt[8]];
    instance q = u::Queue(UInt[8], 4, false, false);
    q.enq := enq;
    deq := q.deq;
}
```

E3: a part is data, so a channel cannot hold a channel. A link is five ports. B and D take the other port word.

```text
module PassLink(comptime P: Nat) {
    input ca: Decoupled[TLA[P]];
    output cb: Decoupled[TLB[P]];
    input cc: Decoupled[TLC[P]];
    output cd: Decoupled[TLD[P]];
    input ce: Decoupled[TLE[P]];
    output ma: Decoupled[TLA[P]];
    input mb: Decoupled[TLB[P]];
    output mc: Decoupled[TLC[P]];
    input md: Decoupled[TLD[P]];
    output me: Decoupled[TLE[P]];
    ma := ca;
    cb := mb;
    mc := cc;
    cd := md;
    me := ce;
}
```

The leaves are `enq$bits$valid`, `enq$bits$data`, and `enq$ready`. Chisel names the same wires `enq_valid`, `enq_bits`, and `enq_ready`. The extra level `bits` comes from the rule of one forward part.

#### Form (ii): no new item, a port type `Channel[F, B]` of the prelude

The prelude gets one type family, `Channel[F, B]`, as it has `Reg[T]`. `F` and `B` are hardware data types. The compiler knows the two parts `forward` and `backward`. A `comptime fn` gives the generic channel, because a call can stand in a type position today.

```text
comptime fn Decoupled(T: Type) -> Type {
    return Channel[b::Valid[T], Bool];
}
```

E2: the ports read `input enq: Decoupled(T);`. The body reads `enq.forward.valid` and binds `enq.backward := ready;`. `Buffer` has the same two connections as in form (i).

E3: a link is one channel. Its forward part groups each wire from the client, also the `ready` flags of B and D. Its backward part groups the rest.

```text
struct TLDown(comptime P: Nat) {
    a: b::Valid[TLA[P]],
    b_ready: Bool,
    c: b::Valid[TLC[P]],
    d_ready: Bool,
    e: b::Valid[TLE[P]],
}
struct TLUp(comptime P: Nat) {
    a_ready: Bool,
    b: b::Valid[TLB[P]],
    c_ready: Bool,
    d: b::Valid[TLD[P]],
    e_ready: Bool,
}
comptime fn TLLink(P: Nat) -> Type {
    return Channel[TLDown[P], TLUp[P]];
}
module PassLink(comptime P: Nat) {
    input client: TLLink(P);
    output manager: TLLink(P);
    manager := client;
}
```

This is the request and response form of many SystemVerilog libraries. It needs no keyword and no item. Its cost shows at a queue on the channel A: the queue has a `Channel[b::Valid[T], Bool]`, and the link has no such part. The user then binds the fields one by one. The pairs of `valid` and `ready` live in the names again.

#### Form (iii): a channel item with a list of members, and a member can be a channel

A `channel` item has a list of members. Each member is `forward` or `backward`. Its type is a hardware data type or a channel type. Form (i) is the case with exactly one member in each direction.

```text
channel Decoupled(comptime T: Type) {
    forward valid: Bool,
    forward bits: T,
    backward ready: Bool,
}
```

E2: the queue reads `enq.valid` and `enq.bits`, and it binds `enq.ready`. `Buffer` has two ports and two connections, as in form (i).

E3: a link is one channel with five channel members. `backward` turns a whole member around. It never applies to a data field inside a member.

```text
channel TLLink(comptime P: Nat) {
    forward a: Decoupled[TLA[P]],
    backward b: Decoupled[TLB[P]],
    forward c: Decoupled[TLC[P]],
    backward d: Decoupled[TLD[P]],
    forward e: Decoupled[TLE[P]],
}
module PassLink(comptime P: Nat) {
    input client: TLLink[P];
    output manager: TLLink[P];
    manager := client;
}
```

The leaves are `enq$valid`, `enq$bits`, and `enq$ready`, and `client$a$valid` to `client$e$ready`. They follow the names of Chisel, apart from the separator.

#### The forms on each point

| Point                         | Form 0                     | Form (i)                                | Form (ii)                                | Form (iii)                              |
| ----------------------------- | -------------------------- | --------------------------------------- | ---------------------------------------- | --------------------------------------- |
| Port declaration              | Two ports for each channel | `input enq: Decoupled[T];`              | `input enq: Decoupled(T);`               | `input enq: Decoupled[T];`              |
| Connection of two channels    | One `:=` for each part     | `q.enq := enq;`                         | `q.enq := enq;`                          | `q.enq := enq;`                         |
| A TileLink link               | 10 ports                   | 5 ports                                 | 1 port, with the pairs only in the names | 1 port, with each pair in a type        |
| A queue on the channel A      | Four bindings              | `qa.enq := ca;`                         | Field by field                           | `qa.enq := client.a;`                   |
| Nesting                       | None                       | None                                    | Through the field names only             | A member of a channel type              |
| New keyword                   | None                       | None, with contextual words (section 2) | None                                     | None, with contextual words (section 2) |
| New prelude names             | None                       | `Sink`, `Source`                        | `Channel`, `Sink`, `Source`              | `Sink`, `Source`                        |
| A function that drives a part | `Wire[Bool]` and a binding | A side handle (section 6)               | A side handle (section 6)                | A side handle (section 6)               |
| Generic payload               | `b::Valid[T]`              | A parameter of the item                 | A `comptime fn` that returns a `Type`    | A parameter of the item                 |

The points that this table does not list have one answer for the forms (i) to (iii). These points are arrays, registers, wires, domains, handles, names, `sec`, and contracts. Sections 5 to 9 give the answers for form (iii).

### 2. The recommendation: form (iii)

Form (iii) is the recommendation. The reasons follow:

- **Orthogonality.** One concept, the channel, covers a single channel and a bundle of channels. A bundle is a channel, so each rule of a channel applies to a TileLink link with no new rule. A struct stays plain data, and a channel is never data.
- **Keywords.** The form adds no keyword. `channel` is a contextual word at the start of an item, as `requires` is a contextual word in a signature (ADR 0041). `forward` and `backward` are contextual words at the start of a member, inside a channel body only. The 31 keywords and the test `every_keyword_of_the_grammar` stay.
- **What a user learns.** One item with two words, two side types, and one rule for the direction (section 3). The rest is the port, the `:=`, and the handle of today.
- **TileLink.** A link is one type and one port. The five pairs of `valid` and `ready` stay in their channel types. A widget connects a whole link, one channel, or one member with the same `:=`.
- **Names.** The leaf names follow the member names: `enq$valid`, `enq$bits`, and `enq$ready`. Form (i) adds a level, `enq$bits$valid`.
- **Size of the change.** The size is close to form (i), because nesting reuses the walk over the members. Section 11 names the files.

The case for form (i) is real. It is the literal text of the owner decision: a forward type and a backward type. It has fewer cases, because a member is never a channel. Its cost is the TileLink link: five ports and five connections for each link, with the direction of B and D on each port. Form (iii) contains form (i), so a user can still write a channel with one part in each direction.

The case for form (ii) is real too. It adds no item, and the industry knows the request and response pattern. Its cost: a nested channel has no type, so a widget wires each channel of a link field by field. It also needs a generic `type` or a `comptime fn` for each generic channel, and the user sees `Decoupled(T)` with parentheses next to `Valid[T]` with brackets.

The case for form 0 is the size: no change. It keeps the cost of "The cost today" at each call site.

**Why form (iii) is not option A.** A member has a direction, so form (iii) can look like a struct with a `Flipped` field. Three rules keep it apart:

- A channel is not data. No register, wire, struct field, tuple, `==`, `if`, or `T()` takes a channel. A struct never has a direction.
- A member direction is relative to the channel, never absolute. The words are `forward` and `backward`, not `input` and `output`. Only the port word is absolute, and it applies once.
- `backward` turns a whole member around. Inside a data member, each leaf has the direction of the member. No word turns a part of a data member.

### 3. Which side counts

This rule decides each direction. It is the answer to the objection of the owner against option A.

- **A channel has a forward direction.** Each `forward` member goes in that direction. Each `backward` member goes the other way.
- **The port word gives the forward direction.** `input p: C;` means that the forward direction comes into the module. `output p: C;` means that the forward direction goes out of the module.
- **A member of a channel type is a channel in the same direction, or in the other direction.** A `forward` member keeps the direction of its outer channel. A `backward` member reverses it.
- **Count the words `backward`.** Take the path from the port to a data leaf. With an even number of `backward` members on it, the leaf goes in the direction of the port word. With an odd number, it goes the other way.

For `output m: TLLink[P];` in a client module, the leaves go as follows:

| Leaf                    | `backward` members on the path | Direction in the client |
| ----------------------- | ------------------------------ | ----------------------- |
| `m.a.valid`, `m.a.bits` | 0                              | Output                  |
| `m.a.ready`             | 1 (`ready`)                    | Input                   |
| `m.b.valid`, `m.b.bits` | 1 (`b`)                        | Input                   |
| `m.b.ready`             | 2 (`b`, `ready`)               | Output                  |
| `m.d.valid`, `m.d.bits` | 1 (`d`)                        | Input                   |
| `m.e.valid`, `m.e.bits` | 0                              | Output                  |

The manager declares `input s: TLLink[P];`, and each direction in it is the opposite.

### 4. Grammar

The grammar of the v0.1 proposal gets one item. `channel`, `forward`, and `backward` are contextual words: the lexers give them as identifiers.

```text
item     = ... | channel ;
channel  = "channel", IDENT, [ params ], "{", [ member, { ",", member }, [ "," ] ], "}" ;
member   = ( "forward" | "backward" ), IDENT, ":", type_expr ;
(* "channel": an identifier with the text `channel` at the start of an item, after an optional `pub`. *)
(* "forward" and "backward": an identifier with that text at the start of a member. *)
```

The parameters are those of a struct: each has `comptime`. `pub channel` exports the item. A channel with no member is valid, and it has no leaf.

A statement, a port, and a `:=` keep their grammar. The type of a port can now be a channel type. The right side of a `:=` can now be a side (section 5).

### 5. Types and rules

**Channel types.** A channel item with its arguments is a channel type, for example `Decoupled[UInt[8]]`. A channel type is a static value of the type `Type`, as a struct type is. Its identity is nominal: two channel items with equal members are two types. An array of a channel type is a channel type too. No other type former takes a channel type.

**Member types.** The type of a member is a hardware data type or a channel type. Each other type is `S010`. A channel that holds itself through its members is `S019`, as for a struct. Two members with one name are `S002`.

**Side types.** For a channel type `C`, the prelude gives two handle types:

- `Sink[C]` is the side that the forward direction comes into. Its holder reads the forward data members and binds the backward data members.
- `Source[C]` is the side that the forward direction leaves. Its holder binds the forward data members and reads the backward data members.

A side is a handle in the sense of chapter 8 of the book. It is not hardware data. A list, an array, a tuple, a struct of handles, a parameter, and a result can hold it. A port, a register, a wire, and a module argument cannot (`S010` and `S011`, as for each handle).

**Where a channel type can stand.** A channel type is valid in these positions only:

- The type of a port, also of a family entry and of a port with an `as` key.
- The argument of `Sink` and `Source`.
- The type of a member of a channel, and the element of an array in these positions.
- A static value of the type `Type`, for example an argument of a module.

A register, a wire, a memory word, a struct field, a tuple element, an enum payload, `T()`, `data_bits(T)`, `reinterpret`, and a typed `let` reject a channel type with `S010`. A port of an `extern module` rejects it with the `S010` of today.

**The sides of a port.** The name of a channel port gives a side:

| Port                            | Side                                      |
| ------------------------------- | ----------------------------------------- |
| An own `input p: C;`            | `p` is a `Sink[C]`                        |
| An own `output p: C;`           | `p` is a `Source[C]`                      |
| The input `p` of the child `u`  | `u.p` is a `Source[C]`: the parent sends  |
| The output `p` of the child `u` | `u.p` is a `Sink[C]`: the parent takes    |
| A port of the type `[C; N]`     | An array of `N` sides of the element type |

**Members of a side.** A selection `s.m` of a side `s` gives:

- For a data member that the holder reads: a hardware value. It reads the own input or the child output that the member lowers to.
- For a data member that the holder binds: a target of `:=` with exactly one binding (`S018`). It lowers to an own output or a child input. A read of it follows the rule of that resource: an own output reads, and a child input is `S017`.
- For a channel member: a side of the member type. A `forward` member keeps the side, and a `backward` member gives the other side.

A data member is a whole resource. Thus `enq.ready := e;` is valid. A step into a data member, for example `deq.bits.data := e;`, is `S017`, as for each part of a resource.

### 6. Connections and functions

**One `:=` connects two channels.** The statement `x := y;` with a `Source[C]` on the left and a `Sink[C]` on the right binds each data member that the two sides bind. The forward data members of `x` take the values of `y`. The backward data members of `y` take the values of `x`. The left side of a `:=` thus sends the forward direction, as for each other `:=`.

The two sides have one channel type. Another type on the right is `S010`. A `Sink` on the left is `S017`. A connection counts as one binding of each data member that it binds. A second binding of such a member, by a connection or by a member `:=`, is `S018`.

**A function takes a side.** A parameter of the type `Sink[C]` or `Source[C]` takes a side, as a parameter of the type `Wire[T]` takes a wire. The function reads and binds the members through it. This is the arbiter of the library with sides:

```text
pub fn priority_arbiter(comptime T: Type, comptime N: Nat, inputs: [Sink[b::Decoupled[T]]; N], out: Source[b::Decoupled[T]]) -> UInt[b::index_width(N)] {
    static_assert(N >= 1, "priority_arbiter needs N of at least 1");
    let mut valid = [Bool; N]();
    let mut bits = [T; N]();
    comptime for i in 0..N {
        valid[i] = inputs[i].valid;
        bits[i] = inputs[i].bits;
    }
    let flags = last_default(N, valid);
    let mut free = true;
    comptime for i in 0..N {
        inputs[i].ready := out.ready && free;
        free = free && !valid[i];
    }
    out.valid := !free;
    out.bits := b::priority_select(bits, flags);
    return b::priority_encode(flags).data;
}
```

The call site of "The cost today" becomes two ports and one statement:

```text
module Merge(comptime N: Nat) {
    input req: [b::Decoupled[UInt[8]]; N];
    output out: b::Decoupled[UInt[8]];
    let chosen = u::priority_arbiter(UInt[8], N, req, out);
}
```

**What changes for a function.** A function already binds handles. Two things are new:

- The two side types, with the selection rules of section 5.
- An own output becomes reachable through a side. `out.valid := !free;` in the function binds the own output `out$valid` of the caller. A plain own output keeps its rule: it has no handle type, and the `S010` of today stays.

The restricted form needs neither. A function takes the data of the forward members and of the backward members, and it returns the data of the other members. The arbiter of today has this form. The caller binds the members. Slice 3 of section 14 ships without side handles in functions, so the restricted form is the only form until slice 4.

### 7. Lowering

A channel port lowers before the core IR to plain ports. The core IR, the core semantics, the backend, and the theorems of the core do not change.

The lowering is in the port declaration of the evaluator. Each data member of a channel port becomes one port declaration (`PortDecl`) with its own direction (section 3). The declaration keeps the public name of the port and gets the path of the member. From there, the code of today runs:

- `Layout.foldLeaves` expands the leaves of each member in packing order.
- `Flatten.lowerInst` takes the direction from `q.input` and makes the core ports, as today.
- `Layout.arrange` puts each input member with the inputs and each output member with the outputs.
- `Vectors` gives each leaf one schema entry, and `Schema` gives each member one entry of the binding schema.

Rust follows the same steps in `crates/elab/src/eval/inst/public.rs`, `layout.rs`, `flatten.rs`, `vectors.rs`, and `schema.rs`. A connection `x := y;` lowers to one connection or `assign` for each leaf, as the member bindings do.

**The port layout.** The layout sorts by public name, then by family key. The members of one port follow in member order, depth first. A member path is unique in its port, so the order has no ties.

**Names.** A member adds a user field to the leaf name, as a struct field does. The port `enq` of `Decoupled[UInt[8]]` gives the core ports `enq$valid`, `enq$bits`, and `enq$ready`. A family entry gives `req$2f$valid`. A source vector names the leaves `enq.valid`, `enq.bits`, and `enq.ready`, with each leaf in `in=` or `out=` by its direction. A member name is a source identifier, so `names_injective` needs no new case.

**SystemVerilog and the name map.** The emitted ports are the leaf names: `enq$valid`, `enq$bits`, `enq$ready`. The rows of `.svnames` keep their format, one row for each leaf. Finding 5 of #719 asks for the flat names of Chisel, for example `io_enq_valid`. That change applies to each aggregate port, not only to a channel. It goes to its own ADR (Open).

### 8. Other rules

- **Arrays.** `input req: [Decoupled[T]; N];` declares one port with `N` channels. Its leaves are `req$0e$valid` and so on. A port family `input req[k]: Decoupled[T];` declares one channel port for each key. An array of sides holds the sides of a channel array.
- **Registers and wires.** A register or a wire of a channel type is `S010`. A channel has no state. A buffer is a module, for example `u::Queue`. A local channel between two children needs no wire: `b.enq := a.deq;`.
- **Generics.** A channel item takes static parameters as a struct does. A member can have the type of a parameter. A parameter of the type `Type` can hold a channel type.
- **Domains.** A channel port takes one domain annotation, `input enq: C in d;`. Each member leaf gets the domain `d`. The tag check of slice 6b runs on the leaves, as today. A side holds no domain of its own.
- **`Wire` handles.** `Wire[C]` with a channel type `C` is `S010`. A member that the holder binds can take a wire value: `deq.valid := w;`.
- **Reflection.** `@ports(u)` gives one `PortInfo` for a channel port. Its `ty` is the channel type, and `is_input` is the port word. `@typeInfo` of a channel type is `S010` until a use needs it. `@field` with a side as its base is `S010` too.

### 9. `cargo xtask sec` and contracts

**`sec`.** A channel port is plain ports in the emitted SystemVerilog. The engine thus needs no change. The pair of slice 7 of section 14 needs two changes of `xtask/src/sec.rs` (finding 6 of #719):

- A key `deps` of a side gives `silicon build` the flag `--deps`.
- The error of a failed build prints the stdout of `silicon`, where the message is.

**Contracts.** The actual machine is the core `step` of the design, so it does not change. The binding schema of the contracts spec (section 4.1) lists each data member of a channel port as one port. The entry has the direction and the name of the member, for example `enq.ready`. A clause of ADR 0041 reads such a member as it reads a port.

### 10. The two related findings of #719

**A `type` item with parameters (finding 3).** The channel does not need it. A channel item takes its own parameters. A generic alias of another type has a form today: a `comptime fn` that returns a `Type` (F64, verified by a run). Decision: not now. A new ADR comes when two uses need a short form.

**A default value of a static parameter (finding 2).** The channel does not need it. The cost stays at the call sites of `u::Queue(T, Depth, false, false)`. A default changes the arity rule of `S007`, the short call of ADR 0043, and the emitted names of an instantiation. Decision: its own ADR, after this one, when the TileLink widgets show the cost.

### 11. Size of the change

These parts change. The table gives the files and the definitions that a reading of the code found. This ADR gives no count of lines, because no part exists yet.

| Part                   | Lean (`lean/Silicon/Source/`)                                                                                                         | Rust (`crates/`)                                                                         |
| ---------------------- | ------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------- |
| AST                    | `Syntax.lean`: `Item.channel` with its members                                                                                        | `parse/src/ast.rs`: `Item::Channel`                                                      |
| Parser and printer     | `Parse.declItem` and a new `channelItem`; `Print.lean`; the dump of section 11.1                                                      | `parse/src/item.rs`, `dump.rs`; `syntax/src/kind.rs` gets the node kinds, and no keyword |
| Proofs of the parser   | `Proof/ParsePrint/`: the item case of `parse_print`                                                                                   | None                                                                                     |
| Resolver and pre-check | `Resolve.lean`: the item table, the prelude names `Sink` and `Source`; `Check.lean`                                                   | `resolve/src/lib.rs`, `walk.rs`, `prelude.rs`; `typeck/src/walk.rs`                      |
| Types                  | `Value.lean`: `Ty.channel` and `Ty.side`; `Eval/Types.lean`: the specialization of a channel                                          | `elab/src/types.rs`, `eval/types.rs`                                                     |
| Ports                  | `Eval/Inst/Public.lean` (`port`, `portValue`); `Eval/Inst.lean` (`keyed`, `iface`); `Eval/Basic.lean` (`PortDecl` with a member path) | `elab/src/eval/inst/public.rs`, `design.rs`, `stmt.rs`                                   |
| Sides and connections  | `Eval/Target.lean`, `Eval/Inst/Bind.lean` (`bindTarget`, `bindings`), `Eval/Typed.lean`, `Eval/Family.lean`                           | `elab/src/eval/target.rs`, `inst/bind.rs`, `handle.rs`, `typed.rs`                       |
| Lowering and layout    | `Layout.lean` (`order`), `Flatten.lean` (`lowerInst`), `Vectors.lean`, `Schema.lean`                                                  | `elab/src/layout.rs`, `flatten.rs`, `vectors.rs`, `schema.rs`                            |
| Reflection             | `Eval/Reflect.lean`: `@ports`, and `S010` for `@typeInfo` and `@field`                                                                | `elab/src/eval/ports.rs`, `reflect.rs`                                                   |
| Generator              | None                                                                                                                                  | `srcgen`: channel items and ports, inside the rule `srcgen-size`                         |
| Core IR and backend    | None                                                                                                                                  | None                                                                                     |

### 12. Diagnostics

No code is new, so the rule `arch-codes` sees no change. Section 6.2 of the front-end spec gets these rows. Each row lands with its code in both front ends, because the rule `spec-texts` reads both directions.

| Code   | Case                        | Message                                                                                                                    |
| ------ | --------------------------- | -------------------------------------------------------------------------------------------------------------------------- |
| `S001` | Member without a direction  | a channel member starts with `forward` or `backward`; write one of them before `{x}`                                       |
| `S002` | Member twice                | the channel `{c}` has two members `{x}`; rename one of them                                                                |
| `S010` | Channel as data             | `{T}` is a channel type, not hardware data; use it as the type of a port, or take a side with `Sink[{T}]` or `Source[{T}]` |
| `S010` | Member type                 | the member `{x}` needs a hardware data type or a channel type, not `{T}`                                                   |
| `S010` | Side of a type              | `{k}` takes a channel type, not `{T}`; declare a `channel` item for the two directions                                     |
| `S010` | Connection of two channels  | the right side of this `:=` must be a `Sink[{C}]`, but it is `{T}`; connect two sides of one channel type                  |
| `S017` | Connection from a sink      | the left side of a channel `:=` sends the forward members, so it is a `Source[{C}]`, not a `Sink[{C}]`; swap the two sides |
| `S017` | Incoming member as a target | the member `{x}` comes into this side, so it is a value, not a target; bind a member that this side sends                  |
| `S018` | Member without a binding    | the member `{x}` of `{p}` has no binding; bind it with `{p}.{x} := ...;`, or connect the whole channel with `:=`           |
| `S019` | Channel that holds itself   | the channel `{c}` holds itself through the member `{x}`; a channel cannot contain itself                                   |

A second binding of a member gives the `S018` text of today, with the member as `{p}.{x}`. A register, a wire, and a module argument of a side type give the `S010` and `S011` texts of a handle. The exact positions follow the rules of section 6.2: the member name for `S001` and `S002`, the type for `S010`, and the start of the target for `S017`.

### 13. The examples in full

The package `base` gets the channel next to `Valid`:

```text
// A ready/valid channel. A transfer happens in a cycle with `valid` and `ready` both true.
pub channel Decoupled(comptime T: Type) {
    forward valid: Bool,
    forward bits: T,
    backward ready: Bool,
}
```

The queue of `util` with two channel ports. Each rule of the queue stays. Only the ports and their uses change:

```text
pub module Queue(comptime T: Type, comptime Depth: Nat, comptime Flow: Bool, comptime Pipe: Bool) {
    input enq: b::Decoupled[T];
    output deq: b::Decoupled[T];
    output count: UInt[b::index_width(Depth + 1)];
    static_assert(Depth >= 1, "Queue needs Depth of at least 1");
    wire push: Bool;
    wire pop: Bool;
    let tail = counter(Depth, push).value;
    let head = counter(Depth, pop).value;
    reg grew: Bool = false;
    let same = tail == head;
    let empty = same && !grew;
    let full = same && grew;
    let passes = if (Flow) { empty } else { false };
    let ready = if (Pipe) { !full || deq.ready } else { !full };
    push := enq.valid && ready && !(passes && deq.ready);
    pop := deq.ready && !empty;
    reg slots: [T; Depth] = [T; Depth]();
    slots := b::update(slots, tail, enq.bits, push);
    grew := if (push != pop) { push } else { grew };
    deq.valid := if (passes) { enq.valid } else { !empty };
    deq.bits := if (passes) { enq.bits } else { b::select_or(slots, head, slots[0]) };
    enq.ready := ready;
    let C = b::index_width(Depth + 1);
    let size = resize(UInt[C], tail) -% resize(UInt[C], head);
    count := if (full || head > tail) { size +% Depth } else { size };
}
```

The call site:

```text
module Buffer() {
    input enq: b::Decoupled[UInt[8]];
    output deq: b::Decoupled[UInt[8]];
    instance q = u::Queue(UInt[8], 4, false, false);
    q.enq := enq;
    deq := q.deq;
}
```

Its core ports are `enq$bits`, `enq$valid`, and `deq$ready` as inputs, and `deq$bits`, `deq$valid`, and `enq$ready` as outputs. The count of core ports equals the count of today. The SystemVerilog thus has the same wires with other names.

The TileLink payloads, in a package of #672. `P` is the width of the source identifier, and the example fixes the other widths. The fields follow the public TileLink specification:

```text
struct TLA(comptime P: Nat) {
    opcode: UInt[3],
    param: UInt[3],
    size: UInt[4],
    source: UInt[P],
    address: UInt[32],
    mask: UInt[8],
    data: UInt[64],
    corrupt: Bool,
}
// TLB has the fields of TLA. TLC has no `mask`. TLD has `sink` and `denied` in place of
// `address` and `mask`. TLE has only `sink`.
channel TLLink(comptime P: Nat) {
    forward a: b::Decoupled[TLA[P]],
    backward b: b::Decoupled[TLB[P]],
    forward c: b::Decoupled[TLC[P]],
    backward d: b::Decoupled[TLD[P]],
    forward e: b::Decoupled[TLE[P]],
}
```

A widget with one queue on each channel. Each `:=` has the side that sends on its left:

```text
module TLBuffer(comptime P: Nat) {
    input client: TLLink[P];
    output manager: TLLink[P];
    instance qa = u::Queue(TLA[P], 2, false, false);
    instance qb = u::Queue(TLB[P], 2, false, false);
    instance qc = u::Queue(TLC[P], 2, false, false);
    instance qd = u::Queue(TLD[P], 2, false, false);
    instance qe = u::Queue(TLE[P], 2, false, false);
    qa.enq := client.a;
    manager.a := qa.deq;
    qb.enq := manager.b;
    client.b := qb.deq;
    qc.enq := client.c;
    manager.c := qc.deq;
    qd.enq := manager.d;
    client.d := qd.deq;
    qe.enq := client.e;
    manager.e := qe.deq;
}
```

`client` is a `Sink[TLLink[P]]`. Its member `a` is `forward`, so `client.a` is a `Sink`, and the queue input `qa.enq` is a `Source`. Its member `b` is `backward`, so `client.b` is a `Source`, and the module sends B to the client. A widget with no queue is `manager := client;`.

### 14. The slices

Each slice stays at or below 1,500 changed lines, outside test data. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`). Each pull request of code holds both front ends for its part, because the rule `spec-texts` needs each new text in both.

01. **The spec.** One pull request with prose only. The front-end spec gets the departure of section 1 and the rows of section 6.1. It gets the item and the types of section 5.6. It gets the leaf names of section 7.3 and the port rows of section 7.5. It also gets the dump of section 11.1 and the vectors of section 11.2. The history gets the decision row F82. The contracts spec gets the members in section 4.1. The rows of section 12 of this ADR land with their code in slices 3 and 4. Done: `just ci` passes, with `doc-sentence-lines`. No file below `lean/`, `crates/`, or `tests/` changes.
02. **Acceptance.** The owner sets this ADR to `accepted`. Done: the status line says `accepted`, and no other line of the ADR changes.
03. **Channel ports.** Two pull requests. Each has a commit of Lean code, then Lean tests, Rust code, and Rust tests.
    1. The item and its types. This part holds the parser, the printer, the dump, the resolver, and the pre-check. It holds the `S001`, `S002`, `S010`, and `S019` rows. A channel port is `S004` until 3.2. Done: `channel Decoupled` parses back with `parse_print`, and `Decoupled[UInt[8]] == Decoupled[UInt[8]]` gives `(bool true)` in both front ends.
    2. Ports, sides in a module body, member bindings, and the `:=` of two channels. This part also holds the layout, the lowering, the vectors, the schema, and `@ports`, with the `S010`, `S017`, and `S018` rows. Done: `Buffer` of section 13 gives equal core IR and equal vectors in both front ends. Its `.svnames` has the six rows of section 13.
04. **Sides in functions.** One pull request: `Sink` and `Source` as parameter and result types, and the binding of a member of a caller through a side. Done: the arbiter of section 6 gives equal core IR in both front ends, and `svsim` passes on it.
05. **The generator.** `srcgen` draws channel items, channel ports, and connections. Done: `diff-si` covers them, and `srcgen-size` passes.
06. **`sec` with packages.** The two changes of section 9 in `xtask/src/sec.rs`. Done: a pair with a side that imports `util` builds, and a failed build prints the message of `silicon`.
07. **The first end-to-end target.** A pair in `tests/sec/` compares two Silicon sides. The reference is the queue of today, frozen in a test design. A wrapper binds its ports to the members of two channel ports. The subject is the channel queue of section 13, with the same top ports. Done: `cargo xtask sec` gives `PASS` for `Queue(UInt[8], 4, false, false)`, `Queue(UInt[8], 1, true, true)`, and `Queue(UInt[8], 2, false, false)`. A mutant of the subject gives `FAIL`.
08. **The library.** `base` gets `Decoupled`, and `util` moves `Queue` and the two arbiters to channels and sides. Both packages get the version 0.2.0. Their READMEs, their digests in `lib/*.deps`, and the tests of `tests/source/lib/` follow. Done: the suite `lib` and `svsim` pass. The pair of slice 7 then takes its subject from `util`.
09. **The first TileLink bundle.** The package of #672 gets `TLA` to `TLE`, `TLLink`, and `TLBuffer` of section 13. Done: `TLBuffer` gives equal core IR and equal vectors in both front ends, and `svsim` passes on it.
10. **The book.** A new section of chapter 9, after the port families, gives the channel, the sides, the rule of section 3, and `TLBuffer`. Its examples live under `tests/source/book/ch09/`. Chapter 10 names `b::Decoupled`. `doc/book/A-verilog.md` gets a row: an `interface` with a `modport` is a `channel` and a side. Done: `just ci` passes, with `book-examples`.

The split points of slice 3 follow the rows of the table of section 11. When a part exceeds 1,500 lines, it splits at the next row of that table, or it states a `Size-Exempt:` trailer with #785.

## Consequences

- A ready/valid channel is one port and one `:=`. A TileLink link is one port and one `:=` too.
- A struct stays plain data. The direction lives only in a channel item, and only the port word is absolute.
- The language keeps its 31 keywords. A source that uses `channel`, `forward`, or `backward` as a name keeps its meaning.
- The core IR, the core semantics, the backend, the name format, and `cargo xtask sec` see plain ports.
- An own output becomes reachable through a side in a function. A plain own output keeps its rule.
- The library changes its interfaces in version 0.2.0. Each user of `u::Queue` and of the arbiters changes its ports.

## Alternatives considered

- **Option A: a direction on a struct field.** The owner rejected it in #785.
- **Form 0: no language change.** Section 1 gives its cost.
- **Form (i): one forward part and one backward part.** Section 2 gives its fair case and its cost for TileLink.
- **Form (ii): a prelude type `Channel[F, B]`.** Section 2 gives its fair case and its cost for a nested channel.
- **`channel` as a keyword.** It matches `struct` and `enum`, but it breaks each source that uses the name, and it changes the keyword test. The contextual word costs one rule of the parser.
- **A new operator for a connection, for example `<>`.** It adds a token. The `:=` with the sending side on the left needs no new token.
- **An interface item with views, as in SystemVerilog.** A view per direction is a second concept next to the port word. Form (iii) gives the two sides from one item.
- **A register or a wire of a channel type.** A channel has no state of its own. A buffer is a module.

## Open

Each point has a recommendation.

- **The words of the item.** `channel`, `forward`, and `backward`. Another pair is `fwd` and `bwd`. Recommendation: the full words, because they read as English.
- **The names of the sides.** `Sink[C]` and `Source[C]`. Another pair is `In[C]` and `Out[C]`. Recommendation: `Sink` and `Source`, because `Input[T]` already names the handle of a child input.
- **Form (i) against form (iii).** Form (i) is the literal text of the owner decision. Recommendation: form (iii), for the reasons of section 2.
- **The separator of the emitted ports (finding 5 of #719).** `$` stays in this ADR. A flat name such as `enq_valid` changes each aggregate port. Recommendation: its own ADR, with the port names of the TileLink reference as its first test.
- **A local channel.** A `wire` of a channel type, which gives both sides in one module, is not in this ADR. Recommendation: wait for a use that two children with a direct `:=` do not cover.
- **`@typeInfo` and `@field` on a channel.** Recommendation: `S010` until a generic helper needs them.
- **The short call with sides.** ADR 0043 lets a call leave out the static arguments that the argument types fix. This ADR did not verify that a side type fixes `T` and `N`. Recommendation: verify in slice 4, and keep the full call in the examples until then.
- **Claims that this ADR did not verify by a run.** The size of each pull request of section 14. The effect on the proofs under `Source/Proof/Fuel/`. The room under the rule `srcgen-size` for slice 5. The member rules of section 5 for a family entry with an `as` key.

## Decisions that the owner must confirm

- The form is (iii): a `channel` item with a list of `forward` and `backward` members, and a member can be a channel. Reason: one concept covers a channel and a bundle of channels.
- The port word gives the forward direction, and each `backward` member reverses it. Reason: one rule decides each leaf, and it applies once for each level.
- `channel`, `forward`, and `backward` are contextual words, and the keywords stay 31. Reason: no source breaks, as for ADR 0041.
- `Sink[C]` and `Source[C]` are handle types of the prelude. Reason: a side is a group of parts of the circuit, as a handle is.
- `x := y;` connects two channels, with the sending side on the left. Reason: the `:=` keeps its direction, and no token is new.
- A channel port lowers to plain ports in the evaluator. Reason: the core IR, the backend, and `sec` stay as they are.
- A register, a wire, a struct field, and an extern port take no channel type. Reason: a channel is not data.
- A `type` item with parameters waits, and a default of a static parameter gets its own ADR. Reason: the channel needs neither.
- The first end-to-end target is the queue in `cargo xtask sec` against its form of today, then `TLBuffer` of #672.
