# 48. A channel item names the party that drives each member

- Status: proposed
- Date: 2026-12-25

## Context

A ready/valid channel moves values between two parties. The `valid` flag and the payload go from the producer to the consumer. The `ready` flag goes from the consumer to the producer. No Silicon type holds both directions (#785, finding 1 of #719).

The owner took the decision of #785 on 2026-12-25:

- The language gets a type for a channel.
- The form is option B: a channel item that composes the two directions, and that has two sides.
- The owner rejects option A, a direction on a struct field (the `Flipped` of Chisel). It is not clear which direction counts, and a struct stays plain data.

The owner also gave the direction of the language. Build orthogonal concepts, merge concepts that are not orthogonal, add few keywords, and keep the language usable beyond one design.

This ADR places the forms of option B in three families. It works out three forms in full and recommends one, because the owner decides between them. It gives the exact semantics and the slices of the recommended form. It also decides three related findings of #719. These are a `type` item with parameters, a default of a static parameter, and the separator of the port names.

### What exists today

Each fact below comes from `main` at `55e76662`. A fact with "run" comes from a run of both front ends on a small source of this ADR. Both front ends gave the same output for each such source.

| Part                   | Fact                                                                                                                                                                                                                                                                                                             |
| ---------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Port                   | A port has one direction: `Stmt.input` or `Stmt.output` (`lean/Silicon/Source/Syntax.lean`). `Eval.PortDecl` has one field `input : Bool` (`Source/Eval/Basic.lean`). Rust `PortDecl` has the same field (`crates/elab/src/eval/inst/design.rs`).                                                                |
| Struct                 | A struct is nominal hardware data. A struct field has no direction. A `:=` binds a whole resource, so `enq.ready := e;` on an input `enq` is `S017` (#719, finding 1).                                                                                                                                           |
| Lowering of a port     | `Flatten.lowerInst` reads each `PortDecl` of the body, takes its direction from `q.input`, and expands its leaves with `Layout.foldLeaves`. Rust has the same steps in `crates/elab/src/flatten.rs` and `crates/elab/src/layout.rs`.                                                                             |
| Port order             | `layoutOrder` (`Eval/Basic.lean`) sorts the ports by `portBefore` on the key `(name, sym, key)`, then splits the inputs from the outputs. Rust `port_order` (`crates/elab/src/layout.rs`) has the same key. `Proof/Schema.lean` proves the schema order with this key, and one key names one port.               |
| Leaf names             | The field `data` of the port `enq` has the core name `enq$data` (front-end spec, section 7.3). The emitted SystemVerilog keeps it (run: `input [7:0] enq$data`). The `.svnames` row is `input enq$data enq$data 8` (run).                                                                                        |
| Handles                | A function can bind a `Wire[T]` and an `Input[T]` (a child input) through a parameter (run). A function is thus a generator, not a pure expression (book, chapter 8).                                                                                                                                            |
| An own output          | "An output is not a handle, so no parameter can hold it" (book, chapter 8). A call `drive(ready, x)` with a parameter `Wire[Bool]` gives `` S010: `ready` is an output, and an output has no handle type; use `ready` directly as data `` (run). A module can read its own output (front-end spec, section 5.1). |
| A call as a type       | A `comptime fn` that returns a `Type` can stand in a type position (F64). `input x: Chan(UInt[8]);` with `comptime fn Chan(T: Type) -> Type` elaborates (run).                                                                                                                                                   |
| Short call             | A handle argument fixes no static parameter (ADR 0043, row "a handle at `P`" of `S007`).                                                                                                                                                                                                                         |
| `type` item            | `type Channel(comptime T: Type) = Valid[T];` is `` S001: expected `=` `` (#719, finding 3).                                                                                                                                                                                                                      |
| Default of a parameter | `comptime Pipe: Bool = false` is `` S001: expected `,` or `)` `` (run, #719, finding 2).                                                                                                                                                                                                                         |
| Keywords               | The lexers have 31 keywords: `Lex.keywords` in Lean and `SyntaxKind::keyword` in `crates/syntax/src/kind.rs`. The test `every_keyword_of_the_grammar` of `crates/syntax/src/lexer.rs` counts them. `with` and `as` are keywords.                                                                                 |
| Contextual words       | Neither parser has a contextual word today. ADR 0041 proposes `requires` and `ensures` as the first ones, and it is still `proposed`.                                                                                                                                                                            |
| Free words             | `channel`, `between`, `forward`, and `backward` are identifiers today. A port named `channel`, `forward`, or `backward` elaborates (run). No file of `lib/` and `tests/` declares an item with the name `channel`.                                                                                               |
| Item position          | `Parse.declItem` gives `unexpected ... an item` for each token that is not an item keyword. An identifier never starts an item today.                                                                                                                                                                            |
| Statement position     | A statement that starts with an identifier is an expression or a binding: `Parse.stmt` calls `postfixExpr` in Lean, and `stmt` calls `expr_or_assign` in Rust (`crates/parse/src/stmt.rs`). After a bare name, a second identifier is `S001`. Thus no statement starts with two identifiers today.               |
| Lookahead              | Lean has `peekAt k` (`Parse.lean`). Rust has `next` and `next_text` (`crates/parse/src/parser.rs`).                                                                                                                                                                                                              |
| Domain map             | `instance u = M() with { c = p, };` maps a domain formal of the child to a domain of the parent (slice 6b, `Syntax.DomainBinding`).                                                                                                                                                                              |
| Prelude names          | `Reg`, `Wire`, `Input`, `Mem`, and `Instance` are prelude names (`Resolve.lean`). A user item can shadow a prelude name (front-end spec, section 5.6). `tests/source/corpus/bus_port_keys.si` declares `module Sink()`.                                                                                          |
| Domains                | A value crosses a domain only inside an extern (ADR 0040). A port of an `extern module` has the type `Bool`, `UInt[w]`, or `SInt[w]` (`S010`).                                                                                                                                                                   |
| `cargo xtask sec`      | Each port needs a partner with the same name, width, and direction (`xtask/src/sec.rs`). `emitted` runs `silicon build` without `--deps`, and it refuses a design with a memory (#719, finding 6).                                                                                                               |

### The cost today

The library holds a channel in two parts: `b::Valid[T]` for the producer part and a `Bool` port for `ready` (`lib/util/README.md`).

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

**The arbiter.** `u::priority_arbiter` takes the producer parts of the inputs and the `ready` of the output. It returns the other parts in the struct `Arbitration`. A module with `N` input channels and one output channel needs four ports and three statements:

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

**A TileLink link.** A TileLink link has five ready/valid channels. The client produces on A, C, and E. The manager produces on B and D. Today each channel needs one `b::Valid` port and one `Bool` port. One link thus needs 10 port declarations, and a widget with a link on each side needs 20. A widget that passes each channel through a child needs 20 bindings. The pairing of each `ready` with its `valid` lives only in the names.

## Decision

### 1. The three families

One channel type serves two parties. Each leaf goes from one party to the other. A type that both parties use must thus say, for each leaf, which party drives it. Three ways exist, and each form of this ADR is in one of them:

| Family              | How the type says who drives a leaf                                                                                 | Forms                                                                                                     |
| ------------------- | ------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------- |
| (a) Relative marker | One direction is implicit. A marker on a member says "the other way". The port word fixes the implicit direction.   | `Flipped` of Chisel (option A), form (i), form (ii), form (iii)                                           |
| (b) Named drivers   | The type names its two parties. Each member names the party that drives it. The port names the party of the module. | Form (iv)                                                                                                 |
| (c) Duplication     | Each party gets its own type or its own list of the signals, with absolute directions.                              | Form 0 (the library of today), the dual interface types of Bluespec, the `modport` lists of SystemVerilog |

Family (a) has one fact that no choice of words removes. When `forward` is implicit, `backward` is `Flipped`. The forms (i) to (iii) differ from option A in three points only:

- The marker lives in a channel item, which is not data. A struct stays plain data.
- No absolute word, such as `Input` or `Output` of Chisel, stands inside a channel.
- Form (i) allows the marker at one level only.

The objection of the owner applies to each form of family (a): the reader must follow the markers to find which direction counts. Family (b) has no marker. Family (c) has no marker either, but it writes each signal more than once.

### 2. The forms

Each form has the same three examples:

- **E1.** A ready/valid channel that is generic in its payload.
- **E2.** The queue and its call site `Buffer`.
- **E3.** A TileLink link with the channels A to E, and a widget with a queue on each channel.

**Form 0, no change (family (c)).** The library keeps `b::Valid[T]` and a `Bool` for each channel. E2 is the code of "The cost today". E3 is 10 ports for each link and 20 bindings for a widget. It adds nothing, and it keeps the cost.

**Form (ii), a prelude type `Channel[F, B]` (family (a)).** The prelude gets one type family with the parts `forward` and `backward`. A generic channel is a `comptime fn` that returns a `Type`. A TileLink link groups each wire of the client in one struct, also the `ready` of B and D. A queue on the channel A then has no matching part, and the user binds it field by field. The form drops out, because the pairs of `valid` and `ready` live in the names again.

The forms (i), (iii), and (iv) follow side by side.

**Form (i), one part in each direction (family (a), one level).** A `channel` item has exactly one `forward` part and one `backward` part, and each part is data. A channel never holds a channel. The port word gives the direction of the forward part.

**Form (iii), a list of members with a relative marker (family (a)).** A `channel` item has a list of members. Each member is `forward` or `backward`, and its type is data or a channel type. The port word gives the direction of the forward members. A `backward` member goes the other way.

**Form (iv), named drivers (family (b)).** A `channel` item names its two parties. Each data member names the party that drives it. A channel member maps one party of its type to a party of the outer channel. A port names the party that the module plays.

#### E1: the channel

```text
// Form (i)
channel Decoupled(comptime T: Type) {
    forward bits: b::Valid[T],
    backward ready: Bool,
}

// Form (iii)
channel Decoupled(comptime T: Type) {
    forward valid: Bool,
    forward bits: T,
    backward ready: Bool,
}

// Form (iv)
channel Decoupled(comptime T: Type) between producer, consumer {
    producer valid: Bool,
    producer bits: T,
    consumer ready: Bool,
}
```

#### E2: the queue and its call site

```text
// Form (i)
pub module Queue(comptime T: Type, comptime Depth: Nat, comptime Flow: Bool, comptime Pipe: Bool) {
    input enq: Decoupled[T];
    output deq: Decoupled[T];
    ...
    push := enq.bits.valid && ready && !(passes && deq.ready);
    deq.bits := if (passes) { enq.bits } else { stored };
    enq.ready := ready;
}

// Form (iii)
pub module Queue(comptime T: Type, comptime Depth: Nat, comptime Flow: Bool, comptime Pipe: Bool) {
    input enq: Decoupled[T];
    output deq: Decoupled[T];
    ...
    push := enq.valid && ready && !(passes && deq.ready);
    deq.valid := if (passes) { enq.valid } else { stored.valid };
    deq.bits := if (passes) { enq.bits } else { stored.data };
    enq.ready := ready;
}

// Form (iv)
pub module Queue(comptime T: Type, comptime Depth: Nat, comptime Flow: Bool, comptime Pipe: Bool) {
    consumer enq: Decoupled[T];
    producer deq: Decoupled[T];
    ...
    push := enq.valid && ready && !(passes && deq.ready);
    deq.valid := if (passes) { enq.valid } else { stored.valid };
    deq.bits := if (passes) { enq.bits } else { stored.data };
    enq.ready := ready;
}
```

The call site has two ports and two connections in each form. Only the port words differ:

```text
// Forms (i) and (iii)
module Buffer() {
    input enq: Decoupled[UInt[8]];
    output deq: Decoupled[UInt[8]];
    instance q = u::Queue(UInt[8], 4, false, false);
    q.enq := enq;
    deq := q.deq;
}

// Form (iv)
module Buffer() {
    consumer enq: Decoupled[UInt[8]];
    producer deq: Decoupled[UInt[8]];
    instance q = u::Queue(UInt[8], 4, false, false);
    q.enq := enq;
    deq := q.deq;
}
```

#### E3: the TileLink link and the widget

```text
// Form (i): no nesting, so a link is five ports on each side.
module TLBuffer(comptime P: Nat) {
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
    instance qa = u::Queue(TLA[P], 2, false, false);
    ... // qb to qe
    qa.enq := ca;
    ma := qa.deq;
    qb.enq := mb;
    cb := qb.deq;
    ... // C, D, and E
}

// Form (iii)
channel TLLink(comptime P: Nat) {
    forward a: Decoupled[TLA[P]],
    backward b: Decoupled[TLB[P]],
    forward c: Decoupled[TLC[P]],
    backward d: Decoupled[TLD[P]],
    forward e: Decoupled[TLE[P]],
}
module TLBuffer(comptime P: Nat) {
    input up: TLLink[P];
    output down: TLLink[P];
    instance qa = u::Queue(TLA[P], 2, false, false);
    ... // qb to qe
    qa.enq := up.a;
    down.a := qa.deq;
    qb.enq := down.b;
    up.b := qb.deq;
    ... // C, D, and E
}

// Form (iv)
channel TLLink(comptime P: Nat) between client, manager {
    a: Decoupled[TLA[P]] with { producer = client },
    b: Decoupled[TLB[P]] with { producer = manager },
    c: Decoupled[TLC[P]] with { producer = client },
    d: Decoupled[TLD[P]] with { producer = manager },
    e: Decoupled[TLE[P]] with { producer = client },
}
module TLBuffer(comptime P: Nat) {
    manager up: TLLink[P];
    client down: TLLink[P];
    instance qa = u::Queue(TLA[P], 2, false, false);
    ... // qb to qe
    qa.enq := up.a;
    down.a := qa.deq;
    qb.enq := down.b;
    up.b := qb.deq;
    ... // C, D, and E
}
```

A widget with no queue is five connections in form (i). It is `down := up;` in the forms (iii) and (iv).

In form (iv), `manager up: TLLink[P];` says: this module is the manager of the link `up`. The member `b` says that the manager is the producer of `b`. The member `ready` of `Decoupled` says that the consumer drives it. Thus the module reads `up.b.ready`.

#### The rejected port words `sink` and `source`

A fix round of this ADR gave the forms (i) and (iii) the port words `sink` and `source` in place of `input` and `output`. The owner rejected them: a plain port has two words, a channel port two more, and the four words say one thing twice. Form (iv) needs no fixed port word, because the names of the parties come from the channel item.

### 3. How a reader finds who drives a leaf

The table counts the steps from the port to the leaf for five leaves of the examples. For form (i), the TileLink leaves are those of its five ports, for example `cb.ready` for `up.b.ready`.

| Leaf                        | Form (i)                                                   | Form (iii)                                                                                       | Form (iv)                                                                                     |
| --------------------------- | ---------------------------------------------------------- | ------------------------------------------------------------------------------------------------ | --------------------------------------------------------------------------------------------- |
| `enq.ready` in `Queue`      | 2: `input`; `ready` is `backward`, so it goes out          | 2: `input`; `ready` is `backward`, so it goes out                                                | 2: the module is the consumer; the consumer drives `ready`                                    |
| `deq.valid` in `Queue`      | 2: `output`; `bits` is `forward`, so `bits.valid` goes out | 2: `output`; `valid` is `forward`, so it goes out                                                | 2: the module is the producer; the producer drives `valid`                                    |
| `up.a.valid` in `TLBuffer`  | 2: `input ca`; `bits` is `forward`, so it comes in         | 3: `input`; `a` is `forward`; `valid` is `forward`, so it comes in                               | 3: the module is the manager; the client is the producer of `a`; the producer drives `valid`  |
| `up.b.ready` in `TLBuffer`  | 2: `output cb`; `ready` is `backward`, so it comes in      | 3: `input`; `b` is `backward`, so it turns; `ready` is `backward`, so it turns back and comes in | 3: the module is the manager; the manager is the producer of `b`; the consumer drives `ready` |
| `down.d.bits` in `TLBuffer` | 2: `input md`; `bits` is `forward`, so it comes in         | 3: `output`; `d` is `backward`, so it turns and comes in; `bits` is `forward`, so it stays in    | 3: the module is the client; the manager is the producer of `d`; the producer drives `bits`   |

The counts are equal for the forms (iii) and (iv). The kind of step differs:

- Form (i) has two steps for each leaf, and no nesting. The cost moves to the ports: B and D need the other port word on each side.
- Form (iii) turns a direction at each `backward`. Two turns cancel, as in `up.b.ready`. This is the step that the owner finds confusing in option A.
- Form (iv) looks up a name at each step. No step turns anything, and the answer is a party, not a direction. The direction comes only at the end: the module binds a leaf that its own party drives.

### 4. The recommendation: form (iv)

Form (iv) is the recommendation. The criteria come in the order of the owner.

1. **The objection of the owner.** Form (iv) has no relative marker, so no reader asks which direction counts. Each data member names its driver in the text of the channel. Each step is a look-up of a name. Form (iii) keeps the objection: its `backward` is `Flipped`. Form (i) keeps it at one level, and the ports of B and D carry it.
2. **Orthogonality.** A channel is a non-data item, and a struct stays plain data. The party map of a channel member has the form of the domain map of an instance: `with { inner = outer }`. Form (iv) needs no `Sink[C]` and no `Source[C]`, because a party name says the same.
3. **Words.** Two contextual words: `channel` and `between`. `with` is a keyword today. The names of the parties are user names, so they add no word. The forms (i) and (iii) each need three contextual words: `channel`, `forward`, and `backward`.
4. **Size.** The lowering, the names, and the port order are the same in the forms (iii) and (iv). Form (iv) adds the resolution of a party name and the party map. Form (i) is the smallest, because it has no channel member.

The case for form (i) is strong. It is the literal text of the owner decision: a forward type and a backward type. Each leaf takes two steps, and no rule for a channel member exists. Its cost is TileLink. A widget has 10 ports, B and D need the other port word, and a link in a helper needs 5 parameters. A later step from form (i) to form (iii) breaks no source. A later step from form (i) to form (iv) changes the words of each channel.

The case for form (iii) is the shortest text: `forward` and `backward` need no `between` clause and no party map. It is also the form of Chisel, which many users know. Its cost is the objection of the owner.

Against family (c): a dual type of Bluespec, or a `modport` of SystemVerilog, writes each signal again for each party. A `modport` list of TileLink names each of the 15 data members of a link twice more, with a direction each time. Form (iv) writes each member once, with its driver.

### 5. Form (iv) in full

#### Grammar

The grammar of the v0.1 proposal gets one item, one port form, and one parameter form. Each new word is contextual: the lexers give it as an identifier.

```text
item     = ... | channel ;
channel  = "channel", IDENT, [ params ], "between", IDENT, ",", IDENT,
           "{", [ member, { ",", member }, [ "," ] ], "}" ;
member   = IDENT, IDENT, ":", type_expr                                 (* data: the driver, the name *)
         | IDENT, ":", type_expr, "with", "{", IDENT, "=", IDENT, [ "," ], "}" ;   (* channel *)
port     = ... | IDENT, IDENT, [ "[", expr, "]" ], ":", type_expr,
           [ "as", expr ], [ domain_annotation ], ";" ;                   (* the party, the name *)
param    = ... | IDENT, IDENT, ":", type_expr ;                           (* a party parameter of a fn *)
```

The lookahead:

- **`channel` and `between`.** At an item, an identifier with the text `channel` starts a channel item. One token decides, because no item starts with an identifier today. `between` follows the parameters. `pub channel` exports the item.
- **A member.** Two identifiers start a data member, and one identifier before `:` starts a channel member. Two tokens decide.
- **A party port.** At a statement, two identifiers start a party port. Two tokens decide. Today such a statement is `S001`, because no statement starts with two identifiers. Thus `source := x;` and `client.f(x);` keep their meaning.
- **A party parameter.** In a parameter list, two identifiers start a party parameter. Two tokens decide.

Rust gets the tokens from `cur`, `next`, and `next_text`. Lean gets them from `peek` and `peekAt 1`. The recovery of the Rust parser (`starts_stmt`) lists keywords only, so a party port is no recovery point. This changes no first error.

`channel` is the first contextual word of the parsers, because ADR 0041 is still `proposed`. The proof `parse_print` must cover an identifier that starts an item (`Proof/ParsePrint/Parse/Item.lean`) and two identifiers that start a statement (`Proof/ParsePrint/Parse/Stmt.lean`).

The parameters of a channel are those of a struct: each has `comptime`. A channel with no member is valid, and it has no leaf.

#### Parties and party maps

- A channel has exactly two parties, with two different names (`S002`). A party name is a name of the channel item, as a field name is a name of a struct.
- A data member names one of the two parties as its driver. Another name is `S003`.
- A channel member maps one party of its type to one party of the outer channel. The other party of its type maps to the other party of the outer channel, so one entry suffices. Two entries are valid when they agree. Two entries that disagree are `S010`.
- The type of a data member is hardware data, and the type of a channel member is a channel type (`S010`).
- A channel that holds itself through its members is `S019`, as for a struct. Two members with one name are `S002`.

#### Channel types and where they stand

A channel item with its arguments is a channel type, for example `Decoupled[UInt[8]]`. A channel type is a static value of the type `Type`. Its identity is nominal. An array of a channel type is a channel type too.

A channel type is valid in these positions only:

- The type of a party port, also of a family entry and of a port with an `as` key.
- The type of a party parameter of a function.
- The type of a channel member, and the element of an array in these positions.
- A static value of the type `Type`, for example an argument of a module.

Each other position rejects a channel type with `S010`. These include an `input`, an `output`, a register, a wire, a memory word, a struct field, a tuple element, and an enum payload. They also include `T()`, `data_bits(T)`, `reinterpret`, a typed `let`, and a port of an `extern module`.

#### Ends

The name of a channel port is an **end**: a handle of the channel with the party that the module plays.

| Port                                       | End in the module                                                     |
| ------------------------------------------ | --------------------------------------------------------------------- |
| An own `consumer p: C;`                    | `p` is the end of `C` where the module is the consumer                |
| The port `consumer p: C;` of the child `u` | `u.p` is the end where the parent is the producer: it faces the child |
| A port of the type `[C; N]`                | An array of `N` ends with the party of the port                       |

A selection `e.m` of an end `e` gives:

- For a data member that the other party drives: a hardware value. It reads the own input or the child output that the member lowers to.
- For a data member that the party of the end drives: a target of `:=` with exactly one binding. It is a target only: no position reads it through the end, also for an own port. A read is `S017`.
- For a channel member: an end of the member type. Its party is the party of the member type that the party map gives to the party of `e`.

The type of the end decides each rule. The resource behind the end never decides. Thus `fn fire(consumer c: D) -> Bool { return c.valid && c.ready; }` is `S017` at `c.ready` in each call, with an own port and with a child port. A module that needs the value of a member that it drives keeps the value in a `let` before the `:=`.

A data member is a whole resource. Thus `enq.ready := e;` is valid. A step into a data member, for example `deq.bits.data := e;`, is `S017`, as for each part of a resource.

#### Connections

`x := y;` with two ends of one channel type connects them. The module must play the two different parties at `x` and at `y`. Each data member then has its driver at one end, and the connection binds the member at the other end from it. The order of `x` and `y` has no meaning, because the parties decide each member. Two ends with one party are `S017`, and two channel types are `S010`. A connection counts as one binding of each data member that it binds.

A pass-through is `down := up;` in `TLBuffer`: the module is the manager at `up` and the client at `down`.

#### Functions and `Output[T]`

A parameter of a function can take an end. It has the form of a party port: `consumer c: D`. An array parameter has one party for each element: `consumer inputs: [D; N]`. A result of an end type has no form yet. This is the arbiter of the library:

```text
pub fn priority_arbiter(comptime T: Type, comptime N: Nat, consumer inputs: [b::Decoupled[T]; N], producer out: b::Decoupled[T]) -> UInt[b::index_width(N)] {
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
module Merge(comptime N: Nat) {
    consumer req: [b::Decoupled[UInt[8]]; N];
    producer out: b::Decoupled[UInt[8]];
    let chosen = u::priority_arbiter(UInt[8], N, req, out);
}
```

An argument for a party parameter is an end with the same party and the same channel type. Another party is `S010`.

**The break in the rule of today.** The book says: "an output is not a handle, so no parameter can hold it". Through an end, a function binds an own output of its caller: `out.valid := !free;` binds `out$valid` of `Merge`. A plain own output of the type `Bool` still has no handle.

**The fix: an `Output[T]` handle.** The prelude gets `Output[T]`, the handle of an own output, next to `Input[T]`, the handle of a child input. Then an end is a record of existing kinds:

- A member that the end drives is an `Output[T]` for an own port, or an `Input[T]` for a child port.
- A member that the end reads is data.
- A channel member is an end.

An `Output[T]` is a target only, as an `Input[T]` is. A plain own output keeps its name as data in the module body. Only a position that keeps a handle gives the `Output[T]`. The recommendation: add `Output[T]` in its own pull request, before the ends in functions.

**The restricted form.** A function can also take the data of the members that it reads, and return the data of the members that its caller binds. The arbiter of today has this form, and it stays valid.

**Positions of `S018`.** A member without a binding has the `S018` of today. For an own port, the error is at the port declaration, as for an output. For a child port, it is at the `instance` statement, as for a child input. A second binding is at the second `:=` when the caller body holds it. When a function of another package holds the second `:=`, the error is at the call in the caller body that passed the end. `Ctx.calls` holds the frames, so the front end finds that call. A user thus never gets an error position inside `lib/util/lib.si` for a binding of the user.

**The short call.** An end argument fixes no static parameter, as each handle argument (ADR 0043). `u::priority_arbiter(req, out)` is thus `S007`, and the examples give the full call. A short call with ends needs its own change of ADR 0043.

#### Lowering

A channel port lowers before the core IR to plain ports. The core IR, the core semantics, the backend, and the theorems of the core do not change.

The lowering is in the port declaration of the evaluator. Each data member of a channel port becomes one port declaration (`PortDecl`). Its direction is output when the party of the port drives the member, and input else. These definitions change:

- `PortDecl` (`Eval/Basic.lean`, `crates/elab/src/eval/inst/design.rs`) gets a member path and a member index. `PortDecl.path` appends the member fields after the family field.
- `portBefore` and `layoutOrder` (`Eval/Basic.lean`) and `port_order` (`crates/elab/src/layout.rs`) get the order key `(name, sym, key, member)`. The member index counts the data members of the port depth first, in member order. Today the members of one port would tie on `(name, sym, key)`, and `Proof/Schema.lean` relies on one key for each port.
- `Layout.order` and `Layout.foldPort` (`Layout.lean`) read the member path.
- `Proof/Schema.lean` proves the schema order with the new key.

`Flatten.lowerInst`, `Vectors`, and `Schema` then read the member declarations as ports. A connection lowers to one connection or `assign` for each leaf.

**Names.** A member adds a user field to the leaf name, as a struct field does. The port `enq` of `Decoupled[UInt[8]]` gives the core ports `enq$valid`, `enq$bits`, and `enq$ready`. A family entry gives `req$2f$valid`. A source vector names the leaves `enq.valid`, `enq.bits`, and `enq.ready`. A member name is a source identifier, so `names_injective` needs no new case. A party name is in no core name.

**The port order of `Buffer`.** The inputs are `deq$ready`, then `enq$valid` and `enq$bits` in member order. The outputs are `deq$valid`, `deq$bits`, and `enq$ready`. In the `.svnames` file, the top `Buffer` has nine rows for itself and its ports: the top, the clock, the reset input, and the six leaves.

#### Other rules

- **Arrays.** `consumer req: [Decoupled[T]; N];` declares one port with `N` channels. Its leaves are `req$0e$valid` and so on. A port family `consumer req[k]: Decoupled[T];` declares one channel port for each key.
- **Registers and wires.** A register or a wire of a channel type is `S010`. A channel has no state. A buffer is a module, for example `u::Queue`. Two children connect with `b.enq := a.deq;` and need no wire.
- **Generics.** A channel item takes static parameters as a struct does. A module can take a channel type as a parameter of the type `Type`. A party port of that type then names a party of the channel that the argument gives. A missing party is `S003` at elaboration.
- **A port in a helper.** A helper `fn` can declare a channel port, as it declares each port (F37). The port belongs to the owner of the caller. Its binder is an end in the helper.
- **`@TypeOf`.** `@TypeOf(enq)` of a channel port is `S010`, because an end type has no written form. `@TypeOf(enq.valid)` gives the data type of the member.
- **`@field` and `@ports`.** `@field(u, "enq")` on an `Instance` handle gives the end of the child port, as `u.enq` does. `@ports(u)` gives one `PortInfo` for a channel port. Its `ty` is the channel type, and `is_input` is false. A party field of `PortInfo` waits for a use.
- **`@typeInfo` and `@field` on a channel.** `@typeInfo` of a channel type is `S010`. `@field` with an end as its base is `S010` too.
- **A receiver call on an end.** `c.valid` selects the member, and `c.fire()` calls the function `fire(c)`. This is the rule of today: a name after a dot with parentheses is always a function.
- **A `comptime fn` and a contract clause.** An end is a handle, so a static position rejects it (`S011`). A `comptime fn` thus takes no end. A clause of ADR 0041 reads a data member as it reads a port, and it binds nothing.
- **Domains.** A channel port takes one domain annotation, `consumer enq: C in d;`. Each member leaf gets the domain `d`, and the tag check runs on the leaves.
- **A crossing of domains.** A value crosses a domain only inside an extern (ADR 0040), and an extern takes no channel port. An asynchronous queue is thus an extern with plain ports, and its parent binds the members one by one. The recommendation: an extern takes a channel port in the same ADR that opens the aggregate ports of an extern (F47).
- **Prelude names.** Form (iv) adds no prelude name for an end, so a user item named `Sink` or `Source` changes nothing. The new prelude name is `Output`. A user item `Output` shadows it in its file, by the rule of today.

#### `cargo xtask sec` and contracts

A channel port is plain ports in the emitted SystemVerilog, so the engine needs no change. Slice 11 of section 9 needs two changes of `xtask/src/sec.rs` (finding 6 of #719):

- A key `deps` of a side gives `silicon build` the flag `--deps`.
- The error of a failed build prints the stdout of `silicon`, where the message is.

The actual machine of a contract is the core `step` of the design, so it does not change. The binding schema of the contracts spec (section 4.1) lists each data member of a channel port as one port. The entry has the direction and the name of the member, for example `enq.ready`.

#### Diagnostics

No code is new, so the rule `arch-codes` sees no change. Section 6.2 of the front-end spec gets these rows. Each row lands with its code in both front ends, because the rule `spec-texts` reads both directions.

| Code   | Case                        | Message                                                                                                                             |
| ------ | --------------------------- | ----------------------------------------------------------------------------------------------------------------------------------- |
| `S001` | Channel without parties     | a channel names its two parties after its parameters; write `between {a}, {b}` before `{`                                           |
| `S002` | Party twice                 | the two parties of the channel `{c}` have one name `{a}`; give them two names                                                       |
| `S002` | Member twice                | the channel `{c}` has two members `{x}`; rename one of them                                                                         |
| `S003` | Unknown party               | `{a}` is not a party of the channel `{c}`; its parties are `{p}` and `{q}`                                                          |
| `S010` | Channel at a direction port | `{w}` takes hardware data, and `{T}` is a channel type; write the party of this module before the name, for example `{p} {x}: {T};` |
| `S010` | Channel as data             | `{T}` is a channel type, not hardware data; use it at a party port, for example `{p} {x}: {T};`                                     |
| `S010` | Member type                 | the member `{x}` is a {k} member, so it needs {t}, not `{T}`                                                                        |
| `S010` | Party map                   | the map of the member `{x}` gives the party `{a}` of `{T}` two parties of `{c}`; give one entry                                     |
| `S010` | End argument                | the parameter `{x}` takes the {p} end of `{C}`, but the argument is the {q} end; pass an end where the caller is the {p}            |
| `S017` | Connection of one party     | the module is the {p} at both ends of this `:=`; connect one end of the {p} to one end of the {q}                                   |
| `S017` | Read of a driven member     | the end `{e}` drives its member `{x}`, so `{e}.{x}` is a target, not a value; keep the value in a `let` before its `:=`             |
| `S017` | Binding of a read member    | the {d} drives `{x}`, and the module is the {p} at `{e}`; bind it at an end where the module is the {d}                             |
| `S018` | Member without a binding    | the member `{x}` of `{e}` has no binding; bind it with `{e}.{x} := ...;`, or connect the whole channel with `:=`                    |
| `S019` | Channel that holds itself   | the channel `{c}` holds itself through the member `{x}`; a channel cannot contain itself                                            |

A second binding of a member gives the `S018` text of today, with the member as `{e}.{x}`. A register, a wire, and a module argument of an end give the `S010` and `S011` texts of a handle. The positions follow section 6.2 of the front-end spec. This section gives the positions of `S018`.

### 6. What changes when the owner chooses form (i) or form (iii)

The lowering, the names, the port order, the connection count, `Output[T]`, the positions of `S018`, and the slices stay. These parts change:

- **Port words.** `input` and `output` with a channel type. The port word gives the direction of the forward members, and each `backward` member goes the other way.
- **Ends.** The prelude types `Sink[C]` and `Source[C]` name the two ends, because a function parameter needs a type. `Sink[C]` reads the forward data members and binds the backward data members, and `Source[C]` does the opposite. They fit both forms. In form (iv), a party name takes their place, so form (iv) has no use for them.
- **Connection.** `x := y;` needs a `Source[C]` on the left and a `Sink[C]` on the right. The left side sends the forward members.
- **Errors.** An `S017` text names the member that turned the end: "because `{m}` is a `backward` member of `{o}`".
- **Form (i) only.** A member is never a channel, so the rule for a channel member goes away.

### 7. The related findings of #719

**A `type` item with parameters (finding 3).** The channel does not need it. A channel item takes its own parameters. A generic alias has a form today: a `comptime fn` that returns a `Type` (F64, verified by a run). Decision: not now. A new ADR comes when two uses need a short form.

**A default of a static parameter (finding 2).** The channel does not need it. A default changes the arity rule of `S007`, the short call of ADR 0043, and the emitted names. Decision: its own ADR, after this one, when the TileLink widgets show the cost.

**The separator of the emitted ports (finding 5).** Each TileLink port of the reference has a flat Chisel name such as `auto_in_a_valid`. Decision: its own ADR before pull request 4 of section 9, because pull requests 4 to 7 fix port names in tests. The recommendation for that ADR:

- The core IR keeps `$`, because `names_injective` and the decoder of section 7.2 of the front-end spec need it.
- The SystemVerilog ports get flat names: each `$` of a port leaf becomes `_`, for example `enq_valid`.
- Two port leaves of one module with one flat name are an error at the second port, with both source names in the text.
- The `.svnames` map keeps the core name next to the flat name, so `sec` and LEC still find each port.

### 8. Size of the change

These parts change for form (iv). The table gives the files and the definitions that a reading of the code found.

| Part                   | Lean (`lean/Silicon/Source/`)                                                                                                                    | Rust (`crates/`)                                                                               |
| ---------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------- |
| AST                    | `Syntax.lean`: `Item.channel` with its parties and members, the party port, and the party parameter                                              | `parse/src/ast.rs`                                                                             |
| Parser and printer     | `Parse.declItem`, a new `channelItem`, `Parse.stmt`, and the parameter parser; `Print.lean`; the dump of section 11.1                            | `parse/src/item.rs`, `stmt.rs`, `dump.rs`; `syntax/src/kind.rs` gets node kinds and no keyword |
| Proofs of the parser   | `Proof/ParsePrint/Parse/Item.lean`, `Parse/Stmt.lean`, and the other modules of `parse_print` that match on an item, a statement, or a parameter | None                                                                                           |
| Resolver and pre-check | `Resolve.lean`: the item table, the party names, and the prelude name `Output`; `Check.lean`                                                     | `resolve/src/lib.rs`, `walk.rs`, `prelude.rs`; `typeck/src/walk.rs`                            |
| Types                  | `Value.lean`: `Ty.channel`, an end type, and `Ty.output`; `Eval/Types.lean`: the specialization of a channel                                     | `elab/src/types.rs`, `eval/types.rs`                                                           |
| Ports                  | `Eval/Inst/Public.lean` (`port`, `portValue`); `Eval/Inst.lean` (`keyed`, `iface`); `Eval/Basic.lean` (`PortDecl`, `portBefore`, `layoutOrder`)  | `elab/src/eval/inst/public.rs`, `design.rs`, `stmt.rs`                                         |
| Ends and connections   | `Eval/Target.lean`, `Eval/Inst/Bind.lean` (`bindTarget`, `bindings`), `Eval/Typed.lean`, `Eval/Family.lean`, `Eval/Call.lean`                    | `elab/src/eval/target.rs`, `inst/bind.rs`, `handle.rs`, `typed.rs`, `call.rs`                  |
| Lowering and layout    | `Layout.lean` (`order`, `foldPort`), `Flatten.lean` (`lowerInst`), `Vectors.lean`, `Schema.lean`                                                 | `elab/src/layout.rs` (`port_order`), `flatten.rs`, `vectors.rs`, `schema.rs`                   |
| Proof of the schema    | `Proof/Schema.lean`: the order with the new key                                                                                                  | None                                                                                           |
| Reflection             | `Eval/Reflect.lean`: `@ports`, and `S010` for `@TypeOf`, `@typeInfo`, and `@field`                                                               | `elab/src/eval/ports.rs`, `eval/reflect.rs`                                                    |
| Generator              | None                                                                                                                                             | `srcgen`: channel items, channel ports, and connections, inside the rule `srcgen-size`         |
| Core IR and backend    | None                                                                                                                                             | None                                                                                           |

The review of the first draft estimates 6,000 to 9,000 changed lines with tests and proofs. The port families of slice 4 are the nearest feature, and their code commits took about 3,300 lines. Section 9 thus splits the work into seven pull requests of code, each at or below 1,500 changed lines.

### 9. The slices

Each pull request stays at or below 1,500 changed lines, outside test data, and passes `just ci`. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`). Each pull request of code holds both front ends for its part, because the rule `spec-texts` needs each new text in both. No slice plans a `Size-Exempt:` trailer.

01. **The spec.** Prose only. The front-end spec gets the departure of section 1 and the rows of section 6.1. It gets the item, the party ports, and the types of section 5.6. It gets the leaf names of section 7.3 and the port rows of section 7.5. It also gets the dump of section 11.1 and the vectors of section 11.2. The history gets the decision row F82, and the contracts spec gets the members in section 4.1. Done: `just ci` passes. No file below `lean/`, `crates/`, or `tests/` changes.
02. **Acceptance.** The owner sets this ADR to `accepted`, and no other line changes.
03. **Pull request 1: `Output[T]`.** The handle of an own output, with its rules in both front ends. Done: a function binds a `Bool` output of its caller through `Output[Bool]`, with equal core IR in both front ends.
04. **Pull request 2: the syntax.** The item, the party ports, the party parameters, the print, the dump, and `parse_print` with `Parse/Item.lean` and `Parse/Stmt.lean`. The `S001` row lands here. A channel port is `S004` until pull request 4. Done: each new form parses back in both front ends.
05. **The separator ADR (finding 5).** The owner accepts it before pull request 4, because the tests of pull requests 4 to 7 fix port names.
06. **Pull request 3: the types.** Channel types, parties, party maps, member types, the resolver, the pre-check, and the rows of `S002`, `S003`, `S010`, and `S019`. Done: `Decoupled[UInt[8]] == Decoupled[UInt[8]]` gives `(bool true)` in both front ends.
07. **Pull request 4: own channel ports.** The member declarations, the order key, `Layout`, `Flatten`, `Vectors`, `Schema`, `Proof/Schema.lean`, and member reads and bindings. The `S010` port rows, the `S017` rows, and the `S018` rows land here. Done: a module with two party ports gives equal core IR and equal vectors in both front ends.
08. **Pull request 5: child channel ports and connections.** `u.p` as an end, the `:=` of two ends, `@ports`, `@TypeOf`, and `@field` on an `Instance`. Done: `Buffer` and `TLBuffer` of section 2 give equal core IR and equal vectors in both front ends. The `.svnames` of `Buffer` has the nine rows of section 5 for its top and its ports.
09. **Pull request 6: ends in functions.** Party parameters, arrays of ends, and the call position of `S018`. Done: the arbiter of section 5 gives equal core IR in both front ends, and `svsim` passes on it.
10. **Pull request 7: the generator.** `srcgen` draws channel items, channel ports, and connections. Done: `diff-si` covers them, and `srcgen-size` passes.
11. **The first end-to-end target.** It has two checks.
    - The channel queue of section 10 and the queue of today give equal core IR in both front ends. The comparison applies a fixed map of four port names and the port order of section 5. The map takes `enq$data` to `enq$bits` and `enq_ready` to `enq$ready`, and the same for `deq`. A test of `tests/source/` pins both texts and the map for `Queue(UInt[8], 4, false, false)`, `Queue(UInt[8], 1, true, true)`, and `Queue(UInt[8], 2, false, false)`.
    - A pair of `tests/sec/` compares the channel queue with a queue in hand-written SystemVerilog with the same flat port names. It needs the two changes of `sec` in section 5. Done: `cargo xtask sec` gives `PASS`, and a mutant of the hand-written queue gives `FAIL`.
12. **The library.** `base` gets `Decoupled`, and `util` moves `Queue` and the two arbiters to channels and ends, in version 0.2.0. Done: the suite `lib` and `svsim` pass.
13. **The first TileLink bundle.** The package of #672 gets `TLA` to `TLE`, `TLLink`, and `TLBuffer`. Done: `TLBuffer` gives equal core IR and equal vectors in both front ends, and `svsim` passes on it.
14. **The book.** A new section of chapter 9 gives the channel, the parties, the ends, and `TLBuffer`. Chapter 8 gets `Output[T]`. `doc/book/A-verilog.md` gets a row: an `interface` with a `modport` is a `channel` and a party port. Done: `just ci` passes, with `book-examples`.

The split points follow the rows of the table of section 8. Pull request 4 holds the parts of the rows "Ports", "Lowering and layout", and "Proof of the schema" for own ports. Pull request 5 holds the rows "Ends and connections" and "Reflection". When a pull request exceeds the limit, the next row of its part moves to the next pull request.

### 10. The examples in full

The package `base` gets the channel next to `Valid`:

```text
// A ready/valid channel. A transfer happens in a cycle with `valid` and `ready` both true.
pub channel Decoupled(comptime T: Type) between producer, consumer {
    producer valid: Bool,
    producer bits: T,
    consumer ready: Bool,
}
```

The queue of `util`. Each rule of the queue stays, and so does each local:

```text
pub module Queue(comptime T: Type, comptime Depth: Nat, comptime Flow: Bool, comptime Pipe: Bool) {
    consumer enq: b::Decoupled[T];
    producer deq: b::Decoupled[T];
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
    let stored = b::Valid[T](b::select_or(slots, head, slots[0]), !empty);
    deq.valid := if (passes) { enq.valid } else { stored.valid };
    deq.bits := if (passes) { enq.bits } else { stored.data };
    enq.ready := ready;
    let C = b::index_width(Depth + 1);
    let size = resize(UInt[C], tail) -% resize(UInt[C], head);
    count := if (full || head > tail) { size +% Depth } else { size };
}
```

The TileLink payloads and the link, in a package of #672. `P` is the width of the source identifier, and the example fixes the other widths. The fields follow the public TileLink specification:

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
channel TLLink(comptime P: Nat) between client, manager {
    a: b::Decoupled[TLA[P]] with { producer = client },
    b: b::Decoupled[TLB[P]] with { producer = manager },
    c: b::Decoupled[TLC[P]] with { producer = client },
    d: b::Decoupled[TLD[P]] with { producer = manager },
    e: b::Decoupled[TLE[P]] with { producer = client },
}
module TLBuffer(comptime P: Nat) {
    manager up: TLLink[P];
    client down: TLLink[P];
    instance qa = u::Queue(TLA[P], 2, false, false);
    instance qb = u::Queue(TLB[P], 2, false, false);
    instance qc = u::Queue(TLC[P], 2, false, false);
    instance qd = u::Queue(TLD[P], 2, false, false);
    instance qe = u::Queue(TLE[P], 2, false, false);
    qa.enq := up.a;
    down.a := qa.deq;
    qb.enq := down.b;
    up.b := qb.deq;
    qc.enq := up.c;
    down.c := qc.deq;
    qd.enq := down.d;
    up.d := qd.deq;
    qe.enq := up.e;
    down.e := qe.deq;
}
```

At `up`, the module is the manager. The client produces on `a`, so the module is the consumer of `up.a`. The queue port `enq` is a consumer port, so the parent is the producer of `qa.enq`. The two ends have two parties, so `qa.enq := up.a;` connects them.

## Consequences

- A ready/valid channel is one port and one `:=`. A TileLink link is one port, and a pass-through is one `:=`.
- Each data member names the party that drives it. No word inside a channel is relative, and no rule turns a direction.
- `input` and `output` keep one meaning for data ports. A channel port names the party of the module.
- A struct stays plain data, and a channel is never data.
- The language keeps its 31 keywords. `channel` and `between` are the first contextual words of the parsers.
- The core IR, the core semantics, and the backend see plain ports.
- With `Output[T]`, a function can bind a plain own output of its caller. The book changes its rule for an output.
- The library changes its interfaces in version 0.2.0.

## Alternatives considered

- **Option A: a direction on a struct field.** The owner rejected it in #785.
- **Form (iii): `forward` and `backward`.** Its `backward` is `Flipped` in a non-data item, so the objection of the owner stays.
- **Form (i): one part in each direction.** Section 4 gives its full case. It is the main alternative.
- **Form (ii): a prelude type `Channel[F, B]`.** A nested channel has no type, so the pairs of `valid` and `ready` live in the names.
- **Form 0 and the other forms of family (c).** Each signal comes once for each party, or a type comes twice.
- **The port words `sink` and `source`.** A plain port has two words, and a channel port two more. The four words say one thing twice.
- **`channel` and `between` as keywords.** A keyword breaks each source that uses the name, and it changes the keyword test.
- **A new operator for a connection, for example `<>`.** It adds a token. The parties decide each member, so `:=` serves.
- **A read of a driven member when the resource permits it.** Then the type of an end does not decide its rules. A library function then passes with an own port and fails with a child port.
- **A register or a wire of a channel type.** A channel has no state of its own. A buffer is a module.

## Open

The owner chooses between three forms. Each column gives the recommendation of this ADR for that form.

| Point                       | Form (iv): named drivers (recommended)          | Form (iii): `input`/`output` and `backward` | Form (i): no nesting                                 |
| --------------------------- | ----------------------------------------------- | ------------------------------------------- | ---------------------------------------------------- |
| Family                      | (b)                                             | (a)                                         | (a), one level                                       |
| The objection of the owner  | Gone: no relative word                          | Stays: `backward` is `Flipped`              | Stays at one level, and in the port words of B and D |
| Steps to a leaf (section 3) | 2, 2, 3, 3, 3, each a look-up of a name         | 2, 2, 3, 3, 3, each a turn or no turn       | 2, 2, 2, 2, 2                                        |
| Contextual words            | `channel`, `between`                            | `channel`, `forward`, `backward`            | `channel`, `forward`, `backward`                     |
| Port form                   | The party before the name                       | `input` or `output`                         | `input` or `output`                                  |
| Function parameter          | The party before the name                       | `Sink[C]` or `Source[C]`                    | `Sink[C]` or `Source[C]`                             |
| TileLink widget             | 2 ports                                         | 2 ports                                     | 10 ports                                             |
| Size                        | Party names and party maps on top of form (iii) | The base                                    | No channel member                                    |

Each other point has one recommendation:

- **`Output[T]`.** Add it before the ends in functions, so an end holds only existing kinds of handles. The other choice keeps a special rule for a channel output.
- **An extern with a channel port.** Open it with the aggregate ports of an extern (F47), not in this ADR.
- **The separator.** Its own ADR before pull request 4, with `$` in the core and flat `_` names in SystemVerilog with a collision error.
- **A local channel.** A `wire` of a channel type is not in this ADR. Wait for a use that a direct `:=` of two children does not cover.
- **A written end type.** Form (iv) writes an end only as a party parameter. A list of ends, a result, and `@TypeOf` of an end need a type form. Wait for a use.
- **Claims that this ADR did not verify by a run.** The sizes of the pull requests. The effect on the proofs under `Source/Proof/Fuel/`. The room under the rule `srcgen-size`.

## Decisions that the owner must confirm

- The form: (iv) named drivers, (iii) a relative marker, or (i) no nesting.
- For form (iv): a channel names two parties with `between`, and each data member names its driver. A channel member maps one party with `with { inner = outer }`.
- A channel port names the party of the module before its name. `input` or `output` with a channel type is `S010`.
- `channel` and `between` are contextual words, and the keywords stay 31.
- `Output[T]` is a handle type of the prelude.
- The type of an end decides each rule. A driven member is a target only, also for an own port.
- `x := y;` connects two ends where the module plays two different parties.
- A channel port lowers in the evaluator to plain ports, with the order key `(name, sym, key, member)`.
- A `type` item with parameters waits. A default of a static parameter gets its own ADR. The separator gets its own ADR before pull request 4.
- The first end-to-end target is equal core IR of the two queues, and a `sec` pair against a hand-written SystemVerilog queue.
