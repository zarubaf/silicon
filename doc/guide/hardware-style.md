# Hardware style

This guide gives the rules for the Silicon source of a library module or a design. The principles of [`AGENTS.md`](../../AGENTS.md) are the source: separation of concerns, DRY, and KISS. The examples come from `InstructionBuffer` in [`lib/rocket/lib.si`](../../lib/rocket/lib.si), a port of the `IBuf` of Rocket Chip. The flat form of that port is in [`tests/sec/designs/ibuf_flat.si`](../../tests/sec/designs/ibuf_flat.si).

Write the module that a good engineer writes from the design intent. Do not copy the netlist that a generator gives.

## Interface as records

Give each bundle of the design a `struct`. A port has the struct type. A ready/valid channel is a `b::Valid[T]` port and a separate `Bool` port for the ready, as in `lib/util`.

Before:

```text
input io_imem_valid: Bool;
input io_imem_bits_pc: UInt[32];
input io_imem_bits_xcpt_pf_inst: Bool;
output io_imem_ready: Bool;
```

After:

```text
input imem: b::Valid[FetchResponse];
output imem_ready: Bool;
```

The emitted port names are the paths of the leaves, with `$` between the steps: `imem$data$pc`.

## State as records

Keep the state of one concept in one register of a record type. Give the register the shape of the concept, not of a bus. The buffer keeps one parcel of 16 bits, so its record has a field of 16 bits.

Before:

```text
reg buf_pc: UInt[32] = _;
reg buf_data: UInt[32] = _;
reg buf_xcpt_pf_inst: Bool = _;
```

After:

```text
reg held: Bool = false;
reg kept: Parcel = _;
```

A register has one reset value for all its fields. A flag with a reset and data without a reset are thus two registers.

## One statement for each concept

Select, compare, and bind a whole record in one statement. The hardware `if` takes two records.

Before:

```text
io_inst_0_bits_xcpt0_pf_inst := if (buffered) { buf_xcpt_pf_inst } else { io_imem_bits_xcpt_pf_inst };
io_inst_0_bits_xcpt0_gf_inst := if (buffered) { buf_xcpt_gf_inst } else { io_imem_bits_xcpt_gf_inst };
io_inst_0_bits_xcpt0_ae_inst := if (buffered) { buf_xcpt_ae_inst } else { io_imem_bits_xcpt_ae_inst };
```

After:

```text
out.xcpt0 = if (held) { kept.xcpt } else { word.xcpt };
```

A `:=` binds a whole output. To set the fields of an output one by one, build the value in a `let mut` local with `=`. Then bind the output one time.

## Functions for repeated logic

Put logic that two places use into a `fn`. Use a module only when a reader, a tool, or a proof needs the border. Chapter 4 of the book gives the rule.

Before: the expander is a child module, and the parent reads four flat outputs of it. After: `expand(raw)` gives an `Expanded` record.

## Names from the design intent

Name a port, a register, and a local for its meaning in the design. Do not keep a name only because a generated netlist has it. Keep the upstream name of a module in its section comment.

Before: `nBufValid`, `buf_*`, `io_inst_0_bits_*`. After: `held`, `kept`, `inst`.

## Bit ranges

The language has no range syntax `x[7:0]`. Use these forms, from the best to the worst:

1. A view of the word as an array: `reinterpret([UInt[16]; 2], word)[1]` gives the upper half.
2. A receiver call that infers the width: `x.b::bits(LO, N)` and `x.b::bit(I)`.
3. A local helper with the bounds of SystemVerilog, if the text copies a table of ranges.

Before: `b::bits(66, 33, 32, remainder)`. After: `remainder.b::bits(33, 32)`.

Do not write the width of the operand. The type of the operand gives it.

## Constants and enums

Give each number with a meaning a name. Use an `enum` for a set of states or codes. A count or an index can stay a literal.

Before: `buf_pc := io_imem_bits_pc | 2;`. After: `word.pc | UPPER_PARCEL`, with `const UPPER_PARCEL: UInt[32] = 2;` and a comment.

## File and section structure of a package

A package is one file today. Give each module a section, in this order:

1. A comment line that names the upstream file and its license.
2. The records of the interface, then the private records of the state.
3. The constants and the functions.
4. The module, with a comment that tells the algorithm, not the signals.

A comment tells why. It does not narrate a signal.

## A port that stays provable against a flat reference

The library module has the interface of the design intent. The flat names of a reference never shape it. The proof pair holds the translation:

- A `port` line of the map of the pair pairs a flat port with the leaf of a record port.
- A `shared` line pairs a flat register, or a range of it, with the leaf of a record register.
- A top cannot be a module of a package (issue #801). The pair thus has a top that only forwards each port.

The pair `ibuf_records` in `tests/sec/` shows each form.

## What a reviewer rejects

- A group of ports or registers with a common prefix where a record fits.
- Two or more statements that differ only in a field name.
- A static argument that the type of an argument gives, for example the width in `b::bits`.
- A number with a meaning and no name.
- A name or a shape that comes from a reference netlist and not from the design.
- A library module that a proof forced into a shape. Put the translation into the pair.
- A comment that repeats the code.
