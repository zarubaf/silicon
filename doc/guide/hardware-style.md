# Hardware style

This guide gives the rules for the Silicon source of a library module or a design. The principles of [`AGENTS.md`](../../AGENTS.md) are the source: separation of concerns, DRY, and KISS. The examples come from `IBuf` in [`lib/rocket/lib.si`](../../lib/rocket/lib.si), a port of the `IBuf` of Rocket Chip. The flat form of that port is in [`tests/sec/designs/ibuf_flat.si`](../../tests/sec/designs/ibuf_flat.si).

Write the module that a good engineer writes. Do not copy the netlist that a generator gives.

## Ported and new designs

A ported design follows the upstream structure: its modules, its bundles, and the order of its logic. A reader can then put the port next to the upstream source. A new design follows the design intent.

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
input imem: b::Valid[FrontendResp];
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
reg buf_valid: Bool = false;
reg buf: Parcel = _;
```

A register has one reset value for all its fields. A flag with a reset and data without a reset are thus two registers.

## Names

A port keeps the upstream names of its modules, bundles, fields, ports, and registers. Write each name in snake_case, without `io_`, `bits`, and vector indices. A reader can then find each name in the upstream source.

Rename only a name that the specialization made false. Give the upstream name in a comment at the declaration. A local that upstream does not name is free.

Before: `io_inst_0_bits_xcpt0`, `nBufValid`. After: `inst.data.xcpt0`, and `buf_valid` with the comment that names `nBufValid`. The upstream register counts the parcels, but this buffer keeps at most one, so the register is a flag.

## The order of the body

Write the body of a module in this order:

1. The ports.
2. The state.
3. The combinational logic.
4. The outputs.

The next value of each register closes the logic, before the outputs.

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
let xcpt0 = if (buf_valid) { buf.xcpt } else { resp.xcpt };
```

## One constructor for each record

Build a record with one constructor. Give each argument a local with the name of its field. Do not write the fields of a `let mut` local one by one.

Before:

```text
let mut out = Instruction();
out.xcpt0 = if (held) { kept.xcpt } else { word.xcpt };
out.rvc = rvc;
out.raw = raw;
```

After:

```text
let data = Instruction(xcpt0, xcpt1, replay, rvc, expand(raw), raw);
let valid = n_valid >= 1 && full_insn;
inst := b::Valid[Instruction](data, valid);
```

When a port has the name of a field, a short call can stand for the local. In `IBuf`, the port `inst` has the name of the field `inst`, so the argument is `expand(raw)`.

## Functions for repeated logic

Put logic that two places use into a `fn`. Use a module only when a reader, a tool, or a proof needs the border. Chapter 4 of the book gives the rule.

Before: the expander is a child module, and the parent reads four flat outputs of it. After: `expand(raw)` gives an `ExpandedInstruction` record.

## Bit ranges

The language has no range syntax `x[7:0]`. ADR 0049 replaces this section. Until then, use these forms:

- `x.b::bits(LO, N)` for the `N` bits from the bit `LO`.
- `x.b::bit(I)` for the bit `I`.
- A view of the word as an array only for equal parts of a word: `reinterpret([UInt[16]; 2], resp.data)` gives the two parcels.

Before: `b::bits(66, 33, 32, remainder)`. After: `remainder.b::bits(33, 32)`.

Do not write the width of the operand. The type of the operand gives it.

## Constants and enums

Name a number that occurs two or more times. Name a number that a reader cannot derive. A bit position of the data sheet stays a literal. Use an `enum` for a set of states or codes.

Before: `(word.pc & UPPER_PARCEL) != 0`, with `const UPPER_PARCEL: UInt[32] = 2;`. After: `resp.pc.b::bit(1)`.

Give a number its width with the receiver form of ADR 0050, `0x13.u(7)`, when it lands. Do not write the plain call `u(0x13, 7)`.

## File and section structure of a package

A package is one file today. That file grows only until packages with more than one file land (issue #840). Give each module a section, in this order:

1. A comment line that names the upstream file and its license.
2. The records of the interface, then the private records of the state.
3. The constants and the functions.
4. The module, with a comment that tells the algorithm, not the signals.

A comment tells why. It does not narrate a signal.

## A proof for each rewrite of a port

Each rewrite of a port has a proof pair of the old form against the new form, and a mutant of that pair. The library module has the interface of the design. The flat names of the old form never shape it. The map of the pair holds the translation of the names:

- A `port` line of the map pairs a flat port with the leaf of a record port.
- A `shared` line pairs a flat register, or a range of it, with the leaf of a record register.
- A top cannot be a module of a package (issue #801). The pair thus has a top that only forwards each port.

The pairs `ibuf_records` and `ibuf_records_mutant` in `tests/sec/` show each form.

## Known gaps of the language

These gaps make the source longer than necessary. Each issue removes one gap:

| Issue | Gap | Form until then |
| -- | -- | -- |
| #835 | No bit range `x[7:0]` and no bit index `x[i]` | `x.b::bits(LO, N)`, `x.b::bit(I)` |
| #836 | A value with a width needs its type in full, until `0x13.u(7)` of ADR 0050 | A typed literal in one arm only: `if (c) { Parcels(1) } else { 0 }` |
| #841 | A constructor takes no field names, and a port drive cannot set one field | Locals with the names of the fields, in the order of the fields |
| #845 | A generic constructor does not infer its type argument | `b::Valid[Instruction](data, valid)` |
| #846 | No `else if` | An `if` in the `else` arm, or a local for each step |
| #847 | No direct conversion of a `Bool` to a count | `if (buf_valid) { Parcels(1) } else { 0 }` |
| #840 | A package is one file | One section for each module |

## What a reviewer rejects

- A group of ports or registers with a common prefix where a record fits.
- Two or more statements that differ only in a field name.
- A record that a `let mut` local builds field by field.
- A static argument that the type of an argument gives, for example the width in `b::bits`.
- A number that occurs two or more times, or that a reader cannot derive, with no name.
- A name of a port that differs from the upstream name, with no comment that gives the upstream name.
- A library module that a proof forced into a shape. Put the translation into the pair.
- A comment that repeats the code.
