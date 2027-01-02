# Hardware style

This guide gives the rules for the Silicon source of a library module or a design. The principles of [`AGENTS.md`](../../AGENTS.md) are the source: separation of concerns, DRY, and KISS. The examples come from `IBuf` in [`lib/rocket/ibuf.si`](../../lib/rocket/ibuf.si), a port of the `IBuf` of Rocket Chip. The flat form of that port is in [`tests/sec/designs/ibuf_flat.si`](../../tests/sec/designs/ibuf_flat.si).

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

## Bundles in two directions

A bundle can have fields in both directions, as `HellaCacheIO` of Rocket Chip has. The language has no type for such a bundle yet (#785). Give the bundle two records, one for each direction. Name each record for the direction of its data. Give the port of the backward record the name of the bundle and `_back`. The ready of a channel is a field of the backward record.

```text
input requestor: [ToHellaCache; N];
output requestor_back: [FromHellaCache; N];
```

`ToHellaCache` holds the request channel `req: b::Valid[HellaCacheReq]`, and `FromHellaCache` holds `req_ready`.

## Equal clients

Give `N` equal clients one array port. Write the logic of one client in one `comptime for`, not a copy for each client. Make the number of clients a parameter of the module when the upstream module has it as a parameter.

A record can go from one side to the other side with some changed fields. Write the update form, with the record of the other side as its base:

```text
requestor_back[i] := FromHellaCache { req_ready: arbitration.ready[i], s2_nack, resp, ..cache_back };
```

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

A register can leave a part without a reset. Write `_` for that part of its reset value ([ADR 0056](../adr/0056-a-record-register-can-leave-a-part-without-a-reset.md)). Keep one register for each upstream register. `IBuf` keeps `buf_valid` and `buf`, because upstream has two registers. `CSRFile` keeps one register `state`, and each `_` is a part with no reset in the reference. This example shows two of its fields:

```text
reg_dpc: _,
reg_pmp: [comptime for i in 0..config::PMP_ENTRIES {
    PMPEntry { l: false, a: 0, x: _, w: _, r: _, addr: _ }
}],
```

Write the next value of a record register in one statement. A pipeline stage of Rocket takes the instruction of the stage before it, or it keeps its own. Write each event as an update form, with the result of the event before it as its base. The last event wins, as the later `when` block of Chisel does. This example shortens the record literal of `core.si` to two of its seven fields, as short entries:

```text
ex_reg := if (id_take) { ExReg { rvc, load_use, ..ex_caught } } else { ex_caught };
```

## Names

A port keeps the upstream names of its modules, bundles, fields, ports, and registers. Write each name in snake_case, without `io_`, `bits`, and vector indices. A reader can then find each name in the upstream source.

Rename only a name that the specialization made false. Give the upstream name in a comment at the declaration. A local that upstream does not name is free.

Before: `io_inst_0_bits_xcpt0`, `nBufValid`. After: `inst.data.xcpt0`, and `buf_valid` with the comment that names `nBufValid`. The upstream register counts the parcels, but this buffer keeps at most one, so the register is a flag.

An upstream name that is a keyword of Silicon gets the same new name in each module. `in` names too many different things for one name, so it gets the name of its role in each module:

| Upstream | Silicon | Example |
| -- | -- | -- |
| `fn` | `func` | The function code of `RocketALU` |
| `mem` | `cache` | The cache side of `HellaCacheArbiter` |
| `in` | The name of its role | `raw` for the instruction word of `RVCExpander`, as `IBuf` names it. `requests` for the inputs of the arbiter `LLWBArbiter` |

Give the upstream name in a comment at the declaration.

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

## One list for each priority chain

Write a rule of priority as one list of entries, each with its flag and its value, in the order of the priority. The function `b::first_valid` gives the value of the first entry with its flag set, and the OR of the flags. The list is then the one place of the order. Do not write the OR of the flags again.

```text
let mem_ldst_xcpt = b::first_valid([
    b::Valid[config::XWord](csr::DEBUG_TRIGGER_CAUSE, mem_debug_breakpoint),
    exception(isa::Exception::Breakpoint, mem_breakpoint),
]);
```

## A chain of conditions and a `match`

Write `else if` for conditions with a priority. Each condition is a flag of its own, and the first true condition selects its arm. [`else_if.si`](../../tests/source/book/ch02/else_if.si) of chapter 2 of the book gives the form:

```text
y := if (clear) { 0 } else if (take_b) { b } else { a };
```

Write a `match` when each condition compares one value with a constant. A `match` shows that the cases are disjoint and complete, and its coverage check finds a missing case. [`lib/rocket/core.si`](../../lib/rocket/core.si) selects the first operand of the ALU:

```text
let ex_op1 = match (ex_ctrl.sel_alu1) {
    decode::ALU1Sel::Rs1 => ex_rs[0],
    decode::ALU1Sel::Pc => ex_reg.pc,
    _ => 0,
};
```

Do not write an `else` arm that holds only an `if`. Write `else if`. The `else` of a `comptime if` stays a block (ADR 0053, decided question 1). When the code also needs the OR of the flags, write one list for `b::first_valid`, as the section before this one tells.

## One arm for the values with one result

Write the arms of a `match` that have the same expression as one arm with a list of patterns (ADR 0054). The list shows that the values share one result, and the circuit has one select for the arm. [`decode.si`](../../tests/source/book/ch07/decode.si) of chapter 7 of the book gives the form:

```text
unit := match (op) {
    0 | 1 | 2 | 3 => 0,
    4 | 5 => 1,
    6 | 7 => 2,
};
```

Write a long list on several lines, with each `|` at the start of a line. [`lib/rocket/hellacache.si`](../../lib/rocket/hellacache.si) lists the nine AMO commands:

```text
fn is_amo(cmd: MemoryCommand) -> Bool {
    return match (cmd) {
        MemoryCommand::XaSwap
            | MemoryCommand::XaAdd
            | MemoryCommand::XaXor
            | MemoryCommand::XaOr
            | MemoryCommand::XaAnd
            | MemoryCommand::XaMin
            | MemoryCommand::XaMax
            | MemoryCommand::XaMinu
            | MemoryCommand::XaMaxu => true,
        _ => false,
    };
}
```

A list holds no binder, so a variant with a binder keeps its own arm.

A `_` arm can hide cases that have no relation. When the variants fill the tag type, write a list of these variants, not `_`. A new variant then needs a wider tag type, because a `match` with no `_` needs variants that fill the tag type. The `match` then gives the error `S021`, because it does not cover the new variant. With `_`, the new variant gets the value of `_` with no error. When the tag type has a value with no variant, the `match` needs `_` for it, as the coverage rule of [chapter 7 of the book](../book/07-enums.md#the-coverage-rule) tells.

## A base for each class of the rows of a table

Give each class of the rows of a table a base record, with a comment. A row names only the columns in which it differs from the base of its class. Each column that the class shares then has one place. The bases of the decode of Rocket are in the order of the Chisel tables:

```text
DecodeRow(by_funct3(isa::OP_BRANCH, isa::F3_BNE), IntCtrlSigs { alu_fn: alu::ALUFn::Sne, ..BRANCH }),
```

## One constructor for each record

Build a record with one constructor. Do not write the fields of a `let mut` local one by one.

Write a record literal `P { f: e }` (ADR 0052) for a record of three or more fields, and for a record of two fields of one type. The names of the fields make a swap of two values visible. Give a value a local with the name of its field, and write the short entry `f` for `f: f`. The positional form `P(a, b)` stays valid. Use it for a record of one or two fields of different types, and for the rows of a table.

Before:

```text
let mut out = Instruction();
out.xcpt0 = if (held) { kept.xcpt } else { word.xcpt };
out.rvc = rvc;
out.raw = raw;
```

After:

```text
let data = Instruction { xcpt0, xcpt1, replay, rvc, inst: expand(raw), raw };
let valid = n_valid >= 1 && full_insn;
inst := b::Valid[Instruction](data, valid);
```

In `IBuf`, the port `inst` has the name of the field `inst`, so its entry has a value: `inst: expand(raw)`.

To change some fields of a register and keep the other fields, write the register as the base of the update form. Each field without an entry keeps its value:

```text
r := Counter { count: r.count +% 1, ..r };
```

## Functions for repeated logic

Put logic that two places use into a `fn`. Use a module only when a reader, a tool, or a proof needs the border. Chapter 4 of the book gives the rule.

Before: the expander is a child module, and the parent reads four flat outputs of it. After: `expand(raw)` gives an `ExpandedInstruction` record.

Do not write a function that one place of its own member calls and that only gives an expression a name. A local or a comment gives the name. A fact of another member, for example a bit of its register, is a function of that member, also for one caller: `csr::disable_icache_clock_gate(csr.custom_csrs)`.

## Bit ranges

Write a field with the bounds of the data sheet (ADR 0049):

- `x[hi:lo]` for the bits `hi` down to `lo`.
- `x[i]` for the bit `i`, as a `Bool`.
- `a ## b` for a concatenation. The first operand takes the high bits, as in the tables of the specification.
- A view of the word as an array only for equal parts of a word: `reinterpret([UInt[16]; 2], resp.data)` gives the two parcels.

Before: `remainder.b::bits(33, 32)`. After: `remainder[64:33]`.

Before: `reinterpret(UInt[6], (c.b::bits(2, 5), c.b::bit(12)))`. After: `c[12] ## c[6:2]`.

Give a view of a word of the specification a layout record ([ADR 0057](../adr/0057-a-record-can-state-the-bit-range-of-each-field-of-a-word.md)). Write its ranges from the high bit down, as the specification does. Write reserved bits as `_[hi:lo]`. Keep plain records for groups of signals.

```text
struct PMPConfigBits: UInt[8] {
    l[7]: Bool,
    _[6:5],
    a[4:3]: UInt[2],
    x[2]: Bool,
    w[1]: Bool,
    r[0]: Bool,
}
```

A reserved range reads 0 after a read-modify-write through the layout. A register that stores the whole word needs a named field for bits it must keep. Thus `MisaBits` of `CSRFile` names its bits 29 to 26 `zero26`, because `reg_misa` keeps them.

A layout register has one leaf for each field, so each field gets its own cells of a word. Judge a layout register by bit-level cells, not word cells.

## Constants and enums

Name a number that occurs two or more times. Name a number that a reader cannot derive. A bit position of the data sheet stays a literal. Use an `enum` for a set of states or codes.

Before: `(word.pc & UPPER_PARCEL) != 0`, with `const UPPER_PARCEL: UInt[32] = 2;`. After: `resp.pc[1]`.

Give each variant of a code its upstream value as its tag. The tag is then the one place of the encoding, and a table that produces the code names the variant. Select on a function with a `match` over the variants.

Write each variant in PascalCase. Write an abbreviation in a variant as one word, also when upstream writes it in capitals. The constant `M_XSC` of Rocket Chip is the variant `Xsc`, and `IMM_SB` is `Sb`:

```text
let ex_sc = match (ex_ctrl.mem_cmd) { hellacache::MemoryCommand::Xsc => true, _ => false };
```

A type name that is an upstream name stays as upstream writes it, for example `CSRFile`, `PMPChecker`, and `RocketALU`. A new type name writes an abbreviation of an upstream type name as upstream writes it there. Thus `CSRCommand` and `PMPAddressMatch` keep the capitals of `CSRFile` and `PMPChecker`. A new type name writes each other abbreviation as one word, as a variant does. No upstream type name has `misa`, so the layout of `misa` is `MisaBits`. A prefix of one letter stays a capital and starts a new word, as in `XWord` and `PAddr`. In [`lib/rocket/muldiv.si`](../../lib/rocket/muldiv.si), the function code `ALUFn` keeps the capitals of `RocketALU`, and `MulDivFn` keeps the upstream name `MulDiv`:

```text
fn mul_div_fn(func: alu::ALUFn) -> MulDivFn {
```

An encoding can give a bit of a code a meaning that the logic reads for each value, also for a value with no variant. A `match` gives one result to all values with no variant, so it cannot keep that logic. State the rule of each bit at the enum. Write a named function for each use of a bit, and name it for that use. The datapath then calls the name, and the bit position appears only in those functions. In [`lib/rocket/alu.si`](../../lib/rocket/alu.si), the bit 3 of `ALUFn` has three uses, so three functions read it. `inverts_in2` selects the operand of the adder and of the logic. `shift_arithmetic` selects SRA, and `cmp_eq` selects the compare for equality. A pair of `cargo xtask sec` cannot assume that an input holds only the declared codes (#934). Thus the rewrite keeps the result of each code.

Give a number its width with the receiver form of ADR 0050, `0x13.u(7)`. Do not write the plain call `u(0x13, 7)`. Where the use gives the type, write the plain number: `let size: Parcels = if (rvc) { 1 } else { 2 };`.

Do not name an import alias `u` or `s` in a file that uses the width call. An import alias is a name in the item scope of the file. It hides the prelude function after the dot, as an item does. Thus `import util as u;` makes each `0.u(2)` of the file `S003`: "`u` names a package, not a function". Write `import util as util;`.

## File and section structure of a package

A package is a file or a directory ([ADR 0051](../adr/0051-a-package-is-a-directory-and-each-file-is-a-namespace.md)). Write a library package as a directory: each `.si` file of it is a member with its own namespace. Give each ported module its own member. Put the records and the constants that two or more members use into a member of their own. [Chapter 10 of the book](../book/10-packages.md#how-to-lay-out-a-package) gives the rules for the names of the members. Write each member in this order:

1. A comment line that names the upstream file and its license.
2. The records of the interface, then the private records of the state.
3. The constants and the functions.
4. The module, with a comment that tells the algorithm, not the signals.

Mark only the interface with `pub`. A user names a `pub` item without its member, so give it a name that is clear alone, for example `decode_completed`. Do not name an import alias or an enum after a member. The head of a path then has two meanings, and the compiler rejects it (`S002`).

A comment tells why. It does not narrate a signal.

## The configuration of a package

Put the configuration of a package into one member, `config.si`. A value is configuration when another configuration of the design can change it. Examples are the register width XLEN, the width of a physical address, and the number of PMP entries. Give each value a comment that names its upstream parameter. Put into `config.si` also the types that follow from these values, for example `type PAddr = UInt[PADDR_BITS];`.

A width that the specification or the upstream design fixes is not configuration. Examples are the 32 bits of an instruction, the 5 bits of a register index, and the 2 bits of a privilege level. The 5 bits of the memory command of Rocket Chip are an example of the upstream design. Give such a width a name in the member of its concept. A width of this kind that two members need goes into the member `isa.si`. So does the encoding of the instruction set when two members need a part of it. Its major opcodes, its function codes, and the encoders of its base formats stay together there. The first rewrite that needs such a width makes that member.

A member reads `config::X`, and it never writes the number of a value again. Derive a width from a value with a function of `base`, for example `b::index_width(DCACHE_PORTS)`.

Before: `input io_addr: UInt[32];`. After: `input addr: config::PAddr;`.

A module rejects each value of the configuration that it cannot take with a `static_assert`, and the message names the option. A guard is true: it rejects no value that the module takes. A guard is necessary: no child rejects the value already. Change the value in scratch to show that the guard fails, and that the module takes each value that the guard lets pass:

```text
static_assert(config::DECODE_WIDTH == 1, "Rocket: one decode lane");
```

## A proof for each rewrite of a port

Each rewrite of a port has a proof pair of the old form against the new form, and a mutant of that pair. The library module has the interface of the design. The flat names of the old form never shape it. The map of the pair holds the translation of the names:

- A `port` line of the map pairs a flat port with the leaf of a record port.
- A `shared` line pairs a flat register, or a range of it, with the leaf of a record register.
- A side can name the package itself as its root: the package file, or the package directory with a last `/` (ADR 0051, section 3.11). Its top is then a module of the package, and no top forwards the ports again. The pair `proven_pkg` in `tests/sec/` shows it.

The pairs `ibuf_records` and `ibuf_records_mutant` in `tests/sec/` show the `port` and `shared` lines.

A rewrite that adds a parameter also adds a test at a value of the parameter that the reference does not have. The vectors of `arbiter_n3.si` test `HellaCacheArbiter(3)`.

## Known gaps of the language

These gaps make the source longer than necessary. Each issue removes one gap:

| Issue | Gap | Form until then |
| -- | -- | -- |
| #845 | A generic constructor does not infer its type argument | `b::Valid[Instruction](data, valid)` |
| #847 | No direct conversion of a `Bool` to a count | `let n_buf: Parcels = if (buf_valid) { 1 } else { 0 };` |
| #785 | No type for a bundle with fields in both directions | Two records, one for each direction |
| #924 | No projection of one field over an array of records | A `let mut` array and a `comptime for` |
| #925 | A record cannot include the fields of another record | The fields again in each record |
| #937 | No product of the full width | A `resize` of each operand to the width of the product before `*%` |

## What a reviewer rejects

- A group of ports or registers with a common prefix where a record fits.
- Two or more statements that differ only in a field name.
- A record that a `let mut` local builds field by field.
- A static argument that the type of an argument gives, for example the type in `b::select_or`.
- A number that occurs two or more times, or that a reader cannot derive, with no name.
- A value of the configuration that a member writes as a number, not as `config::X`.
- A name of a port that differs from the upstream name, with no comment that gives the upstream name.
- A library module that a proof forced into a shape. Put the translation into the pair.
- A chain of `else if` whose conditions compare one value with constants. Write a `match`.
- An `else` arm that holds only an `if`. Write `else if`.
- Two or more arms of a `match` with the same expression. Write one arm with a list of patterns.
- A comment that repeats the code.
