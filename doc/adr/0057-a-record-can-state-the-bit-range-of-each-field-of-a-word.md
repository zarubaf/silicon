# 57. A record can state the bit range of each field of a word: `struct S: UInt[W] { f[hi:lo]: T }`

- Status: proposed
- Date: 2026-12-31

## Context

Issue #954 found a gap in the design of the `CSRFile` rewrite (#955). A record cannot state the bit position of a field. A CSR of the RISC-V specification is a word with named fields at fixed positions. The specification gives each field as a bit range in a table, from the high bit down.

The best form today is a layout record and `reinterpret` ([ADR 0042](0042-reinterpret-gives-the-bits-of-each-hardware-data-type.md)). `reinterpret(Bits, word)` gives the fields of a word, and `reinterpret(UInt[W], bits)` gives the word of the fields. `reinterpret` gives the first field the low bits (front-end spec, section 5.1, "Bits of a value"). This order is the opposite of `##` ([ADR 0049](0049-a-uint-takes-a-bit-range-and-a-bit-index.md)) and of the tables of the specification. Thus a layout record lists its fields from the bit 0 up, and only the order states each position.

### The places in `lib/`

`lib/rocket/csr.si` has eight layout records at `main` (`d1629031`): `MisaBits`, `MStatusBits`, `MIPBits`, `MCauseBits`, `MCountInhibitBits`, `DCSRBits`, `TData1Bits`, and `PMPConfigBits`. `lib/rocket/core.si` has `CoreTag`. Two comments carry `TODO(#954)`. The comment above the layouts of `csr.si`, at line 267:

```text
// The layouts of the CSRs, from the bit 0 up: `reinterpret` gives the first field the low bits. A
// field of the specification that this configuration does not implement keeps its name, and a
// field without a name gets the name of its lowest bit or its upstream name. The module checks the
// width of each layout. TODO(#954): a field cannot state its bit position, so only the order of
// the fields states it.
```

`MStatusBits` of RV32, at line 306, shortened:

```text
struct MStatusBits {
    wpri0: Bool,
    sie: Bool,
    wpri2: Bool,
    mie: Bool,
    ...
    mpp: isa::Privilege,
    ...
    wpri23: UInt[8],
    sd: Bool,
}
```

The module checks only the total width, at line 1189 and after:

```text
static_assert(data_bits(MStatusBits) == config::XLEN, "CSRFile: MStatusBits is one word");
```

The tag of a cache request in `core.si`, line 152:

```text
// TODO(#954): a field cannot state its bit position, so the fields go from the bit 0 up.
struct CoreTag {
    fp: Bool,
    waddr: isa::RegisterIndex,
}
```

### The cost of the workaround

- **The position is a hidden fact.** A reader must add the widths of each field before a field to find its position. `mpp` is at the bits 12 to 11 of `mstatus` because the ten bits before it have that width.
- **A field in the wrong place gives no message.** Two adjacent fields of one width can swap with no error. `static_assert(data_bits(D) == XLEN)` catches only a wrong total width. The module has seven such asserts, and one more for the bytes of `pmpcfg`.
- **The order is the reverse of the specification.** The tables of the privileged specification list the fields from the high bit down, and so do `##` and the SystemVerilog `struct packed`. The layout lists them from the bit 0 up.
- **Reserved bits need invented names.** `wpri0`, `wpri2`, `wpri23`, `zero15`, `zero26`, and `reserved` are fields that only fill bits. A literal must cover them, so each literal ends in `..MStatusBits()`.
- **Each access is a `reinterpret` round trip.** A read builds a record and packs it. A write unpacks the word and takes some fields. This part stays with this ADR, because the round trip is the meaning of a layout. Only the position becomes explicit.

### What exists today

Each fact comes from `main` at `d1629031`. LSF job 29904145 ran the probe with `silicon elab` and `silicon-check elab`, and both front ends gave the same bytes.

| Fact                   | Source                                                                                                                                                                                                          |
| ---------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| The bits of a value    | The leaves go in packing order, and the first leaf takes the low bits. Three rules use these bits: an enum payload, a memory word, and `reinterpret` (front-end spec, section 5.1).                             |
| `data_bits(D)`         | The sum of the widths of the leaves of `D`.                                                                                                                                                                     |
| `reinterpret`          | A pack converts a data type `D` to `UInt[data_bits(D)]`, and an unpack converts back. Each leaf takes its bits `o_i` to `o_i + w_i - 1` (section 5.6). `Eval/Pack.lean` has `packHw`, `packOf`, and `unpackOf`. |
| The proofs of the pack | `static_pack_data_agrees` and `static_unpack_data_agrees` in `Source/Proof/StaticOps.lean` prove that the static pack and unpack agree with their core IR.                                                      |
| The struct item        | `Item.struct` with a name, parameters, and a list of `StructField`, each a name and a type (`Source/Syntax.lean`).                                                                                              |
| The enum item          | `enum E: UInt[W] { V = 1, ... }` states its tag type after `:` and a tag for each variant. The first use of an enum checks the tags in pass 5, and a second variant with one tag is `S021` (section 5.6).       |
| A position on a field  | None. The probe `struct S: UInt[8] { a[3]: Bool }` gives `S001` "expected `{`" at the `:` in both front ends.                                                                                                   |
| A width of 0           | `UInt[0]` is `S012`. A bit range with `hi == lo - 1` is `S013` "Empty bit range" (ADR 0049, section 12).                                                                                                        |
| The emitted ports      | A port of a record type is one port for each leaf. No port is a packed word, so the layout of a record never shows in a port.                                                                                   |

### How other languages do it

| Language                | Form                                                         | Position                                    | Reserved bits                       | Check                            |
| ----------------------- | ------------------------------------------------------------ | ------------------------------------------- | ----------------------------------- | -------------------------------- |
| SystemVerilog           | `struct packed { logic sd; logic [7:0] wpri; ... }`          | By order, the first field high              | A named field                       | The total width at each use      |
| C bit-fields            | `unsigned mie : 1;`                                          | By order, the direction set by the compiler | Unnamed padding `unsigned : 3;`     | None. The layout is not portable |
| Rust `#[repr(C)]`       | A struct with the C layout                                   | Bytes only, no bit fields                   | Padding fields                      | None                             |
| Rust `bitbybit`         | `#[bitfield(u32)] struct S { #[bits(11..=12, rw)] mpp: u2 }` | Explicit, for each field                    | Bits that no field names            | The width of each field          |
| Rust `modular-bitfield` | `#[bitfield] struct S { a: B3, #[skip] _r: B5 }`             | By order, the first field low               | `#[skip]` fields                    | The total width                  |
| Zig                     | `packed struct(u32) { a: u3, _r: u5, ... }`                  | By order, the first field low               | A named padding field               | The total width against `u32`    |
| Chisel                  | A `Bundle` and `asUInt`, `asTypeOf`                          | By order, the first field high              | A named field                       | None                             |
| Bluespec, Clash         | `deriving (Bits)`, `deriving BitPack`                        | By order, the first field high              | A named field                       | None                             |
| SystemRDL, PeakRDL      | `reg { field {} mie[3:3]; field {} mpp[12:11]; } mstatus;`   | Explicit `[hi:lo]` for each field           | Bits that no field names, read as 0 | Overlap and the register width   |

Two families exist. The order family (SystemVerilog, Zig, Chisel, Bluespec, Clash, Silicon today) states each position through the order and the widths. The position family (SystemRDL, `bitbybit`) states each position next to the field and checks it. C bit-fields are the warning of the first family: the compiler picks the direction, and the same source gives two layouts. Each language of the first family picks one direction, and the two directions disagree.

The register descriptions of a CSR file come from the position family. Silicon takes the explicit `[hi:lo]` of SystemRDL and the word type in the header of Zig `packed struct(u32)`. It takes the check of the width of each field from `bitbybit`, and it adds a check of overlap and cover. It does not take the access properties and the reset of SystemRDL (section 8).

## Decision

### 1. The form: a word type and a bit range for each field

A struct item can state a word type after its name, as an enum states its tag type. Each field then states its bit range, with the bounds of a bit range of ADR 0049:

```text
struct MStatusBits: UInt[config::XLEN] {
    sd[31]: Bool,
    _[30:23],
    tsr[22]: Bool,
    tw[21]: Bool,
    tvm[20]: Bool,
    mxr[19]: Bool,
    sum[18]: Bool,
    mprv[17]: Bool,
    xs[16:15]: UInt[2],
    fs[14:13]: UInt[2],
    mpp[12:11]: isa::Privilege,
    vs[10:9]: UInt[2],
    spp[8]: Bool,
    mpie[7]: Bool,
    ube[6]: Bool,
    spie[5]: Bool,
    _[4],
    mie[3]: Bool,
    _[2],
    sie[1]: Bool,
    _[0],
}
```

Such a record is a **layout record**. The grammar:

```text
struct_item  = "struct", IDENT, [ params ], [ ":", type_expr ], "{", [ fields ], "}" ;
fields       = field, { ",", field }, [ "," ] ;
field        = IDENT, ":", type_expr                    (* a field of a plain record *)
             | IDENT, bit_range, ":", type_expr         (* a field of a layout record *)
             | "_", bit_range ;                         (* reserved bits of a layout record *)
bit_range    = "[", expr, [ ":", expr ], "]" ;          (* [hi:lo], or [i] for one bit *)
```

The rules of the form:

- **All or none.** A struct with a word type has a bit range on each field. A struct without a word type has none. A mix is `S001` at the first field that breaks the rule.
- **One bit.** `[i]` is `[i:i]`, as a bit index of ADR 0049 names one bit. A field of one bit is `Bool`, `UInt[1]`, or another type of one bit.
- **Reserved bits.** `_[hi:lo]` names bits with no field. A reserved range has no type and no leaf.
- **The order.** The fields come from the high bit down, as in the specification and in `##`. The first field or reserved range starts at the bit `W - 1`. Each next one starts at the bit right below the one before it. The last one ends at the bit 0. Thus each bit has exactly one field or reserved range, and a field out of order is `S021`. One order is one form: a layout has no second spelling with the same bits. The declaration order stays the order of the fields for a positional constructor, a printer, and `@typeInfo`.
- **SystemRDL readers.** In SystemRDL, `f[3]` declares a field of 3 bits, not the bit 3. Here `f[3]` is the bit 3, as a bit index of ADR 0049. A reader who writes `vs[2]: UInt[2]` for a field of 2 bits gets `S012`, because the range has 1 bit and the type has 2.
- **Parameters.** A generic struct can take a word type and bounds from its parameters: `struct Req(comptime N: Nat): UInt[N + 1] { valid[N]: Bool, id[N - 1:0]: UInt[N] }`.

### 2. Static semantics: the checks of a layout

The first use of a specialization of a layout record runs these checks in pass 5. The first use of an enum checks its tags in the same way. Each check is at the node that fails it.

1. **The word type.** It evaluates as a type expression, and it is `UInt[W]` (`S010`). `W` is 1 to 65536 by the width rule of today (`S012`).
2. **For each field in declaration order:**
   1. The bounds evaluate as static integers. A bound that names a resource is `S005`, and a hardware bound is `S011`, as for a bit range.
   2. The range is in order and inside the word, with the texts of ADR 0049 (`S013`). The order of the tests: "Reversed bit range" for `hi < lo - 1`, "Empty bit range" for `hi == lo - 1`, `hi < W`, and `0 <= lo`.
   3. The range starts at the bit right below the range before it, or at `W - 1` for the first range. Else it is `S021` at the range. The text names the bit where the range must start and the field before it. One check covers an overlap, a gap, and a field out of order. This is the rule of one tag for each variant of an enum.
   4. The type of a named field evaluates. It is hardware data (`S010`). Its `data_bits` equals `hi - lo + 1` (`S012`). A type with 0 bits thus fails here too.
3. **The end.** The last range ends at the bit 0. Else the bits below it have no field, and that is `S021` at the word type. With check 2.3, each bit of `[W - 1:0]` thus belongs to exactly one field or reserved range.

A forgotten field is thus an error, not a silent gap. A source that wants bits with no field writes `_[hi:lo]` for them.

### 3. Dynamic semantics: the record stays a record

A layout record is a struct. The layout changes only the bits of a value. Each other rule of a struct stays:

- **The leaves.** The named fields are the leaves, in declaration order, so the first leaf is the highest field. A reserved range has no leaf. A port, a wire, and a register of a layout record have one core node for each leaf, as today. Their names do not change.
- **The record forms.** A record literal, the update form `..b`, a field read, a part binding, `@field`, `T()`, and `==` see only the named fields. A record literal no longer needs `..MStatusBits()` to fill the reserved bits.
- **The bits of a value.** Today section 5.1 defines the bits of a value leaf by leaf. The leaf `l_i` takes the bits `o_i` to `o_i + w_i - 1`, where `o_i` is the sum of the widths of the leaves before it. This ADR makes the definition recursive over the parts of a type. A value of a layout type is one part of `W` bits in each container. The containers are a plain record, an array, a tuple, an enum payload, and a memory word. A plain container puts its parts in packing order, the first part in the low bits. Each part takes `data_bits` of its type. Inside a layout value, the field `f` with the range `[hi:lo]` takes the bits `lo` to `hi`, and each reserved bit is 0. Inside the field, the bits of the field value follow the same rule again. A type with no layout inside it gives the bits of today, so no value of today changes its bits.
- **`data_bits`.** It is `W` for a layout record, and the sum of `data_bits` of the parts for a plain container. Thus `data_bits` is no longer the sum of the widths of the leaves: a reserved range counts, and it has no leaf.
- **The changed definitions.** The spec text changes in three places. These are the item "Bits of a value" of section 5.1, `data_bits` in section 5.6, and the memory word of section 7.6. In Lean, `Meta.width` of the type metadata (`Source/Value.lean`) takes `W` for a layout. `Value.pack`, `Agg.packLeaves` with the node `Op.pack`, `packHw`, `unpackHw`, and `unpackOf` (`Source/Eval/Pack.lean`) take a reserved range as a constant part. `PackLeaf` and `packRow` of `Source/Proof/StaticOps.lean` follow.
- **The three users of the bits.** `reinterpret`, a memory word, and an enum payload read the bits of a value. Thus each of them takes the layout with no rule of its own. A memory word of a layout record holds `W` bits, also its reserved bits.
- **The round trip.** `reinterpret(D, reinterpret(UInt[W], d))` equals `d` for each `d`. `reinterpret(UInt[W], reinterpret(D, w))` equals `w` with each reserved bit at 0. The second rule is the meaning of reserved bits.

### 4. The lowering: what the core IR sees

A pack and an unpack lower to nodes that exist: `concat`, `extract`, and `const`.

- **A pack** gives one `concat` chain of the parts in declaration order, which is the order from the high bit down. Each field packs its own value. Each reserved range is `(const k 0)` with its width `k`. The pack needs no sort. A reserved range acts as a leaf with the constant value 0.
- **An unpack** gives one `extract` of the range of each field, then the unpack of the field type for that part. A reserved range gives no node.
- **A static value** packs and unpacks by the same rule in elaboration, so `static_pack_data_agrees` and `static_unpack_data_agrees` keep their statements.

The core IR, its checker, its semantics, and the backend do not change. The library slice gives each migrated record the positions of today, so each bit stays and the core IR keeps its logic.

### 5. Endianness and numbering

The bit 0 is the least significant bit, as in each bit range and bit index of ADR 0049 and in the core IR. A range `[hi:lo]` names the bits from `hi` down to `lo`. The language has no byte order, so a layout has none. A layout of a word in memory follows the bits of a value, also for a memory word of more than 8 bits.

### 6. Relation to `reinterpret`, enums, and plain records

- **`reinterpret`.** It stays the one conversion between a word and a layout record. The layout gives it the positions. No new conversion and no implicit conversion come with this ADR.
- **Enums with tags.** A field can have an enum type: `mpp[12:11]: isa::Privilege`. The field holds the bits of the enum, the tag below the payload, as ADR 0025 gives them. The enum states the codes, and the layout states the position. #969 changes the fields of the CSR registers to enums with the same rule.
- **Plain records.** A record without a word type keeps the packing of today: the first field takes the low bits. This ADR does not change the order of a plain record. A plain record serves as a group of signals, and a layout record serves as a view of a word. The style guide says when to take each.
- **Nested layouts.** A field of a layout record can be another layout record, of the width of its range. Its bits keep their positions inside the range.
- **A field of an array type.** A field can have an array type of the width of its range, for example `cfg[31:0]: [PMPConfigBits; 4]` for a `pmpcfg` word. The array is a plain container, so its element 0 takes the low bits of the range. The element `k` takes the bits `8k + 7` to `8k`. Each element is one part of 8 bits by the rule of a layout value.
- **A layout record and a plain record with the same fields.** They are two nominal types. `reinterpret` between them is `S010`, because two data types convert only through a bits type. A conversion through `UInt[W]` gives other positions, because the two types put their fields at other bits. Thus the two types convert only through a record literal that names each field: `L { a: p.a, b: p.b }`.

### 7. Error codes

No code is new, and no code goes away. The rule `arch-codes` sees no change. The new cases of section 6.2:

| Code   | Case                         | Message                                                                                                           |
| ------ | ---------------------------- | ----------------------------------------------------------------------------------------------------------------- |
| `S001` | Layout field without a range | the struct `{s}` has the word type `{t}`, so each field states its bits: write `{f}[hi:lo]: T` or `_[hi:lo]`      |
| `S001` | Range without a word type    | the field `{f}` states its bits, but the struct `{s}` has no word type; write `struct {s}: UInt[W]`               |
| `S010` | Layout word type             | the word type of `{s}` is `{t}`; a layout record has a word type `UInt[W]`                                        |
| `S012` | Layout field width           | the field `{f}` has `{n}` bits, and its range [{hi}:{lo}] has `{k}` bits; give the field a type of `{k}` bits     |
| `S013` | Layout range outside a word  | the range [{hi}:{lo}] of `{f}` is outside the word `UInt[{w}]`                                                    |
| `S021` | Layout range out of order    | the range of `{f}` starts at the bit {h}, not at the bit {e} below `{g}`; write the fields from the high bit down |
| `S021` | Layout bit of no field       | the bit {i} of `{s}` has no field; name it in a field, or write `_[{i}]` for a reserved bit                       |

"Reversed bit range" and "Empty bit range" of ADR 0049 apply to a layout range with their texts of today.

### 8. Out of scope

- **Read-only, WARL, WPRI, and write-1-to-clear fields.** These are rules of the logic of a CSR file, not of a type. The functions of `csr.si`, for example `mstatus_write`, keep them. A field has no access property in this ADR.
- **A reset in the layout.** The reset of a register is a part of its declaration (ADR 0047, ADR 0056), not of a type.
- **Views of one word that overlap, as a SystemVerilog `union packed`.** A bit has one field (`S021`). Two layout records of one width give two views through `reinterpret(B, reinterpret(UInt[W], a))`.
- **A layout of a generated record type of `@Struct`, and the bit ranges in `@typeInfo`.** A later ADR can add them with a use.
- **A register description language.** SystemRDL and PeakRDL also generate the address decode and the documentation. This ADR gives the language one fact of such a description, the positions.

### 9. Zero width and `N = 0`

A field has at least one bit, and a range is never empty, as in ADR 0049. Thus no width is ever silent. The generic struct `Req` of section 1 at `N = 0`:

- `id[N - 1:0]` is `[-1:0]`, which is `S013` "Empty bit range" at the bound `hi`.
- `UInt[N]` is `UInt[0]`, which is `S012` at the type.

The check of section 2 finds the range first, so the error names the empty range. A generic layout with a part that can vanish needs the ADR on `UInt[0]` that ADR 0049, section 12, names. That ADR then decides an empty range in a layout together with the empty range of a bit range. Until then, a layout of a parameter writes a separate struct for the case `N = 0` behind a `comptime if`.

### 10. The library

The library slice rewrites the nine layout records with their positions of today. Thus each pack and each unpack keeps its bits.

`CoreTag`, before:

```text
// TODO(#954): a field cannot state its bit position, so the fields go from the bit 0 up.
struct CoreTag {
    fp: Bool,
    waddr: isa::RegisterIndex,
}
```

After:

```text
struct CoreTag: UInt[config::CORE_TAG_BITS] {
    waddr[5:1]: isa::RegisterIndex,
    fp[0]: Bool,
}
```

The word type states the width, so the `static_assert` of `config::CORE_TAG_BITS == data_bits(CoreTag)` in `Rocket` (line 392) goes. A change of `CORE_TAG_BITS` is then an error at the struct. The error is `S021` for a bit of no field, or `S013` for a range outside the word.

`MStatusBits` becomes the form of section 1. Its four named reserved fields become `_` ranges. `mstatus_read` keeps its base `..MStatusBits()`, which now gives only the named fields their zero:

```text
let bits = MStatusBits { mie: s.mie, mpie: s.mpie, mpp, ..MStatusBits() };
```

The seven `static_assert(data_bits(...) == config::XLEN, ...)` lines of `CSRFile` go, because each word type states `config::XLEN`. `PMPConfigBits` gets the word type `UInt[8]`, and its assert stays, because it checks that four entries fill one word. The comment above the layouts loses the sentences on the order and the `TODO(#954)`. The SystemVerilog keeps its logic. No layout record is the type of a port or a register of `lib/`. Thus no leaf name and no line of a `sec` map changes.

### 11. The book and the style guide

- **The book.** Chapter 5, section "Structs", gets "A record with a layout" after "Record literals". Its example decodes a CSR word with a layout record and `reinterpret`, under `tests/source/book/ch05/`. The table of ADR 0042 on the order of the first field gets the row of a layout record. Appendix A gets the row of a SystemVerilog `struct packed`: a layout record with ranges from the high bit down.
- **The style guide.** Section "Bit ranges" gets the rule: "Give a view of a word of the specification a layout record. Write its ranges from the high bit down, as the specification does. Write reserved bits as `_[hi:lo]`." The style guide keeps plain records for groups of signals.

## Alternatives considered

- **(b) of the issue: a declaration order from the high bit down for each record.** It matches `##`, SystemVerilog, and Chisel. It changes the packing of each record of today, also each memory word and each enum payload, against ADR 0042 and ADR 0025. The positions also stay hidden in the order.
- **An order keyword, for example `struct S msb_first { ... }`.** No packing of today changes. The position of a field is still the sum of the widths before it. A swap of two fields of one width still gives no message.
- **(a) of the issue: `mie @ 3: Bool`.** It states the same facts. The form `mie[3]` uses the bounds of a bit range of ADR 0049 and the form of SystemRDL `mie[3:3]`, so a reader knows it. `@` names the builtins in Silicon.
- **A new item, for example `bitfield MStatus: UInt[32] { ... }`.** A new keyword for a struct with one more fact. The record forms, the part bindings, and `@field` would need a second case. The enum header `enum E: UInt[W]` already gives the form of a word type in an item.
- **Gaps with no name, as SystemRDL and `bitbybit`.** A forgotten field then becomes a silent gap that reads 0. `_[hi:lo]` states each gap.
- **A named reserved field, as today, Zig, and SystemVerilog.** A reserved field becomes a leaf with an invented name. Each literal must cover it, and a port of the type gets a port for it.
- **C bit-fields.** The compiler picks the direction and the padding, so one source gives two layouts. Silicon states each position.
- **(c) of the issue: no change, and a sentence in the book.** The position stays a hidden fact, and a swap stays silent. The nine records of `lib/rocket` and the seven asserts show the cost.

## Consequences

- A field of a word states its position next to its name, in the order of the specification. A wrong position, an overlap, a gap, and a field out of order are errors.
- Reserved bits need no invented names, and a literal of a layout record names only its real fields.
- The core IR, the backend, the name maps, and `cargo xtask sec` do not change. A layout changes only the bits of a value.
- The spec changes in five sections of the front-end spec. Section 5.1 gets the bits of a layout and `data_bits`. Section 5.6 gets the struct item, its checks, and `reinterpret`. Section 6.2 gets the cases of section 7, section 7.6 the memory word, and section 11.1 the dump. Section 1 gets a departure line, and the history gets a decision row.
- The Lean front end: `Item.struct` gets `word : Option TypeExpr`, and `StructField` gets a bit range and a reserved form (`Source/Syntax.lean`). `Parse`, `Print`, `Resolve`, and `Check` follow. The struct checks of pass 5, `data_bits`, and `Eval/Pack.lean` (`packHw`, `packOf`, `unpackOf`) take the layout. The proofs of `Source/Proof/ParsePrint/`, `Source/Proof/Fuel/`, and `Source/Proof/StaticOps.lean` follow. The proofs of the pack get a constant leaf for a reserved range.
- The Rust front end: `crates/parse` (`ast.rs`, `item.rs`, `lower.rs`, `dump.rs`, and `api.txt`), `crates/resolve`, `crates/typeck`, and `crates/elab` (the struct checks and the pack). The code of `elab` stays in the subset of section 4.5.
- `srcgen`: the generator gives some records a layout and converts them with `reinterpret`, so `diff-si` meets the feature. At `d1629031`, the rule `srcgen-size` counts 24,912 non-test lines in `srcgen` and 34,817 in `elab`: 71.6%, below its ceiling of 83%.
- The book and the style guide change as section 11 says.

**Risks.**

- **The proofs of the pack.** `static_pack_data_agrees` and `static_unpack_data_agrees` hold for a chain of leaves in packing order. A layout keeps its declaration order and adds constant parts, with no sort. The proof still needs the recursive definition of the bits, and it is the largest part of the Lean slice.
- **Two directions of the leaf order.** In a plain record the first leaf is low, and in a layout record it is high. Each place that takes the leaf order as the bit order must read the layout. Examples are the pack in `elab` and the memory lowering. The tests of slice 4 use a layout whose declaration order is not its bit order. They check `reinterpret`, a memory word, and an enum payload.

**Left out on purpose.** Section 8 lists the cases.

## The slices

Each slice stays at or below 1,500 changed lines outside test data. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit.

| Slice | Content                                                                                                                                                                            | Done criteria and tests                                                                                                                                                                                                       | Estimate           |
| ----- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------ |
| 1     | The spec, prose only (section "Consequences"). The rows of section 6.2 come with the code.                                                                                         | `just ci` passes with `doc-sentence-lines`. No file below `lean/`, `crates/`, or `tests/` changes.                                                                                                                            | 150 to 250 lines   |
| 2     | Acceptance by the owner, done on 2026-12-31 in pull request #995                                                                                                                   | Only the status line of this ADR changes.                                                                                                                                                                                     | 1 line             |
| 3a    | `feat(lean)`: syntax, parser, printer, the checks of section 2, and the proofs of `parse_print` and of the fuel. `test(lean)`: the dump pins and a case for each row of section 7. | `lake build` passes with no `sorry`. Each row of section 7 has a pin in `tests/source/check/`.                                                                                                                                | 500 to 900 lines   |
| 3b    | `feat(lean)`: the bits of a value, `data_bits`, the pack and the unpack, and `StaticOps`. `test(lean)`: the cases of the round trip.                                               | `lake build` passes with no `sorry`. `static_pack_data_agrees` and `static_unpack_data_agrees` keep their statements.                                                                                                         | 300 to 700 lines   |
| 4     | `feat(parse)`, `feat(elab)`, and `test(parse)`: the Rust front end. `feat(srcgen)`. `test`: the source suites.                                                                     | `just ci` passes. Both front ends give equal core text and vectors for a layout whose declaration order is not its bit order. The tests cover `reinterpret`, a memory word, and an enum payload. `diff-si` meets the feature. | 600 to 1,100 lines |
| 5     | The book and the style guide (section 11)                                                                                                                                          | `just ci` passes with `book-examples`.                                                                                                                                                                                        | 100 to 200 lines   |
| 6     | `refactor(lib)`: the nine layout records of section 10                                                                                                                             | `just ci` passes. The pairs `csr_records`, `csr_records_pdr`, `rocket_records`, and `rocket_records_pdr` keep their results, and their mutants fail. No `TODO(#954)` stays in `lib/`. No map line changes.                    | 150 to 300 lines   |

## Open

- **The size of slice 3b.** No draft exists. The fixed order from the high bit down removes the sort from the pack and from its proof. Thus the estimate drops from 500 to 1,000 lines to 300 to 700 lines. The recursive definition of the bits stays the largest unknown.
- **`@typeInfo` of a layout record.** It shows the named fields with no range. A generator that needs the ranges waits for a later ADR.
- **The SystemVerilog of the migrated modules.** This ADR expects the same logic, because each range equals the position of today. It did not build the migrated modules.

## Decided questions

The owner decided each question on 2026-12-31, and each decision takes the recommendation of the draft. The review of the draft added the fixed order from the high bit down.

- **Bits with no field.**

  ```text
  (a) explicit: struct S: UInt[8] { a[7:4]: UInt[4], _[3:1], b[0]: Bool }
  (b) implicit: struct S: UInt[8] { a[7:4]: UInt[4], b[0]: Bool }     // the bits 3 to 1 read 0
  ```

  Decided by the owner on 2026-12-31: (a), with a check that each bit has one field or reserved range.

- **The form of a position.** The options were (a) `mie[3]: Bool`; (b) `mie @ 3: Bool`; (c) `[3] mie: Bool`.

  Decided by the owner on 2026-12-31: (a), the bounds of ADR 0049.

### The order of ADRs 0055, 0056, and 0057

The three ADRs come in one pull request, and they are independent decisions. The owner decided this order of the implementation on 2026-12-31:

1. **ADR 0055 first.** It is the smallest, and it changes no semantics of a value. ADR 0056 needs it for an array of records of a static length, for example `reg_pmp` of `CSRFile`.
2. **ADR 0056 second.** It gives `lib/rocket` the most. `CSRFile` loses one register and four types. One of them is the pair type `CSRs`, which 59 lines of `csr.si` name today.
3. **ADR 0057 last, or next to ADR 0056.** It touches no other ADR. Its proofs of the pack are the largest risk of the three.

## Decisions that the owner confirmed

- A struct item can state a word type `UInt[W]` after its name. Each field then states its bit range `f[hi:lo]: T` or `f[i]: T`, and reserved bits are `_[hi:lo]`. Reason: the bounds of ADR 0049, the header of an enum, and the ranges of the tables of the specification.
- The fields of a layout come from the high bit down and cover each bit of the word once. A field out of order, an overlap, and a bit with no field are `S021`. Reason: no silent gap, no silent swap, and one form for each layout.
- A layout record stays a struct: its leaves are its named fields, and only the bits of a value take the layout. Reason: the record forms, the leaf names, and the `sec` maps do not change.
- A plain record keeps its packing: the first field takes the low bits. Reason: ADR 0042 and ADR 0025.
- Access properties, a reset in the type, and views that overlap are out of scope.
- A field has at least one bit, and an empty range stays `S013`, as in ADR 0049. Reason: no silent width, until the ADR on `UInt[0]`.
- No error code is new. Seven cases are new.
- The slices are the spec, the acceptance, Lean in two parts, Rust with `srcgen`, the book and the style guide, and the library.
