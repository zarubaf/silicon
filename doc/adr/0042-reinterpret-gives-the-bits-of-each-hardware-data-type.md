# 42. `reinterpret` gives the bits of each hardware data type, and the bit operations are library functions

- Status: accepted, partly superseded by ADR 0049
- Date: 2026-12-23

## Context

The package `base` of pull request 716 is the first library of the language. Its writer recorded that the language has no bit select, no slice, no concatenation, and no conversion between `Bool` and `UInt[1]` (#718). A review then found idioms for most of these operations. Thus the question of this ADR is smaller: which operation has no form today, and which forms are too costly as idioms or library functions? By the rule of #678, a language change needs evidence from the port.

### What exists today

The core IR has the operations already. The front end does not give them to the source as functions.

| Layer                     | Operation                                                         | Where                                                                      |
| ------------------------- | ----------------------------------------------------------------- | -------------------------------------------------------------------------- |
| Core IR spec              | `concat` (`a` gives the high bits), `extract x LO N`, `replicate` | `doc/design/2026-10-08-core-ir.md`, lines 184 to 189 and 334 to 336        |
| Lean core syntax and type | `Expr.extract`, `Expr.replicate`, `BinOp.concat`                  | `lean/Silicon/Core/Syntax.lean:31` and `:47`, `Typed.lean:30` to `:37`     |
| Lean core semantics       | `evalConcat`, `evalExtract`, `evalReplicate`                      | `lean/Silicon/Core/Semantics/Expression.lean:32` to `:39`, `Value.lean:71` |
| Lean lowering to `comb`   | `comb.concat`, `comb.extract`, `comb.replicate`                   | `lean/Silicon/Core/Lower.lean:84` to `:136`                                |
| Rust interpreter          | `Bits::concat`, `Bits::extract`, `Bits::replicate`                | `crates/core-ir/src/value.rs:222` to `:239`                                |
| Rust lowering to CIRCT    | `comb.concat`, `comb.extract`, `comb.replicate`                   | `crates/backend-circt/src/lower.rs:463`, `:494`, `:502`                    |

The front end already makes these nodes. `resize` lowers to `extract` and `concat` (front-end spec, section 7.4). A memory word packs its leaves with a `concat` chain and unpacks them with `extract` (section 7.6). `reinterpret` packs and unpacks an enum the same way (decision row F26, [ADR 0025](0025-enum-payload-packs-its-leaves.md)).

Section 3 of [the v0.1 spec](../reference/SILICON_SPEC.md) makes a slice, a concatenation, and the conversion between `Bool` and `UInt[1]` library functions. It derives them from `resize`, `reinterpret`, shifts, comparisons, and multiplexers.

### The idioms and their output

LSF jobs ran each form below in both front ends on `main` at `ae86c3f1`. Both front ends gave the same core IR. The last column is the SystemVerilog of `firtool` 1.160:

| Operation                            | Form of today                                                           | Emitted SystemVerilog                   |
| ------------------------------------ | ----------------------------------------------------------------------- | --------------------------------------- |
| Field 11 to 7 of `insn`              | `resize(UInt[5], insn >> 7)`                                            | `insn[11:7]`                            |
| Bit 3 as a `Bool`                    | `((x >> 3) & 1) == 1`                                                   | `x[3]`                                  |
| Bit `i` as a `Bool`, `i` is hardware | `((x >> i) & 1) == 1`                                                   | `_GEN_0 = x >> _GEN;`, then `_GEN_0[0]` |
| `{x, insn[3:0]}`                     | `(resize(UInt[12], x) << 4) \| resize(UInt[12], resize(UInt[4], insn))` | `{x, 4'h0} \| {8'h0, insn[3:0]}`        |
| `Bool` to `UInt[1]`                  | `if (b) { UInt[1](1) } else { UInt[1](0) }`                             | `b`                                     |
| The OR and the AND of all bits       | `x != 0`, `x == 255`                                                    | `\|x`, `&x`                             |
| One-hot of an index                  | `UInt[8](1) << i`                                                       | `8'h1 << _GEN`                          |

`firtool` folds a shift by a constant into a slice, so the output of a slice and of a bit select has no shifter. A concatenation keeps an OR of zero-filled parts. A synthesis tool removes it, but the output is harder to read.

These operations have no form today. Each is `S010` in both front ends:

- `reinterpret` and `resize` from or to `Bool`;
- `reinterpret` of a struct, a tuple, or an array, also `[Bool; N]`.

Thus no function gives the bits of an aggregate. A generic one-hot multiplexer cannot be an AND-OR structure (#719, row 6), and a struct cannot give a view of an instruction word. This is the one gap.

### The idioms as library functions

The same job wrote the idioms as generic functions, with each width as a static parameter. Both front ends accept them and give the same core IR:

```text
fn bits(comptime W: Nat, comptime LO: Nat, comptime N: Nat, x: UInt[W]) -> UInt[N] {
    static_assert(LO + N <= W, "bits: the field is outside the value");
    return resize(UInt[N], x >> LO);
}
fn bit(comptime W: Nat, comptime I: Nat, x: UInt[W]) -> Bool {
    static_assert(I < W, "bit: the index is outside the value");
    return ((x >> I) & 1) == 1;
}
fn cat(comptime A: Nat, comptime B: Nat, a: UInt[A], b: UInt[B]) -> UInt[A + B] {
    return (resize(UInt[A + B], a) << B) | resize(UInt[A + B], b);
}
```

The evidence, against a builtin that reads the widths from its arguments:

- **Call site.** `bits(32, 7, 5, insn)` against `bits(insn, 7, 5)`: one more number. The language has no inference of static arguments (#719, row 3), so the width of `insn` is in each call.
- **Wrong width.** `bits(16, 7, 5, insn)` with a 32-bit `insn` is `S010` "expected UInt[16], but the value is UInt[32]" at the call. The extra number thus cannot hide a mistake.
- **Field out of range.** `bits(32, 30, 5, insn)` is `S014` with the message of the library. The position is the line of the `static_assert`, not the call (#719, row 10).
- **Output.** `bits` and `bit` give the same SystemVerilog as the idiom: `insn[11:7]` and `insn[31]`.
- **`cat`.** A chain of four parts needs the sum of the earlier widths in each call: `cat(12, 1, cat(8, 4, cat(2, 6, cat(1, 1, p, q), r), s), z)`. A wrong sum is `S010`, but the call is hard to read. The output keeps the OR of zero-filled parts.

## Decision

### The language change: the bits of each hardware data type

`reinterpret` converts a hardware data type `T` to and from exactly `UInt[data_bits(T)]`. `UInt` and `SInt` of one width still convert to each other, as now. This is decision row F26 with "enum" replaced by "hardware data type". It is the only language change. It adds no keyword, no syntax, and no prelude name.

The **bits of a value** of a hardware data type `T` are a bit vector of `data_bits(T)` bits. The leaves of the value go in packing order, and the first leaf takes the low bits. A memory word (front-end spec, section 7.6) and an enum payload (ADR 0025) already pack this way. The emitted port of an enum shows the order: a small payload is in the low bits (book, chapter 7). ADR 0025 made the enum payload a second use of the packing of a memory word. The bits of a value are a third use of the same packing, not a new order. Thus these parts take the low bits:

- element 0 of an array, also of `[Bool; N]`;
- element 0 of a tuple;
- the first field of a struct;
- the tag of an enum, as `reinterpret` gives it now.

Thus `Bool` to `UInt[1]`, `UInt[N]` to `[Bool; N]`, and a struct to `UInt[data_bits(S)]` are this function, in both directions. A conversion between two aggregates is not. A struct goes to a tuple in two explicit steps, through `UInt[N]`. The reasons for this narrow rule:

- Each use in this ADR has a `UInt` side.
- A conversion between two structs relabels bits with no visible bit vector. A mistake in a field order then gives no error.
- A later ADR can widen the narrow rule with no break. A general rule cannot become narrow again without a break.

**Width.** The `UInt` side is a type, so the width rule applies to it: `UInt[n]` with `n` above 65536 is `S012` at the type, as now. A memory word has the same limit. Thus an aggregate of more than 65536 bits has no bits as one value. Its parts, for example each field, convert one at a time. The core limit of `concat` thus holds by the existing rule.

**Stages.** The rule holds at both stages with one meaning, as now. A static finite value gives a static finite result. A `Nat` or an `Int` has no width, so it is not hardware data.

**Lowering.** Between `UInt` and `SInt`, the function makes no node, as now. A pack makes the `concat` chain of a memory word over the leaves of `x`. An unpack makes `(extract b o_i w_i)` for each leaf of `T`. An operand that two or more leaf statements use binds to a temporary, as the operand of `reinterpret(E, b)` does now.

**Charges.** A pack and an unpack charge as for an enum. A static value charges the size of its result. Each core node charges 1 in the lowering. Slice 1 states where the check of the width comes among the charges. It follows the order of the enum: the type check, then the depth check of an unpack, then the charge.

### The error texts

Each case keeps the code `S010`. ADR 0022 makes a text of section 6.2 normative, so this ADR fixes each text. `{T}` is the target type, `{U}` the type of the value, `{n}` is `data_bits(T)`, and `{m}` is `data_bits(U)`. The rules apply in this order:

| Case                                                             | Text                                                                                                                         |
| ---------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------- |
| `T` and `U` are `UInt` or `SInt`, with different widths          | Unchanged: "`reinterpret` gives a type of the same width, so it does not convert {U} to {T}; change the width with `resize`" |
| `T` or `U` is not hardware data                                  | New: "`reinterpret` converts only hardware data, not {X}", with `{X}` the first of `T` and `U` that is not                   |
| `T` and `U` are hardware data, and neither is a `UInt` or `SInt` | New: "`reinterpret` converts {U} to {T} only through UInt[{m}]; convert the value to UInt[{m}] first"                        |
| `T` is not a `UInt` or `SInt`, and `U` is not `UInt[n]`          | Changed from the enum text: "`reinterpret` makes {T} only from UInt[{n}], not {U}"                                           |
| `U` is not a `UInt` or `SInt`, and `T` is not `UInt[m]`          | Changed from the enum text: "`reinterpret` gives the bits of {U} only as UInt[{m}], not {T}"                                 |

- The rows "not hardware data" and "through `UInt`" come before the last two rows. A `Nat`, an `Int`, and a list thus get the text of their kind, not a false fix.
- In the third row, `m` can differ from `n`. The text then names the first step, and the second step reports its own width.
- No text advises `resize` for an aggregate, because `resize` takes only `UInt` and `SInt`.
- The two enum texts of today (`lean/Silicon/Source/Eval/Pack.lean:76` and `:96`) become the last two rows. For an enum, the words are the same.
- Two pinned texts change, in a commit that changes only tests. `s010_reinterpret_enum_static_int` gets "not hardware data" for `Int`. `s010_reinterpret_enum_from_bool` gets the text "through UInt[1]", because `Bool` is not a `UInt`.
- The three `S010` tests of an enum with `Bool` or `SInt` stay errors.
- Section 6.2 replaces the sentence "An enum has its own text" (near line 3195) by these rows.

### The bit operations: the intended library form

`bits`, `bit`, `bit_at`, `cat`, `replicate`, and `parity` are the intended functions of the package `base`, not builtins. The slice and the bit select give the best output already, and `firtool` folds the shift. A builtin does not beat that by evidence of output.

Their signatures depend on the inference of static arguments (#719, row 3). With inference, `bits(W, LO, N, x)` can lose `W`, and each call of the form below breaks. Thus the slice of these functions is blocked until an ADR on inference decides. That ADR comes next. These forms stay valid with either decision:

- the struct view `reinterpret(IType, insn)`;
- the flags `reinterpret([Bool; N], x)[i]`;
- the idiom `resize(UInt[N], x >> LO)`.

`cat` uses the new `reinterpret`. A tuple has its first element in the low bits, so `cat` packs the tuple `(b, a)`. The lowering then makes one `concat` node, as for an enum. The output thus becomes `{a, b}`, not an OR of parts. The intended source of `base`, with the widths of today:

```text
pub fn bits(comptime W: Nat, comptime LO: Nat, comptime N: Nat, x: UInt[W]) -> UInt[N] {
    static_assert(LO + N <= W, "bits: the field is outside the value");
    return resize(UInt[N], x >> LO);
}
pub fn bit(comptime W: Nat, comptime I: Nat, x: UInt[W]) -> Bool {
    static_assert(I < W, "bit: the index is outside the value");
    return reinterpret(Bool, bits(W, I, 1, x));
}
pub fn bit_at(comptime W: Nat, comptime IW: Nat, x: UInt[W], i: UInt[IW]) -> Bool {
    return reinterpret(Bool, resize(UInt[1], x >> i));
}
pub fn cat(comptime A: Nat, comptime B: Nat, a: UInt[A], b: UInt[B]) -> UInt[A + B] {
    return reinterpret(UInt[A + B], (b, a));
}
pub fn replicate(comptime W: Nat, comptime K: Nat, x: UInt[W]) -> UInt[W * K] {
    static_assert(K >= 1, "replicate needs K of at least 1");
    let mut parts = [UInt[W]; K]();
    comptime for i in 0..K {
        parts[i] = x;
    }
    return reinterpret(UInt[W * K], parts);
}
pub fn parity(comptime W: Nat, x: UInt[W]) -> Bool {
    let flags = reinterpret([Bool; W], x);
    let mut p = false;
    comptime for i in 0..W {
        p = p != flags[i];
    }
    return p;
}
```

The OR and the AND of all bits stay the idioms `x != 0` and `~x == 0`. `firtool` already emits `|x` and `&x` for them.

### Bounds and order

- **Bounds: `(LO, N)`.** The second number is the width, and the width is the result type `UInt[N]`. `bits(32, 7, 5, insn)` is the field `insn[11:7]`. The core IR has the same form, `extract x LO N`. An inclusive `(hi, lo)` and a half-open `(LO, HI)` both state the width only as a difference. The half-open form matches a loop `lo..hi`, but a reader must still compute `HI - LO` to know the type.
- **`cat` order: the first argument is most significant.** This is the order of the core `concat`, of SystemVerilog `{a, b}`, and of Chisel `Cat`.
- **Packing order stays: the first element is least significant.** A tuple thus puts its first element low, and `cat` puts its first argument high. The book shows the two rules in one table.

The order matches part of the prior art, and not the rest:

| Form                                                  | Element 0 or first field |
| ----------------------------------------------------- | ------------------------ |
| Silicon: array, tuple, struct, enum                   | Low                      |
| Chisel `Vec.asUInt`, SystemVerilog array `[N-1:0]`    | Low                      |
| Chisel `Bundle.asUInt`, SystemVerilog `struct packed` | High                     |

The emitted SystemVerilog has no packed struct, because each port is a list of leaves. Thus the output has no mismatch. A port of a Chisel `Bundle` or a SystemVerilog `struct packed` reverses its field order. Appendix A of the book gets this warning in the row of `struct packed`.

### Static and hardware positions

- The bounds of `bits` and the index of `bit` are `comptime` parameters, so they are static positions. A hardware value there is `S011`.
- A bit select by a hardware index is `bit_at`: a shift and a one-bit slice. `b::select` over `reinterpret([Bool; N], x)` gives a multiplexer tree instead.

## Consequences

### What the library gains

The one-hot helpers of `base` can take `UInt[N]`, and `onehot_select` becomes an AND-OR structure for each element type. These helpers need only `reinterpret`, so they do not wait for the decision on inference. Proposed source:

```text
pub fn index_to_onehot(comptime N: Nat, comptime W: Nat, index: UInt[W]) -> UInt[N] {
    static_assert(fits(N, W), "index_to_onehot needs N from 1 to 2^W");
    return UInt[N](1) << index;
}
pub fn onehot_to_index(comptime N: Nat, comptime W: Nat, onehot: UInt[N]) -> UInt[W] {
    static_assert(fits(N, W), "onehot_to_index needs N from 1 to 2^W");
    let flags = reinterpret([Bool; N], onehot);
    let mut result = UInt[W](0);
    comptime for i in 1..N {
        result = result | (if (flags[i]) { UInt[W](i) } else { UInt[W](0) });
    }
    return result;
}
// The OR of the bits of each element whose flag is set. A value that is not one-hot
// gives the OR of the selected elements.
pub fn onehot_select(comptime T: Type, comptime N: Nat, items: [T; N], onehot: UInt[N]) -> T {
    let D = data_bits(T);
    static_assert(N >= 1 && D >= 1, "onehot_select needs N and data_bits(T) of at least 1");
    let flags = reinterpret([Bool; N], onehot);
    let mut acc = UInt[D](0);
    comptime for i in 0..N {
        acc = acc | (if (flags[i]) { reinterpret(UInt[D], items[i]) } else { UInt[D](0) });
    }
    return reinterpret(T, acc);
}
```

Only `onehot_select` needs the bits of an aggregate: it packs an element of any type. `index_to_onehot` needs no loop, so the N² cost of #719 row 1 goes away for it. The `[Bool; N]` forms stay, and `reinterpret` converts between the two forms. A value that is not one-hot changes its contract: `onehot_select` gives the OR of the selected elements, not the lowest one. The library README states it.

### A decoder

The main decoder form is a struct view of the whole word. The first field takes the low bits, so the fields follow the instruction format from bit 0:

```text
struct IType { opcode: UInt[7], rd: UInt[5], funct3: UInt[3], rs1: UInt[5], imm: UInt[12] }

let fields = reinterpret(IType, insn);
let imm_i = reinterpret(SInt[12], fields.imm);
```

A field across formats, such as the B immediate, needs a slice. The same fields in four forms:

| Form                           | Field 11 to 7                | B immediate                                                                                                                                 |
| ------------------------------ | ---------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------- |
| SystemVerilog                  | `insn[11:7]`                 | `{insn[31], insn[7], insn[30:25], insn[11:8], 1'b0}`                                                                                        |
| Chisel                         | `insn(11, 7)`                | `Cat(insn(31), insn(7), insn(30, 25), insn(11, 8), 0.U(1.W))`                                                                               |
| Silicon, idiom of today        | `resize(UInt[5], insn >> 7)` | `(resize(UInt[13], insn >> 31) << 12) \| (resize(UInt[13], resize(UInt[1], insn >> 7)) << 11) \| ...`                                       |
| Silicon, intended library form | `b::bits(32, 7, 5, insn)`    | `reinterpret(UInt[13], (UInt[1](0), b::bits(32, 8, 4, insn), b::bits(32, 25, 6, insn), b::bits(32, 7, 1, insn), b::bits(32, 31, 1, insn)))` |

`b::bits(32, 7, 5, insn)` is worse at the call site than `insn[11:7]` and `insn(11, 7)`. It states the width of `insn` again, and the bounds need a subtraction from the data sheet. The tuple lists the parts from the low end, against the order of the data sheet. Thus `bits` is the fallback, and the struct view is the main form. A decision on inference can make the call shorter.

### Cost by layer

| Layer                       | Change                                                                                                                               |
| --------------------------- | ------------------------------------------------------------------------------------------------------------------------------------ |
| Core IR, Lean core, backend | None                                                                                                                                 |
| Front-end spec              | The rule of `reinterpret` (section 5.6), its rows in section 7.4, the texts of section 6.2, and `static_op_agrees`. Decision row F77 |
| Cost spec                   | A pack and an unpack of each type charge as for an enum. No new builtin                                                              |
| Lean front end              | The general pack and unpack in `Eval/Pack`, the texts, the rows in `Flatten`, and the proof rows for at most 60 leaves               |
| Rust front end              | The same in `elab` (`eval/pack.rs`, `eval/call.rs`) and the lowering                                                                 |
| `srcgen`                    | `reinterpret` of aggregates. Its total size stays at most 83% of the total of `elab` (rule `srcgen-size`)                            |
| Tests                       | New source vectors, and two changed `expected-message` lines in a commit that changes only tests                                     |
| Book                        | Chapters 2, 5, and 7, and appendix A with the warning on `struct packed`                                                             |

The slices of this ADR are the `reinterpret` change only. Each is below 1,500 changed lines, and no commit touches `lean/` and `crates/` together:

1. **Spec.** The front-end spec, the cost spec, the texts, and the decision row F77.
2. **Lean.** `Eval/Pack`, the texts, `Flatten`, the unit tests, and the rows of `static_op_agrees`.
3. **Rust.** `elab`, the texts, the lowering, the source vectors, and the two changed test expectations.
4. **`srcgen`.** The generator makes `reinterpret` of aggregates.
5. **Book.** Chapters 2, 5, and 7, and appendix A.

The one-hot helpers of `base` can follow slice 3. The bit functions of `base` wait for the ADR on inference.

## Alternatives considered

- **(A) Builtins `bits(x, lo, n)` and `cat(a, b)` in the prelude.** They read the widths from their arguments. The evidence above shows the same output for a slice and one more checked number at the call. `cat` on a tuple gives the output of a builtin. The gain does not pay for two prelude names, their charge rules, and their proofs, before the decision on inference.
- **(B) No language change.** The idioms cover each scalar operation. But no form gives the bits of an aggregate, so a generic AND-OR multiplexer and a struct view stay impossible.
- **(C) A general `reinterpret` between each pair of hardware data types with equal `data_bits`.** It converts a struct to a tuple in one step. But it relabels bits with no visible bit vector, and no use in this ADR needs that. The rule also makes three `S010` tests valid by accident: an enum to and from `Bool` and `SInt`. The narrow rule can grow into it later. The reverse is a break.
- **(D) A new pair `pack` and `unpack`.** `reinterpret` already converts an enum to and from its bits. A second function for the same work breaks the rule of one concept.
- **(E) Syntax: `x[hi:lo]`, `x[i]`, `{a, b}`, or `a ++ b`.** An index selects an element of a container at a static position. On a `UInt`, it makes a number a container. `{a, b}` collides with a block, and `++` is a new operator token. Each form changes the grammar of both front ends and the generator.
- **(F) Methods, such as `insn.bits(7, 5)`.** A receiver call cannot name a function of a package (#719, row 4). The receiver also binds to the first parameter without `comptime`, so the call is `insn.b::bits(32, 7, 5)` at best.

## Out of scope

These items are out of scope:

- A register without reset (#696).
- The inference of static arguments (#719, row 3). It gets its own ADR next.
- A slice with hardware bounds.
- A packed struct as a declaration form.

## Decisions that the owner must confirm

- The only language change is `reinterpret` between a hardware data type `T` and exactly `UInt[data_bits(T)]`. Reason: it is the one operation without a form today, and the narrow rule can grow later with no break.
- The packing order stays: the first element and the first field take the low bits. Reason: ADR 0025 and the emitted output of enum ports and memory words already fix it.
- The library form of `bits`, `bit`, `bit_at`, `cat`, `replicate`, and `parity` waits for the decision on inference of static arguments. Reason: inference changes their signatures, and each call would break.
- The intended library contract has the bounds `(LO, N)`, and `cat` puts its first argument high. Reason: the width is the type, and the core IR, SystemVerilog, and Chisel join in this order.
