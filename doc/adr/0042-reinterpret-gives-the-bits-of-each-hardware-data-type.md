# 42. `reinterpret` gives the bits of each hardware data type, and the bit operations are library functions

- Status: proposed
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

`reinterpret(T, x)` accepts each pair of hardware data types with equal `data_bits`. The result has the bits of `x`, read as a value of `T`. This is the only language change. It adds no keyword, no syntax, and no prelude name.

The **bits of a value** of a hardware data type `T` are a bit vector of `data_bits(T)` bits. The leaves of the value go in packing order, and the first leaf takes the low bits. This is the order of a memory word (section 7.6), of an enum payload (ADR 0025), and of the port layout ([ADR 0019](0019-aggregates-lower-to-leaves.md)). Thus these parts take the low bits:

- element 0 of an array, also of `[Bool; N]`;
- element 0 of a tuple;
- the first field of a struct;
- the tag of an enum, as `reinterpret` gives it now.

The two cases of today become one rule. `Bool` to `UInt[1]`, `UInt[N]` to `[Bool; N]`, a struct to a `UInt`, and a struct to a tuple are all this function. `UInt` to `SInt` of one width and an enum to `UInt[data_bits(E)]` keep their meaning.

- **Errors.** Two types with different `data_bits` stay `S010`, with the text "`reinterpret` to another width" for each pair. A type that is not hardware data stays `S010`. No code is new.
- **Stages.** The rule holds at both stages with one meaning, as now. A static finite value gives a static finite result. A `Nat` or an `Int` has no width, so it stays `S010`.
- **Lowering.** Between two scalar types, the function makes no node, as now. Else it packs the leaves of `x` with the `concat` chain of a memory word. It unpacks each leaf of `T` with `(extract v o_i w_i)`. An operand that two or more leaf statements use binds to a temporary, as the operand of `reinterpret(E, b)` does now.

### The bit operations: functions of the package `base`

`bits`, `bit`, `bit_at`, `cat`, `replicate`, and the reductions are Silicon functions of `base`, not builtins. The slice and the bit select give the best output already. The call site costs one checked number. A builtin does not beat that by evidence.

`cat` changes with the new `reinterpret`. A tuple has its first element in the low bits, so `cat` packs the tuple `(b, a)`. The lowering then makes one `concat` node, as for an enum. The output thus becomes `{a, b}`, not an OR of parts. Proposed source of `base`:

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
    comptime if (K == 1) {
        return x;
    }
    return cat(W, W * (K - 1), x, replicate(W, K - 1, x));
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

- **Bounds: `(LO, N)`.** The second number is the width, and the width is the result type `UInt[N]`. `bits(32, 7, 5, insn)` is the field `insn[11:7]`. The core IR has the same form, `extract x LO N`. Generic code writes `bits(W, i * K, K, x)` with no `- 1`. A pair `(hi, lo)` hides the width in `hi - lo + 1`, which is the usual source of an off-by-one error.
- **`cat` order: the first argument is most significant.** This is the order of the core `concat`, of SystemVerilog `{a, b}`, and of Chisel `Cat`.
- **Packing order stays: the first element is least significant.** A tuple thus puts its first element low, and `cat` puts its first argument high. The book shows the two rules in one table. A SystemVerilog `struct packed` and a Chisel `Bundle` put the first field high. The emitted SystemVerilog has no packed struct, because each port is a list of leaves (ADR 0019). Thus the output has no mismatch. A port of SystemVerilog or Chisel source reverses the field order of a packed struct.

### Static and hardware positions

- The bounds of `bits` and the index of `bit` are `comptime` parameters, so they are static positions. A hardware value there is `S011`.
- A bit select by a hardware index is `bit_at`: a shift and a one-bit slice. `b::select` over `reinterpret([Bool; N], x)` gives a multiplexer tree instead.

### When a builtin comes back

The decision for #719 row 3 can bring inference of static arguments. Then the library calls lose their width arguments, and no builtin is necessary. If the owner rejects inference, a later ADR can move `bits` and `cat` to the prelude. That ADR needs evidence from the port: the count of calls and the errors that the width arguments caused.

## Consequences

### What the library gains

The one-hot helpers of `base` can take `UInt[N]`, and `onehot_select` becomes an AND-OR structure for each element type. Proposed source:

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

Only `onehot_select` needs the language change: it packs an element of any type. `index_to_onehot` needs no loop, so the N² cost of #719 row 1 goes away for it. The `[Bool; N]` forms stay, and `reinterpret` converts between the two forms. A value that is not one-hot changes its contract: `onehot_select` gives the OR of the selected elements, not the lowest one. The library README states it.

### A decoder

The fields of a 32-bit instruction word, with the idioms of today:

```text
let opcode = resize(UInt[7], insn);
let rd = resize(UInt[5], insn >> 7);
let imm_i = reinterpret(SInt[12], resize(UInt[12], insn >> 20));
// {insn[31], insn[7], insn[30:25], insn[11:8], 0}
let imm_b = (resize(UInt[13], insn >> 31) << 12)
    | (resize(UInt[13], resize(UInt[1], insn >> 7)) << 11)
    | (resize(UInt[13], resize(UInt[6], insn >> 25)) << 5)
    | (resize(UInt[13], resize(UInt[4], insn >> 8)) << 1);
let negative = ((insn >> 31) & 1) == 1;
```

The same fields with `base` and the new `reinterpret`. A tuple joins the parts of `imm_b` with one stated width, from the low part up:

```text
let opcode = b::bits(32, 0, 7, insn);
let rd = b::bits(32, 7, 5, insn);
let imm_i = reinterpret(SInt[12], b::bits(32, 20, 12, insn));
let imm_b = reinterpret(UInt[13], (UInt[1](0), b::bits(32, 8, 4, insn), b::bits(32, 25, 6, insn), b::bits(32, 7, 1, insn), b::bits(32, 31, 1, insn)));
let negative = b::bit(32, 31, insn);
```

A struct gives a view of the whole word. The first field takes the low bits, so the fields follow the instruction format from bit 0:

```text
struct IType { opcode: UInt[7], rd: UInt[5], funct3: UInt[3], rs1: UInt[5], imm: UInt[12] }

let fields = reinterpret(IType, insn);
```

### Cost by layer

| Layer                       | Change                                                                                                      |
| --------------------------- | ----------------------------------------------------------------------------------------------------------- |
| Core IR, Lean core, backend | None                                                                                                        |
| Front-end spec              | The rule of `reinterpret` (section 5.6), its rows in section 7.4, and `static_op_agrees`. Decision row F77  |
| Cost spec                   | A pack and an unpack of each type charge as for an enum. No new builtin                                     |
| Lean front end              | The general pack and unpack in `Eval/Pack`, the rows in `Flatten`, and the proof rows for at most 60 leaves |
| Rust front end              | The same in `elab` (`eval/pack.rs`, `eval/call.rs`) and the lowering                                        |
| `srcgen`                    | `reinterpret` between aggregates. Its growth stays at most 83% of the growth of `elab` (rule `srcgen-size`) |
| Tests                       | `s010_reinterpret_enum_from_bool`, `_from_sint`, and `_sint` become valid. They move in a test-only commit  |
| Book and library            | Chapters 2, 5, and 7, appendix A, and the functions of `base`                                               |

The slices come in this order. Each is below 1,500 changed lines, and no commit touches `lean/` and `crates/` together:

1. **Spec.** The front-end spec, the cost spec, and the decision row F77.
2. **Lean.** `Eval/Pack`, `Flatten`, the unit tests, and the rows of `static_op_agrees`.
3. **Rust.** `elab`, the lowering, the source vectors, and the moved test files.
4. **`srcgen`.** The generator makes `reinterpret` between aggregates.
5. **Library and book.** The functions of `base`, the one-hot forms, chapters 2, 5, and 7, and appendix A.

## Alternatives considered

- **(A) Builtins `bits(x, lo, n)` and `cat(a, b)` in the prelude.** They read the widths from their arguments. The evidence above shows the same output for a slice and one more checked number at the call. `cat` on a tuple gives the output of a builtin. The gain does not pay for two prelude names, their charge rules, and their proofs.
- **(B) No language change.** The idioms cover each scalar operation. But no form gives the bits of an aggregate, so a generic AND-OR multiplexer and a struct view stay impossible.
- **(C) A new pair `pack` and `unpack`.** `reinterpret` already converts an enum to and from its bits. A second function for the same work breaks the rule of one concept.
- **(D) Syntax: `x[hi:lo]`, `x[i]`, `{a, b}`, or `a ++ b`.** An index selects an element of a container at a static position. On a `UInt`, it makes a number a container. `{a, b}` collides with a block, and `++` is a new operator token. Each form changes the grammar of both front ends and the generator.
- **(E) Methods, such as `insn.bits(7, 5)`.** A receiver call cannot name a function of a package (#719, row 4). The receiver also binds to the first parameter without `comptime`, so the call is `insn.b::bits(32, 7, 5)` at best.

## Out of scope

These items are out of scope:

- A register without reset (#696).
- The inference of static arguments (#719, row 3).
- A slice with hardware bounds.
- A packed struct as a declaration form.

## Decisions that the owner must confirm

- The only language change is `reinterpret` for each pair of hardware data types with equal `data_bits`. Reason: it is the one operation without a form today.
- `bits`, `bit`, `bit_at`, `cat`, and `replicate` are functions of `base`, not builtins. Reason: the measured output is the same, and the call costs one checked number. A builtin needs a later ADR with evidence, if #719 row 3 brings no inference.
- The bounds are `(LO, N)`, not `(hi, lo)`. Reason: the width is the type, the core IR has the same form, and generic code has no `- 1`.
- Packing order stays: the first element and the first field take the low bits, against a SystemVerilog `struct packed`. Reason: memory words, enum payloads, and ports already use it, and ADR 0025 is accepted.
- `cat` puts its first argument high, so `cat` and a tuple have opposite orders. Reason: the core IR, SystemVerilog, and Chisel use this order.
- `reinterpret` between an enum and a `Bool` or an `SInt` becomes valid. Reason: one rule replaces two, and three `S010` tests become valid.
