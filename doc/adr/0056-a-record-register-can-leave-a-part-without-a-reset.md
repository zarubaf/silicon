# 56. A record register can leave a part without a reset with `_` in its reset value

- Status: accepted
- Date: 2026-12-31

## Context

Issue #953 found a gap in the design of the `CSRFile` rewrite (#955). A register of a record type has one reset for all its leaves. [ADR 0047](0047-a-register-can-have-no-reset-value.md) decided "all or none" for an aggregate register, because "a partial value needs a value that is no value". [ADR 0052](0052-a-record-literal-names-its-fields-and-a-binding-can-name-a-part.md) gave a record value its field names, and its section 4 recommended a form for the next ADR: `P { data: _, valid: false }`. The owner decided in 0052, question (e), that the partial reset belongs to the next ADR, with that form as its starting point. This ADR is that next ADR.

Upstream state often resets only some fields of a bundle. In the Chisel `CSRFile`, each PMP entry resets `cfg.l` and `cfg.a`, and not `cfg.x`, `cfg.w`, `cfg.r`, and `addr`. Each breakpoint resets `dmode`, `action`, `x`, `w`, and `r`, and not `tmatch` and `address`. The Chisel source writes these resets as assignments in a `when (reset)` block, in a loop over the entries.

### The places in `lib/`

`lib/rocket/csr.si` has three `TODO(#953)` at `main` (`d1629031`). Each splits one concept into two types by reset. The excerpts below write each struct on one line. The breakpoint, at line 720:

```text
// The registers of a trigger, `reg_bp` upstream. The reset clears the fields of `BPState`, and
// `tmatch` and `address` in `BPData` have no reset.
// TODO(#953): one record `reg_bp` when a record register can leave a field without a reset.
struct BPState { dmode: Bool, action: Bool, x: Bool, w: Bool, r: Bool }
struct BPData { tmatch: UInt[2], address: config::XWord }
```

The PMP entry at line 738 has the same split: `PMPState` and `PMPData`. The whole state, at line 754:

```text
// TODO(#953): one record when a record register can leave a field without a reset.
struct CSRState { reg_mstatus: MachineStatus, ..., reg_bp: [BPState; config::BREAKPOINTS],
    reg_pmp: [PMPState; config::PMP_ENTRIES], ... }
struct CSRData { reg_dpc: config::XWord, ..., reg_bp: [BPData; config::BREAKPOINTS],
    reg_pmp: [PMPData; config::PMP_ENTRIES], ... }
struct CSRs { state: CSRState, data: CSRData }
```

The module declares two registers, at line 1166:

```text
reg state: CSRState = CSRState {
    reg_mstatus: MachineStatus { mpp: MACHINE, ..MachineStatus() },
    reg_mtvec: config::MTVEC_INIT,
    reg_misa: MISA_RESET,
    reg_custom: CHICKEN_MASK,
    ..CSRState()
};
reg data: CSRData = _;
```

### The cost of the workaround

- **One state in two registers and six types.** A breakpoint is two records in two arrays, `state.reg_bp[0]` and `data.reg_bp[0]`. The style guide rejects parallel arrays elsewhere. The pair type `CSRs` exists only to carry the two halves.

- **Each update names the half.** `csr.si` names `CSRs` or `CSRData` on 63 lines. A write of `tdata1` changes one breakpoint, and it builds two records and two state halves:

  ```text
  let control = BPState { dmode, action: dmode && w.action, x: w.x, w: w.w, r: w.r };
  let tmatch = BPData { tmatch: w.tmatch, ..base.data.reg_bp[0] };
  let state = CSRState { reg_bp: [control], ..base.state };
  return CSRs(state, CSRData { reg_bp: [tmatch], ..base.data });
  ```

- **The reset decides the type.** A field moves from one type to the other when its reset changes. The reset is a fact of the register, not of the data.

- **A full reset changes the hardware.** A reset of all fields is not the reference. A `sec` pair against the reference then fails (#953).

The house style states the workaround: "A register has one reset value for all its fields. A flag with a reset and data without a reset are thus two registers" (`doc/guide/hardware-style.md`, line 73).

### What exists today

Each fact comes from `main` at `d1629031`. LSF job 29904145 ran each probe with `silicon elab` and `silicon-check elab`, and both front ends gave the same bytes. The probe `p3` also ran `silicon build`.

| Layer               | Fact                                                                                                                                                                                                                                          |
| ------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Core IR             | A register of an aggregate type is one core `reg` for each leaf, and each core `reg` has its own optional reset. Probe `p3`: `(reg r$0e$a (bits 2) clock$0clk (reset sync clock$0rst (const 2 2)))` and `(reg s$a (bits 2) clock$0clk)`.      |
| Lean `Flatten`      | The loop over `b.regs` (`Source/Flatten.lean`, lines 729 to 740) folds the leaves of each register. It gives each leaf `none` when `r.init` is `none`, and else `some reset` with the leaf of the value.                                      |
| Rust `flatten`      | `regs` in `crates/elab/src/flatten.rs` (line 1254) has the same rule, with `reset: None` or `reset: Some(Reset { .. })` for each leaf.                                                                                                        |
| Lean `RegDecl`      | `init : Option Value` (`Source/Eval/Basic.lean`, line 1147). The `reg` case of `Source/Eval.lean` (line 941) evaluates the value, copies it, and takes `staticAt` of it at the type of the register.                                          |
| The parser          | `= _ ;` is the register with no reset (ADR 0047). In each other place, `_` is a name.                                                                                                                                                         |
| A hole in a literal | Probe `p1`: `reg r: E = E { l: false, a: _ };` gives `S003` "`_` is not declared" at the `_`. Probe `p2`: `E { l: false, .._ }` gives the same `S003` at the `_`, so both parsers read `.._` as a base already.                               |
| A hole by position  | Probe `p10`: `reg r: E = E(false, _);` gives the same `S003`.                                                                                                                                                                                 |
| SystemVerilog       | `firtool` writes one `always_ff` with an `if (clock$0rst)` branch for the registers with a reset (probe `p3`). It writes one `always_ff` with no reset branch for the others.                                                                 |
| The name map        | `PREFIX.svnames` has one row for each leaf. A leaf with no reset has `-` as its reset and its value: `reg s$a reg$$s$a 2 clock$0clk - -` (probe `p3`).                                                                                        |
| `cargo xtask sec`   | `xtask/src/sec/names.rs` pairs register leaves by path. "A register without a reset value has `-` as its reset, and it pairs as each other register does."                                                                                    |
| The proof maps      | `tests/sec/csr_records/map.txt`, `csr_records_mutant`, and `csr_records_pdr` each have 41 `shared` lines with a subject leaf `reg$$data$...` and 43 with `reg$$state$...`. Eight lines of `tests/inventory/sec.txt` name `reg$$data$` leaves. |

Thus the core IR, the backend, the name map, and `sec` already handle a leaf without a reset next to a leaf with one. Only the source cannot state it for one register.

### How other languages do it

| Language      | Form                                                                         | Effect                                                                                         |
| ------------- | ---------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------- |
| Chisel        | `Reg(new T)` and `when (reset) { r.f := 0.U }`, often in a loop over a `Vec` | The reset is logic in the body. Rocket writes its PMP and breakpoint resets this way.          |
| Chisel        | `RegInit(init)` with `DontCare` in a field of `init`                         | The field still has a reset. The source gives no reset value, so `firtool` can pick any value. |
| SystemVerilog | An `always_ff` with an `if (rst)` branch that assigns some fields            | The reset is statements. Lint rules often reject a block that resets only part of its state.   |
| SystemVerilog | `'{default: '0}` in the reset branch                                         | A whole reset. A partial reset needs field assignments again.                                  |
| Bluespec      | `mkReg(v)` and `mkRegU`                                                      | All or none for each register, as Silicon today.                                               |
| Clash         | `register (Foo { a = 0, b = undefined })` or `deepErrorX`                    | An undefined value inside a value, with a reset. Synthesis can pick any value.                 |
| SystemRDL     | `field { reset = 0; } f[3:3];`, and no `reset` for a field with no reset     | The reset is a property of each field of the register description.                             |

Silicon takes the place of the reset from Bluespec and ADR 0047: the reset is a part of the register declaration, not logic. It takes the scope from SystemRDL: the choice is for each field. It rejects the "undefined value with a reset" of Chisel and Clash, because Silicon has 2-state semantics and no `x`.

## Decision

### 1. The form: `_` at a hole position of the reset value

In the reset value of a `reg`, a `_` can stand for a part of the value. Such a part has no reset. A `_` at such a place is a **hole**.

```text
reg buf: b::Valid[Parcel] = b::Valid[Parcel] { data: _, valid: false };
reg entry: PMPEntry = PMPEntry { l: false, a: 0, .._ };
reg line: [Parcel; 2] = [Parcel(), _];
reg pmp: [PMPEntry; N] = [comptime for i in 0..N { PMPEntry { l: false, a: 0, .._ } }];
```

The **hole positions** of a reset value are syntactic. A position is a hole position when it is one of these:

1. the reset value itself (this is `= _` of ADR 0047);
2. the value of an entry `f: e` of a record literal at a hole position;
3. the base `..b` of a record literal at a hole position;
4. an element of an array literal at a hole position;
5. an element of a tuple literal at a hole position, as for an array element;
6. the body of an array comprehension of [ADR 0055](0055-an-array-comprehension-builds-an-array-from-an-expression-for-each-index.md) at a hole position.

The grammar does not change. The parsers read each hole as the name `_` already (probes `p1` and `p2`). The resolver gives the name `_` the meaning "hole" at a hole position. The text of the grammar of the front-end spec gets this note:

```text
resource    = "reg", IDENT, ":", type_expr, [ domain_annotation ], "=", reset_value, ";" ;
reset_value = "_" | expr ;
(* In a reset value, the name "_" at a hole position is a hole: the value itself, an entry
   value "f: _" or the base ".._" of a record literal, an element of an array literal or of a
   tuple literal, or the body of an array comprehension, each at a hole position. *)
```

The meanings:

- `f: _`: the field `f` has no reset.
- `.._`: each field without an entry has no reset.
- An element `_` of an array or a tuple: that element has no reset. A tuple element is a part as an array element is, with the path `.N` (ADR 0052), so it takes the same rule.
- A nested literal at a hole position can hold holes too, at each depth.

### 2. Static semantics

- **`_` is never a name.** This ADR decides it. A `let` with the binder `_`, for example `let _ = e;`, evaluates `e` and discards its value: it binds nothing and gives no core `let`. A read of `_` outside a hole position is `S003`, also after `let _ = e;`. Thus a hole never meets a binding of `_`, and `f: (_)` and `= (_)` are holes too. The AST keeps no parentheses, so the two forms are one form.
- **No hole outside a reset value.** A hole exists only in the reset value of a `reg`. A `const`, a `let`, a function result, and an argument with a hole are `S003`: a reset value with holes is not a value. Thus `const R: E = E { l: false, a: _ };` and `return E { l: false, a: _ };` are `S003` at the `_`.
- **A `_` at no hole position.** A `_` inside a reset value at a position that is no hole position is `S003` too. Examples: `E(false, _)`, `if (c) { _ } else { 0 }`, and `_ +% 1`.
- **The type of a hole.** A hole has the type of its part of the register type. A record literal at a hole position gets its typed use at its part type, as each value gets today. A head of another type is the `S010` of today.
- **The other parts.** Each part that is not under a hole is static, as each reset value is today (rule 5 of `S005`, and `S011`). Its constant must fit its type (`S012`).
- **A record literal.** `.._` covers each field without an entry, so the literal has no `S007` for a missing field. A second entry for one field stays `S007`. `f: _` with `..b` is valid: `f` has no reset, and the other fields take their reset from `b`.
- **A part with no leaf.** A hole over a part with no leaf, for example `()` or `[T; 0]`, is valid and has no effect.
- **All holes.** A reset value whose holes cover each leaf gives the register of `= _`. It is valid. The style guide prefers `= _`.
- **No hole.** A reset value with no hole is the reset value of today. Each source of today that does not bind `_` keeps its meaning.

### 2a. `_` today, and the sentence of ADR 0047 that changes

Today `_` is a name outside a pattern and the form `= _ ;`. LSF job 29927899 elaborates `let _ = d; q := _;` in both front ends to `(let _ (bits 8) d)` and `(assign q _)`. ADR 0047, section 1, says so in this sentence: "Thus `reg r: T = (_);` and `reg r: T = _ +% 1;` read a name `_`, which is `S003` when no declaration binds it." This ADR supersedes that sentence: `= (_)` is a hole, and `= _ +% 1` is `S003` with the text of section 6. It also supersedes the rule "all or none" of ADR 0047, section 2, paragraph "An aggregate register". Each other decision of ADR 0047 stays. The text of ADR 0047 does not change, because the rule `adr-frozen` keeps each accepted ADR. Its status line becomes `accepted, partly superseded by ADR 0056`, the form that ADR 0042 has for ADR 0049.

The sources that bind or read `_` at `d1629031`, by a search of each `.si` file below `lib/` and `tests/`:

| File                                              | Form                    | Change                                                                 |
| ------------------------------------------------- | ----------------------- | ---------------------------------------------------------------------- |
| `lib/`                                            | None                    | None                                                                   |
| `tests/source/parse/reg_without_reset_value.si`   | `let _ = 0;`, `= (_)`   | The parser does not change, so the dump stays. The comment changes.    |
| `tests/source/elab/reg_without_reset_value.si`    | `let _ = 0;`, `= (_)`   | The register `m` of `= (_)` loses its reset. Its `CHECK` line changes. |
| `tests/source/check/s003_reg_reset_paren_wild.si` | `= (_)` with no binding | It becomes a valid hole. The file moves to `tests/source/elab/`.       |

Thus two test files bind `_`, and no source reads a binding of `_`. Patterns and the binders of a `match` arm already treat `_` as no name, and no `let _` lowers in them (`tests/source/elab/match_binder_names.si`). These changes are test expectations, so they go in the `test` commit of slice 3.

The acceptance tests of slice 3 for `_`:

- `let _ = d;` elaborates with no core `let` (a `CHECK-NOT: (let _`).
- `let _ = d; q := _;` is `S003` at the read.
- `reg r: UInt[8] = (_);` gives a register with no reset, as `= _`.
- `const C: E = E { l: false, a: _ };` and a function result with a hole are `S003`.

### 3. Semantics in the 2-state model

Each leaf of the register follows the rules of ADR 0047 for its own reset:

- **A leaf under a hole.** It has no reset. It has one free value at power-on, fixed for the run, for each instance. It takes its next value at each edge of its clock, also while the reset is 1.
- **Each other leaf.** It has the reset value of its part of the value. While the reset is 1, it takes that value at each edge.

Thus the register behaves as the two registers of today, with the same leaves. During a reset, the leaves under a hole take their next value from the one `:=` of the register. The other leaves take their reset values. A hold `r := P { count: r.count +% 1, ..r };` keeps each free leaf through a reset, as a register with `= _` does.

The language has no `x`. A leaf under a hole reads a real 2-state value in each cycle. A read before the first write is valid (ADR 0047, section 4).

### 4. The lowering: what the core IR sees

The construct is syntax over two parts that exist: the reset value of ADR 0047 and the leaf loop of `Flatten`. The steps:

1. **The value.** The reset value evaluates as an ordinary expression in which each hole is the zero `T()` of its type. `T()` exists for each hardware data type. The evaluator thus needs no value that is no value.
2. **The holes.** The evaluator records the path of each hole, relative to the register: for example `.reg_pmp[3].addr` or `.data`. A hole in an array comprehension gives one path for each pass.
3. **The declaration.** `RegDecl` keeps `init : Option Value`, and it gets `free : List Path`. `= _` keeps `init = none`. A reset value with holes has `init = some v` and the list of its hole paths.
4. **The leaves.** The loop of `Flatten` gives a leaf `none` as its reset in two cases. In the first case, `init` is `none`. In the second case, a path of `free` is a prefix of the path of the leaf. Each other leaf gets `some reset`, as today.

The record `E` of the probes has the fields `l: Bool` and `a: UInt[2]`. The core IR of `reg r: E = E { l: false, a: _ };` is then:

```text
(reg r$a (bits 2) clock$0clk)
(reg r$l (bits 1) clock$0clk (reset sync clock$0rst (const 1 0)))
```

These are the two core registers of `reg r_a: UInt[2] = _;` and `reg r_l: Bool = false;` today, with other names. The probe `p3` shows each of the two forms of a leaf. The core IR, its checker, its semantics, its theorems, and `silicon-check` do not change. `lower_correct` covers each checked design, also one with this mix.

**The charge.** A hole charges as the zero `T()` of its type. The test of the prefixes charges 1 for each pair of a leaf and a hole path. Section 5.4 of the front-end spec gets the rows.

### 5. The backend, the name map, and `sec`

- **SystemVerilog.** The backend writes one `seq.compreg` for each leaf, as for the two registers of today. Only a leaf with a reset gets a ` reset` part. `firtool` groups the registers by their reset (probe `p3`). The leaves with a reset go into one `always_ff` with an `if (rst)` branch. The leaves under a hole go into one `always_ff` without a reset branch. Thus one source register can give two `always_ff` blocks. This is the text of the two registers of today, with the names of the leaves of one register.
- **The name map.** Each leaf has its row, as today. A leaf under a hole has `-` as its reset and its value. The format does not change.
- **LEC.** Register correspondence pairs leaves. Nothing changes.
- **`cargo xtask sec`.** `names.rs` pairs leaves by path, with or without a reset. A `shared` line pairs one leaf. A leaf under a hole has a free power-on value. A `power-on` pair gives two such leaves one value, as for a register with `= _` today. A register with both kinds of leaves needs no new rule. Slice 3 adds a pair with such a register to test it.
- **The rename of leaves.** A merge of two registers into one changes the core names of the leaves. The pattern: the leaf `reg$$<old>$<path>` becomes `reg$$<new>$<path>`. For `CSRFile`, the register `data` merges into the register `state`, and the paths below the root stay. Thus each map line changes only in its root: `reg$$data$reg_dpc` becomes `reg$$state$reg_dpc`, and `reg$$data$reg_bp$0e$address` becomes `reg$$state$reg_bp$0e$address`. The three maps of `csr_records` change in 41 lines each, and `tests/inventory/sec.txt` in eight lines. An inventory line lists its power-on pairs in the order of their names. Thus the order of the pairs in a line can change with the root. This change goes in its own `test` commit.

### 6. Error codes

No code is new, and no code goes away. The rule `arch-codes` sees no change. One case of `S003` is new in section 6.2 of the front-end spec:

| Code   | Case           | Message                                                                                                     |
| ------ | -------------- | ----------------------------------------------------------------------------------------------------------- |
| `S003` | `_` as a value | `_` is no name: `let _ = e;` discards `e`, and in a reset value `_` means no reset for a part; name a value |

The case applies to each read of `_` outside a hole position, inside and outside a reset value, also after `let _ = e;`. The probes of section "What exists today" then give this text at `p10` and no error at `p1` and `p2`.

### 7. Zero width and `N = 0`

- A hole over a part with no leaf has no effect. `reg r: [PMPEntry; 0] = [];` and `reg r: [PMPEntry; 0] = _;` declare the same register with no core node.
- A comprehension over `0..N` with `N = 0` at a hole position is `[]` with no pass (ADR 0055). It gives no hole path. Thus `reg pmp: [PMPEntry; N] = [comptime for i in 0..N { PMPEntry { l: false, a: 0, .._ } }];` is valid at `N = 0` with no `comptime if`.
- A field of a type with no leaf has no leaf to reset. The literal still names it or covers it with `..b` or `.._`, as ADR 0052 requires today.

### 8. `..base` updates and one statement for each stage

The hole changes only the declaration. The `:=` of the register, the update form `..base`, and the part bindings of ADR 0052 do not change. Thus the style "one statement for each stage" of the style guide stays as it is. The next value of a record register is one record literal. Its base is the result of the event before it.

The difference: a record whose fields have different resets is now one record in one register. Each update names one record type, and the pair type `CSRs` goes.

### 9. Test vectors, contracts, and the reference interpreter

The rules of ADR 0047, sections 5 and 7, apply to each leaf under a hole:

- `run` starts each leaf at zero, also a leaf under a hole. The vectors keep their format. A design with a partial reset depends on the zero start, and it gets the mark of #693, as a design with `= _` does.
- A design whose output can show a leaf under a hole after a reset has no certificate.

### 10. The library: `CSRFile` with one state register

The library slice merges the halves. `BPState` and `BPData` become one record `BP`. `PMPState` and `PMPData` become one record `PMPEntry`. `CSRState` takes the fields of `CSRData`, and `CSRs` goes. The register keeps the name `state`, so only the root of the `data` leaves changes in the maps.

Before, at line 1166:

```text
reg state: CSRState = CSRState {
    reg_mstatus: MachineStatus { mpp: MACHINE, ..MachineStatus() },
    reg_mtvec: config::MTVEC_INIT,
    reg_misa: MISA_RESET,
    reg_custom: CHICKEN_MASK,
    ..CSRState()
};
reg data: CSRData = _;
```

After:

```text
reg state: CSRState = CSRState {
    reg_mstatus: MachineStatus { mpp: MACHINE, ..MachineStatus() },
    reg_mtvec: config::MTVEC_INIT,
    reg_misa: MISA_RESET,
    reg_custom: CHICKEN_MASK,
    // The breakpoints reset `dmode`, `action`, `x`, `w`, and `r`, and the PMP entries `l` and `a`.
    reg_bp: [comptime for i in 0..config::BREAKPOINTS { BP { tmatch: _, address: _, ..BP() } }],
    reg_pmp: [comptime for i in 0..config::PMP_ENTRIES { PMPEntry { l: false, a: 0, .._ } }],
    reg_dpc: _,
    reg_dscratch0: _,
    reg_single_stepped: _,
    reg_mie: _,
    reg_mepc: _,
    reg_mtval: _,
    reg_mscratch: _,
    ..CSRState()
};
```

Each field without a reset shows its name. The other fields reset to zero through `..CSRState()`, as today.

A write of `tdata1`, before:

```text
fn tdata1_write(base: CSRs, debug: Bool, wdata: config::XWord) -> CSRs {
    let w = reinterpret(TData1Bits, wdata);
    let dmode = w.dmode && debug;
    let control = BPState { dmode, action: dmode && w.action, x: w.x, w: w.w, r: w.r };
    let tmatch = BPData { tmatch: w.tmatch, ..base.data.reg_bp[0] };
    let state = CSRState { reg_bp: [control], ..base.state };
    return CSRs(state, CSRData { reg_bp: [tmatch], ..base.data });
}
```

After:

```text
fn tdata1_write(base: CSRState, debug: Bool, wdata: config::XWord) -> CSRState {
    let w = reinterpret(TData1Bits, wdata);
    let dmode = w.dmode && debug;
    let bp = BP { dmode, action: dmode && w.action, x: w.x, w: w.w, r: w.r, tmatch: w.tmatch,
        ..base.reg_bp[0] };
    return CSRState { reg_bp: [bp], ..base };
}
```

The three `TODO(#953)` go. The comment above `CSRState` loses the sentence on the two registers. The SystemVerilog keeps its logic, and only the names of the `data` leaves change. The `sec` pairs `csr_records`, `csr_records_pdr`, and `csr_records_mutant` keep their results with the map change of section 5.

`IBuf` keeps its two registers `buf_valid` and `buf`, because the upstream source has two registers, `nBufValid` and `buf`. The style guide rule "keep the upstream names" decides it, not the reset.

### 11. The book and the style guide

- **The style guide.** Line 73 changes to: "A register of a record type can leave a part without a reset. Write `_` for that part of the reset value. Keep one register for each upstream register." The example "Before/After" of the section keeps its two registers, because they are two upstream registers.
- **The book.** Chapter 5, section "A part of a record register", gets an example of a record register with a partial reset, under `tests/source/book/ch05/`. Its vectors read the free field before its first write, so they show the zero convention.

## Alternatives considered

- **Two registers, as today.** No change of the language. One concept splits into two types and two registers, and each update names both halves (section "The cost of the workaround").
- **A reset statement for each part, as Chisel `when (reset)` and the reset branch of SystemVerilog.** For example `reset r.reg_pmp[i].l = false;` in a `comptime for`. It handles loops with the statement that exists. A register then has two places for its reset, the declaration and the statements. The reset becomes logic, but in Silicon the reset is a primitive of the register (core IR, decision D3). ADR 0052 named this cost.
- **`DontCare` or an undefined value with a reset, as Chisel `RegInit` with `DontCare` and Clash `undefined`.** The leaf keeps a reset with an unspecified value. That is not the reference, which has no reset on the leaf. It also needs a value that is no value, with a rule for each operation that meets it. Silicon has no `x`.
- **`_` as a name that a source can bind, as today.** Then a hole and a binding of `_` compete, and `= (_)` and `f: (_)` need a parser rule each. No source of `lib/` and `tests/` reads a binding of `_`.
- **`_` as a value that can flow through `let`, a call, and a loop.** Then a helper could build a reset value with holes. Each operation needs a rule for a hole, as option B of ADR 0047 shows. The comprehension of ADR 0055 covers the loop without such a value.
- **A reset for each field in the struct declaration, as SystemRDL.** `struct PMPEntry { l: Bool = false, addr: UInt[30] }`. One type serves wires, ports, and registers, and the reset belongs to the register. ADR 0052 also rejected defaults in a declaration.
- **A wrapper type `NoReset[T]`, for example `data: NoReset[Parcel]`.** The type of a field then says that it has no reset. The leaf names change, because the wrapper adds a level to each path, and each `sec` map with them. A type would also carry a fact of the register, and the same type serves wires and ports.
- **A mask next to the value, for example `reg r: T = v free m;`.** Two values describe one fact, and the mask is a second form of a value of the same shape.
- **Holes in a positional constructor `P(_, false)`.** A hole would then have no name. The record literal shows the name of each free field. The positional form stays without holes.
- **Only `.._`, as the short form of 0052.** A wide record then cannot show which fields are free. `f: _` shows each one, and `.._` stays the short form.

## Consequences

- A register of a record type can have a reset on some leaves and none on others. One upstream register is one Silicon register.
- The core IR, the backend, the name map format, LEC, and `silicon-check` do not change. `cargo xtask sec` needs no new rule.
- A merge of two registers into one renames leaves. Each proof map then changes in a separate `test` commit, with the pattern of section 5.
- ADR 0047 decided "all or none" for an aggregate register, and that `= (_)` reads a name `_`. This ADR supersedes these two points (section 2a). Each other decision of ADR 0047 stays. With the acceptance, ADR 0047 gets the status line `accepted, partly superseded by ADR 0056`.
- `_` is never a name. `let _ = e;` discards, and a read of `_` is `S003`.
- The spec: section 1 gets a departure line. Section 5.6 gets the hole positions and the rules of section 2. Section 7.5 gets the lowering of section 4, and section 5.4 the charges. Section 6.2 gets the new case of `S003`. The history gets a decision row.
- The Lean front end: `Source/Resolve.lean` marks the holes of a reset value, and the resolved `Expr` gets a `hole` case. `Source/Check.lean` skips a hole in rule 5 of `S005`. `Resolve` and `Eval` treat a `let` with the binder `_` as a discard. `Source/Eval/Scan.lean`, `Source/Eval.lean` (the `reg` case), `Source/Eval/Basic.lean` (`RegDecl.free`), and `Source/Flatten.lean` (the leaf loop) change. The proofs of `Source/Proof/Fuel/` follow the changed branches. The parser, the printer, and `parse_print` do not change, because the syntax does not change.
- The Rust front end: `crates/resolve/src/walk.rs` with the discard of `let _`, and in `crates/elab` the `reg` case of `eval/inst/stmt.rs`, `RegDecl` of `eval/inst/design.rs`, and `regs` of `flatten.rs`. `crates/parse` does not change.
- `srcgen`: the generator gives some record registers a hole in their reset value (`crates/srcgen/src/records.rs`), so `diff-si` meets the feature. The lift from the core IR gives one source register for each core register, so it never needs a hole. At `d1629031`, the rule `srcgen-size` counts 24,912 non-test lines in `srcgen` and 34,817 in `elab`: 71.6%, below its ceiling of 83%.
- The book and the style guide change as section 11 says.

**Risks.**

- The resolver must know the hole positions before the evaluation. The positions are syntactic, so a walk of the reset value finds them. A comprehension body is a hole position, so the walk enters it.
- The zero of the type at a hole is only a placeholder. A bug that uses it as a reset constant gives a reset that the source does not state. The tests of slice 3 check the core IR of each hole position, and a `sec` pair checks a migrated register.

**Left out on purpose.**

- A hole in a positional constructor, in a call, in a `let`, in a `const`, or in a function result.
- A reset value that a function computes with holes.
- A reset that depends on another reset input. Each register has the reset of its domain.

## The slices

Each slice stays at or below 1,500 changed lines outside test data. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit. Slice 3 needs ADR 0055 for a hole in a comprehension, and each other part can come before it.

| Slice | Content                                                                                                                                                                                                                                                                                  | Done criteria and tests                                                                                                                                                                                                        | Estimate         |
| ----- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ---------------- |
| 1     | The spec, prose only (section "Consequences"). The row of section 6.2 comes with the code.                                                                                                                                                                                               | `just ci` passes with `doc-sentence-lines`. No file below `lean/`, `crates/`, or `tests/` changes.                                                                                                                             | 100 to 200 lines |
| 2     | Acceptance by the owner, done on 2026-12-31 in pull request #995. ADR 0047 gets `accepted, partly superseded by ADR 0056`.                                                                                                                                                               | Only the two status lines change.                                                                                                                                                                                              | 2 lines          |
| 3     | `feat(lean)`, `test(lean)`, `feat(elab)` with `crates/resolve`, `test(elab)`, `feat(srcgen)`, then `test`. The `test` commit adds files to `tests/source/run/`, `elab/`, and `check/`. It also adds the `sec` pair `tests/sec/partial_reset`, with both kinds of leaves in one register. | `just ci` passes. Both front ends give equal core text for each hole position, also nested, in a comprehension, and at `N = 0`. The pair passes, and its mutant, which resets a free leaf, fails. `diff-si` meets the feature. | 500 to 900 lines |
| 4     | `refactor(lib)`: `CSRFile` with one state register (section 10). Then `test`: the 41 lines of each `csr_records` map and the eight lines of `tests/inventory/sec.txt`, with the root rename of section 5 only.                                                                           | `just ci` passes. `csr_records` passes by `smtbmc yices`, `csr_records_pdr` by `abc pdr`, and `csr_records_mutant` fails. No `TODO(#953)` stays in `lib/`.                                                                     | 200 to 400 lines |
| 5     | The book and the style guide (section 11)                                                                                                                                                                                                                                                | `just ci` passes with `book-examples`.                                                                                                                                                                                         | 100 to 200 lines |

## Open

- **The size of slice 3.** No draft exists. The fuel proofs of the changed `reg` branch are the largest unknown.
- **The SystemVerilog of `CSRFile` after the merge.** This ADR expects the same logic with other names of the `data` leaves, and it did not build the merged module.
- **The power-on lines of the inventory.** The eight lines of `tests/inventory/sec.txt` list power-on pairs by name. This ADR expects only the root rename and a new order of the pairs in a line, and it did not run the pairs.

## Decided questions

The owner decided each question on 2026-12-31, and each decision takes the recommendation of the draft. The review of the draft added the tuple element and the rule that `_` is never a name.

- **The hole positions.**

  ```text
  (a) all:    CSRState { reg_pmp: [comptime for i in 0..N { PMPEntry { l: false, a: 0, .._ } }], reg_dpc: _, ..CSRState() }
  (b) 0052:   PMPEntry { l: false, a: 0, .._ }  only, so reg_pmp stays split
  (c) fields: b::Valid[Parcel] { data: _, valid: false }  only
  ```

  Decided by the owner on 2026-12-31: (a), each position of section 1, with the tuple element.

- **One register or two for upstream pairs such as `IBuf`.** The options were (a) two registers where the upstream source has two; (b) one `b::Valid[T]` register for each flag and its data.

  Decided by the owner on 2026-12-31: (a). `IBuf` keeps `buf_valid` and `buf`.

### The order of ADRs 0055, 0056, and 0057

The three ADRs come in one pull request, and they are independent decisions. The owner decided this order of the implementation on 2026-12-31:

1. **ADR 0055 first.** It is the smallest, and it changes no semantics of a value. ADR 0056 needs it for an array of records of a static length, for example `reg_pmp` of `CSRFile`.
2. **ADR 0056 second.** It gives `lib/rocket` the most. `CSRFile` loses one register and four types. One of them is the pair type `CSRs`, which 59 lines of `csr.si` name today.
3. **ADR 0057 last, or next to ADR 0056.** It touches no other ADR. Its proofs of the pack are the largest risk of the three.

## Decisions that the owner confirmed

- In the reset value of a `reg`, the name `_` at a hole position means no reset for that part. The hole positions are the value itself, an entry `f: _`, the base `.._`, an array element, a tuple element, and a comprehension body. Each of them must itself be at a hole position. Reason: the form of ADR 0052, section 4, with the cases of an array and of the rest of a record.
- `_` is never a name: `let _ = e;` discards, and a read of `_` outside a hole position is `S003`. Thus `= (_)` is a hole too, and this ADR supersedes that sentence of ADR 0047.
- A leaf under a hole follows ADR 0047: a free power-on value, and no effect of the reset. Each other leaf keeps its reset.
- The syntax and the core IR do not change. The lowering evaluates a hole as the zero of its type, and `Flatten` gives each leaf under a hole no reset. Reason: the core IR has one reset for each leaf already.
- This ADR supersedes two points of ADR 0047. These are the rule "all or none" for an aggregate register and the sentence that `= (_)` reads a name `_`. ADR 0047 gets the status line `accepted, partly superseded by ADR 0056`.
- No error code is new. One case of `S003` is new.
- `CSRFile` merges its halves into one register `state`, and the `sec` maps change only in the root of the `data` leaves. `IBuf` keeps its two registers.
- The slices are the spec, the acceptance, the implementation with a `sec` pair, `CSRFile`, and the book and the style guide.
