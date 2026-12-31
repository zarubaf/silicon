# 58. A module takes its configuration as a parameter record: `CSRFile(comptime P: RocketParams)`

- Status: proposed
- Date: 2026-12-31

## Context

Issue #968 asks how a module of `lib/rocket` gets its configuration. The owner decided on 2026-12-31: option B, a parameter record that a module takes. The constants of `config.si` are not the mechanism. This ADR gives the form of the record, the rules for its use, and the plan that moves the library to it.

The goal of the Chipyard milestone is a set of Rocket configurations, each proven equal to its Chipyard reference. Two instances of `Rocket` with two configurations must thus exist in one design.

### The configuration of `lib/rocket` today

`lib/rocket/config.si` holds 20 constants and two types at `main` (`acd36824`). Each member reads them as `config::X`. One build thus has one configuration. The reads of each member, outside the types `XWord` and `PAddr` and the value `XLEN`:

| Member          | Reads of `config.si`                                                                                                                                                         |
| --------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `csr.si`        | `PMP_ENTRIES` 17, `BREAKPOINTS` 5, `RETIRE_WIDTH` 5, `DECODE_WIDTH` 4, `USE_COMPRESSED` 4, `USE_ATOMICS` 3, `USE_MULDIV` 3, `CUSTOM_ISA_EXTENSION` 2, `PADDR_BITS` 2, 6 more |
| `core.si`       | `LG_PAUSE_CYCLES` 5, `CORE_TAG_BITS` 3, and one read each of `BREAKPOINTS`, `PMP_ENTRIES`, `MUL_UNROLL`, `DIV_UNROLL`, `HART_ID_BITS`, `DECODE_WIDTH`, `PADDR_BITS`          |
| `hellacache.si` | `CORE_TAG_BITS`, `DCACHE_PORTS`, and the widths                                                                                                                              |
| `pmp.si`        | `PMP_GRANULARITY`, `PADDR_BITS`, and the widths                                                                                                                              |
| Each other      | Only `XLEN`, `XWord`, or none                                                                                                                                                |

Some reads are outside a module body. `csr.si` has the state records `CSRState` and `CSRData` with arrays of `config::BREAKPOINTS` and `config::PMP_ENTRIES` entries, the type `PMPIndex`, and the constants `PMP_CFG_CSRS` and `MISA_RESET`. `core.si` has the record `DatapathPTW` with an array of `config::PMP_ENTRIES` entries.

Guards fix most values. A `static_assert` rejects an XLEN other than 32 and a breakpoint count other than 1. Others reject a decode or retire width other than 1, a PMP granularity other than 4, and a false extension flag (#966). The README of the package states each guard.

Four modules of the package already take scalar parameters, as their upstream classes do: `BreakpointUnit(N)`, `PMPChecker(N)`, `MulDiv(MUL_UNROLL, DIV_UNROLL)`, and `HellaCacheArbiter(N)`. `Rocket` passes them values of `config.si`. The package `tilelink` has modules with a record parameter: `Buffer(comptime P: Params, comptime S: Stages)`, with the generic records `A[P]` to `E[P]` and ports inside a `comptime if (P.cached)`.

### The Chipyard references

The scratch reference of #984 has three configurations, each generated at Chipyard commit `a7946ede`:

| Configuration      | ISA of the device tree                            | Use for this ADR                                                   |
| ------------------ | ------------------------------------------------- | ------------------------------------------------------------------ |
| `TinyRocketConfig` | RV32IMAC with Zicsr, Zifencei, Zihpm, and Xrocket | The configuration of the port today                                |
| `RocketConfig`     | RV64 with F, D, Zfh, Zba, Zbb, and Zbs            | Needs RV64, an FPU, and the B extensions: outside the port         |
| `DualRocketConfig` | The same as `RocketConfig`, two tiles             | Two cores of one configuration. Chipyard emits one `Rocket` module |

Thus no second configuration of the references is in reach of a parameter record alone. The first second configuration is a test configuration with another value of a count. The repository holds no reference text. After #984 it can hold the digests and the file names of the reference.

### What exists today: the probes

Each fact comes from `main` at `acd36824`. LSF jobs 29960348, 29960894, and 29962183 ran each probe with `silicon` and `silicon-check`. Both front ends gave the same bytes for each probe, also for each error. The only difference is the usage error of a top selection: the Rust tool puts `silicon: ` before the same text. The probe sources are in `.scratch/968/probes/` of the author, outside the repository.

| Probe                                                                                                               | Result in both front ends                                                                                                            |
| ------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------ |
| `module Core(comptime P: CoreParams)` with a record of an enum, a `Bool`, three `Nat`, and a nested record          | Valid                                                                                                                                |
| `instance tiny = Core(TINY);` with a `const TINY: CoreParams`                                                       | Valid. The emitted module is `Core$0hbcd755c9c02292f6`                                                                               |
| `Core(CoreParams { breakpoints: 2, pmp_entries: 4, ..TINY })` as the argument (ADR 0052)                            | Valid. A second module `Core$0h9540dac750e8e338`                                                                                     |
| `Core(CoreParams { ..TINY })` next to `Core(TINY)`                                                                  | One module: the identity is the value, not the text of the argument                                                                  |
| A field as a width: `input pmp: [UInt[P.lg_pause_cycles]; P.pmp_entries]`, `UInt[P.mul_div.mul_unroll]`             | Valid                                                                                                                                |
| A field as an array length: `input bp: [Bool; P.breakpoints]`                                                       | Valid                                                                                                                                |
| A field as a `comptime if` condition: `comptime if (P.use_atomics)`                                                 | Valid                                                                                                                                |
| A field as a `comptime for` bound: `comptime for i in 0..P.pmp_entries`                                             | Valid                                                                                                                                |
| A field as a child argument, `Unit(P.breakpoints)`, and the whole record, `Csr(P)`                                  | Valid. `Unit$1`, `Unit$2`, and a digest name for `Csr`                                                                               |
| A nested record as a child argument: `Div(P.mul_div)`                                                               | Valid. Both configurations share one `Div$0hf6d50ec0433968a3`, because the nested records are equal                                  |
| A record as a static argument of a function: `pause_done(P, time)`                                                  | Valid                                                                                                                                |
| A parent that passes its own record on: `module Wrap(comptime P: CoreParams)` with `Core(P)`                        | Valid                                                                                                                                |
| An enum field as a hardware value: `kind := P.variant;`                                                             | Valid                                                                                                                                |
| `P.variant == Variant::Tiny`                                                                                        | `S010` "`Variant` has no `==`". A `match` gives the flag                                                                             |
| `comptime if (P == TINY)`: equality of two records                                                                  | Valid                                                                                                                                |
| A guard on a field: `static_assert(P.breakpoints >= 1, msg)` at 0 breakpoints                                       | `S014` "static assertion failed", with the text of the guard                                                                         |
| Two runs of `names` on one design                                                                                   | The same bytes                                                                                                                       |
| A default value: `module Core(comptime P: CoreParams = TINY)`                                                       | `S001` "expected `,` or `)`"                                                                                                         |
| An instance without the argument, and the top `Core()`                                                              | `S007` "the top takes 1 argument(s), but it has 0"                                                                                   |
| The top selection `Core(TINY)`, and `Core(config::TINY)` in a root directory                                        | A usage error, exit code 2: "the top selection `Core(TINY)` is not a module name with literal arguments"                             |
| A member `config.si` with `pub struct RocketParams` and `pub const TINY`, read as `config::TINY` in `core.si`       | Valid. The name map serializes the struct as `config::RocketParams`                                                                  |
| A generic record of the record: `struct Status(comptime P: CoreParams) { bp: [Breakpoint[P]; P.breakpoints] }`      | Valid, as a port type `Status[P]` and as a register `reg s: State[P] = State[P]();`                                                  |
| A function whose argument type fixes the record: `any_hit(s)` for `fn any_hit(comptime P: CoreParams, s: State[P])` | Valid, by ADR 0043                                                                                                                   |
| A type function: `comptime fn xword(P: CoreParams) -> Type`, used as `input w: xword(P);`                           | Valid                                                                                                                                |
| A type alias with a parameter: `type Word(comptime P: CoreParams) = UInt[P.xlen];`                                  | `S001` "expected `=`"                                                                                                                |
| A record field of a hardware type, `mtvec_init: UInt[32]`, and of type `String`                                     | Valid. The name map shows the string and the word                                                                                    |
| An output inside `comptime if (P.use_atomics)`, read by the parent for the configuration that has it                | Valid. The other configuration has no such port                                                                                      |
| The parent reads that output of the configuration without it                                                        | `S010` "`Instance[Core, CoreParams(false)]` has no public port `amo`"                                                                |
| A child inside `comptime if (P.use_mul_div)`, with the output bound in both arms                                    | Valid. Only the configuration with the flag has the child                                                                            |
| A record literal in a `comptime for` bound, outside parentheses                                                     | `S001` "expected `;`", as ADR 0052, section 2.1, says                                                                                |
| `silicon build` of two configurations to SystemVerilog                                                              | One `module` for each emitted name: `Core$0h9540dac750e8e338`, `Core$0hbcd755c9c02292f6`, two `Csr` digest names, `Unit$1`, `Unit$2` |

The name map line of an instantiation holds the full record, in the order of the declaration:

```text
(module Core$0hbcd755c9c02292f6 root Core ((record (struct root CoreParams ()) ((enum (enum root Variant ()) 0) (bool true) (int 1) (int 8) (int 5) (record (struct root MulDivParams ()) ((int 8) (int 1)))))) root 60 1)
```

The test of the package `tilelink` shows the same rule in a dependency: `tilelink$0_1_0r$0hbdc5ca75a10f4013$Buffer$0h9662e6668c3428ca`.

`Rocket` of today elaborates in 0.10 s with `silicon` and in 0.30 s with `silicon-check`, in the same LSF job. The emitted modules of `Rocket()` today are `Rocket`, `CSRFile`, `IBuf`, `RocketALU`, `LLWBArbiter`, `BreakpointUnit$1`, and `MulDiv$8$1`.

### What the probes show

The language already has the mechanism. A module takes a record of static values, and each field can stand at each static place. The front ends agree, and the emitted names are distinct and deterministic. Three gaps remain:

- **G1. The top selection takes only literals.** A pair of `cargo xtask sec` names its top in this form, for example `top = "CSRFile()"`. Five pairs name `CSRFile()` or `Rocket()` with the package directory as the root: `csr_records`, `csr_records_pdr`, `rocket_records`, `rocket_records_pdr`, and `proven_pkg_rocket`. None of them can name a record.
- **G2. A type alias takes no parameter.** `csr.si` has `type PMPIndex = UInt[b::index_width(config::PMP_ENTRIES)];`. A `comptime fn` that returns a type covers it today.
- **G3. A record type has no field that exists only for some configurations.** A module can declare a port inside a `comptime if`. A field of a record port cannot. Section 7 states what this means for the library.

## Decision

### 1. The record and its named values

`config.si` declares one record of the configuration of a Rocket core and one named value for each Chipyard configuration that the port mirrors:

```text
// The configuration of one Rocket core: values of `RocketCoreParams`, of the tile, and of the
// debug module upstream. A module that reads more than one of them takes the whole record.
pub struct RocketParams {
    // `nBreakpoints`.
    n_breakpoints: Nat,
    // `nPMPs`.
    n_pmps: Nat,
    // `lgPauseCycles`.
    lg_pause_cycles: Nat,
    // `mulDiv.mulUnroll` and `mulDiv.divUnroll`.
    mul_unroll: Nat,
    div_unroll: Nat,
    // `useAtomics`, `useCompressed`, `mulDiv` (M when set), and `customIsaExt`.
    use_atomics: Bool,
    use_compressed: Bool,
    use_mul_div: Bool,
    custom_isa_extension: Bool,
    // `hartIdLen`.
    hart_id_bits: Nat,
    // `mtvecInit`, and `debugEntry` and `debugException` of the debug module. Integers: a module
    // converts each at its use, `UInt[config::XLEN](P.mtvec_init)`, so the record has no width.
    mtvec_init: Nat,
    debug_entry: Nat,
    debug_exception: Nat,
}

// `TinyRocketConfig` of Chipyard.
pub const TINY_ROCKET_CONFIG: RocketParams = RocketParams {
    n_breakpoints: 1,
    n_pmps: 8,
    lg_pause_cycles: 5,
    mul_unroll: 8,
    div_unroll: 1,
    use_atomics: true,
    use_compressed: true,
    use_mul_div: true,
    custom_isa_extension: true,
    hart_id_bits: 1,
    mtvec_init: 0,
    debug_entry: 0x800,
    debug_exception: 0x808,
};
```

The rules:

- **One record for the package.** The record is flat. A nested record comes when a second module takes the same group of fields. No such group exists today.
- **A value enters the record when the port takes more than one value of it.** A value that a guard fixes stays a constant of `config.si` until the work that frees it. That work moves the value into the record together with its readers. Section 2 lists the values that stay.
- **A named value is a configuration of Chipyard.** Its name is the name of the Chipyard class in the form of a constant: `TinyRocketConfig` gives `TINY_ROCKET_CONFIG`. The library holds no other named value. A test that needs another value writes its own constant, with the update form: `const BP2: r::RocketParams = r::RocketParams { n_breakpoints: 2, ..r::TINY_ROCKET_CONFIG };`.
- **No default.** A module parameter has no default value. The probe shows `S001` for the form, and this ADR adds none. Each instance names its configuration. A forgotten argument is `S007`. This is the rule of ADR 0052, section 2.3: no silent default.
- **No field depends on `XLEN`.** An address is a `Nat`, and the module converts it to `XWord` at its use. Thus the record stays valid when `XLEN` joins it (#1007). Each other Chipyard reference is RV64. Open question 5 asks the owner.
- **No name field.** A field of type `String` would show the name of the configuration in the name map. The values already identify the configuration, and a name field can disagree with them.

### 2. The values that stay constants of `config.si`

These values shape the types of many members, and the port takes one value of each:

| Value                           | Why it stays                                                                                                                                      | What frees it                                  |
| ------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------- |
| `XLEN`, `XWord`                 | About 170 reads, and the type of most records of the package. RV64 needs the word operations of `RocketALU` and `MulDiv` (#813). A guard keeps 32 | The port of RV64, #1007                        |
| `PADDR_BITS`, `PAddr`           | A guard keeps it equal to `XLEN`: no virtual memory                                                                                               | The port of virtual memory                     |
| `CORE_TAG_BITS`, `DCACHE_PORTS` | The tag records of `hellacache.si`. A guard keeps the tag of `CoreTag`                                                                            | The tile (#678)                                |
| `DECODE_WIDTH`, `RETIRE_WIDTH`  | Rocket has one lane of each in each configuration of Chipyard. Guards keep 1                                                                      | None: Rocket is a core of one lane             |
| `PMP_GRANULARITY`               | The functions of `pmp.si`. A guard keeps 4                                                                                                        | A test at another granularity. No plan has one |

The comment at the top of `config.si` changes. The record is the configuration. The constants are the fixed values of this port, each with its guard.

### 3. How a module takes the record

A module that reads more than one value of the record takes the whole record as its first parameter:

```text
pub module CSRFile(comptime P: config::RocketParams) {
    input hartid: UInt[P.hart_id_bits];
    output bp: [breakpoint::Breakpoint; P.n_breakpoints];
    output pmp: [pmp::PMP; P.n_pmps];
    static_assert(P.n_pmps % PMP_CFG_ENTRIES == 0 && P.n_pmps <= PMP_MAX_ENTRIES,
        "CSRFile: four PMP entries in each pmpcfg, at most 16");
```

Outside the package, the record is `r::RocketParams`, and the instance is `r::CSRFile(r::TINY_ROCKET_CONFIG)`.

**What a child gets.** A leaf module keeps its parameters of today. Upstream has no one rule for them. `BreakpointUnit(n)` takes its count. `MulDiv` takes the parameter class `MulDivParams` and a width. `PMPChecker` takes `lgMaxSize` and reads its count from its context. The parent gives each child the record or its fields:

| Child                                             | Upstream class                                         | Instance in `Rocket`                                  |
| ------------------------------------------------- | ------------------------------------------------------ | ----------------------------------------------------- |
| `CSRFile`                                         | Reads the core parameters of its context               | `csr::CSRFile(P)`                                     |
| `BreakpointUnit`                                  | `BreakpointUnit(n)`                                    | `breakpoint::BreakpointUnit(P.n_breakpoints)`         |
| `MulDiv`                                          | `MulDiv(cfg: MulDivParams, width)` and more            | `muldiv::MulDiv(P.mul_unroll, P.div_unroll)`          |
| `PMPChecker`                                      | `PMPChecker(lgMaxSize)`, with the count of its context | `pmp::PMPChecker(P.n_pmps)`, by the users of the tile |
| `IBuf`, `RocketALU`, `RVCExpander`, `LLWBArbiter` | Read no value of the record                            | No parameter, as today                                |

Thus the leaf modules keep their readable names, for example `BreakpointUnit$1` and `MulDiv$8$1`, and their pairs and vector files do not change. Open question 6 shows this choice to the owner.

The fields `mul_unroll` and `div_unroll` take their names from `mulUnroll` and `divUnroll` of `MulDivParams`. `use_mul_div` takes its name from the field `mulDiv` of the core parameters, an optional `MulDivParams`: M exists when it is set. They are not a nested record now. Only `MulDiv` reads the two counts, and it takes them as scalars. A nested `MulDivParams` comes when `MulDiv` takes a record. A projection record of a few fields is not taken: no second module needs the same group (YAGNI).

**The items of a member.** An item outside a module body that reads a value of the record takes the record as a static parameter:

| Item today                                                               | After                                                                                                |
| ------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------- |
| `struct CSRState { reg_bp: [BPState; config::BREAKPOINTS] }`, shortened  | `struct CSRState(comptime P: config::RocketParams) { reg_bp: [BPState; P.n_breakpoints] }`           |
| `struct DatapathPTW { pmp: [pmp::PMP; config::PMP_ENTRIES] }`, shortened | `struct DatapathPTW(comptime P: config::RocketParams)`, and the port `ptw: DatapathPTW[P]`           |
| `type PMPIndex = UInt[b::index_width(config::PMP_ENTRIES)];`             | `comptime fn pmp_index(P: config::RocketParams) -> Type`, by G2                                      |
| `const PMP_CFG_CSRS: Nat = config::PMP_ENTRIES / PMP_CFG_ENTRIES;`       | `comptime fn pmp_cfg_csrs(P: config::RocketParams) -> Nat`                                           |
| `const MISA_RESET: config::XWord`, from the flags                        | `fn misa_reset(comptime P: config::RocketParams) -> config::XWord`                                   |
| A function that reads a count                                            | `comptime P` as its first parameter. A call leaves `P` out when an argument type fixes it (ADR 0043) |

G2 needs no language change. A type alias with a parameter would save the parentheses of a call, and it waits for a second use.

### 4. The name of each emitted module

A record argument gives the digest form of section 7.1 of the front-end spec. No rule changes:

- **The form.** `CSRFile$0h` and the first 16 hexadecimal digits of the SHA-256 of the serialization of the `InstantiationId`. The suffix has 19 bytes. A module of a dependency gets its package prefix first, for example `rocket$0_1_0r$0h<16 hex>$CSRFile$0h<16 hex>`.
- **The identity is the value.** Two instances with equal records share one module, whatever the text of their argument. `DualRocketConfig` thus gives one `Rocket` module for its two tiles, as Chipyard does.
- **Determinism.** The serialization lists the fields in the order of the declaration. A change of a value, and a new, renamed, or moved field, give a new name to each module that takes the record. A change of the text of the package changes the package digest, so it already changes the prefix of each module of a dependency today.
- **A reader finds the configuration in the name map.** The name map line gives the values of the record in the order of the declaration, without field names. A reader reads them against the declaration of `RocketParams`.
- **A field that a module does not read still splits its module.** Two records that differ only in such a field give two modules with one body. The probe `r04_unread_field.si` of the review gives three `Csr` and three `Core` modules with equal bodies. A configuration that changes only `lg_pause_cycles` thus gives a second `CSRFile`, and each digest needs its own proof. This ADR accepts the cost: `CSRFile` and `Rocket` take the whole record (open question 6).
- **The guard of `tests/sec/chipyard` (pull request #999).** It removes the digest fields `$0h…` of the names before its SHA-256. After this ADR a name has two such fields: the package digest and the digest of the arguments. The guard must remove only the package digest and keep each argument digest. Else two configurations that swap their instances give one guard digest: the `Pair` and `Swap` probe of the review shows it. Pull request #999 gets this fix now, and slice 4 needs it on `main`.
- **The `sec` maps do not change.** A map names ports, register leaves, and instance paths, never a module name. A `child` line compares the texts of the two child modules, and both sides elaborate the same instantiation. The lines of `tests/inventory/sec.txt` quote leaf names, so they keep their text.
- **The LEC inventory does not change.** `tests/inventory/lec.txt` names the files of the core corpus, and no module of `lib/rocket`.

### 5. The top of a pair: a static expression as a top argument (G1)

A top selection takes a module name and literal arguments (front-end spec, section 8). This ADR recommends one more form: each argument is a static expression, and the tool evaluates it as `silicon eval` evaluates one. Both front ends have this evaluator: `Cli.evalText` in Lean and `eval_source` in Rust. Thus `csr_records` names its subject top `CSRFile(config::TINY_ROCKET_CONFIG)`, and a test can name `CSRFile(config::RocketParams { n_breakpoints: 2, ..config::TINY_ROCKET_CONFIG })`.

What `eval` takes today, in both front ends with the same bytes (LSF job 29975936):

| Expression                                                                                       | Result                                                     |
| ------------------------------------------------------------------------------------------------ | ---------------------------------------------------------- |
| `TINY`, and `CoreParams { breakpoints: 2, ..TINY }` in a one-file root                           | The serialized record                                      |
| `Variant::Small`, and `tl::OpA::Get` of a dependency                                             | The serialized enum value                                  |
| `config::TWO`, and `config::RocketParams { breakpoints: 3, ..config::TINY }` in a root directory | The serialized record                                      |
| `tl::Params { cached: false, ..P }` with the dependency `tilelink`                               | The serialized record                                      |
| `config::XLEN` with `lib/rocket/` as the root directory                                          | `(int 32)`: `pub` has no effect in the root                |
| `r::XLEN`, a private item of a dependency                                                        | `S003` at 1:4, "`XLEN` is private to the package `rocket`" |
| `NOPE`, and `TINY.breakpoints + true`                                                            | `S003` at 1:1, and `S010` at 1:1                           |

The rules:

- **The scope.** The argument evaluates in the file scope of the root, as `eval` does. In a root directory, a member item is `member::NAME`.
- **The same identity.** The value takes its typed use at the parameter type, as a literal does. `CSRFile(config::TINY_ROCKET_CONFIG)` thus gives the module of `instance c = CSRFile(config::TINY_ROCKET_CONFIG);`.
- **Errors.** A private item of a dependency is a usage error with exit code 2, as each fault of the text of a top selection is. A value of a wrong type is `S010` at 1:1, as `Core(1)` gives today. Each other error of the evaluation keeps the position of its source. No error code is new.
- **`cargo xtask sec`.** It passes the text of `top` to `silicon build`, and it reads the name of the top from the core design. It needs no change.

A path to a `const` item is the special case of a static expression. As a rule of its own it would exclude an enum variant and a literal with `..base`, and it would need a second resolver. Open question 1 keeps both options for the owner.

The frozen sides keep their tops: `rocket_flat.si` and `csr_flat.si` declare modules without parameters.

### 6. A field that guards hardware

A field of the record can select hardware with `comptime if`. The probes show three forms that work today:

- **Logic.** `comptime if (P.use_atomics)` and its `else` arm select statements. #966 uses it for the rows of A and M in the decode and for the alignment checks of C.
- **A child.** `comptime if (P.use_mul_div)` holds `instance div = muldiv::MulDiv(P.mul_unroll, P.div_unroll);`, and its `else` arm holds no child. Each arm binds each output. The configuration without the flag has no `MulDiv` module.
- **A port of a module.** `comptime if (P.use_atomics)` holds `output amo: Bool;` and its binding. The parent reads it inside the same `comptime if`. A read of the port of the configuration that lacks it is `S010` "has no public port".

**A field compare.** An enum field has no `==` (`S010`), so a field of an enum type selects with `match`. Two records compare with `==` in a `comptime if`, but no place of the library compares a whole record. `decode_completed` of `decode.si` is a fact of the reference of `TinyRocketConfig`. `Rocket` uses it only when the fields that the decode reads equal those of `TINY_ROCKET_CONFIG`: the four extension flags. A compare of the whole record would switch the decode netlist when only `lg_pause_cycles` changes, with no message. Each other configuration uses `decode`, the specified function.

**Out of scope: an optional field of a record port (G3).** Upstream bundles have fields that exist only for some configurations, for example the FPU and RoCC groups of #813. A record field cannot sit inside a `comptime if`. Today a module can split such a group into its own port inside a `comptime if`, or keep the field with a constant. Optional fields need their own ADR. Issue #1008 asks the question.

### 7. The library

`lib/rocket` moves to the record in the slices of section "The slices". Each slice is refactor-first: the record `TINY_ROCKET_CONFIG` gives each module the logic of today. Thus each `sec` pair keeps its result, and each vector file keeps its expected values.

The frozen flat forms of `tests/sec/designs/`:

- `rocket_flat.si` makes its children from the package. Its lines `r::CSRFile()` and `r::BreakpointUnit(1)` become `r::CSRFile(r::TINY_ROCKET_CONFIG)` and stay `r::BreakpointUnit(1)`. Its own logic keeps its literals, as its frozen rule says.
- `csr_flat.si` and `pmp_flat.si` read no value of `config.si`. They name a value of `config.si` in a comment only. They do not change.
- The wrappers `csr.si`, `csr_mutant.si`, `csr_records_mutant.si`, `rocket.si`, and `rocket_mutant.si` change their instance line only.

The pairs keep their maps. The tops of five pairs change: `csr_records`, `csr_records_pdr`, `rocket_records`, `rocket_records_pdr`, and `proven_pkg_rocket` name the record in their subject top (section 5).

The vector files of `tests/source/lib/rocket/` change their instance line: `csr.si`, `csr_trap.si`, `csr_ports.si`, `csr_constants.si`, `core.si`, `core_trap.si`, and `core_ports.si`. The expected values do not change, so each such line goes in a `test` commit after its code commit.

`lib/rocket/README.md` and the style guide change in the same slices. The tables of `CSRFile` and `Rocket` name the field of the record for each value. Section "The configuration of a package" of the style guide gets the rule of the record. A module reads `P.field`, and a member item takes `comptime P`. `config.si` holds the record, its named values, and the fixed values of the port.

### 8. The second configuration and its proof

The first slice with a second configuration is the slice of #968: `CSRFile` at 2 breakpoints and at 4 PMP entries. Its tests:

- **Vector files.** `csr_bp2.si` declares `const BP2: r::RocketParams = r::RocketParams { n_breakpoints: 2, ..r::TINY_ROCKET_CONFIG };`. `tselect` selects, and each trigger keeps its own `dmode`. `csr_pmp4.si` takes `n_pmps: 4`: one `pmpcfg`, and the TOR lock of the last entry. A model of the privileged specification gives the expected values, as for `csr.si` today. Both front ends run each file.
- **The mutants.** A mutant of the index arithmetic of `tselect` and of `pmpcfg` fails a vector file. The style guide asks for a test at a value that the reference does not have, as `arbiter_n3.si` does.
- **The pairs at `TINY_ROCKET_CONFIG`.** `csr_records` and `csr_records_pdr` keep `PASS`, with the frozen side unchanged. The new hardware of `tselect` is absent at one breakpoint, so the pair proves that the slice keeps the logic of the reference configuration.

No reference proves the second configuration. Chipyard has no class with these counts, and the repository holds no reference text. Open question 4 asks whether a scratch run of Chipyard at such a configuration comes next. A configuration of Chipyard that the port can take becomes a named value of `config.si`. It gets a pair against its reference by the recipe of #984.

`Rocket` takes its second configuration in the slice of #966: a record with `use_mul_div: false` has no `MulDiv`, and its decode rejects the rows of M. A vector file at `lg_pause_cycles: 3` tests the pause of a FENCE in the same slice.

## Alternatives considered

- **The package of constants (today).** One build has one configuration. Two cores of two configurations cannot exist in one design. A test at another value must change the package, so no vector file can run at it. The owner rejected it on 2026-12-31.
- **One package for each configuration.** The dependency map would list the package once for each configuration, each copy with its own `config.si`. Each copy is a separate `PackageId`, so the names do not collide. Each copy duplicates each module of the package, and the dependency map, not the source, chooses the configuration. A change of the library must then change each copy. Silicon has no package parameter, and this ADR adds none.
- **Single `comptime` parameters for each value.** `CSRFile(1, 8, 5, true, true, true, true, 1, 0, 0x800, 0x808)` has 11 positional arguments of three types. A swap of two `Nat` or two `Bool` values is silent, as ADR 0052 measured. Each parent repeats the list, and a new value changes each instance. The record gives each value a name and one place. The leaf modules keep their scalar parameters, because their upstream classes have them and their lists are short.
- **Implicit parameters, as `Parameters` of Chipyard (CDE).** Chipyard passes a map from keys to values through each module. A module reads a key, and a fragment of a configuration can change a key in a part of the hierarchy. Silicon does not take such a map:
  - **Static check.** A key of the map has its type at the lookup, and a missing key fails at elaboration of the module that reads it. A record field has its type at the declaration, and the record literal checks each field at the instance (`S007`, `S010`).
  - **A readable instance.** An instance line shows each value that the child reads: the whole record or the projection. A map hides what a module reads, and a change of the map at the top can change any module below.
  - **One proof for each instance.** The `InstantiationId` is the module and its arguments, and the name map shows them. A proof of an emitted module thus names its configuration. With an implicit map, the identity of a module is the set of keys that it read. That set is known only after elaboration.
  - **Rocket Chip itself** carries the core parameters as a case class inside the map. The record takes that case class and leaves the map out.
- **A default value for the parameter.** `CSRFile(comptime P: RocketParams = TINY_ROCKET_CONFIG)` would keep each instance and each top of today. A forgotten argument would then select `TinyRocketConfig` with no message. The language has no default value, and ADR 0052 rejected defaults in a record declaration for the same reason.
- **Wrapper modules for the tops (G1).** A module `TinyRocket()` in the package could make `Rocket(TINY_ROCKET_CONFIG)` and forward each port. The top of a pair would then be a wrapper, and each map would need the instance path of the core before each register leaf. Open question 1 compares the options.
- **A type alias with a parameter (G2).** It saves the parentheses of `pmp_index(P)`. Two items of `csr.si` need it. A `comptime fn` covers them, and the language change waits for a second use.

## Consequences

- Two instances of a module of `lib/rocket` with two configurations can exist in one design. Each configuration has its own emitted modules, and equal configurations share them.
- `config.si` holds the record `RocketParams`, the named value `TINY_ROCKET_CONFIG`, and the fixed values of the port with their guards.
- A vector file can test a module at a value that `TinyRocketConfig` does not have. #968 and #966 can close.
- The emitted names of `CSRFile` and `Rocket` become digest names. The name map gives the record of each.
- The front-end spec changes in section 8 only, for G1. The core IR, the core checker, the backend, and `cargo xtask sec` do not change.
- The Lean front end: the top selection of `Source/Cli.lean` parses each argument as an expression, and `evalText` evaluates it. `Source/Test/Elab.lean` pins the text of the usage error. The Rust front end: the same in `crates/driver/src/cli.rs` with `eval_source`, and in `crates/elab/src/lib.rs`, with the tests of `crates/driver/tests/cli.rs`. The code of `elab` stays in the subset of section 4.5.
- `srcgen`: no change. The generator makes tops with literal arguments, and the record mechanism exists. A literal is a static expression, so each generated top keeps its meaning. The rule `srcgen-size` keeps its margin: 71.6% at `d1629031` (ADR 0057), below its ceiling of 83%.
- Error codes: none is new, and none changes (rule `arch-codes`). The usage error of a top selection changes its text.

**Risks.**

- **Duplicate modules.** A field that a module does not read still gives it a new digest (section 4). Each digest of `CSRFile` or `Rocket` that a design uses needs its own proof.

- **The interplay with the rewrite of `Rocket` (#971).** Steps 1 to 8 of #971 change `core.si`. The slice of `Rocket` comes after step 8, so the two series do not edit the same lines.

- **The name of a module of the package changes with each new field.** A field added to the record renames `CSRFile` and `Rocket` in each design. No map names a module, so no test changes. A user of the emitted SystemVerilog must read the name map.

- **Generic records in `csr.si`.** `CSRState` and `CSRData` become generic. Each function that takes them gets `comptime P`. ADR 0043 lets each call leave `P` out, but a call with no argument of such a type must name it.

## The slices

Each slice stays at or below 1,500 changed lines outside test data. Each code commit comes before the `test` commit that changes an instance line or a top. No commit touches `lean/` and `crates/` together. The estimates come from the counts of section "Context", not from a draft.

| Slice | Content                                                                                                                                                                                                                                                                                                                                                   | Done criteria and tests                                                                                                                                                                       | Estimate                        |
| ----- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------- |
| 1     | Acceptance by the owner                                                                                                                                                                                                                                                                                                                                   | Only the status line of this ADR changes                                                                                                                                                      | 1 line                          |
| 2     | The spec, section 8: a static expression as a top argument (G1). Prose only                                                                                                                                                                                                                                                                               | `just ci` passes with `doc-sentence-lines`. No file below `lean/`, `crates/`, or `tests/` changes                                                                                             | 20 to 60 lines                  |
| 3     | `feat(lean)`, then `feat(driver)` and `feat(elab)`: the top selection of both front ends, through the evaluator of `eval`. `test`: one-file roots in `tests/source/elab/` with a top of a constant, a record literal with `..base`, and an enum variant, and the usage errors in `crates/driver/tests/cli.rs`                                             | `just ci` passes. Both front ends give the same bytes for each new file                                                                                                                       | 100 to 300 lines                |
| 4     | `refactor(lib)`: `config.si` gets `RocketParams` and `TINY_ROCKET_CONFIG`. `CSRFile` takes `P`, and its items take `comptime P` (section 3). `Rocket` makes `csr::CSRFile(config::TINY_ROCKET_CONFIG)`. `test`: the instance lines of section 7 for `CSRFile`, and the tops of `csr_records` and `csr_records_pdr`. Needs the guard fix of #999 on `main` | `just ci` passes. `csr_records` and `csr_records_pdr` keep `PASS`, and their mutants keep `FAIL`. No map line and no expected value change                                                    | 200 to 350 lines, 20 test lines |
| 5     | `refactor(lib)`: `Rocket` takes `P` and gives its children the record or a field (section 3). `config.si` loses the moved constants. The README and the style guide. `test`: the instance lines and the tops for `Rocket`, also `rocket_flat.si`                                                                                                          | `just ci` passes. `rocket_records` keeps `PASS` by `smtbmc yices` below 60 s, and `rocket_records_mutant` keeps `FAIL`. No `config::BREAKPOINTS` and no `config::PMP_ENTRIES` stays in `lib/` | 150 to 300 lines, 20 test lines |
| 6     | `feat(lib)`, #968: `tselect` for more than one breakpoint. The guard of one breakpoint goes. `test`: `csr_bp2.si` and `csr_pmp4.si`                                                                                                                                                                                                                       | The criteria of #968. The two vector files pass in both front ends. `csr_records` keeps `PASS` at `TINY_ROCKET_CONFIG`                                                                        | 150 to 350 lines, test data     |
| 7     | `feat(lib)`, #966 and step 9 of #971: the decode, the expander, and the instance of `MulDiv` read the extension flags. The guard of the flags in `csr.si` goes. `test`: vector files at another flag and at `lg_pause_cycles: 3`                                                                                                                          | The criteria of #966. `rocket_records` keeps `PASS`                                                                                                                                           | 150 to 300 lines, test data     |

Slice 4 can come before slices 2 and 3 only with the wrapper of open question 1. Slices 6 and 7 are independent of each other.

### Cost

- **Test time.** Elaboration of `Rocket` takes 0.10 s in `silicon` and 0.30 s in `silicon-check`. The time of a vector file is in the cycles of `run`. Before pull request #972, `core.si` took 255 s and `core_trap.si` 228 s. LSF job 29975936 measured the debug build at `acd36824`, as `just test` runs it. `core.si` took 10.3 s, `core_trap.si` 8.8 s, and `core_ports.si` 4.0 s. The four `csr*.si` files took 2.2 s to 3.4 s. A new vector file of `CSRFile` thus adds some seconds, and one of `Rocket` about 10 s for 600 cycles. Slice 7 measures its file.
- **The cap of the tag oracle.** The oracle of `crates/elab/src/tests_tags.rs` skips the files with a package in `check`, `elab`, `run`, and `corpus`, and `main` is at its cap of 25 (#720). The vector files of slices 4 to 7 go to `tests/source/lib/rocket/`, which the oracle does not read. The files of slice 3 are one-file roots without a package in `tests/source/elab/`. No slice moves the cap.
- **The `sec` time gate.** `rocket_records` stays at `TINY_ROCKET_CONFIG`. Elaboration folds each field into a constant, so the solver sees the netlist of today. Its time under `smtbmc yices` stays below its gate of 60 s. This ADR did not run the pair after the change.
- **A proof against a reference for each configuration.** Each configuration of Chipyard that joins the port needs its own pair. The pair of `Rocket` against `TinyRocketConfig` takes 278 s by `abc pdr` today (#984).

## Open

Claims that this ADR did not verify:

- **The sizes of the slices.** They come from counts of reads, not from a draft.
- **The time of `rocket_records` after slice 5.** The ADR expects no change, because the netlist does not change.
- **`PMPChecker` in the tile.** The users of `PMPChecker` are the TLBs of the tile, which the port does not have yet (#678). The rule of section 3 applies when they come.
- **Upstream names.** The comments of the record name the upstream parameters, as the README does today. This ADR did not read them again in the upstream source.

## Questions for the owner

1. **The top of a pair for a configuration (G1).**

   ```text
   (a) top = "CSRFile(config::RocketParams { n_breakpoints: 2, ..config::TINY_ROCKET_CONFIG })"
       a static expression, evaluated as `silicon eval` evaluates one
   (b) top = "CSRFile(config::TINY_ROCKET_CONFIG)"   only a path to a const item
   (c) top = "TinyCSRFile()"                         a wrapper module in the package
   ```

   Background: the top selection takes only literals, and five pairs need a record. (a) reuses the evaluator of `eval` in both front ends. (b) needs its own resolver and excludes an enum variant and `..base`. (c) needs no language change. But each configuration needs a wrapper that forwards each port. Each map then needs the instance path before each register leaf. Recommendation: (a).

2. **The values in the record.**

   ```text
   (a) the values that the port takes at more than one value (section 2); XLEN and the widths stay constants
   (b) each value of config.si, also XLEN, PADDR_BITS, CORE_TAG_BITS, and DCACHE_PORTS
   ```

   Background: (b) makes each record of the package that holds an `XWord` generic, for example `CSRAccess`, `FrontendReq`, and the records of `hellacache.si`. Each function that takes one then needs `comptime P`. The port takes one value of each, because RV64 and virtual memory are not ported. Recommendation: (a). #1007 moves `XLEN` into the record with the port of RV64.

3. **The names.**

   ```text
   record:  (a) RocketParams          (b) RocketCoreParams      (c) Config
   value:   (a) TINY_ROCKET_CONFIG    (b) TINY_ROCKET           (c) TINY
   fields:  (a) n_breakpoints, n_pmps, use_mul_div   (upstream names in snake_case)
            (b) breakpoints, pmp_entries, muldiv     (the constant names of today in lower case)
   ```

   Background: the record holds values of the core, of the tile, and of the debug module, so `RocketCoreParams` is too narrow. The style guide keeps upstream names for the fields of a record. Recommendation: (a), (a), and (a). `TINY_ROCKET_CONFIG` is the Chipyard class name, so a search for one finds the other.

4. **A reference for a second configuration.**

   ```text
   (a) vectors from a model only, as #968 asks
   (b) also a scratch run of Chipyard at a configuration with 2 breakpoints and 4 PMP entries,
       with its digests in the repository (#984), and a pair against it
   ```

   Background: no Chipyard class has these counts, and the three references are RV32 Tiny and two RV64 configurations. (b) proves the index arithmetic against upstream. It costs a custom class of Chipyard and a run of the generator. Recommendation: (a) now. (b) comes with the recipe of #984, when a runner holds the reference.

5. **The type of an address field.**

   ```text
   (a) mtvec_init: Nat, debug_entry: Nat, debug_exception: Nat     converted at use: UInt[config::XLEN](P.mtvec_init)
   (b) mtvec_init: XWord, ...                                      the type of the CSR
   ```

   Background: a field of type `XWord` ties the record to the constant `XLEN`. Each Chipyard reference other than `TinyRocketConfig` is RV64. The probe `r08_nat_field.si` of the review converts a `Nat` field at its use at 32 and at 64 bits. Recommendation: (a). The record then needs no change of type when `XLEN` joins it (#1007).

6. **How a module takes the record.**

   ```text
   CSRFile, Rocket:  (a) the whole record: CSRFile(P)        (b) only the fields that each reads
   leaves:           (a) scalars as today: MulDiv(8, 1)      (b) the record: MulDiv(P)
   decode_completed: (a) when the four extension flags equal those of TINY_ROCKET_CONFIG
                     (b) when P == TINY_ROCKET_CONFIG
   ```

   Background: with the whole record, a field that `CSRFile` does not read still gives a second `CSRFile` module with an equal body (section 4). Each digest needs its own proof. Fields for each module give one module for each set of values that it reads. But each parent repeats the list, and each new read changes each instance. The leaves keep their names and their vector files with scalars. A compare of the whole record would switch the decode netlist when only `lg_pause_cycles` changes. Recommendation: (a), (a), and (a), decided here and shown with the cost.

## Decided here

- A module that reads more than one value of the record takes the whole record (open question 6). A field that it does not read can thus give a duplicate module. A leaf module keeps its scalar parameters of today and its names.
- The record is flat, with no projection record, until a second module takes the same group.
- The library names only configurations of Chipyard. A test writes its own configuration with `..r::TINY_ROCKET_CONFIG`.
- No default value for a module parameter, and no name field in the record.
- A type alias with a parameter is not added. A `comptime fn` returns the type.
- The emitted names keep the digest form of the spec. The name map is the way from a name to its configuration.
- `decode_completed` serves only the extension flags of `TINY_ROCKET_CONFIG`. Each other configuration uses `decode`.
- The record has no field of type `XWord`: an address is a `Nat`, converted at its use (open question 5).
- The guard of `tests/sec/chipyard` keeps each argument digest (#999).
- An optional field of a record port is out of scope. #1008 asks for its ADR.
- No error code is new.
