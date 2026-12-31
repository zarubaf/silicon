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
    // `mtvecInit`, and `debugEntry` and `debugException` of the debug module.
    mtvec_init: XWord,
    debug_entry: XWord,
    debug_exception: XWord,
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
- **No name field.** A field of type `String` would show the name of the configuration in the name map. The values already identify the configuration, and a name field can disagree with them.

### 2. The values that stay constants of `config.si`

These values shape the types of many members, and the port takes one value of each:

| Value                           | Why it stays                                                                                                                                      | What frees it                                  |
| ------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------- |
| `XLEN`, `XWord`                 | About 170 reads, and the type of most records of the package. RV64 needs the word operations of `RocketALU` and `MulDiv` (#813). A guard keeps 32 | The port of RV64, under a new issue            |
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

**What a child gets.** A module keeps the parameters of its upstream class. Thus the parent gives a child the record or a projection, by one rule:

| Child                                             | Upstream class                                         | Instance in `Rocket`                                  |
| ------------------------------------------------- | ------------------------------------------------------ | ----------------------------------------------------- |
| `CSRFile`                                         | Reads the core parameters of its context               | `csr::CSRFile(P)`                                     |
| `BreakpointUnit`                                  | `BreakpointUnit(n)`                                    | `breakpoint::BreakpointUnit(P.n_breakpoints)`         |
| `MulDiv`                                          | `MulDiv(cfg, width)` and more                          | `muldiv::MulDiv(P.mul_unroll, P.div_unroll)`          |
| `PMPChecker`                                      | `PMPChecker(lgMaxSize)`, with the count of its context | `pmp::PMPChecker(P.n_pmps)`, by the users of the tile |
| `IBuf`, `RocketALU`, `RVCExpander`, `LLWBArbiter` | Read no value of the record                            | No parameter, as today                                |

Thus the leaf modules keep their readable names, for example `BreakpointUnit$1` and `MulDiv$8$1`, and their pairs and vector files do not change. A projection record of a few fields is not taken: no second module needs the same group (YAGNI).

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
- **A reader finds the configuration in the name map.** The line of the module holds the record with each value. `silicon names` and `silicon-check names` print it.
- **The `sec` maps do not change.** A map names ports, register leaves, and instance paths, never a module name. A `child` line compares the texts of the two child modules, and both sides elaborate the same instantiation. The lines of `tests/inventory/sec.txt` quote leaf names, so they keep their text.
- **The LEC inventory does not change.** `tests/inventory/lec.txt` names the files of the core corpus, and no module of `lib/rocket`.

### 5. The top of a pair: a constant as a top argument (G1)

A top selection takes a module name and literal arguments (front-end spec, section 8). This ADR extends the argument forms by one: a path to a `const` item. The path resolves in the item scope of the member that declares the top module. Thus `csr_records` names its subject top `CSRFile(config::TINY_ROCKET_CONFIG)`, and a one-file root names `Core(TINY)`.

The rules:

- **A constant, not an expression.** The argument is a name or a path of a `const` item. Other expressions stay a usage error, so a top selection stays a short text in a pair file.
- **The same identity.** The argument takes its typed use at the parameter type, as a literal does. `CSRFile(config::TINY_ROCKET_CONFIG)` thus gives the module of `instance c = CSRFile(config::TINY_ROCKET_CONFIG);`.
- **Errors.** A path that names no `const` item is the usage error of today, with exit code 2. Its text changes from "literal arguments" to "literal or constant arguments". No error code is new.
- **`cargo xtask sec`.** It passes the text of `top` to `silicon build`, and it reads the name of the top from the core design. It needs no change.

The frozen sides keep their tops: `rocket_flat.si` and `csr_flat.si` declare modules without parameters. Open question 1 gives the alternative.

### 6. A field that guards hardware

A field of the record can select hardware with `comptime if`. The probes show three forms that work today:

- **Logic.** `comptime if (P.use_atomics)` and its `else` arm select statements. #966 uses it for the rows of A and M in the decode and for the alignment checks of C.
- **A child.** `comptime if (P.use_mul_div)` holds `instance div = muldiv::MulDiv(P.mul_unroll, P.div_unroll);`, and its `else` arm holds no child. Each arm binds each output. The configuration without the flag has no `MulDiv` module.
- **A port of a module.** `comptime if (P.use_atomics)` holds `output amo: Bool;` and its binding. The parent reads it inside the same `comptime if`. A read of the port of the configuration that lacks it is `S010` "has no public port".

**A field compare.** An enum field has no `==` (`S010`), so a field of an enum type selects with `match`. Two records compare with `==` in a `comptime if`. One place needs it: `decode_completed` of `decode.si` is a fact of the reference of `TinyRocketConfig`. `Rocket` uses it only when `P == config::TINY_ROCKET_CONFIG`. Each other configuration uses `decode`, the specified function.

**Out of scope: an optional field of a record port (G3).** Upstream bundles have fields that exist only for some configurations, for example the FPU and RoCC groups of #813. A record field cannot sit inside a `comptime if`. Today a module can split such a group into its own port inside a `comptime if`, or keep the field with a constant. Optional fields need their own ADR and a new issue. This ADR does not open the issue.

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
- **Wrapper modules for the tops (G1).** A module `TinyRocket()` in the package could make `Rocket(TINY_ROCKET_CONFIG)` and forward each port. The top of a pair would then be a wrapper, and each map would need the instance path of the core before each register leaf. Open question 1 compares the two.
- **A type alias with a parameter (G2).** It saves the parentheses of `pmp_index(P)`. Two items of `csr.si` need it. A `comptime fn` covers them, and the language change waits for a second use.

## Consequences

- Two instances of a module of `lib/rocket` with two configurations can exist in one design. Each configuration has its own emitted modules, and equal configurations share them.
- `config.si` holds the record `RocketParams`, the named value `TINY_ROCKET_CONFIG`, and the fixed values of the port with their guards.
- A vector file can test a module at a value that `TinyRocketConfig` does not have. #968 and #966 can close.
- The emitted names of `CSRFile` and `Rocket` become digest names. The name map gives the record of each.
- The front-end spec changes in section 8 only, for G1. The core IR, the core checker, the backend, and `cargo xtask sec` do not change.
- The Lean front end: the top selection of `Source/Cli.lean` takes a path, and the evaluation of the top resolves it as a `const` item. `Source/Test/Elab.lean` pins the text of the usage error. The Rust front end: the same in `crates/driver/src/cli.rs` and `crates/elab/src/lib.rs`, with the tests of `crates/driver/tests/cli.rs`. The code of `elab` stays in the subset of section 4.5.
- `srcgen`: no change. The generator makes tops with literal arguments, and the record mechanism exists. The rule `srcgen-size` keeps its margin: 71.6% at `d1629031` (ADR 0057), below its ceiling of 83%.
- Error codes: none is new, and none changes (rule `arch-codes`). The usage error of a top selection changes its text.

**Risks.**

- **The interplay with the rewrite of `Rocket` (#971).** Steps 1 to 8 of #971 change `core.si`. The slice of `Rocket` comes after step 8, so the two series do not edit the same lines.
- **The name of a module of the package changes with each new field.** A field added to the record renames `CSRFile` and `Rocket` in each design. No map names a module, so no test changes. A user of the emitted SystemVerilog must read the name map.
- **Generic records in `csr.si`.** `CSRState` and `CSRData` become generic. Each function that takes them gets `comptime P`. ADR 0043 lets each call leave `P` out, but a call with no argument of such a type must name it.

## The slices

Each slice stays at or below 1,500 changed lines outside test data. Each code commit comes before the `test` commit that changes an instance line or a top. No commit touches `lean/` and `crates/` together. The estimates come from the counts of section "Context", not from a draft.

| Slice | Content                                                                                                                                                                                                                                                                                                            | Done criteria and tests                                                                                                                                                                       | Estimate                        |
| ----- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------- |
| 1     | Acceptance by the owner                                                                                                                                                                                                                                                                                            | Only the status line of this ADR changes                                                                                                                                                      | 1 line                          |
| 2     | The spec, section 8: a constant as a top argument (G1). Prose only                                                                                                                                                                                                                                                 | `just ci` passes with `doc-sentence-lines`. No file below `lean/`, `crates/`, or `tests/` changes                                                                                             | 20 to 60 lines                  |
| 3     | `feat(lean)`, then `feat(driver)` and `feat(elab)`: the top selection of both front ends. `test`: a file with a top `M(K)` for each form and the usage error of a path to no constant                                                                                                                              | `just ci` passes. Both front ends give the same bytes for each new file                                                                                                                       | 200 to 500 lines                |
| 4     | `refactor(lib)`: `config.si` gets `RocketParams` and `TINY_ROCKET_CONFIG`. `CSRFile` takes `P`, and its items take `comptime P` (section 3). `Rocket` makes `csr::CSRFile(config::TINY_ROCKET_CONFIG)`. `test`: the instance lines of section 7 for `CSRFile`, and the tops of `csr_records` and `csr_records_pdr` | `just ci` passes. `csr_records` and `csr_records_pdr` keep `PASS`, and their mutants keep `FAIL`. No map line and no expected value change                                                    | 200 to 350 lines, 20 test lines |
| 5     | `refactor(lib)`: `Rocket` takes `P` and gives its children the record or a field (section 3). `config.si` loses the moved constants. The README and the style guide. `test`: the instance lines and the tops for `Rocket`, also `rocket_flat.si`                                                                   | `just ci` passes. `rocket_records` keeps `PASS` by `smtbmc yices` below 60 s, and `rocket_records_mutant` keeps `FAIL`. No `config::BREAKPOINTS` and no `config::PMP_ENTRIES` stays in `lib/` | 150 to 300 lines, 20 test lines |
| 6     | `feat(lib)`, #968: `tselect` for more than one breakpoint. The guard of one breakpoint goes. `test`: `csr_bp2.si` and `csr_pmp4.si`                                                                                                                                                                                | The criteria of #968. The two vector files pass in both front ends. `csr_records` keeps `PASS` at `TINY_ROCKET_CONFIG`                                                                        | 150 to 350 lines, test data     |
| 7     | `feat(lib)`, #966 and step 9 of #971: the decode, the expander, and the instance of `MulDiv` read the extension flags. The guard of the flags in `csr.si` goes. `test`: vector files at another flag and at `lg_pause_cycles: 3`                                                                                   | The criteria of #966. `rocket_records` keeps `PASS`                                                                                                                                           | 150 to 300 lines, test data     |

Slice 4 can come before slices 2 and 3 only with the wrapper of open question 1. Slices 6 and 7 are independent of each other.

### Cost

- **Test time.** Elaboration of `Rocket` takes 0.10 s in `silicon` and 0.30 s in `silicon-check` today. A new configuration elaborates its own modules once in each file that uses it. Each new vector file thus adds less than one second to the source suites, an estimate.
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
   (a) top = "CSRFile(config::TINY_ROCKET_CONFIG)"     a constant as a top argument
   (b) top = "TinyCSRFile()"                           a wrapper module in the package
   ```

   Background: a pair names its top in the top selection, and the top selection takes only literals. Five pairs need a record. (a) changes section 8 of the spec and both front ends, slices 2 and 3. (b) needs no language change, but each configuration needs a wrapper for each top module that forwards each port. Each map of the core then needs the instance path before each register leaf. Recommendation: (a). It is small, it serves each later configuration, and the maps stay.

2. **The values in the record.**

   ```text
   (a) the values that the port takes at more than one value (section 2); XLEN and the widths stay constants
   (b) each value of config.si, also XLEN, PADDR_BITS, CORE_TAG_BITS, and DCACHE_PORTS
   ```

   Background: (b) makes each record of the package that holds an `XWord` generic, for example `CSRAccess`, `FrontendReq`, and the records of `hellacache.si`. Each such record then needs `[P]` at each use, and each function that takes one needs `comptime P`. The port takes one value of each of these, because RV64 and virtual memory are not ported. Recommendation: (a). The port of RV64 moves `XLEN` with its readers, under a new issue.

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

## Decided here

- A module that reads more than one value of the record takes the whole record. A module keeps the parameters of its upstream class, so the leaf modules keep their scalar parameters and their names.
- The record is flat, with no projection record, until a second module takes the same group.
- The library names only configurations of Chipyard. A test writes its own configuration with `..r::TINY_ROCKET_CONFIG`.
- No default value for a module parameter, and no name field in the record.
- A type alias with a parameter is not added. A `comptime fn` returns the type.
- The emitted names keep the digest form of the spec. The name map is the way from a name to its configuration.
- `decode_completed` serves only `TINY_ROCKET_CONFIG`. Each other configuration uses `decode`.
- An optional field of a record port is out of scope. A separate ADR decides it.
- No error code is new.
