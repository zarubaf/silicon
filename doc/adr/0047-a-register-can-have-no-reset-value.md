# 47. A register can have no reset value with `= _`, and its start value is free

- Status: accepted, partly superseded by ADR 0056
- Date: 2026-12-25

## Context

Each `reg` of a Silicon source has a reset value today. The reference Verilog of Chipyard does not follow this rule. Below `ChipTop` of `TinyRocketConfig`, without the monitors, about 87% of the 14,816 register bits have no reset (#766).

A port of such a design that is equal cycle by cycle needs a register without a reset value. A reset value that the reference does not have changes the behavior. The queue experiment of [the Chipyard equivalence design](../design/2026-12-22-chipyard-equivalence.md), section 11.3, shows it. A second reset clears the storage of the port, and the reference keeps its word. No power-on witness hides this difference (section 4.4 of that design).

The owner approved the feature on 2026-12-25 in #696. The decision of the owner has three parts:

- The language gets a register without a reset value.
- Its power-on value is a free value that does not change during the run. The register keeps that value until its first write.
- This agrees with the free start state of the core IR and with the `power-on` rule of `cargo xtask sec`.

This ADR decides the syntax and the open items of #696. These are the test vectors (#693), the contracts, the Lean reference, and the slices.

### What exists today

The core IR has a register without a reset. Only the source language has none. Each fact below comes from `main` at `1a804270`.

| Layer              | Fact                                                                                                                                                                                                                                                                             |
| ------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Core grammar       | `(reg NAME (bits N) CLK reset?)`. The reset is optional (core IR spec, section 3.2).                                                                                                                                                                                             |
| Core decision D3   | "Synchronous reset is a primitive. The initial state is free."                                                                                                                                                                                                                   |
| Core Lean syntax   | `Core.Stmt.reg` has the field `reset : Option Reset` (`lean/Silicon/Core/Syntax.lean`).                                                                                                                                                                                          |
| Core Lean step     | `nextRegister` (`Core/Semantics/Expression.lean`) gives the next value for `reset = none`. `nextLocalState` (`Core/Semantics/State.lean`) applies it at an edge of the clock.                                                                                                    |
| Core Lean state    | `State` (`Core/Semantics/Step.lean`) is `LocalState`: one value of type `Value width` for each register cell. No definition fixes a start value.                                                                                                                                 |
| Core interpreters  | `Interp.zeroState` (`Core/Interp.lean`) gives the all-zero start. `Core/Main.lean` and `Core/Interp/Named.lean` use it. The Rust interpreter in `crates/core-ir/src/interp.rs` starts at zero too.                                                                               |
| Core vectors       | "The start state is all zero. This start state is a test convention, not semantics" (core IR spec, section 6.4.3).                                                                                                                                                               |
| Core corpus        | `tests/core/corpus/reg_state.sil`, `reg_self.sil`, and `reg_unread.sil` have registers without a reset. LEC and the differential tests read them.                                                                                                                                |
| Source grammar     | `resource = "reg", IDENT, ":", type_expr, [ domain_annotation ], "=", expr, ";"` (`doc/reference/SILICON_GRAMMAR.ebnf`). v0.1 section 4 says: "native reg retains mandatory synchronous reset".                                                                                  |
| Source Lean        | `Source.Stmt.reg` has the field `init : Expr` (`lean/Silicon/Source/Syntax.lean`). `RegDecl.init : Value` (`Source/Eval/Basic.lean`). `Flatten.lean` gives each leaf `some reset` in its loop over `b.regs`.                                                                     |
| Source Rust        | `Stmt::Reg { init: Expr }` (`crates/parse/src/ast.rs`). `RegDecl { init: Value }` (`crates/elab/src/eval/inst/design.rs`). `regs` in `crates/elab/src/flatten.rs` gives each leaf `reset: Some(Reset { .. })`.                                                                   |
| Source start state | "The initial state of a source design is free, as in section 5.2 of the core IR spec" (front-end spec, section 11.2). `run` starts at zero as a test convention.                                                                                                                 |
| Source memory      | A word of a `mem` has no reset. The response registers `m$0rdata` and `m$0rvalid` reset to 0. A reset cancels the write (front-end spec, section 7.6).                                                                                                                           |
| Contracts          | `Source/Actual.lean` maps `(reg n w c)` to `.reg default "n" w "c" none` already (contracts spec, section 5.1).                                                                                                                                                                  |
| Backend            | `crates/backend-circt/src/lower.rs` writes `seq.compreg` with an optional ` reset` part. `firtool` runs with `--disable-all-randomization` (`crates/backend-circt/src/verilog.rs`), so the Verilog has no `initial` process.                                                     |
| Name map           | "A register with no reset has `-` as `<reset>` and as `<value>`" (core IR spec, section 7.3). `NONE` in `crates/backend-circt/src/svnames.rs` writes it.                                                                                                                         |
| `cargo xtask sec`  | Each register bit has a free power-on value. A `power-on` line gives two registers one such value (Chipyard design, section 4.2). `xtask/src/sec/names.rs` rejects a register with no reset: "the source language has none until #696".                                          |
| `sec` inventory    | `FAIL silicon_reset_storage` (`tests/inventory/sec.txt`). Its `unit.si` gives the storage `st` the reset value 0, and the reference has no reset on it.                                                                                                                          |
| Simulation oracle  | Verilator runs with `--x-initial 0` (`xtask/src/svsim.rs`). This is the zero start of the interpreters.                                                                                                                                                                          |
| The identifier `_` | Both lexers give `_` as an identifier. Only a pattern and a binder treat it in a special way: `Parse.binder` and `Parse.pattern` in Lean, and `crates/parse/src/expr.rs` and `lower.rs` in Rust. Elsewhere, `_` is an ordinary name. No file of `tests/` and `lib/` declares it. |

### The diagnostic of today

A `reg` without `=` is `S001` in pass 1. Lean has `regReset` and `regResetText` in `Source/Parse.lean`. Rust has the same rule in `declaration` of `crates/parse/src/stmt.rs`. The row of section 6.2 of [the front-end spec](../design/2026-10-09-frontend.md) is:

| Code   | Case                           | Message                                                                                                    |
| ------ | ------------------------------ | ---------------------------------------------------------------------------------------------------------- |
| `S001` | Register without a reset value | a register has a reset value; write `= VALUE` here, where `VALUE` is the value of the register after reset |

The rule applies at a `;` or at the end of the file after the type or the domain. Each other token there gives `` expected `=` ``. A type that is a call keeps `` expected `=` `` too, because `reg r: UInt[8](0);` has a value in the wrong place. Eight files of `tests/source/parse/` pin these texts:

- `s001_reg_without_reset.si`, `s001_reg_without_reset_eof.si`, and `s001_reg_domain_without_reset.si` pin the text of the row.
- `s001_reg_value_present_angle.si`, `_call.si`, `_field.si`, `_second.si`, and `_space.si` pin `` expected `=` ``.

## Decision

### 1. Syntax: `reg r: T = _;`

A `reg` declaration with `= _` declares a register without a reset value. A `reg` without `=` stays an error. The grammar of the v0.1 proposal changes in one place:

```text
before: resource = "reg", IDENT, ":", type_expr, [ domain_annotation ], "=", expr, ";"
after:  resource = "reg", IDENT, ":", type_expr, [ domain_annotation ], "=", reset_value, ";"
        reset_value = "_" | expr ;   (* "_": the token after "=" is the identifier `_`, and the token after `_` is ";" *)
```

An example:

```text
module Hold() {
    input en: Bool;
    input d: UInt[4];
    output s: UInt[4];
    reg st: UInt[4] = _;
    st := if (en) { d } else { st };
    s := st;
}
```

The core IR of `st` is `(reg st (bits 4) clock$0clk)` and `(next st ...)`. It has no `reset` form.

The parser reads `= _ ;` as one form of the declaration. The `_` is then no expression, so no rule of an expression applies to it. The AST holds `init : Option Expr` with `none`. In each other place, `_` keeps its meaning of today. Thus `reg r: T = (_);` and `reg r: T = _ +% 1;` read a name `_`, which is `S003` when no declaration binds it. Spaces and comments can come between `=`, `_`, and `;`. `Print` writes ` = (_)` for a present value that is the name `_`, because ` = _` parses back as no value. Thus `parse_print` holds.

The options:

| Option                                                             | New tokens                 | Effect on the language                                                                                                                                      |
| ------------------------------------------------------------------ | -------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- |
| E. `reg r: T = _;` (recommended)                                   | None                       | `_` already means "no value here" in a pattern and a binder. A forgotten value stays `S001`. The form is no value, so it cannot occur inside an expression. |
| A. `reg r: T;`, no `=` value                                       | None                       | The source has the shape of the core `reg`, whose reset is optional. A `wire w: T;` has the same form. A forgotten `= 0` is valid source with no message.   |
| B. A word in the value position, for example `= free` or `= undef` | One keyword or one builtin | The word stands where a value stands, but it is no value. Then `(0, free)` and `if (c) { free } else { 0 }` need rules, or a special case rejects them.     |
| C. An attribute, for example `#[no_reset] reg r: T = 0;`           | `#`, `[`, and an attribute | The language has no attribute syntax. The form adds a syntax family for one use. `#[no_reset]` with a value is an illegal state that needs its own error.   |
| D. A second keyword, for example `state r: T;`                     | One keyword                | Two keywords name one primitive. Each rule on a `reg` (`S017`, `S018`, `S024`, `Reg[T]`) then needs a second case.                                          |

Option E is the recommendation. The language has no channel for a warning, so a silent default is a real risk. A user who forgets `= 0` writes a register that a reset does not clear. Simulation from the zero start hides the fault, because the register starts at 0. Under E, the user must write `= _` on purpose, and the source shows the choice.

Option A is the main rejected option, and it has a fair case. It follows two rules of the project: merge two concepts where they overlap, and add no token without need ([ADR 0041](0041-contract-clauses-are-contextual-words-of-a-signature.md), [ADR 0046](0046-a-receiver-call-can-name-its-function-by-a-path.md)). It is also the default of SystemVerilog and of Chisel (`Reg` against `RegInit`). Its only cost is the silent default. The owner can still choose A before the acceptance of this ADR. Then sections 8 and 9 take the text of option A that `Open` gives.

E adds no token and no concept, and it keeps `_` in its one meaning. E also changes one meaning. A source can bind the name `_` today, for example `let _ = 0;`. Under E, `reg r: T = _;` then means no reset, not the value of that binding. Such a source elaborates today, so it changes its meaning. `reg r: T = (_);` reads the binding. No file of `tests/` and `lib/` binds `_`, so no test changes.

### 2. Semantics in the 2-state model

The rules:

- **The start value.** Each core register of the design has one free value at power-on. A register of an aggregate type has one free value for each leaf. Each instance has its own values. The value does not change during the run.
- **The update.** At each edge of its clock, the register takes its next value. The reset of its domain has no effect on it. Without an edge, it keeps its value, as each register does (core IR spec, decision D13).
- **No `x`.** The language has no `x` value and no value for "unknown". A read of the register gives a real 2-state value in each cycle.

Thus the register keeps its start value until the first edge of its clock. A hold form such as `st := if (en) { d } else { st };` keeps it until the first edge with `en`. This is the "first write" of the owner decision.

A reset sets only the registers with a reset value, which include the response registers of a memory. A reset does not set a register without a reset value or a memory word. Such a register takes its next value also during a reset. Thus its value after a reset can depend on the start state and on the inputs of the reset steps. The domain keeps its reset input, because each domain has a clock and a reset (front-end spec, section 7.5). The other registers of the domain use it.

**An aggregate register.** The rule is all or none for each declaration. `reg r: T = v;` gives each leaf the reset constant of its part of `v`, as today. `reg r: T = _;` gives no leaf a reset. The source has no form for a partial value, and it gets none. `_` is no value, so `(0, _)` is no reset value either. A design that needs a reset on some fields declares two registers.

**A memory.** A `mem` already has a free start state. Its words have no reset, and `run` starts them at zero, as it starts the registers. A register without a reset value is thus the same concept as a word: one free value at power-on, then the writes. The response registers `m$0rdata` and `m$0rvalid` of a memory keep their reset to 0, because the `valid` pulse needs a defined value after a reset.

One difference stays on purpose. A reset cancels the write of a memory (front-end spec, section 7.6). A register without a reset value takes its next value also when the reset is 1. The queue counterexample needs this behavior: the reference stores a word while the reset is 1 (Chipyard design, section 4.4). A design that wants the rule of the memory writes `st := if (en && !reset()) { d } else { st };`.

### 3. The core IR and the Lean semantics

The core IR does not change. Its text, its checker, its semantics, and its theorems already cover a register without a reset:

- `Core.Stmt.reg` and `Typed.Equation.reg` carry `Option Reset`. `nextRegister` has the case `none`.
- `State` gives each register cell any value of its width. The start state of `step` is thus already free.
- `Interp.zeroState` stays the start of `run`. It is a test convention, not semantics (core IR spec, section 6.4.3).

No core theorem needs a new case. The theorems of section 6.3 of the core IR spec quantify over each state, or they fix the all-zero state as `canonicalize_sem` does. `lower_correct` covers each checked design, also a register without a reset.

The source side changes in these definitions of Lean. A search of `lean/Silicon/Source/` for `.reg` and `init` found each reader of the value of a source `reg`:

| Module                     | Change                                                                                                                                                          |
| -------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Source/Syntax.lean`       | `Stmt.reg` gets `init : Option Expr`.                                                                                                                           |
| `Source/Parse.lean`        | The `reg` case of `stmt` reads `= _ ;` as `none`. `regResetText` gets the new text of section 8.                                                                |
| `Source/Print.lean`        | The dump prints `init` with `Print.optionTo`, as an `Option` of section 11.1: `none` or `(some <value>)`. The source print writes ` = _` for `none`.            |
| `Source/Resolve.lean`      | The resolved `Stmt.reg` gets `init : Option Expr`, and its walk resolves the value only when it is present.                                                     |
| `Source/Check.lean`        | The `reg` case checks rule 5 of `S005` only for a present value.                                                                                                |
| `Source/Eval/Scan.lean`    | The `reg` case scans the value only when it is present.                                                                                                         |
| `Source/Eval.lean`         | For `none`, the `reg` case skips the evaluation, the copy, the settle, and the conformance of the value.                                                        |
| `Source/Eval/Basic.lean`   | `RegDecl.init` becomes `Option Value`.                                                                                                                          |
| `Source/Flatten.lean`      | The loop over `b.regs` gives `none` as the reset of each leaf of a register without a value. The response registers of a memory keep their reset.               |
| `Source/Proof/ParsePrint/` | `Tokens.lean`, `Erase.lean`, `Statement.lean`, `Run.lean`, and `Parse/Stmt.lean` get the case of `= _`. `parse_print` keeps its statement and its precondition. |
| `Source/Proof/Fuel/`       | The proofs follow the changed branches of `Eval` and `Flatten`. The statement of `eval_cost` does not change.                                                   |

`Source/Tags.lean` and `Source/Actual.lean` read the core `reg`, and they already handle `none`.

Two statements become weaker. Neither is a theorem today:

- **After a reset, the state is known.** Front-end spec, section 11.2, says: "A design that needs a defined start applies its reset". This stays true only for the registers with a reset value. After a reset, the outputs can now depend on the start state through a register without a reset value. They could already do so through a word of a memory.
- **Determinism of the outputs.** `solution_unique` and `interp_step` keep their statements: the outputs are a function of the state and the input. Over a run, the outputs are a function of the start state and the inputs. With a register without a reset value, this dependence can last after each reset.

The prose that states the stronger form changes in the spec slice. These are section 11.2 of the front-end spec and section 7 of [the contracts spec](../design/2026-12-19-contracts.md). Chapter 2 of the book changes in slice 5. The contracts spec says: "Each native register has a synchronous reset, so a clocked top always has a reset step". The second part stays true, because each clocked domain has a reset input.

### 4. A read before the first write

A read before the first write is valid, with no restriction, no lint, and no contract. It gives the free start value, which is a defined 2-state value.

The reasons:

- The reference designs read such registers. A queue of Chisel shows the data of an empty entry. Software can read a register of `rf_31x32` before a write (Chipyard design, section 13.2). A lint would fire on the designs that this feature exists for.
- "Before the first write" is a property of the reachable states, not of the text. A sound lint needs a reachability analysis, and a simple lint gives false alarms.
- `cargo xtask sec` already shows each output that reads an unpaired power-on value.

A diagnostic that names the outputs that read a start value is a possible later tool. Section 13.2 of the Chipyard design calls it a taint. No such tool comes with this ADR.

### 5. Test vectors and the reference interpreter

The vector format does not change, and the interpreters keep the all-zero start. Both front ends run the same core IR through interpreters that start at zero. Thus their outputs stay equal byte for byte.

The rules:

- **The start value of `run`.** `run` starts each register and each memory word at zero, also a register without a reset value. Lean uses `Interp.zeroState`, and Rust uses the start of `crates/core-ir/src/interp.rs`. This is the test convention of today (front-end spec, section 11.2).
- **The meaning of a vector file.** A vector file is evidence for the zero start state only. An output that reads a register without a reset value before its first edge shows 0 in the vectors. The semantics leaves that output free.
- **The comparison.** The suites compare the `out=` lines byte for byte, as today. The emitted files run under Verilator with `--x-initial 0`, which gives the same zero start.

A design with a register without a reset value joins the set of designs that depend on the zero start. A reset step at the start of its vectors does not remove it from that set, because the reset does not set the register. The Chipyard design (section 13.5, decision 3) says that "the vectors of #693 must start with a reset". That rule is not enough for such a design.

The mark is the mark of option 1 of #693, which each design with a memory needs too. The random start run of #693 does not exist yet. Until it exists, `doc/guide/testing.md` names each test of this feature as a design that depends on the zero start. #693 then gives the mark its form, and it counts these designs with the others.

The rejected options:

- **The vector file carries the start value.** It needs a name for each core register leaf of each instance, and a new field in both vector parsers. A vector then states a value that the semantics leaves free. No test needs a start value other than zero now.
- **A mark for a free output in a step** (option 3 of #693). It is the right form for the random start, so #693 decides it. This ADR needs no new form.

Each new test of the feature in `tests/source/run/` reads the register before its first edge in one step. Its vectors show the 0 of the convention there. Thus the agreement of the two interpreters and of Verilator covers that read.

### 6. The backend

A register without a reset value lowers to `seq.compreg %next, %clk : iW`, with no ` reset` part. `firtool` writes an `always_ff` process with no reset branch, and with no `initial` process. The core corpus has such registers today.

- **A 4-state simulator.** A simulator with 4 states shows `x` for the register until its first edge. The `x` spreads through the logic. The 2-state claim still holds, because Silicon defines the meaning, and that meaning has no `x`. Each `x` bit stands for an unknown value of the free start. A 4-state simulator is not an oracle of the 2-state semantics. The emitted text uses `?:` for a `mux`. With an `x` condition, `?:` merges its two operands bit by bit: a bit that differs becomes `x`, also where each 2-state choice gives a known value. Also, `r ^ r` gives `x`, but each 2-state value of `r` gives 0.
- **The name map.** The row of the register in `PREFIX.svnames` has `-` as `<reset>` and as `<value>`. The format already has this form.
- **LEC.** `cargo xtask lec` keeps register correspondence. The edge gate gives the register the next value `mux(edge, next, self)` with no reset inside the `mux` (ADR 0039). The core corpus checks this form today.
- **Translation validation.** `silicon-check` reads the core text, which has the form today. Nothing changes.
- **`cargo xtask sec`.** Slice 3 of section 9 changes `xtask/src/sec/names.rs`. Then a `names = true` pair gives such a register a `shared` pair. The two sides share one power-on value (Chipyard design, section 4.7).

### 7. Contracts

The actual machine is the core `step` of the design, and `Source/Actual.lean` already writes `none` for a register without a reset. Thus the contracts need no new form.

A certificate gives the after-reset guarantee only (contracts spec, section 7). The obligations need equal outputs in each cycle after a reset, from each actual state. `reset_spec` gives one fixed start of the specification. Take a design whose output can show the value of a register without a reset value after a reset. Two start states then give two output traces, and one specification trace cannot equal both. `Cycle.trace` makes `A.run (A.next a r) is` equal to `S.run S.start is`, independent of `a` and of the reset input `r`. Take two actual states `a` and `a'`, two reset inputs `r` and `r'`, and a list `is` that the specification allows from `S.start`. When `A.run (A.next a r) is` and `A.run (A.next a' r') is` differ, the design has no certificate for that specification.

The queue of slice 4 is such a design: it shows the data of an empty entry. Thus it cannot get a certificate. A design whose outputs never show such a value can still get one. Its relation `R` must then leave the value of that register free.

[ADR 0041](0041-contract-clauses-are-contextual-words-of-a-signature.md) is still `proposed`. Its clauses read only ports, never a register. An `ensures` clause over an output that reads such a register cannot have a proof. A contract that holds only after the first write needs another form of claim. It waits for ADR 0041 and for a use.

### 8. Error codes

No code is new, and no code goes away. The rule `arch-codes` thus sees no change. One text of section 6.2 of the front-end spec changes:

| Code   | Case                           | Before                                                                                                     | After                                                                                                                                     |
| ------ | ------------------------------ | ---------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------- |
| `S001` | Register without a reset value | a register has a reset value; write `= VALUE` here, where `VALUE` is the value of the register after reset | a register needs `= VALUE` here, where `VALUE` is the value of the register after reset; write `= _` for a register without a reset value |

Each other rule of a `reg` stays. A token after the type or the domain that is not `in`, `=`, `;`, or the end of the file gives `` expected `=` ``. A type that is a call keeps `` expected `=` ``. A register in a combinational module is `S017`. A register without exactly one `:=` is `S018`. A register without a domain in a module with two or more domains is `S024`.

Of the eight files of `tests/source/parse/`, three change and five stay:

| File                                                                                             | Change                                         |
| ------------------------------------------------------------------------------------------------ | ---------------------------------------------- |
| `s001_reg_without_reset.si`, `s001_reg_without_reset_eof.si`, `s001_reg_domain_without_reset.si` | The `expected-message` line gets the new text. |
| `s001_reg_value_present_angle.si`, `_call.si`, `_field.si`, `_second.si`, `_space.si`            | None.                                          |

The rule `spec-texts` reads the row and the literals of both front ends in both directions. Thus the new text changes in one pull request with the code and the three pins (section 9, slice 3).

### 9. The slices

Each slice is below 1,500 changed lines. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`).

1. **The spec.** One pull request with prose only:

   - Front-end spec: the departures of section 1, the `reg` rules of section 5.6, and the notes of section 6.2 on `= _`.
   - Front-end spec: the rows of section 7.5, the dump of section 11.1, and the start state of section 11.2.
   - The history of the front end: decision row F81.
   - Contracts spec: the sentences of section 7.
   - [The Chipyard design](../design/2026-12-22-chipyard-equivalence.md): decision 3 of section 13.5 and the sentence of section 10 that the vectors must start with a reset. Each gets the statement that a reset step does not remove the dependence on the zero start.
   - The row "Register without a reset value" keeps its old text, because the code still has it.
   - Done: `just ci` passes, with `doc-sentence-lines` and `spec-texts`. No file below `lean/`, `crates/`, or `tests/` changes.

2. **Acceptance.** The owner sets this ADR to `accepted`. Done: the status line says `accepted`, and no other line of the ADR changes.

3. **The implementation.** One pull request with these commits, in order:

   1. Lean code: the modules and the proofs of section 3. The same commit changes the text of the row in the front-end spec. `lake build` passes with no `sorry`.
   2. Lean tests: the new cases of `lean/Silicon/Source/Test/`.
   3. Rust code: `crates/parse` (`ast.rs`, `stmt.rs`, `lower.rs`, `dump.rs`), `crates/resolve/src/walk.rs`, and `crates/typeck/src/walk.rs`. Also `crates/elab` (`scan.rs`, `eval/inst/stmt.rs`, `eval/inst/design.rs`, `flatten.rs`). Each of them reads the value of a source `reg` today. Then commit 3b: the Rust test expectations of `crates/parse/src/dump.rs`, in a commit of their own, because the dump of each `reg` changes.
   4. `srcgen`: `reset_value` in `crates/srcgen/src/lift.rs` lifts a core register with `reset: None` to `= _`, in place of `Unsupported::Reset`. The lift stays within the rule `srcgen-size`. Then `diff-si` covers the feature.
   5. Source expectations: the three pins of section 8. New files in `tests/source/run/` cover a scalar, an aggregate, a domain annotation, and two instances. `doc/guide/testing.md` names them as designs that depend on the zero start (section 5).
   6. `xtask`: `side` in `xtask/src/sec/names.rs` takes the reset of the side from the registers today, with `resets.first()`. A `-` row breaks this, and a hierarchy with only such registers has no reset to find. The new rule skips each `-` row, and it takes the reset from the pair file when no register has one. The module comment and the testing guide lose "a register with no reset is a fault until #696".
   7. `sec` expectations: `tests/sec/designs/unit.si` declares `reg st: UInt[4] = _;`, and its comment and the comment of `tests/sec/silicon_reset_storage/pair.toml` lose the reference to #696. The line `silicon_reset_storage` of `tests/inventory/sec.txt` becomes `PASS`. `self_names` reads the same `unit.si`. Its line changes only if its pairs change.

   Done: `just ci` passes. `silicon build` of `reg r: UInt[8] = _;` gives `(reg r (bits 8) clock$0clk)` with no `reset` form. Its `PREFIX.svnames` row has `-` twice. Both front ends give equal core text and equal vectors for each new file. `diff-si` lifts designs with a register without a reset.

4. **The first end-to-end proof: the queue of the pilot.** This is the done criterion of #696. The FIFO of the pilot (#666), `Queue2_TLBundleD_a32d8s1k1z4u`, is written in Silicon with its storage as registers with `= _`. Done: it passes `cargo xtask sec` against the reference Verilog of `TinyRocketConfig` with no restriction: a `PASS`, with no `EXEMPT` and no reset value that the reference does not have. A mutant of the data in a full queue gives `FAIL`. The place of the reference text follows #666 and #673.

5. **The book.** Chapter 2 gets an example of a register without a reset value, under `tests/source/book/ch02/`. Its vectors read the register before its first edge. Done: `just ci` passes, with `book-examples`. The slice changes these texts:

   - Chapter 2 loses "The reset value is not optional", and it names `= _`.
   - The row of `always_ff` in `doc/book/A-verilog.md` gets the form with no reset branch: `reg r: T = _;`.
   - Chapter 12 states the rule of section 7.
   - Section 4.4 and row C6 of the Chipyard design lose "Silicon cannot write a register with no reset today".

## Consequences

- A port of a Chipyard module can keep the registers without a reset of its reference. A unit with such registers no longer needs `EXEMPT` for this reason.
- The source and the core IR have one concept of a reset: an optional part of a register. The source writes its absence as `= _`.
- A forgotten reset value stays an error. Its text names both forms.
- A design can now show its start state after a reset. The vectors show the zero convention there. Such a design depends on the zero start, and it has no certificate when an output shows that state.
- `srcgen` lifts a core register without a reset, so `diff-si` compares the two front ends on random designs with the feature.

## Alternatives considered

- **(A) of section 1, `reg r: T;`.** It has the shape of the core IR, but a forgotten value becomes silent, and the language has no warning.
- **(B), (C), and (D) of section 1.** Each adds a token or a word for a concept that `= _` already expresses.
- **A reset value that the reference does not have, with a `power-on` pair in `sec`.** A second reset then clears the port and not the reference. The result is a counterexample, or the unit is `EXEMPT` (Chipyard design, section 4.4).
- **A partial reset value of an aggregate.** It needs a value that is no value inside a literal. Two declarations give the same hardware.
- **A lint for a read before the first write.** Section 4 gives the reasons.
- **The reset cancels the next value, as for a memory write.** The queue of the reference stores a word while the reset is 1, so this rule fails the port.
- **A start value in the vector file.** Section 5 gives the reasons.

## Open

- **Option A as the choice of the owner.** Under A, `reg r: T;` is valid, and the row "Register without a reset value" goes away. Each other token after the type then gives `` expected `=` or `;` ``. All eight pins change. `reg r: UInt[8](0);` then has the type `UInt[8](0)`. Pass 5 gives `S010` "Call as a type" at the start of the type (F64). This ADR keeps that text.
- **The grammar file of v0.1.** This ADR adds a departure line to section 1 of the front-end spec, as for the other departures. It does not edit `doc/reference/SILICON_GRAMMAR.ebnf`, which is the v0.1 proposal.
- **The mark of #693.** The form of the mark for a design that depends on the zero start belongs to #693.
- **The reference text of the pilot.** Slice 4 needs the reference Verilog of the queue in a form that `just ci` can read. #666 and #673 decide where it lives.
- **The reading of the reference.** About 87% of the register bits have no reset (#766). Not every one is a storage word. Some can have a reset through other logic, and section 4.4 of the Chipyard design does not count them.

## Decisions that the owner must confirm

- The syntax is `reg r: T = _;`, and `reg r: T;` stays `S001` with a text that names `= _`. Reason: no new token, and a forgotten reset value must not be silent in a language with no warning. The owner can choose option A instead before the acceptance.
- `= _` binds before a name `_`: in that position, `_` always means no reset. Reason: `_` means "no value here" in a pattern and a binder, and no source of the repository binds `_`.
- The start value is free, one for each core register leaf and each instance, and fixed for the run. The reset has no effect on the register. Reason: the owner decision of #696, the core semantics, and the `power-on` rule of `sec`.
- An aggregate register has a reset value for all its leaves or for none. Reason: a partial value needs a value that is no value.
- A memory keeps its rules. A reset still cancels its write, and a register without a reset value still updates during a reset. Reason: the reference queue stores during a reset.
- A read before the first write is valid, with no lint. Reason: the reference designs read such registers, and `sec` shows each such output.
- The vectors keep their format and the zero start of both interpreters. A design with such a register depends on the zero start, and it gets the mark of #693. Reason: the byte agreement of the front ends stays, and #693 owns the random start.
- A design whose output can show such a register after a reset has no certificate. Reason: the obligations need one output trace after each reset.
- No error code changes. Only the text of the row "Register without a reset value" changes.
- The slices are the spec, the acceptance, the implementation in one pull request with `srcgen` and `sec`, the queue of the pilot, and the book.
