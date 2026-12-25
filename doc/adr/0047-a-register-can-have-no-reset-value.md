# 47. A register can have no reset value, and its start value is free

- Status: proposed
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

| Layer              | Fact                                                                                                                                                                                                                                    |
| ------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Core grammar       | `(reg NAME (bits N) CLK reset?)`. The reset is optional (core IR spec, section 3.2).                                                                                                                                                    |
| Core decision D3   | "Synchronous reset is a primitive. The initial state is free."                                                                                                                                                                          |
| Core Lean syntax   | `Core.Stmt.reg` has the field `reset : Option Reset` (`lean/Silicon/Core/Syntax.lean`).                                                                                                                                                 |
| Core Lean step     | `nextRegister` (`Core/Semantics/Expression.lean`) gives the next value for `reset = none`. `nextLocalState` (`Core/Semantics/State.lean`) applies it at an edge of the clock.                                                           |
| Core Lean state    | `State` (`Core/Semantics/Step.lean`) is `LocalState`: one value of type `Value width` for each register cell. No definition fixes a start value.                                                                                        |
| Core interpreters  | `Interp.zeroState` (`Core/Interp.lean`) gives the all-zero start. `Core/Main.lean` and `Core/Interp/Named.lean` use it. The Rust interpreter in `crates/core-ir/src/interp.rs` starts at zero too.                                      |
| Core vectors       | "The start state is all zero. This start state is a test convention, not semantics" (core IR spec, section 6.4.3).                                                                                                                      |
| Core corpus        | `tests/core/corpus/reg_state.sil`, `reg_self.sil`, and `reg_unread.sil` have registers without a reset. LEC and the differential tests read them.                                                                                       |
| Source grammar     | `resource = "reg", IDENT, ":", type_expr, [ domain_annotation ], "=", expr, ";"` (`doc/reference/SILICON_GRAMMAR.ebnf`). v0.1 section 4 says: "native reg retains mandatory synchronous reset".                                         |
| Source Lean        | `Source.Stmt.reg` has the field `init : Expr` (`lean/Silicon/Source/Syntax.lean`). `RegDecl.init : Value` (`Source/Eval/Basic.lean`). `Flatten.lean` gives each leaf `some reset` in its loop over `b.regs`.                            |
| Source Rust        | `Stmt::Reg { init: Expr }` (`crates/parse/src/ast.rs`). `RegDecl { init: Value }` (`crates/elab/src/eval/inst/design.rs`). `regs` in `crates/elab/src/flatten.rs` gives each leaf `reset: Some(Reset { .. })`.                          |
| Source start state | "The initial state of a source design is free, as in section 5.2 of the core IR spec" (front-end spec, section 11.2). `run` starts at zero as a test convention.                                                                        |
| Source memory      | A word of a `mem` has no reset. The response registers `m$0rdata` and `m$0rvalid` reset to 0. A reset cancels the write (front-end spec, section 7.6).                                                                                  |
| Contracts          | `Source/Actual.lean` maps `(reg n w c)` to `.reg default "n" w "c" none` already (contracts spec, section 5.1).                                                                                                                         |
| Backend            | `crates/backend-circt/src/lower.rs` writes `seq.compreg` with an optional ` reset` part. `firtool` runs with `--disable-all-randomization` (`crates/backend-circt/src/verilog.rs`), so the Verilog has no `initial` process.            |
| Name map           | "A register with no reset has `-` as `<reset>` and as `<value>`" (core IR spec, section 7.3). `NONE` in `crates/backend-circt/src/svnames.rs` writes it.                                                                                |
| `cargo xtask sec`  | Each register bit has a free power-on value. A `power-on` line gives two registers one such value (Chipyard design, section 4.2). `xtask/src/sec/names.rs` rejects a register with no reset: "the source language has none until #696". |
| `sec` inventory    | `FAIL silicon_reset_storage` (`tests/inventory/sec.txt`). Its `unit.si` gives the storage `st` the reset value 0, and the reference has no reset on it.                                                                                 |
| Simulation oracle  | Verilator runs with `--x-initial 0` (`xtask/src/svsim.rs`). This is the zero start of the interpreters.                                                                                                                                 |

### The diagnostic of today

A `reg` without `=` is `S001` in pass 1. Lean has `regReset` and `regResetText` in `Source/Parse.lean`. Rust has the same rule in `declaration` of `crates/parse/src/stmt.rs`. The row of section 6.2 of [the front-end spec](../design/2026-10-09-frontend.md) is:

| Code   | Case                           | Message                                                                                                    |
| ------ | ------------------------------ | ---------------------------------------------------------------------------------------------------------- |
| `S001` | Register without a reset value | a register has a reset value; write `= VALUE` here, where `VALUE` is the value of the register after reset |

The rule applies at a `;` or at the end of the file after the type or the domain. Each other token there gives `` expected `=` ``. A type that is a call keeps `` expected `=` `` too, because `reg r: UInt[8](0);` has a value in the wrong place. Eight files of `tests/source/parse/` pin these texts:

- `s001_reg_without_reset.si`, `s001_reg_without_reset_eof.si`, and `s001_reg_domain_without_reset.si` pin the text of the row.
- `s001_reg_value_present_angle.si`, `_call.si`, `_field.si`, `_second.si`, and `_space.si` pin `` expected `=` ``.

## Decision

### 1. Syntax: a `reg` with no `=` value

A `reg` declaration without `= VALUE` declares a register without a reset value. The grammar of the v0.1 proposal changes in one place:

```text
before: resource = "reg", IDENT, ":", type_expr, [ domain_annotation ], "=", expr, ";"
after:  resource = "reg", IDENT, ":", type_expr, [ domain_annotation ], [ "=", expr ], ";"
```

An example:

```text
module Hold() {
    input en: Bool;
    input d: UInt[4];
    output s: UInt[4];
    reg st: UInt[4];
    st := if (en) { d } else { st };
    s := st;
}
```

The core IR of `st` is `(reg st (bits 4) clock$0clk)` and `(next st ...)`. It has no `reset` form.

The options:

| Option                                                         | New tokens                 | Effect on the language                                                                                                                                    |
| -------------------------------------------------------------- | -------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------- |
| A. `reg r: T;`, no `=` value (recommended)                     | None                       | The presence of a value is the one concept. A `wire w: T;` has the same form. No valid source changes its meaning.                                        |
| B. An explicit word, for example `reg r: T = free;` or `undef` | One keyword or one builtin | The word stands in a value position, but it is no value. Then `(0, free)` and `if (c) { free } else { 0 }` need rules, or a special case rejects them.    |
| C. An attribute, for example `#[no_reset] reg r: T = 0;`       | `#`, `[`, and an attribute | The language has no attribute syntax. The form adds a syntax family for one use. `#[no_reset]` with a value is an illegal state that needs its own error. |
| D. A second keyword, for example `state r: T;`                 | One keyword                | Two keywords name one primitive. Each rule on a `reg` (`S017`, `S018`, `S024`, `Reg[T]`) then needs a second case.                                        |

Option A follows two rules of the project: merge two concepts where they overlap, and add no keyword without need ([ADR 0041](0041-contract-clauses-are-contextual-words-of-a-signature.md), [ADR 0046](0046-a-receiver-call-can-name-its-function-by-a-path.md)). The reset value is an optional part of one declaration, as the reset is an optional part of a core `reg`. Thus the source and the core IR have the same shape.

The cost of option A is a silent error: a user can forget `= 0`. Three facts make this cost small:

- The register without a reset is the default form in SystemVerilog and in Chisel (`Reg` and `RegInit`).
- The name map shows `-` as the reset of such a register.
- `cargo xtask sec` and the simulation with a random start state show a missing reset as a difference of the outputs (#693).

### 2. Semantics in the 2-state model

The rules:

- **The start value.** Each core register of the design has one free value at power-on. A register of an aggregate type has one free value for each leaf. Each instance has its own values. The value does not change during the run.
- **The update.** At each edge of its clock, the register takes its next value. The reset of its domain has no effect on it. Without an edge, it keeps its value, as each register does (core IR spec, decision D13).
- **No `x`.** The language has no `x` value and no value for "unknown". A read of the register gives a real 2-state value in each cycle.

Thus the register keeps its start value until the first edge of its clock. A hold form such as `st := if (en) { d } else { st };` keeps it until the first edge with `en`. This is the "first write" of the owner decision.

A reset does nothing to such a register. The domain keeps its reset input, because each domain has a clock and a reset (front-end spec, section 7.5). The other registers of the domain use it.

**An aggregate register.** The rule is all or none for each declaration. `reg r: T = v;` gives each leaf the reset constant of its part of `v`, as today. `reg r: T;` gives no leaf a reset. The source has no form for a partial value, and it gets none. A design that needs a reset on some fields declares two registers. This is the simplest sound rule: a partial value needs option B, with its value that is no value.

**A memory.** A `mem` already has a free start state. Its words have no reset, and `run` starts them at zero, as it starts the registers. A register without a reset value is thus the same concept as a word: one free value at power-on, then the writes. The response registers `m$0rdata` and `m$0rvalid` of a memory keep their reset to 0, because the `valid` pulse needs a defined value after a reset.

One difference stays on purpose. A reset cancels the write of a memory (front-end spec, section 7.6). A register without a reset value takes its next value also when the reset is 1. The queue counterexample needs this behavior: the reference stores a word while the reset is 1 (Chipyard design, section 4.4). A design that wants the rule of the memory writes `st := if (en && !reset()) { d } else { st };`.

### 3. The core IR and the Lean semantics

The core IR does not change. Its text, its checker, its semantics, and its theorems already cover a register without a reset:

- `Core.Stmt.reg` and `Typed.Equation.reg` carry `Option Reset`. `nextRegister` has the case `none`.
- `State` gives each register cell any value of its width. The start state of `step` is thus already free.
- `Interp.zeroState` stays the start of `run`. It is a test convention, not semantics (core IR spec, section 6.4.3).

No core theorem needs a new case. The theorems of section 6.3 of the core IR spec quantify over each state, or they fix the all-zero state as `canonicalize_sem` does. `lower_correct` covers each checked design, also a register without a reset.

The source side changes in these definitions of Lean:

| Module                                                                      | Change                                                                                                                                       |
| --------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------- |
| `Source/Syntax.lean`                                                        | `Stmt.reg` gets `init : Option Expr`.                                                                                                        |
| `Source/Parse.lean`                                                         | The `reg` case of `stmt` reads an optional `= VALUE`. `regReset` and `regResetText` go away.                                                 |
| `Source/Print.lean`                                                         | The dump prints `init` with `Print.optionTo`, as an `Option` of section 11.1: `none` or `(some <value>)`. The source print omits ` = VALUE`. |
| `Source/Check.lean`                                                         | Rule 5 of `S005` applies to a reset value only when it is present.                                                                           |
| `Source/Eval.lean`                                                          | Without a value, the `reg` case skips the evaluation, the copy, the settle, and the conformance of the value.                                |
| `Source/Eval/Basic.lean`                                                    | `RegDecl.init` becomes `Option Value`.                                                                                                       |
| `Source/Flatten.lean`                                                       | The loop over `b.regs` gives `none` as the reset of each leaf of a register without a value.                                                 |
| `Source/Proof/ParsePrint/` (`Tokens.lean`, `Erase.lean`, `Parse/Stmt.lean`) | `parse_print` gets the case of a `reg` without a value. The precondition does not change.                                                    |
| `Source/Proof/Fuel/`                                                        | The proofs follow the changed branches of `Eval` and `Flatten`. The statement of `eval_cost` does not change.                                |

Two statements become weaker. Neither is a theorem today:

- **After a reset, the state is known.** Front-end spec, section 11.2, says: "A design that needs a defined start applies its reset". This stays true only for the registers with a reset value. After a reset, the outputs can now depend on the start state through a register without a reset value. They could already do so through a word of a memory.
- **Determinism of the outputs.** `solution_unique` and `interp_step` keep their statements: the outputs are a function of the state and the input. Over a run, the outputs are a function of the start state and the inputs. With a register without a reset value, this dependence can last after each reset.

The prose that states the stronger form changes in the spec slice. These are section 11.2 of the front-end spec, section 7 of [the contracts spec](../design/2026-12-19-contracts.md), and chapter 2 of the book. The contracts spec says: "Each native register has a synchronous reset, so a clocked top always has a reset step". The second part stays true, because each clocked domain has a reset input.

### 4. A read before the first write

A read before the first write is valid, with no restriction, no lint, and no contract. It gives the free start value, which is a defined 2-state value.

The reasons:

- The reference designs read such registers. A queue of Chisel shows the data of an empty entry. Software can read a register of `rf_31x32` before a write (Chipyard design, section 13.2). A lint would fire on the designs that this feature exists for.
- "Before the first write" is a property of the reachable states, not of the text. A sound lint needs a reachability analysis, and a simple lint gives false alarms.
- `cargo xtask sec` already shows each output that reads an unpaired power-on value. A simulation with a random start state shows the same (#693).

A diagnostic that names the outputs that read a start value is a possible later tool. Section 13.2 of the Chipyard design calls it a taint. No such tool comes with this ADR.

### 5. Test vectors and the reference interpreter

The vector format does not change, and the interpreters keep the all-zero start. Both front ends run the same core IR through interpreters that start at zero. Thus their outputs stay equal byte for byte.

The rules:

- **The start value of `run`.** `run` starts each register and each memory word at zero, also a register without a reset value. Lean uses `Interp.zeroState`, and Rust uses the start of `crates/core-ir/src/interp.rs`. This is the test convention of today (front-end spec, section 11.2).
- **The meaning of a vector file.** A vector file is evidence for the zero start state only. An output that reads a register without a reset value before its first edge shows 0 in the vectors. The semantics leaves that output free.
- **The comparison.** The suites compare the `out=` lines byte for byte, as today. The emitted files run under Verilator with `--x-initial 0`, which gives the same zero start.
- **The random start of #693.** A design with a register without a reset value joins the designs with a memory: its state has bits that no reset defines. The second oracle run of #693 treats both kinds of design by one rule, which #693 decides.

The rejected options:

- **The vector file carries the start value.** It needs a name for each core register leaf of each instance, and a new field in both vector parsers. A vector then states a value that the semantics leaves free. No test needs a start value other than zero now.
- **A mark for a free output in a step** (option 3 of #693). It is the right form for the random start, so #693 decides it. This ADR needs no new form.

Each new test of the feature in `tests/source/run/` reads the register before its first edge in one step. Its vectors show the 0 of the convention there. Thus the agreement of the two interpreters and of Verilator covers that read.

### 6. The backend

A register without a reset value lowers to `seq.compreg %next, %clk : iW`, with no ` reset` part. `firtool` writes an `always_ff` process with no reset branch, and with no `initial` process. The core corpus has such registers today.

- **A 4-state simulator.** A simulator with 4 states shows `x` for the register until its first edge, and the `x` spreads through the logic. The 2-state claim still holds, because Silicon defines the meaning, and that meaning has no `x`. Each `x` bit stands for an unknown value of the free start. A 4-state simulator is not an oracle of the 2-state semantics. For example, its `r ^ r` gives `x`, but each 2-state value of `r` gives 0. Its `if` takes the `else` branch on `x`.
- **The name map.** The row of the register in `PREFIX.svnames` has `-` as `<reset>` and as `<value>`. The format already has this form.
- **LEC.** `cargo xtask lec` keeps register correspondence. The edge gate gives the register the next value `mux(edge, next, self)` with no reset inside the `mux` (ADR 0039). The core corpus checks this form today.
- **Translation validation.** `silicon-check` reads the core text, which has the form today. Nothing changes.
- **`cargo xtask sec`.** `xtask/src/sec/names.rs` stops the rejection of a register with no reset. A `names = true` pair then gives such a register a `shared` pair, with one power-on value for the two sides (Chipyard design, section 4.7).

### 7. Contracts

The actual machine is the core `step` of the design, and `Source/Actual.lean` already writes `none` for a register without a reset. Thus the contracts need no new form.

A certificate gives the after-reset guarantee only (contracts spec, section 7). Obligation 4, `reset_actual`, must hold from each actual state. After a reset, a register without a reset value still holds a value that the reset did not set. Thus the relation `R` must not fix that value, or the proof fails. This is correct: no specification can promise that value.

[ADR 0041](0041-contract-clauses-are-contextual-words-of-a-signature.md) is still `proposed`. Its clauses read only ports, never a register. An `ensures` clause over an output that reads such a register cannot have a proof. A clause form for "after the first write" waits for ADR 0041 and for a use.

### 8. Error codes

No code is new, and no code goes away. The rule `arch-codes` thus sees no change. The texts of section 6.2 of the front-end spec change:

| Code   | Case                                     | Before                                                                                                     | After                                                                                         |
| ------ | ---------------------------------------- | ---------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------- |
| `S001` | Register without a reset value           | a register has a reset value; write `= VALUE` here, where `VALUE` is the value of the register after reset | The row goes away. The source is valid.                                                       |
| `S001` | A token after the type or the domain     | expected `=`                                                                                               | expected `=` or `;`                                                                           |
| `S010` | Call as a type, for `reg r: UInt[8](0);` | (`S001` expected `=`)                                                                                      | a type position needs a `Type`, but the call gives {a}; call a function that returns a `Type` |

The paragraph of section 6.2 on "Register without a reset value" goes away. A new sentence says that the token after the type or the domain of a `reg` is `in`, `=`, or `;`. Each other token gives `` expected `=` or `;` ``, by the form of the text `` expected `,` or `)` ``.

`reg r: UInt[8](0);` parses as a `reg` of the type `UInt[8](0)` now. That type is a call of a value, so pass 5 gives `S010` "Call as a type" at the `(` (front-end spec, section 5.6, F64). The other rules of a `reg` stay. A register in a combinational module is `S017`. A register without exactly one `:=` is `S018`. A register without a domain in a module with two or more domains is `S024`.

The eight files of `tests/source/parse/` change:

| File                                                                      | Change                                                                             |
| ------------------------------------------------------------------------- | ---------------------------------------------------------------------------------- |
| `s001_reg_without_reset.si`                                               | It becomes a valid design. It moves to `tests/source/run/` with vectors.           |
| `s001_reg_domain_without_reset.si`                                        | `S018`, because the register has no `:=`. The file moves to `tests/source/check/`. |
| `s001_reg_without_reset_eof.si`                                           | The message at the end of the file becomes `` expected `=` or `;` ``.              |
| `s001_reg_value_present_angle.si`, `_field.si`, `_second.si`, `_space.si` | The message becomes `` expected `=` or `;` ``.                                     |
| `s001_reg_value_present_call.si`                                          | `S010` "Call as a type" at the `(`. The file moves to `tests/source/check/`.       |

### 9. The slices

Each slice is below 1,500 changed lines. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`).

1. **The spec.** One pull request with prose only:

   - Front-end spec: the departures of section 1, the `reg` rules of section 5.6, and the texts of section 6.2.
   - Front-end spec: the rows of section 7.5, the dump of section 11.1, and the start state of section 11.2.
   - The history of the front end: decision row F81.
   - Contracts spec: the sentence of section 7.
   - Done: `just ci` passes, with `doc-sentence-lines`. No file below `lean/` or `crates/` changes.

2. **Acceptance.** The owner sets this ADR to `accepted`. Done: the status line says `accepted`, and no other line of the ADR changes.

3. **The implementation.** One pull request with these commits, in order:

   1. Lean code: the modules of section 3 and their proofs. `lake build` passes with no `sorry`.
   2. Lean tests: the new cases of `lean/Silicon/Source/Test/`.
   3. Rust code: `crates/parse` (`ast.rs`, `stmt.rs`, `lower.rs`, `dump.rs`), `crates/resolve`, and `crates/elab` (`eval/inst/stmt.rs`, `eval/inst/design.rs`, `flatten.rs`). The diff suites pass.
   4. Source expectations: the eight files of section 8. New files in `tests/source/run/` cover a scalar, an aggregate, a domain annotation, and two instances.
   5. `xtask`: `sec/names.rs` accepts a register with no reset. The testing guide loses the sentence "a register with no reset is a fault until #696".
   6. `sec` expectations: `tests/sec/designs/unit.si` declares `reg st: UInt[4];`. The line `silicon_reset_storage` of `tests/inventory/sec.txt` becomes `PASS`.

   Done: `just ci` passes. `silicon build` of `reg r: UInt[8];` gives `(reg r (bits 8) clock$0clk)` with no `reset` form. Its `PREFIX.svnames` row has `-` twice. Both front ends give equal core text and equal vectors for each new file.

4. **The first end-to-end proof.** A queue with 2 entries in Silicon keeps its storage in registers without a reset value. It has the shape of `Queue2_TLBundleD_a32d8s1k1z4u` (Chipyard design, section 11.3). A SystemVerilog queue by hand in `tests/sec/designs/` has the same shape and storage without a reset. A pair of `tests/sec/` compares the two. A mutant of the data in a full queue is a second pair. Done: `tests/inventory/sec.txt` has `PASS` for the pair and `FAIL` for the mutant, with no `EXEMPT` line, and `just ci` passes.

5. **The book.** Chapter 2 gets an example of a register without a reset value, under `tests/source/book/ch02/`. Its vectors read the register before its first edge. The text "The reset value is not optional" goes away, and chapter 12 states the rule of section 7. Section 4.4 and row C6 of the Chipyard design lose "Silicon cannot write a register with no reset today". Done: `just ci` passes, with `book-examples`.

## Consequences

- A port of a Chipyard module can keep the registers without a reset of its reference. A unit with such registers no longer needs `EXEMPT` for this reason.
- The source and the core IR have one concept of a reset: an optional part of a register.
- A design can now show its start state after a reset. The vectors show the zero convention there, and only the random start of #693 tests other start values.
- A forgotten `= 0` is valid source. The name map, `sec`, and the random start of #693 show its effect, and no compile error does.
- `srcgen` does not draw the new form in this ADR. The fixed suites and the diff suites cover it. A draw of a register without a reset value is a separate issue, within the rule `srcgen-size`.

## Alternatives considered

- **(B), (C), and (D) of section 1.** Each adds a token or a word for a concept that the absence of `=` already expresses.
- **A reset value that the reference does not have, with a `power-on` pair in `sec`.** A second reset then clears the port and not the reference. The result is a counterexample, or the unit is `EXEMPT` (Chipyard design, section 4.4).
- **A partial reset value of an aggregate.** It needs a value that is no value inside a literal. Two declarations give the same hardware.
- **A lint for a read before the first write.** Section 4 gives the reasons.
- **The reset cancels the next value, as for a memory write.** The queue of the reference stores a word while the reset is 1, so this rule fails the port.
- **A start value in the vector file.** Section 5 gives the reasons.

## Open

- **The place of the queue.** `lib/base/lib.si` holds only functions at `1a804270`, and it has no queue. Slice 4 can add a queue helper to `base`, or it can use the port of the pilot of #666. The owner decides.
- **The text for `reg r: UInt[8](0);`.** `S010` "Call as a type" names a type position, but the user meant a value. A special text needs a rule in pass 5 that knows the `reg`. This ADR keeps the general text.
- **The grammar file of v0.1.** This ADR adds a departure line to section 1 of the front-end spec, as for the other departures. It does not edit `doc/reference/SILICON_GRAMMAR.ebnf`, which is the v0.1 proposal.
- **The random start of #693.** The rule for a design with free state, a memory or a register without a reset value, belongs to #693.
- **The reading of the reference.** About 87% of the register bits have no reset (#766). Not every one is a storage word. Some can have a reset through other logic, and section 4.4 of the Chipyard design does not count them.

## Decisions that the owner must confirm

- The syntax is `reg r: T;` with no `=` value. Reason: no new token or keyword, and the source has the shape of the core `reg` with its optional reset.
- The start value is free, one for each core register leaf and each instance, and fixed for the run. The reset has no effect on the register. Reason: the owner decision of #696, the core semantics, and the `power-on` rule of `sec`.
- An aggregate register has a reset value for all its leaves or for none. Reason: a partial value needs a value that is no value.
- A memory keeps its rules. A reset still cancels its write, and a register without a reset value still updates during a reset. Reason: the reference queue stores during a reset.
- A read before the first write is valid, with no lint. Reason: the reference designs read such registers, and `sec` shows each such output.
- The vectors keep their format and the zero start of both interpreters. Reason: the byte agreement of the front ends stays, and #693 owns the random start.
- No error code changes. The row "Register without a reset value" goes away, and the text after a `reg` type becomes `` expected `=` or `;` ``.
- The slices are the spec, the acceptance, the implementation in one pull request, the queue proof, and the book.
