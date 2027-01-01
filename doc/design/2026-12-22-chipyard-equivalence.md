# Chipyard equivalence

- Status: draft
- Date: 2026-12-22

## 1. Purpose and scope

This document defines the method that compares the Silicon port of Chipyard with its reference. Issue #668 asks for it, and issue #678 tracks the port. The method gives one sequential equivalence result for each unit of the reference. A composition theorem makes these results a result for the top.

This document is a design with measurements. It adds no tool and no command. Section 11 gives each experiment, and section 12 lists the questions for the owner.

The document departs from the decisions and defaults of issue #668 in these places:

- **The reset.** The issue says "after the reset sequence". This document uses one reset cycle for each unit, and a reset-delivery assumption at the top (sections 4.1 and 6.2).
- **A register with no reset.** Silicon cannot write one today, so the default has a gap (section 4.4).
- **The border.** A unit is not always one module. A memory with a direct read, and a module with two tied clocks, go into the parent (sections 4.5 and 6.5).
- **Structure.** The port names of the reference are not the port names of the generators (section 6.3).
- **Memories.** A macro needs a wrapper on the Silicon side (section 6.4).

Section 9 states the main risk of the method. Read it before the plan.

Section 13 gives the power-on witness of section 4.2 with its argument and its experiments. Section 4.7 gives the `shared` pairs of its rule C. Section 4.8 gives the child stand-ins of rule C for a child with one text. Section 4.9 gives the third case of its rule B. Section 4.15 gives a child with its own proof. The conditional contract of a memory is a proposal that waits for the owner.

## 2. Decisions and defaults

| # | Question | State |
| -- | -- | -- |
| C1 | The relation | Sequential equivalence in both directions. The owner decided the relation. Section 4.3 gives the condition for both directions. |
| C2 | The reference | Chipyard at commit `a7946ede9bd625204435715dc40c750e2f8a251f`, with the submodules of that commit. The owner decided this. |
| C3 | The configurations | `TinyRocketConfig`, then `RocketConfig`, then `DualRocketConfig`. Each one generates at the pinned commit (section 11.1). |
| C4 | The border | One result for each unit of the reference at or below `ChipTop`. A unit is a module with the children that section 4.5 puts into it. |
| C5 | The start | Cycle 0 is the reset cycle of the unit. The comparison starts in cycle 0, so the outputs in the reset cycle count (section 4.1). |
| C6 | A register with no reset | Each register bit has a free value at power-on. A `power-on` line of the map gives two registers one such value (section 4.2). Silicon cannot write a register with no reset today (section 4.4). |
| C7 | The 2-state reading | The macro `SYNTHESIS` is set, and no other macro. An `x` constant of the reference is a free value, and it must stay inside a unit (section 4.5). |
| C8 | The engine | SymbiYosys with a miter. `cargo xtask lec` cannot state the obligation (section 5). |
| C9 | Simulation | Equal traces are a test. This document never calls them a proof. |

## 3. The reference artifact

### 3.1 How Chipyard makes it

The command is `make -C sims/verilator verilog CONFIG=<config>`. It runs four steps:

1. `sbt` builds one jar of the project `chipyard`. The commit pins `sbt 1.8.2`, `Scala 2.13.16`, and `Chisel 6.7.0`. The variable `USE_CHISEL7` selects `Chisel 7.13.0`, and it stays unset.
2. `chipyard.Generator` elaborates `chipyard.harness.TestHarness` and writes a FIRRTL file and an annotation file.
3. `firtool` makes the SystemVerilog. The commit pins `firtool 1.75.0` in `conda-reqs/circt.json`. The Silicon flake has `CIRCT 1.160.0`, so the reference needs its own `firtool`.
4. `tapeout.macros.MacroCompiler --mode synflops` writes a model of each memory macro to a file `*.top.mems.v`.

These options of `firtool` matter for the comparison:

- `--split-verilog` with no flattening: the output keeps the hierarchy, with one file for each module.
- `--repl-seq-mem`: a memory with a synchronous read becomes an instance of a module `*_ext` with no body. A memory with a combinational read stays as a module `ram_<depth>x<width>` with a `reg` array.
- The lowering options `disallowLocalVariables` and `disallowPortDeclSharing`. The variable `ENABLE_YOSYS_FLOW` of Chipyard adds `disallowPackedArrays`.
- Deduplication and the optimizations are on. Two modules with the same body become one module. Ports and constants go away across module borders (section 6.3).

The output guards each simulation construct with a macro. With `SYNTHESIS` set, the text has no `initial` block, no random value, no assertion, and no print. The module `plusarg_reader` then gives its default value. `SYNTHESIS` is the reading of this document.

### 3.2 What is in it

The device under comparison is `ChipTop`. `TestHarness` and its simulation models stay outside. Section 11.1 gives the commands. The counts of instances and modules include `ChipTop` itself.

| Measure | `TinyRocketConfig` | `RocketConfig` | `DualRocketConfig` |
| -- | -- | -- | -- |
| Files of SystemVerilog and Verilog, with the harness | 329 | 476 | 476 |
| Lines in these files | 80,964 | 128,265 | 129,351 |
| Module instances, with `ChipTop` | 984 | 1,240 | 1,423 |
| Different modules, with `ChipTop` | 275 | 425 | 425 |
| Memory macros (`*_ext`): configurations | 3 | 7 | 7 |
| Memory macros with a write mask | 1 | 6 | 6 |
| Modules with a `reg` array and a direct read | 18 | 35 | 35 |
| `x` constants in these modules | 19 | 41 | 41 |
| Modules with an asynchronous reset | 19 | 19 | 19 |
| State bits of `reg` declarations outside the monitors | 17,856 | 45,864 | 65,457 |
| State bits in the macros | 165,184 | 5,404,160 | 5,958,656 |

The two rows of state bits count each `reg` declaration of each module once for each instance. A `reg` array counts its depth times its width. A macro counts its depth times its width for each instance.

More facts of `TinyRocketConfig`:

- The largest modules are `TLDebugModuleInner` (2,336 lines), `DCache` (1,286), `RocketTile` (1,099), `Rocket` (1,095), and `DigitalTop` (1,015).
- The 44 `TLMonitor` modules have no output. With `SYNTHESIS`, their assertions go away, and 139,613 declared state bits stay as dead logic.
- The three macros have 2048 words of 32 bits, 64 words of 21 bits, and 512 words of 32 bits. The first one has a mask for each byte. Each one has one port that reads and writes, and the read is synchronous.
- These modules come from Verilog source, not from Chisel: `plusarg_reader` (93 instances), `EICG_wrapper` (1), `GenericDigitalInIOCell` (41), and `GenericDigitalOutIOCell` (37). `SimJTAG`, `SimTSI`, `SimUART`, and `ClockSourceAtFreqMHz` are in the harness only.
- `ChipTop` has three clock inputs: `clock_uncore`, `jtag_TCK`, and `serial_tl_0_clock_in`. The JTAG modules use both edges of `jtag_TCK`. `EICG_wrapper` is a clock gate with a latch, for the clock of the debug module. This configuration has no clock divider.
- `CSRFile` has the two clock ports `clock` and `io_ungated_clock`, and `Rocket` ties them together. `TLDebugModuleInner` has `clock` and `io_tl_clock`.
- Each synchronous module gets its reset from `ClockGroupResetSynchronizer`, through `ResetCatchAndSync_d3`. This is a chain of three registers with an asynchronous reset.
- Of the 17,856 state bits outside the monitors, about 80% are in registers with no reset. Yosys gave this share on the flattened `ChipTop`.

## 4. The proof obligation

### 4.1 One unit

Take a unit `R` of the reference and its port `S`. A port map gives each port of `R` its partner in `S`. A state map gives a register of `R` its partner in `S`. The obligation has this form:

1. Take each start state of `R` and each start state of `S`. Each bit that the state map pairs equals its partner. Each other bit is independent on the two sides.
2. In cycle 0, the reset is 1 on both sides.
3. In each cycle from cycle 0 on, each other input is equal on both sides.
4. After cycle 0, the reset is a free input, so it can be 1 again.
5. Prove that each output of `R` equals its partner, in each cycle from cycle 0 on.
6. Prove that each input of each child black box of `R` equals its partner, in the same cycles.
7. Prove that each child black box with its own proof gets the reset at 1 in cycle 0 on both sides (section 4.15). A child with one text on both sides needs no such proof (section 4.8).
8. Prove that the two next values of each `shared` pair of the state map are equal, in each cycle from cycle 0 on. In each cycle, the readers of the two registers read one free value on both sides (section 4.7).

The parts of the obligation:

- **The start states are free.** This is the free initial state of the core IR spec, section 5.2. The state map only selects a witness: for each start state of one side, a start state of the other side (section 4.2). Thus the claim does not depend on a value before the reset.
- **The reset cycle.** The outputs of cycle 0 count. A register with a synchronous reset holds its reset value in cycle 1 on each side. The engine proves that the two values are equal. It is not an assumption. A pair file can list outputs that the engine compares only after the reset of cycle 0 (section 4.14).
- **The power-on pairs.** Section 4.2 defines them. They are an assumption on the start state in cycle 0, and they choose the witness.
- **The `shared` pairs.** Section 4.7 defines them. Their free values are not an assumption: they add traces to the miter, and they remove none.
- **Child black boxes.** In each cycle, one free value drives an output of a child on both sides. Item 6 proves the inputs (sections 4.8 and 6.1).

The obligation has two assumptions, both in cycle 0: the reset is 1, and each paired bit equals its partner. The first one is on a free input. The second one is on free start values, and the checks of section 4.2 keep it satisfiable. Thus some trace always satisfies both. The record of each result still holds a cover: the engine shows a trace that reaches cycle 2.

A unit can need more reset cycles. Then the reset is 1 in the first N cycles, and the record holds N.

A unit with more than one clock counts steps in place of cycles.
Section 4.10 gives the meaning of cycle 0 and of each item above for such a unit.
A unit with an asynchronous reset counts steps too, also with one clock (section 4.11).
So does a unit in which a clock reaches an output or a data pin of a child stand-in (section 4.12).

### 4.2 The power-on pairs

Each register bit has a free value at power-on, before the update of cycle 0. A design with free start states has a set of behaviors. The equivalence of C1 then needs a witness. For each start state of one side, the witness gives a start state of the other side with the same behavior (section 13.1).

A `power-on` line of the map pairs a register of `R` with a register of `S`. The two registers have one free value at power-on. A line can also pair parts of registers, bit for bit (section 4.13). Each other register bit has its own free value. An `invariant` line and a `shared` line imply the `power-on` line of their two registers (sections 4.4 and 4.7). The miter states the lines as an assumption on the start state in cycle 0.

An earlier form of this document gave each pair one fresh shared value in cycle 1, in place of the update of cycle 0. That update can read the free start value of another register. Thus the miter trace of a side was not always a real trace of that side (#762). The form before it assumed that each pair is equal in cycle 1. Let `R` have a register `r` with the next value `d`, and let `S` have the next value `~d`. No trace has equal values in cycle 1, so that assumption removes each trace, and the proof passes. A `power-on` line has neither fault: both registers start with one value, they differ in cycle 1, and the proof fails (`vacuous`).

The tool checks two conditions with no engine:

1. The lines pair the bits one to one. On each side, a bit is in at most one line, and the two sides of a line have one width (section 4.13). The pairs that `invariant` and `shared` lines imply count as lines in this check.
2. No paired bit has a start value on its side, from an `initial` block or from the init of a declaration. A start value has one value only, so a line would force its partner to that value. The tool gives each start value of a register a fault.

A map that breaks a condition gives `FAIL`, or the unit is `EXEMPT` with a reason. Thus a broken condition never gives `PASS`. Section 13.2 gives the statement of a `PASS` and its argument. A wrong line can make a correct pair of designs fail, but it cannot make two different designs pass.

A map pairs each register that an output can read in cycle 0, also a register with a reset. Without a line, the two registers have independent values in cycle 0, and an output that shows them differs (`power_on_reset_shown`).

### 4.3 The direction of the relation

The obligation is symmetric. A `PASS` gives each behavior of `R` a behavior of `S` with the same outputs, and the reverse holds too (section 13.2). Thus a `PASS` is the equivalence of C1 for each input sequence with the reset at 1 in cycle 0.

A register bit with no partner stays free on its own side. The proof then shows that no output depends on it.

A narrowed relation gives one direction only. The example is a port with a reset on a register that has none in the reference. Each behavior of the port is then a behavior of the reference, and not the reverse. The obligation of section 4.1 cannot state this, so such a unit is `EXEMPT`. A proof of the one direction is a refinement proof, and it needs its own design.

### 4.4 The uses of the state map, and each Silicon register has a reset

Three forms of the proof are possible:

1. A miter with induction and no state map. The engine must find each relation between the two state encodings.
2. A full register map. The proof is then a combinational comparison of the next-state functions and the output functions. `cargo xtask lec` works this way.
3. A mix: a map where names match, and the engine for the rest.

This document selects one miter that covers the three forms, and the tool has a part of it (see below). Each pair of the state map pairs the power-on values of its registers (section 4.2). It has one of three uses:

- **Power-on only.** The pair only chooses the witness. The engine proves the outputs.
- **A shared value.** In each cycle, both sides read the register from one free value. The engine proves that the two next values are equal. The power-on pair is the base case. This is form 2 for that pair. It holds for each value of the free values, not only for the reachable values. Thus it can fail on a correct pair. Section 4.7 gives the rule.
- **An invariant.** The engine proves that the pair is equal in each cycle from cycle 0 on, together with the outputs. This use is for a pair that fails as a shared value.

The map of the tool has three kinds of line, one for each use. A `power-on` line pairs the power-on values only. An `invariant` line pairs them too, and it is an assertion in each cycle, which makes the induction step stronger. A `shared` line pairs them too, and it gives the two registers one free value in each cycle (section 4.7).

A wrong pair of any use can make a correct pair of designs fail. It cannot make two different designs pass: the pairs only choose the witness, and the engine proves each assertion. Section 4.7 gives the argument for a `shared` pair. The record lists the pairs, and the two checks of section 4.2 guard them.

The source language requires a reset value for each register. The reference does not: about 80% of its state bits have no reset. The queue experiment shows the result (section 11.3). The port with a reset on its storage is not equivalent to the reference. In the counterexample of the old harness, the reset is 1 again while a write comes. The reference stores the word, and the port clears its storage. The core IR has a register with no reset, and a port from an edited `.sil` file with such registers passes.

A reset can come again after cycle 0. Take a port with a reset on a register that the reference does not reset. A second reset clears the register of the port, and the reference keeps its value. No witness hides this difference. Thus such a unit needs a source register with no reset value (issue #696), or the unit is `EXEMPT`.

### 4.5 Two states, and what a unit is

The reference has three sources of `x`:

- **Random initial values.** `SYNTHESIS` removes them. The free start state of the obligation replaces them.
- **An `x` constant.** `TinyRocketConfig` has 19 at or below `ChipTop`, each of the form `enable ? memory[address] : 'bx` in one of the 18 memory modules.
- **A read outside the range of a memory.** The register file `rf_31x32` has 31 words and an address of 5 bits.

This document reads an `x` constant as a free value, on the reference side. The port has no such value. Thus the obligation fails when an `x` reaches an output or a register of the unit.

The Yosys reading of the reference adds more `x` bits, also in a module with no `x` constant (#766). A read port with a combinational read has the clock `1'x`. A write port has an `x` address and `x` data when its enable is 0. After the map of section 6.4, a read outside the range has no driver.

`cargo xtask sec` gives each `x` bit its own free value, in each cycle and on each side (`setundef -anyseq` of Yosys). A wire with no driver gets the same value. The model of an `x` of a cell, such as a `$shiftx`, is the same (#715). The argument has two parts:

- **Each value of the text is a value of the model.** A 2-state reading puts some value in place of each `x` in each cycle. A free value can take that value. Thus each trace of the text is a trace of the model, on each side.
- **The model does not hide a difference.** The engine proves the outputs equal for each choice of the free values on the two sides. The choices are independent, so a design with an `x` passes against a design with a fixed value only if no output can show the `x`.

The pairs `x_constant`, `x_constant_case`, and `x_constant_state` have an `x` on one side and a fixed value on the other side. They fail. In `x_constant_state`, the `x` reaches the output only after an input sets a register. The pair `x_constant_self` compares a visible `x` with itself, and it fails too. The pair `x_constant_masked` has a mask that clears the `x`, and it passes.

Each of the 18 memory modules shows its `x` at its own border, so none of them can be a unit. Thus a unit is a module together with these children:

- Each memory module with a direct read. Its parent drives the enable with 1 in each case of this configuration, and the `x` then stays inside.
- Each child whose port needs two clocks which the parent ties together, for example `CSRFile` in `Rocket` (section 4.10).

No reading of `x` as zero is a default. A unit with a visible `x` at its border is `EXEMPT` with zero as its listed reading. The reading of Yosys for a read outside the range was not examined, and it is a part of the trusted reader.

### 4.6 A unit with no reset

33 modules of `TinyRocketConfig` have state and no reset input (#766). Examples are `ClockCrossingReg_w15` and a synchronizer with no reset. The memory modules have no reset either. Each word of a memory is a register, and it has a reset only when a reset writes it (section 6.4). The obligation of section 4.1 then has no reset in cycle 0. The tool accepts a side with no reset only when the other side has none too. A reset port on one side only is a fault with no engine (`reset_none_one_side`). A register with a reset on one side only is no fault: the engine finds its reset value in cycle 1 (`line_reset_one_side`).

Cycle 0 is then a usual cycle. Each register bit has its free power-on value, and the `power-on` lines pair the bits of the two sides.

Only designs whose outputs do not read an unpaired power-on value pass. An example is a register that no output reads (`reset_none_unread`). A register `if (en) st <= d` against itself gives `FAIL` with no line, in cycle 0 (`reset_none_free`). This is right: two chips with this register can show different values until `en` is 1. With the line `power-on st st`, the result is `PASS` (`reset_none_self`). A register with no partner stays free on its own side, so a design that shows its power-on state fails (`reset_none_power_on`).

### 4.7 The `shared` pairs

#### The rule

> A `shared` line of the map pairs a register of `R` with a register of `S`. The line implies the `power-on` line of the two registers. In each cycle, each reader of the two registers reads one free value, on both sides. The engine proves that the next values of the two registers are equal, in each cycle from cycle 0 on. The checks of section 4.2 count the line: it pairs bits one to one, and no register of a line has a start value.

The miter cuts each register of a `shared` pair from its readers. The register itself stays, and only the assertion reads it. A line of parts of registers cuts only the bits of the line (section 4.13). In cycle 0, the `power-on` line makes the two registers equal. In a later cycle, each register holds its next value of the cycle before. Thus an assertion that the two registers are equal in each cycle compares the next values of each cycle. A counterexample names the first cycle in which the two registers differ, one cycle after the next values differ.

The obligation is item 8 of section 4.1 together with the outputs. Take each value of each free value in each cycle, and each power-on value of each register bit with no line. Take equal inputs on the two sides, with the reset at 1 in cycle 0. The engine proves equal outputs in each cycle, and equal next values of each `shared` pair in each cycle.

#### Soundness

The proof is an induction over the cycles. It goes over all `shared` pairs together, because the next value of one pair can read another pair. Take a real trace of each side. The two traces start from power-on states that the lines permit, and they have equal inputs. The induction shows two facts for each cycle `t`:

1. The two registers of each `shared` pair are equal in cycle `t`.
2. The two real traces up to cycle `t` are a trace of the cut miter. In it, each free value equals the real value of its pair.

- **Base.** In cycle 0, the `power-on` line makes the two registers of each pair equal. The free value of cycle 0 takes this value, so fact 2 holds for cycle 0.
- **Step.** Let both facts hold for cycle `t`. In the miter trace, each reader of a `shared` register reads the real value, and each other register holds its real value. Thus each register of a `shared` pair gets its real next value. The engine proved the two next values equal in each trace of the miter, so fact 1 holds for cycle `t + 1`. The free value of cycle `t + 1` takes this value, so fact 2 holds too.

Thus each pair of real traces is a trace of the cut miter, and the engine proved its outputs equal in each cycle. A real difference of the two designs then shows in the miter: an output differs, or the next values of some `shared` pair differ. The free values only add traces to the miter. Thus a `shared` line can make a correct pair of designs fail, but it cannot make two different designs pass.

The engine proves the assertions for each trace of the cut miter, not for each value of the state. A register with no line keeps its own power-on value in the miter. The argument needs no more, because each real trace is a trace of the miter.

#### The parts of the rule

- **A reset.** The reset is 1 in cycle 0, so the next value of cycle 0 is the reset value on each side. The engine compares the two reset values, and a difference shows in cycle 1 (`shared_reset`). The assertion does not depend on the reset.
- **An output in cycle 0.** A reader reads the free value also in cycle 0. In a real trace this is the power-on value, which the line pairs. An output that shows it on one side only fails in cycle 0 (`shared_reset_cycle`).
- **A register with no line.** It keeps its own power-on value and its real update. If an output or a next value of a `shared` pair reads it, the pair fails (`shared_unpaired`, the shape of `power_on_read_in_reset`).
- **An `invariant` line.** Its two registers are not cut. The engine proves them equal in each cycle, and the free values of the `shared` pairs are inputs of this proof.
- **A word of a memory.** A word is a register (section 6.4), so a `shared` line can name it. Each read of the word then reads the free value. The engine proves the next value of the word, which is the write.
- **Two lines.** Each line has its own free value, so two pairs of one width do not share one (`shared_two_pairs`).

#### False `FAIL` results

Two classes of correct pairs fail. Neither class can make two different designs pass.

- **A pair that needs a fact of the reachable states.** The free value takes values that the design never reaches. A counter to 9 that tests `c == 9` is equal to a copy that tests `c >= 9` in each reachable state. In the state 10, the next values differ, so the pair fails as `shared` (`count_shared`). It passes as `invariant` (`count_invariant`), and it can pass with a `power-on` line and the outputs only. An output that reads an unreachable combination of two `shared` pairs fails in the same way (`shared_unreachable`).
- **A retimed pair.** `r <= d + 1; q = r` against `r <= d; q = r + 1` has two registers with different values. A witness that only copies bits cannot prove it. It fails with each kind of line (`retime_shared`, `retime_invariant`, and `retime_power_on`).

#### The default kind

A `shared` pair is the default kind, and an `invariant` pair is the fallback for a pair that fails as `shared`. This is the recommendation of section 13.4. The name map of `cargo xtask sec` (the key `names = true`) gives each register a `shared` pair. A line of the map file replaces a generated pair, for example with the kind `invariant`.

#### Evidence

A scratch run on 2026-12-24 compared units of the reference of `TinyRocketConfig` with themselves and with a mutant. The text of the reference is not in the repository (#673). Each mutant changes the update of one register of the unit. The map paired each register with itself as a `shared` pair. Each time is the time of the result line, from the reading of the two sides to the result.

| Unit | Register bits | Against itself | Against a mutant |
| -- | -- | -- | -- |
| `MulDiv` | 116 | `PASS`, 0.6 s | `FAIL`, 0.7 s |
| `Rocket`, flat with its children | 2,778 | `PASS`, 51 s | `FAIL`, 10 s |
| `Queue2_TLBundleD_a32d8s1k1z4u` with `ram_2x10` | 23 | `PASS`, 0.6 s | `FAIL`, 0.6 s |
| `CSRFile` alone | Not counted | `FAIL` with no engine: two clocks (section 6.5) | The same |
| `RocketTile`, flat, with its macro models as registers | 169,704 | `UNKNOWN`: the cover run reached its limit, 444 s | `UNKNOWN`, 442 s |

- `MulDiv` against itself with `power-on` lines only gave `UNKNOWN` after 603 s, and so did the same pair with `invariant` lines. Both engines reached their limit in each run.
- Thus the tool reaches the first milestone of section 13.5: `MulDiv` against itself passes with `shared` pairs by name.
- `RocketTile` has 17,917 registers, and most of them are words of its macros. The cover run of `smtbmc` stops it. With its macros as child stand-ins, it passes (section 4.9).
- The peak memory of each job was 1 GB or less, and 6 GB for `RocketTile`.

### 4.8 Child stand-ins

#### The rule

> A `child` line of the map names an instance of `R` and an instance of `S`, each by its path below the top, for example `m.u`. The tool replaces the two instances with one stand-in. In each cycle, each output pin of the child is one free value on both sides. The engine proves that each input pin of the child is equal on the two sides, in each cycle from cycle 0 on. The line pairs the power-on state of the two instances bit for bit. The checks below must pass, or the tool refuses the stand-in.

The tool removes each such instance before `flatten` and before `memory_map` of Yosys. Each input pin becomes an output of the side, and each output pin becomes an input of the side. Thus no register and no memory word of the child is in the miter. The obligation is item 6 of section 4.1 together with the outputs.

#### The checks with no engine

A fault of a check gives `FAIL` with no engine, as in section 4.2.

1. **One text.** The two modules have one text. The tool compares them after `proc` of Yosys, with each level below them flattened into them. It ignores the source positions, the names that Yosys makes, and the attribute `module` of each instance that `flatten` puts into it (section 4.17). The parameters are a part of a module, so two depths of a memory are two texts. A child with two texts needs its own proof (section 4.15). Without a proof, two texts are a fault (`child_two_texts`). The text of a box is not its function. Yosys drops the body of a module with the attribute `blackbox`, and `flatten` does not go into a module with the attribute `whitebox`. Thus a box is a fault, also with one text (`child_box`).
2. **No free value inside.** Each `x` is a free value of its side (section 4.5), so two copies of a text with an `x` are not one function. The module has no `x` constant, no cell of the table `FREE`, and no memory read that can be outside the range. The tool permits one `x`: `proc` gives the address and the data of a memory write an `x` where the enable of the write is 0. Such a write writes no bit, and the tool checks that nothing else reads the `x`. Each state cell other than a register and a memory port is a fault too, for example a latch. An output bit of the child that nothing drives is a free value of each side too, so it is a fault. This check is a safety net: `check -assert` of Yosys already rejects such a text, and Yosys makes a module with no body a black box (`child_empty`).
3. **The clocks.**
   Each register and each memory port with a clock is on the rising edge of a pin of the child.
   The parent drives each such pin with a clock of the side, with no cell between (section 4.10).
4. **The pins.** Each pin of the child has a connection on each side.
5. **No cycle.** The union of the combinational paths through the stand-ins of the two sides has no cycle (see below).
6. **One to one.** An instance is in at most one `child` line.

#### Soundness

Take a real trace of each side. The two traces start from power-on states that the lines permit, and they have equal inputs. The induction over the cycles shows two facts for each cycle `t`:

1. The two instances of each `child` line have equal states in cycle `t`.
2. The two real traces up to cycle `t` are a trace of the miter. In it, each free value of an output pin equals the real output of the child, on both sides.

- **Base.** The `child` line pairs the power-on states, so fact 1 holds in cycle 0.
- **Step.** Take the pins of cycle `t` in an order of the union graph below. An output pin reads only the state of its child and the input pins before it. These input pins are equal, and the two children are one function, so the two outputs are equal. The free value takes this value. An input pin reads only the output pins before it, and their free values are the real values. The engine proved the input pins equal in each trace of the miter, so they are equal. Equal states and equal inputs give equal next states, so both facts hold for cycle `t + 1`.

The free values only add traces to the miter. Thus a `child` line can make a correct pair of designs fail, but it cannot make two different designs pass. The witness of section 13.1 copies the state of each instance into its partner. The two modules are one text, so their bits correspond one to one by name. The tool assumes nothing more about the state of a child.

#### The reset of a child

Item 7 of section 4.1 serves a child with its own proof. That proof assumes the reset of the child at 1 in cycle 0, so the parent must prove this reset. A child with one text needs no such proof. Its reset pin is an input, and the engine compares it in each cycle from cycle 0 on. The pair of the review in section 13.4 has two texts, so the tool refuses its stand-in with no proof (`child_reset_late`). With its proof, the parent fails on the reset pin of the child in step 0 (`proof_reset_late`, section 4.15). Without a stand-in, the pair fails (`child_reset_flat`). With one text, a reset that only one parent delays fails on the reset pin in cycle 0 (`child_reset_shift`).

#### The combinational order

An output pin of a child can read an input pin of the child with no register between. The parent can make an input pin from an output pin with no register between. Take a graph with a node for each pin of each `child` line. It has an edge from an input pin to each output pin that reads it in the child. It has an edge from an output pin to each input pin that the parent makes from it, on either side. A cycle of this graph is a fault (condition 4 of section 6.1).

The tool finds the paths in the netlists of Yosys, wire by wire. A register and a memory port with a clock end a path. The tool refuses these shapes:

- An output of a child that reads an input of the child, which the parent makes from that output (`child_cycle`). Without the check, the free value stands for a value that the real design does not have, and the engine gives `PASS`.
- Two children on one path through each other. One side can have the path in one direction, and the other side in the other direction (`child_cross`).

#### False `FAIL` results

These classes of correct pairs fail. None of them can make two different designs pass.

- **Two texts.** A child with two texts fails also when the two texts are equivalent.
- **An input that the child ignores.** The engine compares each input in each cycle, also where the child does not use it. An example is a read address where no read comes (`memory_child_masked`).
- **A cycle of the union only.** Neither side has a cycle, but the union has one (`child_cross`, against `child_cross_flat`).
- **An `x` that the child hides.** The tool does not prove that an `x` never reaches an output or a register of the child. It refuses each `x` outside the pattern of a memory write. A write under two nested conditions has another pattern, so it fails (`memory_child_nested`).
- **A path through a wide wire.** The tool follows whole wires, not bits, so a wire with two unrelated bits can make a false cycle.
- **A stand-in in a stand-in.** The module of a stand-in keeps each instance of a module of another stand-in. Such an instance is a fault of the outer child.

### 4.9 A memory as a child

A memory module can be a child of its parent. Section 13.3 gives three cases. The tool has the third case only. In it, the memory module has one text on both sides. The engine compares each input in each cycle, with no condition. This is the stand-in of section 4.8 for a module with a memory. The memory never becomes registers, because the tool removes the module before `memory_map`.

- **A word with no write.** The `child` line pairs the words of the two memories at power-on. A read of a word with no write thus gives one value on both sides (`memory_child_peek`). Against 0, it fails (`memory_child_unwritten`).
- **The pair of the review** (section 13.3). The read address differs where the parent does not read. The output shows the word there, so the designs differ, and the parent fails on the read address (`memory_child_review`). A parent that does not show the word is a false `FAIL` (`memory_child_masked`).
- **Two depths or two widths** are two texts, so the stand-in is a fault (`memory_child_depth` and `memory_child_width`).
- **A write in one parent only.** The parent fails on the write enable (`memory_child_write`).
- **A memory with an `x`.** A memory module of `firtool` with a direct read gives `x` where its read enable is 0 (section 4.5). Its stand-in is a fault, so the memory stays in the unit of its parent, as registers (`memory_child_x`). A memory that can read outside its range is a fault too (`memory_child_range`). Thus `rf_31x32` stays in `Rocket`.

The conditional comparison of the cases 1 and 2 of section 13.3 stays a proposal.

Section 13.3 says that two copies of one text are the same function of their power-on state and their inputs. This is false for a text with an `x`: each copy reads its own free value. Condition 2 of section 4.8 closes this gap.

#### Evidence

A scratch run on 2026-12-25 compared units of the reference of `TinyRocketConfig` with themselves and with three mutants. The text of the reference is not in the repository (#673). The map has a `child` line for each stand-in and a `shared` line for each register of the parent. The mutants change the logic of the parent, the wiring of an input of a child, and the next value of a register. Each time is the time of the result line.

| Unit | Stand-ins | Registers | Against itself | Logic | Wiring | Register |
| -- | -- | -- | -- | -- | -- | -- |
| `RocketTile` | The 5 macros | 423 | `PASS`, 131 s | `FAIL`, 17 s | `FAIL`, 17 s | `FAIL`, 21 s |
| `DCache` | Its 2 macros | 62 | `PASS`, 2.7 s | `FAIL`, 2.0 s | `FAIL`, 2.1 s | `FAIL`, 2.3 s |
| `ICache` | Its 3 macros | 12 | `PASS`, 1.1 s | `FAIL`, 1.0 s | `FAIL`, 1.1 s | `FAIL`, 1.0 s |
| `Rocket` | `MulDiv`, `RocketALU`, `BreakpointUnit`, `Arbiter3_LLWB`, `CSRFile`, and `PlusArgTimeout` | 144 | `PASS`, 23 s | `FAIL`, 5.9 s | `FAIL`, 6.0 s | `FAIL`, 8.4 s |

- `RocketTile` against itself now passes. With its macros as registers, the cover run reached its limit (section 4.7).
- The largest process of a `RocketTile` run used 128 MB. With the macros as registers, the job used 6 GB (section 4.7). The largest process of each other run used 70 MB or less.
- Each mutant fails with a counterexample of `smtbmc`. A wiring mutant fails on the input pin of its macro. The logic mutant of `RocketTile` fails on the address of a macro of the instruction cache.
- The stand-in of `IBuf` is a fault, because it has a cell `$shiftx`. The stand-in of `rf_31x32` is a fault, because a read can be outside the range. Both stay in `Rocket`.
- `CSRFile` has two clock pins, and `Rocket` drives both with its clock. Thus check 3 permits its stand-in.
- The queue of `memory_child_queue` passes in about 1 s with its memory as a child, at 64, 256, 512, and 1,024 words. Flat, with a `power-on` line for each word, it passes at 64 and 256 words with `abc pdr`. At 512 and 1,024 words, both engines reach their limit of 300 s.

### 4.10 More than one clock

#### The rule

> The key `clock` of a side names its first clock input, and the key `clocks` names its other clock inputs.
> The two sides have the same number of clocks, and the tool pairs them by position.
> Each pair of clocks is one free input of the miter, and the two sides share it.
> With more than one clock, the engine counts steps.
> In each step, each clock and each other input takes a free value, and no assumption relates two clocks.
> A register changes in step `t + 1` only when its clock is 0 in step `t` and 1 in step `t + 1`.
> It then takes its next value of step `t`.
> No register changes in step 0.
> The reset is 1 in each step before the first rising edge of the first clock.
> After that edge, the reset is a free input.
> The engine proves each assertion of section 4.1 in each step from step 0 on.
> The tool checks three conditions with no engine, or it refuses the pair.
> First, each register is on the rising edge of a clock of its side, with no cell between the clock input and the register.
> Second, no register reads a clock at a pin other than its clock pin, also through cells.
> The check reads the netlist after `proc` and `flatten` of Yosys.
> The pins of a child stand-in count as outputs of the side.
> Third, each clock pin of a child stand-in is a clock of its side, with no cell between.
> Section 4.12 gives each end of a clock in the netlist and the mode in which the tool permits it.

The tool runs SymbiYosys in its mode `multiclock on`, and `sby` then runs `clk2fflogic` of Yosys.
This pass gives the steps above.
A scratch run on 2026-12-25 checked them with both engines.
No register changed in step 0, and a register took the value of its input in the step before its edge.
A pair with one clock keeps the rule of section 4.1, in which a step is a cycle.
This holds where it has no asynchronous reset and no clock at an output.
A pair with an asynchronous reset counts steps also with one clock (section 4.11).

#### The words of section 4.1 with more than one clock

- **Step 0** holds the power-on state.
  Each register bit has its free power-on value in step 0.
  The lines of the map pair these values in step 0 only (section 4.2).
- **Cycle 0** is the steps before the first rising edge of the first clock.
  With one clock, cycle 0 is step 0.
- **The reset in cycle 0.**
  The reset is 1 in each step of cycle 0.
  Thus the first update of each register on the first clock reads the reset at 1.
  Another clock can rise in cycle 0, also more than once, or it can stay still.
  After cycle 0, the reset is free, as in section 4.1.
- **The comparison.**
  Each output, each `invariant` pair, each `shared` pair, and each input pin of each child must be equal in each step from step 0 on.
- **A `shared` pair.**
  Each reader of its two registers reads one free value in each step.
  The engine proves the two registers equal in each step.
  In a step where one clock rises alone, only the registers on that clock change.
- **A child.**
  A clock pin of a child is an input pin.
  The engine compares it in each step, as each other input pin.
- **The cover** reaches cycle 2, which is the second rising edge of the first clock.
- **A counterexample** names the first step in which a value differs.
  The depth of 5 of `smtbmc` counts steps.

#### Soundness

The claim has this form.
Take each sequence of values of the clocks and the inputs in the steps, with the reset at 1 in cycle 0.
Take each pair of power-on states that the lines permit.
Then each output of the two sides is equal in each step.

- **The steps.**
  Each clock is free in each step.
  Thus the steps hold each order of the edges: one clock alone, two clocks in one step, and a clock that never rises.
  Two clocks with one frequency, with a ratio, or with no relation all give such sequences.
  Thus the claim needs no relation of the clocks.
  A simulator that raises two clocks at one time updates each register from the values before that time, and so does a step.
- **The power-on pairs.**
  The argument of section 13.2 holds with steps in place of cycles.
  The assumption is only on the free power-on values in step 0.
  A form that pairs the values in each step of cycle 0 is wrong.
  A register on another clock can change in cycle 0, and the assumption then removes each trace in which the two sides differ there.
- **The reset.**
  The reset in cycle 0 stays the only assumption on an input.
  It relates the reset and the first clock, and no other clock.
  Another clock can rise while the reset is 1, so the claim covers this case too.
- **A `shared` pair.**
  The induction of section 4.7 goes over the steps.
  In step `t + 1`, a register keeps its value of step `t`, or it takes its next value of step `t` when its clock rises.
  The engine proves the two registers equal in each step, for each value of each clock.
  Thus fact 1 of section 4.7 holds in each step, and each pair of real traces is a trace of the cut miter.
- **A child.**
  The induction of section 4.8 goes over the steps.
  A child changes its state only at a rising edge of a clock pin.
  Its pins are equal on the two sides in each step, so the two states stay equal.
- **The clock checks.**
  The engine sees only the clock inputs of the top as clocks.
  A cell can make a clock, such as a gated clock or a falling edge.
  The steps have no model of the edges of such a clock, so check 1 refuses a register on it.
  A register reads its inputs in the step before its edge, and its own clock is 0 there.
  A simulator reads 1 there, because the clock is 1 when the register reads it.
  Thus a register that reads its clock as data has another value in the steps than in the text.
  Check 2 refuses each such read, also through cells.
  A cell before an output shows the clock of its own step, as a simulator does, so the tool permits it in steps (`clocks_output`).
  The check reads the netlist of Yosys after `proc` and `flatten`, so it sees only the cells that stay there.
  The reader of Yosys folds a cell with a constant operand, such as `clock_b & 1'b1`, into a connection.
  The check then sees a connection, and it permits it.
  An earlier form of this rule said that the engine reads the one clock of a pair as a free value in each cycle.
  That is false: in cycles, the engines read the clock as 0 (section 4.12).
  Thus a pair with one clock runs in steps where a clock reaches an output or a data pin of a child (`clock_data_one`).
- **The first clock.**
  The first clock is a part of the claim, because the reset rule names it.
  The rule removes each trace in which the reset falls before the first rising edge of the first clock.
  Thus two designs can pass with one clock as the first clock and fail with another (`clocks_first` and `clocks_first_other`).
  Both results are correct for their claims.
  The user must choose as the first clock the clock to which the environment makes the reset synchronous.
  The result line names the first clock of each side as the reset clock, so the inventory shows this part of the claim.
- **The other clocks.**
  The pair file states which clocks pair, as a port map does.
  This pairing adds no assumption, so a result holds for each value of each pair of clocks in each step.

The claim does not cover a race of an input with an edge in one instant.
It also does not cover the timing of a crossing between two clocks, or a glitch of a clock (section 6.5).

#### False `FAIL` results

These classes of correct pairs fail, or the tool refuses them.
None of them can make two different designs pass.

- **A port that needs a relation of the clocks.**
  `Rocket` drives both clocks of `CSRFile` with one clock.
  A port that merges the two clocks of `CSRFile` fails against it alone.
  Such a child goes into the unit of its parent, which ties the clocks.
- **A gated clock or a falling edge.**
  Check 1 refuses them, also when the other side has the same function with a register enable.
- **A clock as data.**
  Check 2 refuses each read of a clock by a register, also where the read cannot change the value of the register.
- **A weaker induction of `smtbmc`.**
  Its depth of 5 steps holds fewer cycles of each clock.
  `abc pdr` has no depth.

#### Attack pairs

Each pair below must fail, or the tool must refuse it.
The pairs are in `tests/sec/`, and the inventory holds their results.

| Pair | The attack | Result |
| -- | -- | -- |
| `clocks_swap` | Each register of the subject is on the other clock. | `FAIL` in step 1, on an output |
| `clocks_together` | The subject is correct only when the two clocks rise together. | `FAIL` in step 1, on an output |
| `clocks_reset_b` | The subject is correct only when the second clock does not rise while the reset is 1. | `FAIL` in step 1, on a `shared` pair |
| `clocks_fall` | A register is on the falling edge of the second clock. | Refused by check 1 |
| `clocks_shared_other` | The two registers of a `shared` pair are on two clocks. | `FAIL` in step 1, on the pair |
| `clocks_child_other` | A child gets the second clock on one side and the first clock on the other side. | `FAIL` in step 0, on the clock pin |
| `clocks_data` | A register reads its own clock as data. | Refused by check 2 |
| `clocks_output` | A cell between the second clock and an output | `FAIL`, on the output |
| `clock_data_one` | A cell between the one clock of a pair and an output | `FAIL` in steps, on the output |
| `clocks_first_other` | The pair `clocks_first` with the second clock as the first clock | `FAIL` in step 3, on an output |
| `clocks_gated` | A gated clock of the second clock and an enable, against a register enable | Refused by check 1 |
| `clocks_order` | The pair file of the subject gives its two clocks in the other order. | `FAIL` in step 1, on a `shared` pair |
| `clocks_count` | Only one side names the second clock. | Refused |
| `clocks_unpaired` | The register on the second clock has no line, and an output shows it. | `FAIL` in step 0, on an output |

Three pairs are correct, and each passes: `clocks_self`, `clocks_renamed`, and `clocks_child_self`.
`clocks_first` passes, because its reset clock is `clock`.
The subject differs from the reference only where the reset falls before the first rising edge of that clock.
The mutants `clocks_mutant` and `clocks_renamed_mutant` fail in step 1.
`clocks_child_other` is the mutant of `clocks_child_self`.

Two scratch runs show that the rule needs its parts.
Without the mode `multiclock on`, `clocks_swap`, `clocks_together`, `clocks_shared_other`, and `clocks_order` pass.
Without check 2, `clocks_data` passes.

#### Evidence

A scratch run on 2026-12-25 compared units of the reference of `TinyRocketConfig` with themselves and with mutants.
The text of the reference is not in the repository (#673).
The map has a `shared` line for each register, and the stand-ins of section 4.9.
Each time is the time of the result line.

| Unit | Clocks | Registers | Against itself | Logic | Clock | Register |
| -- | -- | -- | -- | -- | -- | -- |
| `CSRFile` alone | 2 | 84 | `PASS`, 4.9 s | `FAIL`, 2.7 s | `FAIL`, 2.6 s | `FAIL`, 3.0 s |
| `Rocket` with its 6 stand-ins | 1 | 144 | `PASS`, 24 s | Not run | Not run | Not run |
| `RocketTile` with its 5 macros as stand-ins | 1 | 423 | `PASS`, 129 s | Not run | Not run | Not run |

- The logic mutant changes an output, and it fails on that output in step 0.
  The clock mutant moves the registers of the second clock to the first clock, and it fails on a `shared` pair in step 1.
  The register mutant inverts the next value of a register, and it fails on its pair in step 1.
- `Rocket` and `RocketTile` keep their result of section 4.9, in about the same time.
- The largest process of a `CSRFile` run used 56 MB, of a `Rocket` run 68 MB, and of a `RocketTile` run 127 MB.
- 26 modules have two or more inputs with `clock` in their names.
  In 11 of them, the registers below the module use two or more clocks.
  Of these 11, only `CSRFile` reaches an engine, and it passes.
  Each of the other 10 has a register with an asynchronous reset, which the tool then refused (section 4.11).
- The reader of section 5 rejects the text of `ChipTop`.
- Of the other 14 modules, 9 pass against themselves.
  Their registers use one clock, or they only pass clocks through.
  Four have a register with an asynchronous reset, which the tool then refused.
  `TilePRCIDomain` holds `RocketTile` with its macros as registers, and its cover run reaches its limit, as in section 4.7.

### 4.11 An asynchronous reset

#### The rule

> A register with an asynchronous reset is a cell `$adff` or `$adffe` of Yosys, after `proc` and `flatten`.
> Its reset value is a constant with no `x`.
> Its asynchronous reset is a function of the inputs of its side, with no register and no free value between.
> An output pin of a child stand-in counts as an input here, as the soundness below says.
> Thus the reset input, another input, or an expression of inputs such as `reset | ~x` can be such a reset.
> A signal from a register cannot be such a reset, for example the output of a reset synchronizer.
> In a child stand-in, the reset of such a register is a function of the input pins of the child in the same way.
> A pair with such a register on either side, also in a child stand-in, runs in the steps of section 4.10.
> This holds also for a pair with one clock.
> In each step in which its reset is active, the register shows its reset value at once.
> In each other step, it keeps its value, or it takes its next value of the step before where its clock rises.
> Thus after a step with an active reset, the register holds its reset value until the next rising edge of its clock.
> A `power-on` line pairs the power-on values of its two registers, as section 4.2 says.
> The miter states the line in step 0: the two registers are equal there, or the reset of one of them is active there.
> The tool refuses each other state cell with no engine, for example `$aldff`, `$dffsr`, and `$dlatch`.

#### Why the steps

The miter of section 4.1 has one step in each cycle.
SymbiYosys gives a register with an asynchronous reset there the model of `async2sync` of Yosys.
The reset has one value in each cycle, so it cannot rise and fall between two edges of the clock.
A register with an asynchronous reset clears at such a pulse, and a register with a synchronous reset does not.
The pair `async_sync` shows the difference.
Its reference has an asynchronous reset.
Its subject has a synchronous reset, and its output shows 0 where the reset is 1.
The two designs give equal outputs for each sequence with one reset value in each cycle.
After a pulse between two edges, the reference shows 0, and the subject shows its old value.
In the steps of section 4.10, the reset is a free input in each step, so the engine finds this pulse.
In a scratch run, the miter of section 4.1 proved the pair, and the steps gave a counterexample.
Thus the tool uses the steps for each pair with an asynchronous reset.
The result line then names the reset clock of each side, as section 4.10 says.

#### The power-on pairs

Where the reset of a register is active in step 0, the register shows its reset value in step 0.
It holds this value after step 0 too, so its power-on value never shows.
Take one power-on value for the two registers of a line.
The assumption of the rule then permits the same values in step 0 in each of three cases:

- **Neither reset is active.** Both registers show the power-on value, so they are equal.
- **One reset is active.** That register shows its reset value, and the other register shows the power-on value, which is free.
- **Both resets are active.** Each register shows its reset value, and the power-on value never shows.

Thus the assumption pairs the power-on values, as section 4.2 says.
For each value of the inputs, one power-on value for the two registers satisfies it.
Thus it removes no input sequence, and some trace always satisfies it.

A form that assumes the two registers equal in step 0 with no condition is wrong.
Take the pair `async_none`.
Its reference holds its register, and the reset clears it at once.
Its subject holds its register, and it has no reset.
With the line `power-on r r`, that form forces the power-on value of the subject to 0, the reset value of the reference.
Then the engine proves the pair, but the subject can show 1 in each cycle.
With the rule, the pair fails in step 0.
The pair `async_input` is the same, but a data input clears the register of its subject.
The input can be 0 in step 0, so the subject can show its power-on value.
Where two reset values differ, the form with no condition removes each trace, and only the cover finds it.
With the rule, the pair `async_power_on_value` has a line between two registers with the reset values 0 and 1, and it fails in step 0.

#### The other words

- **A `shared` pair.**
  The value of a register in step `t + 1` is a function of four values.
  These are its value in step `t`, its next value of step `t`, its clock, and its reset in step `t + 1`.
  Its reset is a function of the inputs, and the inputs are equal on the two sides.
  Thus the induction of section 4.7 goes over the steps, as section 4.10 says.
  A register with an asynchronous reset differs from a register with a synchronous reset in step 0 (`async_shared_sync`).
- **A child.**
  The rule of section 4.8 stays, so the two modules have one text.
  The reset pin of a child is an input pin, and the engine compares it in each step (`async_child_reset`).
  A register with an asynchronous reset shows its reset in the same step.
  Thus the check of a cycle in section 4.8 follows a path from the reset of such a register to its output.
  Without this path, the check does not see the cycle of `async_child_cycle`.
- **A clock as data.**
  Section 4.12 applies to each pair, also to a pair with an asynchronous reset (`async_clock_data`).

#### Soundness

The claim of section 4.10 holds, with the steps above for a register with an asynchronous reset.
`clk2fflogic` of Yosys gives these steps.
A scratch run on 2026-12-25 checked them with both engines.
The reset acted in its own step, and the register held the reset value after the reset fell.

- **A function of the inputs.**
  In each step, the reset of a register is then a function of the inputs of the same step.
  The inputs are equal on the two sides.
  Thus the inductions of sections 4.7 and 4.8 need no order of the registers in one step.
  A reset from a register would make the value of one register in a step depend on another register in the same step.
  A `shared` pair cuts that read, and a cycle of such reads has no meaning.
  Thus the tool refuses such a reset (`async_synchronized`).
  The tool permits a reset synchronizer whose registers the reset input clears (`async_synchronizer_self`).
- **A reset from a child stand-in.**
  An output pin of a child stand-in is an input of its side, so an asynchronous reset can read it.
  In the miter, the pin is one free value in each step, and the two sides share it.
  Thus the two resets are equal by construction where their other inputs are equal.
  The induction of section 4.8 gives the free value the real output of the child, which is equal on the two sides.
  The pin is a value of the same step, so the order of section 4.8 must put the pin before the reset.
  The check of a cycle in section 4.8 follows the path from a reset to its register, so it finds each other order.
  The pair `async_child_output` passes, and `async_child_output_mutant` fails.
- **The reset rule.**
  The reset in cycle 0 stays the only assumption on an input.
  After cycle 0, the reset is free in each step, so it can rise and fall between two edges.
- **The reset value.**
  An `x` in a reset value would be a value that the two engines read in two ways.
  Thus the tool refuses it (`async_unknown`).
- **Other cells.**
  `$aldff` loads a value that is not a constant, and `$dffsr` sets and clears each bit with its own signal.
  The reading of a side refuses both.
  `proc` of Yosys already rejects the texts of the pairs `async_load_value` and `async_set_reset`.
- **A cell `$adffe`.**
  `proc` of Yosys gives a register with an asynchronous reset as a cell `$adff`, with its enable in its next value.
  Only a later pass of Yosys gives a cell `$adffe`, and the tool runs no such pass.
  Thus a unit test of `xtask`, and no pair, covers the reading of `$adffe`.

The claim does not cover the release of a reset at an edge of the clock.
It also does not cover a pulse shorter than the delay of a cell, or a value between 0 and 1 (section 6.5).

#### False `FAIL` results

These classes of correct pairs fail, or the tool refuses them.
None of them can make two different designs pass.

- **A reset from a register.**
  The tool refuses it also when both sides have the same synchronizer.
  The synchronizer and the registers that it clears must then be in two units.
- **A register with an asynchronous reset and a `shared` line.**
  The free value of the line covers each value, also a value that the reset does not permit.
  Such a pair fails as `shared`, and it can pass with a `power-on` or an `invariant` line, as section 4.7 says.

#### Attack pairs

Each pair below must fail, or the tool must refuse it.
The pairs are in `tests/sec/`, and the inventory holds their results.

| Pair | The attack | Result |
| -- | -- | -- |
| `async_sync` | An asynchronous reset against a synchronous reset, with the output at 0 in each cycle with the reset at 1 | `FAIL` in step 4, on an output |
| `async_value` | The reset values 0 and 1 | `FAIL` in step 0, on an output |
| `async_low` | A reset that acts on 0 on one side only | `FAIL` in step 0, on an output |
| `async_none` | An asynchronous reset against no reset, with a `power-on` line | `FAIL` in step 0, on an output |
| `async_synchronized` | The subject clears its register with a registered copy of the reset. | Refused |
| `async_input` | A data input clears the register of the subject, with a `power-on` line. | `FAIL` in step 0, on an output |
| `async_shared_sync` | A `shared` pair of an asynchronous and a synchronous reset | `FAIL` in step 0, on the pair |
| `async_child_reset` | The reset pin of a child with an asynchronous reset gets two signals. | `FAIL` in step 0, on the pin |
| `async_clocks_sync` | The register of the second clock has an asynchronous reset on one side only. | `FAIL` in step 0, on a `shared` pair |
| `async_power_on_value` | A `power-on` line between the reset values 0 and 1 | `FAIL` in step 0, on an output |
| `async_child_cycle` | A cycle through the reset pin of a child and its output | Refused |
| `async_clock_data` | A cell reads the one clock of a pair with an asynchronous reset. | `FAIL`, on the output |
| `async_unknown` | A reset value with an `x` | Refused |
| `async_load_value` | A reset that loads a value that is not a constant | Refused by Yosys |
| `async_set_reset` | An asynchronous set and an asynchronous reset | Refused by Yosys |

These pairs are correct, and each passes: `async_self`, `async_renamed`, `async_synchronizer_self`, `async_clocks_self`, `async_child_self`, and `async_low_self`.
`async_self` passes with no line, because the reset hides each power-on value in step 0.
Their mutants fail: `async_mutant`, `async_renamed_mutant`, `async_synchronizer_mutant`, `async_clocks_mutant`, and `async_child_mutant`.
`async_low` is the mutant of `async_low_self`.

Two scratch runs show that the rule needs its parts.
Without the steps, `async_sync` passes.
With the assumption in step 0 with no condition, `async_none` and `async_input` pass, and `async_power_on_value` fails only in the cover.

#### Evidence

A scratch run on 2026-12-25 compared units of the reference of `TinyRocketConfig` with themselves.
The text of the reference is not in the repository (#673).
The map has a `shared` line for each register, and the stand-ins of section 4.9 for `Rocket` and `RocketTile`.
The clocks of a unit are its inputs with a name that ends in `clock`, and its reset is the reset of its first clock.
Each time is the time of the result line.

| Units | `PASS` | `UNKNOWN` | Refused |
| -- | -- | -- | -- |
| The 19 modules with an asynchronous reset | 15, each in 2.2 s or less | 1: `TLDebugModuleInner` | 3 |
| The 26 modules with two or more clock inputs | 13, from 0.7 s to 289 s | 10 | 3 |

- The refused units are these.
  `DebugTransportModuleJTAG` and `JtagTapController` have a register on the falling edge of the JTAG clock.
  `DigitalTop` and `SerialTL0ClockSinkDomain` clear registers with the output of a reset synchronizer, so the reset reads a register.
  The reader rejects the text of `ChipTop`, because an IO cell drives its pad with `z` where its output enable is 0.
  Yosys rejects such a tri-state driver.
- Each `UNKNOWN` result in steps has a cover run that reaches its limit of 300 s.
  In the run of `CLINTClockSinkDomain`, Yices waited at step 3.
  On the same model, `yosys-smtbmc` with `z3` reached the cover in 0.5 s.
  Thus these results show a limit of the solver, not of the rule.
- `AsyncQueue` has two clocks, and the second reset clears the registers of the second clock.
  It passes in 2.5 s.
- Three mutants of each of `AsyncQueueSink_Phit` and `AsyncQueue` fail, each in 2.0 s or less.
  They change an output, invert the next value of a register, and set the reset value of that register to 1.
  The mutants of `AsyncQueue` change the register of the second clock.
  Each fails in step 0, or in step 1 or 3 for the next value.
- `CSRFile`, `Rocket`, and `RocketTile` keep their result: `PASS` in 5.3 s, 23 s, and 129 s.
- `TilePRCIDomain` holds `RocketTile` and registers with an asynchronous reset, so it runs in steps.
  With its macros as stand-ins, both engines give no proof in 658 s.
  With its macros as registers, the cover run reaches its limit after 482 s, and the job used 8 GB.
  Each other job used 1 GB or less.

### 4.12 The clocks of the one-step miter

#### The model

A pair with one clock and no asynchronous reset runs in cycles, with one step in each cycle.
SymbiYosys then runs no `clk2fflogic`, and each register takes its next value in each step.
The clock input stays in the netlist, but the engines read it as 0 in each step.
A scratch run showed it.
A design whose output is its clock passed against the same design with the output 0, with both engines (`clock_output_one`).
Thus in cycles the clock is no signal, and a value that reads the clock is not a value of the real design.
Only a pin that the engine reads as a clock is a faithful use of a clock there.

#### The rule

> In cycles, a clock can reach only clock pins of registers and of child stand-ins, with no cell between.
> A clock that reaches an output of the side or a data pin of a child stand-in makes the pair run in steps.
> This holds with or without cells between.
> In steps, each clock is a free input in each step, as section 4.10 says.
> A clock that reaches another pin of a register is refused in both modes, also through cells (check 2 of section 4.10).
> So is a clock that reaches a cell outside the registers and the tables `PLAIN` and `FREE`.
> The result line names the mode: one step in each cycle, or steps with their causes.

#### The ends of a clock

The tool follows each clock forward in the netlist after `proc` and `flatten`.
A connection and a cell of `PLAIN` or `FREE` pass the clock on, so they are no end.
The pins of a child stand-in are ports of the side, so the tool sees them as ends.
Each end has one of these kinds:

| Kind | The end | In cycles | In steps |
| -- | -- | -- | -- |
| `register clock pin` | The pin `CLK` of a register, with no cell between | Permitted | Permitted |
| `child clock pin` | A pin that clocks a register or a memory port of a child stand-in, with no cell between | Permitted | Permitted |
| `output` | An output of the side | Steps | Permitted |
| `child data pin` | Another pin of a child stand-in, or a clock pin through a cell | Steps | Permitted, and check 3 refuses a clock pin through a cell |
| `register input` | Another pin of a register, or its pin `CLK` through a cell | Refused | Refused |
| `other cell` | A pin of each other cell | Refused | Refused |

After `memory_map`, a side holds no memory port, so only a child stand-in has one.
A unit test of `xtask` fails when a kind of the code has no row in this table.
The tool sorts each end that it does not know as an `other cell`, so it refuses it.
The result line names each cause of the steps: a clock at an output, or a clock at a named pin of a named child.
A clock at a data pin that nothing in the child reads also forces steps.
Cycles would be sound for such a pin, and this point stays open.

#### Soundness

- **An output in steps.**
  In each step, the output shows the clock of that step, as a simulator does.
  Both sides read one free clock, so a difference shows in some step.
- **A child data pin in steps.**
  The engine compares the pin in each step.
  The two copies of the child have one text, so equal pins in each step give equal outputs (section 4.8).
  This holds also where the child reads the pin into a register.
- **A child clock pin.**
  Check 3 of section 4.10 makes the pin a clock of its side, with no cell between, on both sides.
  Thus both copies of the child get one clock, and the miter reads no value of the pin.
  The child can also read its clock pin as data, or show it at an output.
  The two copies have one text and one waveform on each pin, so they still agree.
  An output pin of the child is one free value of the miter in each step, on both sides.
- **A register input.**
  A register reads its inputs in the step before its edge, as section 4.10 says.
  In cycles, it reads the clock as 0.
  Neither is the value of a simulator, so the tool refuses such a read in both modes.
- **A clock in its own block.**
  Yosys reads `if (clock)` in a block `always @(posedge clock)` as 1, so the walk sees no read of the clock there.
  A simulator runs that block at the rising edge, where the clock is 1, so the reading keeps the meaning of the text.
- **Cycles.**
  With the rule, no compared value reads a clock in cycles.
  Each such value is a function of the state, the inputs, and the free values of the cycle.
  Each of these has the same meaning in the miter as in the real design, so the argument of section 4.1 holds.

#### Attack pairs

| Pair | The attack | Result |
| -- | -- | -- |
| `clock_output_one` | An output shows the clock, against an output at 0. | `FAIL` in steps, on the output |
| `clock_output_through` | The same through a module that passes the clock on | `FAIL` in steps, on the output |
| `clock_child_data` | A data pin of a child gets the clock, against 0. | `FAIL` in steps, on the pin |

Their twins compare each design with the clock with itself, and each passes.
These are `clock_output_self`, `clock_output_through_self`, and `clock_child_data_self`.
The code of the branch before this rule ran the three attack pairs in cycles, and each passed.

#### Evidence

A scratch run on 2026-12-25 compared units of the reference with themselves again, with the maps of section 4.11.
The text of the reference is not in the repository (#673).

| Unit | Mode | Result |
| -- | -- | -- |
| `CSRFile` | Steps for more clocks | `PASS`, 5.2 s |
| `Rocket` with its 6 stand-ins | Steps for a clock at an output | `PASS`, 57 s |
| `RocketTile` with its 5 macros as stand-ins | One step in each cycle | `PASS`, 130 s |
| `AsyncQueue`, `AsyncQueueSink_Phit`, and `AsyncQueueSource_Phit` | Steps | `PASS`, 1.6 s or less each |

- Only `Rocket` changed its mode, and its time grew from 23 s to 57 s.
  With the macro `SYNTHESIS`, the stand-in `PlusArgTimeout` has no register.
  Thus its pin `clock` is a data pin, and nothing in the child reads it.
  The clock at that pin makes the pair run in steps.
  A data pin that nothing reads could stay in cycles, but the rule does not use this yet.
- Each job used 1 GB or less.

### 4.13 Parts of registers in a line

#### The rule

> A line of the kind `power-on`, `invariant`, or `shared` pairs the bits of its two sides, bit for bit.
> A side of such a line is one part, or a list of parts in braces, for example `{a, b[3:0]}`.
> A part is a whole register, or the bits `h` down to `l` of a register with the range `[h:l]` after its name.
> The first part of a list holds the high bits, as in a concatenation of Verilog.
> Bit `k` of the reference side pairs with bit `k` of the subject side.
> A range counts in the declared indices of its register, not from bit 0 of the wire of Yosys.
> Thus for `reg [8:1] w`, `w[8:5]` names the four high bits, and `w[7:0]` is outside the register.
> For `reg signed [3:-4] s`, `s[-1:-4]` names the four low bits.
> A range of a register with an ascending declared range, such as `[0:7]`, is a fault, and a whole such register is no fault.
> A word of a memory is the register `m[i]` (section 6.4), with its declared address `i`.
> Thus a memory `m [4:5]` has the words `m[4]` and `m[5]`.
> `m[i][7:0]` names bits of a word, and `m[i]` names the whole word.
> A `child` line keeps the paths of two instances.
> The tool checks four conditions with no engine, or the pair fails.
> First, each part names a register of its side, and its range is inside the declared bits of that register.
> Second, the two sides of a line have the same number of bits.
> Third, on each side, a bit is in at most one line of the three kinds, and at most once in that line.
> Fourth, no paired bit has a start value (section 4.2).
> A bit that no line names keeps its own free power-on value, and each reader reads its real value.
> The result line gives the number of such bits on each side.
> With the key `names`, a line replaces the generated pair of each register that it names, also in part.

A Silicon register of a struct type is one register for each field (#719).
The reference keeps such a value as one packed word, often in a memory, and `firtool` removes the fields that no reader uses.
A line of whole registers cannot pair the two forms, so each such proof needed a wrapper that packs the fields (#793).
With parts, the map pairs the packed word with the fields directly.

#### The checks with no engine

- **One line for each bit.**
  Each line pairs power-on values (sections 4.4 and 4.7).
  A bit in two lines gets two partners, and the assumption of cycle 0 then makes two bits of the other side equal.
  These two bits are independent in the claim, so the witness of section 13.2 does not exist for each start state.
  Section 13.2 shows the attack: such lines make `a ^ b` pass against 0.
  A bit in a `shared` line and in a `power-on` line is in two lines too, so the check refuses it.
  The check also refuses two lines with the same partner, because one rule for each bit is simpler than a rule for equal partners.
- **Equal widths.**
  A line with more bits on one side gives its extra bits no partner.
  The check gives a fault, as for two registers of two widths in section 4.2.
- **The order of the bits.**
  No check finds a wrong order, for example two swapped fields.
  Such a line pairs bits that hold different values, so the engine finds a difference (`slice_swapped`).

#### Soundness

- **The witness.**
  The argument of section 13.2 is over bits: the lines give a one-to-one map `L` of the paired bits.
  A part only changes which bits `L` pairs.
  The third condition keeps `L` one to one, so the copy of the witness exists for each start state.
- **The cut.**
  The miter cuts each register as section 4.7 says.
  The readers of a register read one value of its width.
  Each bit of a `shared` line comes from the free value of its line, at the place of the bit in the line.
  Each other bit comes from the register itself.
- **A `shared` line.**
  The induction of section 4.7 holds for each bit.
  Fact 1 is about the bits of each `shared` line, and fact 2 gives each free bit the real value of its pair.
  The engine asserts that exactly the bits of the line are equal on the two sides, in each cycle.
  A bit with no `shared` line keeps its real update and its own value in the miter, as a register with no line does.
  Thus each pair of real traces is still a trace of the cut miter.
- **The rest of a register.**
  A register can have bits in a `shared` line and other bits in no line.
  These other bits are state of the miter with their own power-on values.
  An output that reads them fails, as for a register with no line (`slice_unpaired_shown`).
  A difference in the update of such bits shows on an output or on a pair in a later cycle (`slice_remainder`).
- **An `invariant` line.**
  The engine asserts that the bits of the two sides are equal, as their readers read them.
  No bit of such a line is in a `shared` line, so the readers read the bits of the registers.
- **An asynchronous reset.**
  The tool splits a line into segments, and each segment holds a part of one register on each side.
  The assumption of step 0 holds for each segment: the two parts are equal, or the reset of one of the two registers is active.
  A reset acts on a whole register, so this is the condition of section 4.11 for each bit.
  Where a reset is active, the segment shows the bits of the reset value of its register (`slice_async_value`).
- **A child stand-in.**
  The reading of a side removes each register of a stand-in (section 4.8).
  Thus a part of such a register names no register of the side, and the first condition refuses it (`slice_child`).
- **Cycles and steps.**
  The rule adds no clock and no cell, so each mode keeps its rule of sections 4.10 to 4.12.
- **The bits with no line.**
  Each such bit is free on its side, and the proof shows that no output depends on it (section 4.3).
  Its number in the result line shows how much of the state the witness leaves free.

#### A memory of packed words

A word of a memory is a register, so a line pairs a packed word with the registers of the fields of a struct.
The pair `slice_queue` compares a queue in SystemVerilog with the `Queue` of the package `util` with a struct element.
The queue packs each entry as `{last, data, flag}`, with the first field in the low bit.
The Silicon side has one register for each field of each slot.
These lines pair the two words with the two slots, the first in one line, the second in three:

```text
shared word[0] {q.reg$$slots$0e$last, q.reg$$slots$0e$data, q.reg$$slots$0e$flag}
shared word[1][9:9] q.reg$$slots$1e$last
shared word[1][8:1] q.reg$$slots$1e$data
shared word[1][0:0] q.reg$$slots$1e$flag
```

A field that only one side keeps has no line.
Its bits keep their own power-on values, so the pair passes only where no output reads them (`slice_pack` and `slice_dropped_shown`).

#### Attack pairs

Each pair below must fail, or the tool must refuse it.

| Pair | The attack | Result |
| -- | -- | -- |
| `slice_swapped` | A line that swaps two fields of two correct designs | `FAIL` in cycle 0, on an output |
| `slice_widths` | A line of 10 bits against 9 bits | Refused |
| `slice_twice` | A line that names one bit twice | Refused |
| `slice_overlap` | Two lines that name one bit | Refused |
| `slice_outside` | A range outside its register | Refused |
| `slice_unpaired_shown` | Two correct designs, and no line for a field that an output shows | `FAIL` in cycle 0, on an output |
| `slice_remainder` | A `shared` line for a part of a register, and a difference in the rest of the register | `FAIL` in cycle 1, on an output |
| `slice_dropped_shown` | A field of one side only, with no line, that an output shows | `FAIL` in cycle 0, on an output |
| `slice_async_value` | A line of parts with an asynchronous reset, and two reset values in a paired part | `FAIL` in step 0, on an output |
| `slice_child` | A part of a register of a child stand-in | Refused |
| `slice_pack_mutant` | The subject loads a field from the input of another field. | `FAIL` in cycle 1, on the pair |
| `slice_queue_mutant` | The reference writes a wrong field into its memory. | `FAIL` in cycle 1, on a pair |
| `slice_queue_swapped` | Lines that pair each word with the other slot | `FAIL` in cycle 0, on an output |
| `slice_offset_zero` | A range from bit 0 of a word declared as `[8:1]` | Refused |
| `slice_offset_shift` | Ranges of a word declared as `[8:1]` that count from bit 0 and stay inside the declared bits | `FAIL` in cycle 0, on an output |
| `slice_negative_swapped` | The two halves of a word declared as `signed [3:-4]` in the other order | `FAIL` in cycle 0, on an output |

These pairs are correct, and each passes: `slice_pack`, `slice_queue`, `slice_async_self`, `slice_offset`, `slice_negative`, and `slice_memory_offset`.
`slice_dropped_differs` passes too.
Its subject inverts a field that no line names and no output reads, so its outputs are equal to those of the reference.

#### Evidence

A scratch run on 2026-12-25 compared three queues of the reference of `TinyRocketConfig` with the `Queue` of `util`.
The element of each `Queue` is a struct of the package `tilelink`, so each slot has one register for each field.
The text of the reference is not in the repository (#673).
No module packs a field: a Silicon wrapper only gives the ports the names of the reference.
The map has a `shared` line for each control register.
Another `shared` line pairs each word of the memory with the fields of its slot.

| Queue | Element | Fields in a word | Bits with no line in the subject | Map | Swapped fields |
| -- | -- | -- | -- | -- | -- |
| `Queue2_TLBundleD_a32d8s1k1z4u` | `D` | 3, 10 bits | 22 | `PASS`, 0.8 s | `FAIL` in cycle 0 |
| `Queue2_TLBundleD_a32d32s7k1z3u` | `D` | 8, 50 bits | 0 | `PASS`, 0.9 s | `FAIL` in cycle 0 |
| `Queue2_TLBundleA_a32d32s7k1z3u` | `A` | 7, 84 bits | 2 | `PASS`, 1.2 s | `FAIL` in cycle 0 |

- The word of the first queue holds 3 of the 8 fields of the struct.
  The other 11 bits of each slot of the subject have no line, and no output reads them.
- The reference of the second queue writes 0 into four fields that have no input.
  The wrapper gives these fields the same constants.
- The third queue drops the field `corrupt`, 1 bit in each slot.
- The column "Swapped fields" uses the same map with two fields of each word in the other order.
- Each pair gave the same result in both modes: one step in each cycle, and steps with a scratch switch.
  So did each pair `slice_*` of `tests/sec/`.

### 4.14 Outputs compared after the reset only

#### The rule

> The key `after_reset` of a pair file lists outputs of the pair.
> The miter does not compare a listed output in the steps in which the reset rule of section 4.1 holds the reset at 1.
> These steps are cycle 0, or the steps before the first rising edge of the first clock (section 4.10).
> This window is not each step with the reset at 1.
> After the window, the environment can hold the reset at 1, and the miter compares each listed output there (`window_reset_held`).
> From the next step on, the miter compares each listed output as each other output.
> Each other assertion stays from step 0 on.
> These are the other outputs, the `invariant` and `shared` pairs, and the input pins of the child stand-ins.
> The result line lists the outputs of the key, so a `PASS` names its weaker claim.
> The tool refuses the key for a pair with no reset, a name that is no output, and a name that the key lists twice.

A queue of `firtool` with a depth that is no power of two has an index with more values than words (#766).
The power-on value of the index can be outside the memory.
In cycle 0, a read there has no driver, so it gives a free value in each cycle (section 4.5).
The Silicon port reads a fixed word there.
The source language has no free value in each cycle, so no port can be equal to such a read.
The reset sets the index in cycle 0, so the index is outside the memory only in the reset of cycle 0.

#### Soundness

The claim with the key has this form.
Take each input sequence with the reset at 1 in cycle 0, and each pair of power-on states that the lines permit.
Then each output that the key does not list is equal on the two sides from step 0 on.
Each listed output is equal on the two sides from the first step after the reset of cycle 0.

- **No assumption.**
  The key adds no assumption, and it removes no trace.
  It only removes the assertions of the listed outputs in the reset of cycle 0.
  Thus the engine proves exactly the claim above.
- **The state in the window.**
  The `shared` and `invariant` pairs keep their assertions from step 0 on, so the base case of the induction of section 4.7 stays.
  The miter reads no output.
  A register can keep the value of a listed output in the window, and the miter then compares that register or a later output (`window_state`).
- **The child stand-ins.**
  The engine compares each input pin of a child from step 0 on, so the induction of section 4.8 stays.
- **Equal after the reset.**
  From the first step after the window on, the claim compares each output in each step.
  Thus the key keeps the claim that the two designs are equal after the reset.

The key gives up the behavior of the listed outputs in the reset of cycle 0.
A reader of such an output while the reset is 1 can see two different values.
The composition of section 6.1 needs the outputs of a child equal from cycle 0 on.
Thus such a unit can be a child with its own proof only where its parent does not read these outputs in cycle 0.
Section 4.15 gives each such output of a child its own free value on each side in cycle 0 of the parent.
A parent that reads such an output in cycle 0 then fails where its reader shows the difference.
The claim for the top must list each such output.

A `shared` line of an index is not sufficient here.
Its free value can take a value outside the memory also after the reset, and the read there differs in that cycle.
An `invariant` line of the index keeps the real index, and the engine then proves the pair (section 4.7).

#### Attack pairs

Each pair below must fail, or the tool must refuse it.

| Pair | The attack | Result |
| -- | -- | -- |
| `window_unlisted` | `window_listed` with no key | `FAIL` in cycle 0, on an output |
| `window_other` | An output that differs in cycle 0, and the key does not list it | `FAIL` in cycle 0, on that output |
| `window_late` | A listed output that differs also after the reset | `FAIL` in cycle 3, on that output |
| `window_state` | A register keeps the value of a listed output in the reset. | `FAIL` in cycle 1, on its `shared` pair |
| `window_clocks_mutant` | A listed output that differs in each step, with two clocks | `FAIL` in step 1, on that output |
| `window_no_reset` | The key on a pair with no reset | Refused |
| `window_not_output` | The key names an input. | Refused |
| `window_twice` | The key lists one output twice. | Refused |
| `window_reset_held` | A listed output that differs in each step with the reset at 1 | `FAIL` in cycle 1, on that output |

These pairs are correct, and each passes: `window_listed` and `window_clocks`.
In `window_listed`, the index of a memory of three words can be 3 in cycle 0.
The key lists the two outputs of the read.

#### Evidence

A scratch run on 2026-12-25 compared `Queue3_BankedStoreInnerDecoded` of `RocketConfig` with the `Queue` of `util` of depth 3 with the option `Flow`.
The text of the reference is not in the repository (#673).
The map pairs each word of the memory with its slot and the flag of a full queue, each as a `shared` line.

| Lines of the two indices | The key `after_reset` | Result |
| -- | -- | -- |
| `invariant` | `io_deq_bits_data` | `PASS` by `abc pdr`, 1.6 s |
| `invariant` | None | `FAIL` in cycle 0, on `io_deq_bits_data` |
| `shared` | `io_deq_bits_data` | `FAIL` in cycle 1, on `io_deq_bits_data` |

- Each pair gave the same result in both modes: one step in each cycle, and steps with a scratch switch.
  So did each pair `window_*` of `tests/sec/`.
- `smtbmc` gave no proof for the first row, so the induction of depth 5 is not sufficient for the range of the index.

### 4.15 A child with its own proof

#### The rule

> A `child` line with a third field names the proof of the child, for example `child exp m.exp proven_exp`.
> The field names a pair of the directory of the parent pair.
> Two pairs with one name fail with no engine, so the field names exactly one pair.
> The reference of that pair is the module of the reference instance, and its subject is the module of the subject instance.
> The run of the parent runs the pair of the proof itself, and one run of the tool runs each pair once.
> The pair must give `PASS`, or the tool refuses the stand-in.
> The tool reads the top of each side of the proof as section 4.8 reads the module of a stand-in.
> Thus each level below the top goes into it, and its text has the normal form of check 1 (section 4.8).
> The text of each instance must equal the text of the top of its side of the proof, parameters included.
> The proof pairs the pins of the child.
> It pairs the clocks by their position, the reset by the key `reset`, and each other port by a `port` line or by its name.
> The stand-in is then the stand-in of section 4.8, with five changes.
> First, check 1 compares each text with its side of the proof, and check 2 does not apply.
> Second, the miter compares each input pin with its partner, and each output pin and its partner read one free value.
> Third, the reset pin of a proof with a reset must be active on both sides in each step of cycle 0 of the parent.
> The first clock pin of such a child gets the first clock of the parent on each side, with no cell between.
> Fourth, in cycle 0 of the parent, each output of the key `after_reset` of the proof has its own free value on each side.
> Fifth, the check of a cycle reads the paths of both texts.
> The map of a proof can name the proofs of its own children, at each depth.
> The run of a proof runs the proofs of its map first.
> The tool refuses a proof on a cycle of the maps, because such a proof would rest on itself.
> It also refuses a `child` line whose instance is inside the instance of another `child` line.
> It also refuses a proof with a reset that acts on 0 on one side only.
> The result line names each stand-in of a proof with the pair of the proof and a short digest of its record.
> It also gives the claim of the proof: its mode, its number of power-on pairs, its bits with no line, and its key `after_reset`.
> For a proof whose map names proofs, it also names those proofs.
> The reading of a side refuses an `inout` pin of a child, because the miter gives each pin that is no input a free value (`proof_inout`).

A port of the Chipyard reference proves leaf modules one by one.
A parent such as `IBuf` with its expander, or `Rocket` with `MulDiv` and `CSRFile`, has children with two texts.
A Silicon child never has the text of the reference child, so section 4.8 cannot give it a stand-in.
Without this rule, the proof of each parent flattens each child.

#### The pins

> A `port` line of a map pairs a port of the reference with a port of the subject of another name, for example `port io_in in$bits`.
> Each other port pairs with the port of its name.
> Each port with a partner has the width and the direction of its partner, or the tool refuses the pair.
> A port with no partner is a port of one side, and section 4.16 gives its rule.
> A side with no key `clock` has no clock and no reset, and the other side then has none too.
> Such a pair has one step in each cycle, and a register on such a side is a fault.

A leaf with no clock, such as the reference `RVCExpander`, can then be a side of a proof with no wrapper.
A wrapper would make the top of the proof another text than the instance in the parent.

#### The record

The record of a proof holds the result line of its pair, the text of each top, the pins, the reset, and the first clocks.
The run of the pair reads the two tops once, and the record keeps them, so a later pair cannot change them.
The work directory of a pair is its path below `tests/sec/`, so two pairs never share one.
The result line gives the mode, the lines of the map, the bits with no line, and the key `after_reset`.
The result line of the parent gives the first 8 hexadecimal digits of a SHA-256 digest of the record.
The tool compares the texts themselves, not the digests.
Thus the digest only names the record, and a collision of digests cannot make a stand-in.

The tool runs the pair of the proof in the run of the parent, with the same tool.
Thus no record outlives its run, and no record file can be stale or forged.
The version of the tool is the version of the run.
A proof of an older text of the child, or of another child, has another text, so the tool refuses it (`proof_one_stale` and `proof_seq_swap`).
A run keeps the result of each pair, so a proof that two parents name runs once (`nest_diamond`).
The result line of a proof holds the digest of each proof of its map.
Thus the digest of a proof names the records of the whole tree below it.
A proof that names itself, directly or through other proofs, would make the runs recursive with no end.
Before the run of a proof, the tool follows the proofs that the maps name.
It refuses a proof on a cycle (`nest_self`, `nest_ring_a`, `nest_e_a`).
The check reads only the maps, so each member of a cycle gets the same refusal in each order of the runs.
Such a proof could never pass, because a text cannot hold itself.

#### The claim of a proof

The pair of the proof proves the claim of section 4.1, with the key `after_reset` (section 4.14).
Take each input sequence of the child with equal pins on the two sides.
The reset is at its active level in cycle 0 of the child.
Take each pair of power-on states that the lines of the proof permit, with the lines of each proof below it.
Then each output pin of the child is equal on the two sides in each step from step 0 on.
An output of the key `after_reset` is equal from the first step after cycle 0.
A proof with no reset has no assumption on an input, so its claim holds for each input sequence.

#### Soundness

Take a real trace of each parent.
The two traces have equal inputs.
They start from power-on states that the lines of the parent and the lines of each proof permit.
Each line of a proof names registers of the child only.
Each line of the parent names no register of a stand-in (section 4.13).
Thus the union of the lines is one to one, and the witness of section 13.2 exists.
A parent `PASS` thus claims this of the power-on state of a child.
For each power-on state of the reference parent, some power-on state of the subject parent gives equal outputs.
In it, each child register bit that a line of the proof names copies its partner, and each other child bit is free.
The induction over the cycles shows three facts for each cycle `t`:

1. The two registers of each `shared` pair of the parent are equal in cycle `t`.
2. For each stand-in of a proof, the two children got equal pins in each cycle before `t`.
   Their reset pins were active in cycle 0.
3. The two real traces up to cycle `t` are a trace of the miter.
   In it, each free value equals the real value of its pair or of its pin, on each side.

- **Base.**
  In cycle 0, the lines make the two registers of each pair equal, and fact 2 has no cycle before cycle 0.
- **The pins in one cycle.**
  Take the pins of cycle `t` in an order of the union graph of the check of a cycle.
  An output pin of a child reads only the state of its child and some input pins of the same cycle.
  The union graph holds the paths of both texts, so these input pins come before the output pin on each side.
  The engine proved them equal, because each value that they read is a real value.
  The output pin does not read the other input pins of cycle `t`, on either side.
  Thus it keeps its value where the other input pins of one side take the values of the other side.
  Then the two children have equal pins up to cycle `t`, from power-on states that the lines of the proof permit.
  The claim of the proof makes the two outputs equal, and the free value takes their value.
  An output of the key `after_reset` in cycle 0 has its own free value on each side, which takes the real value of its side.
  An input pin reads only values before it, so it has its real value, and the engine proved it equal.
- **Step.**
  The pins of cycle `t` are equal, so fact 2 holds for cycle `t + 1`.
  The argument of section 4.7 gives fact 1 for cycle `t + 1`, and each free value of cycle `t + 1` takes its real value.

The free values only add traces to the miter.
Thus a proof can make a correct pair of designs fail, but it cannot make two different designs pass.

These cases show the order in one cycle:

- **Two stand-ins in sequence.**
  Child A gives an output to logic of the parent, and that logic gives an input of child B.
  The order is the inputs of A, the outputs of A, the inputs of B, and then the outputs of B.
  The free value of an output of A is real, so the miter computes the real input of B, and the engine proves it equal.
  The proof of B then makes the outputs of B equal (`proof_seq`).
  A mutant before A, between A and B, or after B fails on an input pin or an output (`proof_seq_before`, `proof_seq_between`, and `proof_seq_after`).
- **A stand-in in a loop through a register of the parent.**
  An output of child A goes to a `shared` register `f` of the parent, and `f` gives an input of A.
  A register ends each path, so the loop is no cycle of the union graph.
  In cycle `t`, the readers of `f` read its free value, which is real by facts 1 and 3.
  The engine proves the input of A equal, and the proof of A makes its output equal.
  The next value of `f` reads that output, and the engine proves the two next values equal, so fact 1 holds for cycle `t + 1` (`proof_loop`).

#### A proof with proofs below it

A proof whose map names child proofs proves the same claim as a flat proof of its two texts.
Thus the rule of the parent does not change with the depth of the proof of a child.
The argument is an induction over the depth of the tree of proofs.
A proof with no child proof has depth 1, and the soundness argument above gives its claim.
Take a proof `Q` of depth `d`.
Each proof of its map has a smaller depth, so it has the claim by the hypothesis of the induction.
The argument above then applies to `Q` with no change.
It uses three facts of each child: the claim of its proof, the paths of its two texts, and the real values of its pins.
It does not use how the proof of the child was found.
Thus `Q` has the claim of depth `d`.

The free values of the stand-ins only add traces to the miter of `Q`.
Thus a composed `PASS` is not weaker than a flat `PASS`.
A composed proof can only give more false `FAIL` results.
The power-on relation of the claim is the union of the lines of the tree.
The union is one to one, because the lines of each level name no register of its stand-ins (section 4.13).
The bits with no line of a level count the registers of that level only, and the result line of each proof gives its count.

Each obligation of this section holds at each level:

- **The proof passes.**
  The run of `Q` runs each proof of its map first.
  A proof with no `PASS` at any depth makes the level above it fail with no engine.
  Thus no level above it has a `PASS` (`nest_fail_t`, `nest_unknown`).
- **The text.**
  The parent reads the module of the instance with each level below it flattened into it.
  The tool reads the top of each side of the proof from the hierarchy before the proof removes its own stand-ins.
  Thus both texts hold the text of each grandchild, and the check of the text is transitive (`nest_p_mutant_g`, `nest_t_mutant_g`).
- **The paths.**
  The parent reads the paths of a child from the flat text of the instance, grandchildren included.
  It never reads the miter of the proof, so a stand-in of the proof hides no path from the parent.
  A loop that closes only through a grandchild is thus a cycle of the union graph (`nest_loop_p`, `nest_loop_t`, `nest_loop_cross`).
  The proof needs no export of its paths.
- **The ties and the constants.**
  The parent asserts each tie of `Q`, and the run of `Q` asserts each tie of a proof of its map (`nest_tie_p`).
  A constant of `Q` holds in each real trace by the claim of `Q`.
- **The reset.**
  For each child whose proof has a reset, each level checks that the first clock pin of the child is its own first clock.
  A proof with no reset has no assumption on its inputs, so the alignment of its cycle 0 does not matter.
  Thus cycle 0 of each level is cycle 0 of the top, and each level proves the reset of its children there (`nest_reset_late`, `nest_reset_top`).

#### The parts of the rule

- **The reset of the child.**
  The proof assumes its reset in each step before the first rising edge of its first clock.
  The first clock pin of the child is the first clock of the parent, with no cell between.
  Thus these steps are the steps of cycle 0 of the parent, and the miter asserts the reset pin active on both sides there.
  Item 7 of section 4.1 asks for this proof.
  A child on another clock of the parent can have its first edge after cycle 0 of the parent.
  The proof then needs its reset in steps where the parent does not prove it, so the tool refuses such a child (`proof_two_other`).
  The first pair of the review of section 13.4 fails on the reset pin in step 0, because its parent delays the reset (`proof_reset_late`).
  A parent that never resets the child fails too (`proof_reset_never`).
- **The bits with no line.**
  A register bit of a child with no line in its proof has its own free power-on value on its side.
  The proof holds for each such value, so the two outputs are equal for each of them.
  Thus one free value for each output stands for both children (`proof_keep`).
  The result line of the parent gives the number of such bits, because the witness leaves them free.
  A child whose unpaired state reaches an output after three cycles has no proof, so the tool refuses its stand-in (`proof_count`).
- **The outputs of the key `after_reset`.**
  The proof does not compare them in cycle 0, so the two children can show two values there.
  In cycle 0, the miter gives each such pin its own free value on each side.
  Thus the miter has each pair of real values there.
  A parent that reads such an output in cycle 0 fails where its reader shows the difference (`proof_window`).
  A parent that hides it in cycle 0 can pass (`proof_window_gated`).
- **An `x` in a child.**
  Each `x` of a text is a free value of its side in the proof (section 4.5).
  The proof holds for each value of each such free value, so check 2 of section 4.8 does not apply.
  A box stays a fault, because the text of a box is not its function.
- **The clocks and the modes.**
  Check 3 of section 4.8 stays: each clock pin of the child is a clock of the parent, with no cell between.
  The miter compares each clock pin with its partner in each step, as each other input pin.
  A proof in cycles composes in a parent in steps.
  In a step, the child shows an output of its state and of the inputs of that step.
  Its state changes only at an edge.
  Each step of the parent is thus a cycle of an input sequence of the claim, with the same state.
  A proof in steps composes in a parent in cycles.
  A cycle of the parent is a step with the clock at 0 and then a step with an edge.
  The claim of the proof covers each such sequence of steps (`proof_mode`).
- **The combinational paths.**
  The tool finds the paths of each text in the module of the instance on its side, after the reading (section 4.8).
  It gives each pin of the subject the name of its partner in the reference.
  Thus a cycle that only one side has stops the stand-in (`proof_cycle`).
- **The pins.**
  A parent that connects the pins by another pairing than the proof fails on an input pin (`proof_ports_swap`).

#### False `FAIL` results

These classes of correct pairs fail, or the tool refuses them.
None of them can make two different designs pass.

- **A path of one text only.**
  A text that reads an input with no effect on the output, such as `i > 1'b1` for one bit, still has the path.
  The union graph can then have a cycle that no real design has (`proof_cycle`).
- **The refusals of the rule.**
  A child with a reset on another clock and two levels of the reset are not in this version.

#### Attack pairs

Each pair below must fail, or the tool must refuse it.
Each pair gave the same verdict in both modes: one step in each cycle, and steps with a scratch switch.

| Pair | The attack | Result |
| -- | -- | -- |
| `proof_reset_late` | The first pair of the review of section 13.4: the parent delays the reset of the child. | `FAIL` in step 0, on the reset pin |
| `proof_reset_never` | The parent ties the reset pin of the child to 0. | `FAIL` in step 0, on the reset pin |
| `proof_review` | The second pair of the review of section 13.3, with a memory and four registers as the two texts of the child | `FAIL` in cycle 0, on the read address |
| `proof_one_stale` | The subject has a mutant child, and the line names the proof of the other text. | Refused |
| `proof_one_child` | The subject has a mutant child, and the line names its proof, which gives `FAIL`. | Refused |
| `proof_seq_swap` | Each line names the proof of the other child. | Refused |
| `proof_ports_swap` | The parent connects the pins of the child by another pairing than the proof. | `FAIL` in cycle 0, on an input pin |
| `proof_window` | A second child reads an output of the key `after_reset` of the first child. | `FAIL` in step 0, on an input pin |
| `proof_cycle` | A path from the input to the output in the reference text only, and a loop through the parent | Refused |
| `proof_count` | The child has state with no line that reaches the output after three cycles, so its proof fails. | Refused |
| `proof_two_other` | A child with a reset on the second clock of the parent | Refused |
| `nest_loop_p`, `nest_loop_t` | A loop through the parent that closes only through the leaf two or three levels below it | Refused |
| `nest_loop_cross` | A loop across two nested children, each with its path through its own leaf | Refused |
| `nest_p_mutant_q`, `nest_p_mutant_g`, `nest_t_mutant_p`, `nest_t_mutant_q`, `nest_t_mutant_g` | A mutant one, two, or three levels below the top, with the proofs of the correct texts | Refused |
| `nest_fail_t` | A proof of depth 3 whose lowest proof fails | Refused |
| `nest_unknown` | A proof of depth 2 whose lowest proof gives `UNKNOWN` | Refused |
| `nest_tie_p` | The child does not drive the tie of the proof of the grandchild. | Refused: the proof of the child fails on the tie |
| `nest_reset_late` | The child delays the reset of the grandchild. | Refused: the proof of the child fails on the reset pin |
| `nest_reset_top` | The parent delays the reset of a nested child. | `FAIL` in cycle 0, on the reset pin |
| `nest_diamond_mutant` | Two instances with one nested proof, and the second instance has a mutant leaf | Refused |
| `nest_self`, `nest_ring_a`, `nest_ring_b` | A proof that names itself, and two proofs that name each other | Refused |
| `proof_*_mutant`, `proof_seq_before`, `proof_seq_between`, `proof_seq_after`, `nest_p_mutant_p`, `nest_t_mutant_t` | A mutant of the logic or a register of a parent | `FAIL` |
| `proof_seq_child`, `proof_loop_child`, `proof_two_child` | The subject has the mutant child, and the line names its proof. | Refused |

These pairs are correct, and each passes: `proof_one`, `proof_seq`, `proof_loop`, `proof_two`, `proof_ports`, `proof_keep`, `proof_mode`, and `proof_window_gated`.
The pairs `proof_nest`, `nest_p`, `nest_tie_p_ok`, and `nest_diamond` pass with a proof of depth 2, and `nest_t` passes with a proof of depth 3.
Their flat forms `nest_p_flat` and `nest_t_flat` pass too, and the flat forms of the mutants fail.
`proof_two` runs in steps for its two clocks, and its child has a proof in cycles.
`proof_mode` runs in cycles, and its child has a proof in steps.
The pairs `proven_*` are the proofs of the children.
`proven_acc_bad` and `proven_count` fail, and each other pair passes.
The pairs `nest_g`, `nest_q`, `nest_loop_g`, `nest_loop_q`, `nest_loop_m`, `nest_tie_g`, and `nest_tie_q_ok` are the proofs of the nested children, and each passes.
`nest_fail_g`, `nest_tie_q`, and `nest_reset_q` fail with a counterexample.
`nest_fail_q` and `nest_slow_q` fail with no engine, and `nest_slow_g` gives `UNKNOWN`.
Each pair `nest_*` gave the same verdict in both modes.
The review of the rule added more pairs of the family `nest_*`.
They cover a tie through a tie of a child (`nest_b_*`) and a leaf of the same name with another body (`nest_c1`).
They cover a parameter set at the top only (`nest_c2_t1`).
They cover a line that names a path inside a stand-in (`nest_a3`, `nest_c3`), and latches and false paths at depth (`nest_d*`).
They cover a ring of three proofs (`nest_e_*`), the key `after_reset` at depth (`nest_w_*`), and a gated reset of a grandchild (`nest_r1_*`).

#### Evidence

A scratch run on 2026-12-25 compared the `IBuf` of `TinyRocketConfig` with the `IBuf` of the package `rocket` of the branch of #678.
The text of the reference is not in the repository (#673).
The reference keeps its expander as the instance `exp`, so the tool needs no module map here.
The map has a `shared` line for each of the 7 registers, and the line `child exp m.exp` with the proof of the expanders.
The proof compares the two expanders with no clock and no wrapper.
The reference expander has three cells `$shiftx`, so a stand-in of one text is a fault (section 4.9).

| Pair | Result | Time |
| -- | -- | -- |
| The expanders | `PASS` | 1.1 s |
| `IBuf` with its expander flat | `PASS` | 1.7 s |
| `IBuf` with the stand-in of the proof | `PASS` | 1.1 s |
| A mutant of the input of the expander | `FAIL` in cycle 0, on the input `io_in` of the child | 1.0 s |
| A mutant of an output that reads the expander | `FAIL` in cycle 0, on that output | 0.9 s |
| A mutant of the next value of `buf_replay` | `FAIL` in cycle 1, on its pair | 1.0 s |
| A mutant of the reference expander, with its proof | Refused: the proof gives `FAIL` | 0.3 s |

Each pair gave the same verdict in steps with a scratch switch.
The tool runs the proof once in a run, so each parent with the stand-in then costs 1.1 s.
The stand-in gives no gain on this small parent, and its use is a parent with large children, such as `Rocket`.

A scratch run on 2027-01-01 put the pair `library` of `tests/sec/chipyard/` one level deeper.
A wrapper with the ports of `Rocket` holds the instance `core` on each side.
The pair of the wrapper names `library` as the proof of `core`, and `library` names the proofs of the five children of the core.
The form of depth 1 names the five proofs by the paths `core.ibuf` and so on, with the registers of the core as `core.*` lines.
The times are from one host, and each proof of a child ran once before them.

| Pair | Result | Time |
| -- | -- | -- |
| `library`, the core with five proofs | `PASS` by `abc pdr` | 24.3 s |
| The wrapper, depth 2 | `PASS` | 3.4 s |
| The wrapper, depth 1 | `PASS` by `abc pdr` | 22.5 s |
| A mutant of an output of the subject wrapper, depth 2 | `FAIL` in cycle 0, on that output | 2.5 s |
| The mutant `bypass_priority` of the core, depth 2 | Refused: the text of `core` is not the text of `library` | 1.5 s |
| The same mutant, with its own failed proof as the proof of `core` | Refused: that proof gives `FAIL` | 1.5 s |
| The same mutant, depth 1 | `FAIL` in cycle 0, on the input `io_in2` of the child `core.alu` | 7.2 s |
| A mutant of the ALU of the core, depth 2 | Refused: the text of `core` is not the text of `library` | 1.5 s |
| The same mutant, depth 1 | Refused: the text of `core.alu` is not the text of `alu` | 1.9 s |

The run of depth 2 reads the core once, in `library`.
Each parent above it then reads only the border of the core.

### 4.16 Ports of one side

#### The rule

The rule of this section is normative for `cargo xtask sec` and `cargo xtask cosim`.

> A port of one side has no partner on the other side, by a `port` line or by its name.
> The tool refuses two ports of one name with two widths or two directions.
> Five kinds of map line name a port of one side: `tie`, `free`, `same-clock`, `constant`, and `drop`.
> The second field of such a line is the side of the port: `reference` or `subject`.
> The third field is the port.
> The line `tie <side> <port> <value>` names an input.
> The miter drives that input with the value in each step.
> The line `free <side> <port>` names an input too.
> The miter drives that input with a free value of its own in each step.
> The line `same-clock <side> <port> <clock>` names an input of one bit.
> Its fourth field is a clock of the same side, from the key `clock` or `clocks`.
> The miter drives the input with the input of that clock.
> The reading of the side takes the input as a clock.
> The input is no clock of the pair, so it changes no count, no position, and no mode (section 4.10).
> Each input of one side needs exactly one `tie`, `free`, or `same-clock` line.
> Each output of one side needs exactly one `drop` or `constant` line.
> An output with no such line keeps the fault of a port with no partner, so the tool refuses the pair.
> The line `drop <side> <port>` leaves the output out of the claim, and the miter does not compare it.
> The line `constant <side> <port> <value>` names such an output too.
> The miter asserts that the output equals the value in each step from step 0 on.
> A value is a decimal number, a hexadecimal number after `0x`, or a binary number after `0b`.
> It must fit the width of its port.
> The result line lists each tie, each free input, each `same-clock` line, and each constant.
> It also lists each output of a `drop` line by its side and its name.
> The tool checks six conditions with no engine, or it refuses the pair.
> First, a `tie` line and a `free` line name an input of one side.
> A `constant` line and a `drop` line name an output of one side.
> Second, a `same-clock` line names no data port of its side and no port of the other side.
> Its clock is a clock of its side.
> Third, a port is in at most one line of the five kinds.
> Fourth, each value is a number that fits its port.
> Fifth, each input and each output of one side is in a line.
> Sixth, the key `after_reset` names only outputs with a partner (section 4.14).

A library module has the full interface of its Chisel module (`lib/rocket/README.md`).
The tool `firtool` removes each port that no reader uses.
It also removes each input that the parent drives with a constant.
Thus the reference `CSRFile` lacks 17 inputs and 144 outputs of the library module.
It has one input that the library module lacks: `io_ungated_clock`.
The parent `Rocket` drives that input with its clock.
The parent of the library module gives each of the 17 inputs the value 0 in each step.
It reads one of the 144 outputs, `io_rw_stall`.
Without this rule, such a child needs a wrapper with the border of the reference.
That wrapper is another text than the instance in the parent (section 4.15).

An output with no partner leaves the claim only by a `drop` line that names it.
Without the line, a renamed or a lost output could turn the refusal of a pair into a `PASS`.
An output of the reference is the more dangerous case, because the reference is the truth.
Thus the result line names each output of a `drop` line on both sides, not only their count.
The form is one line for each port, with no pattern and no file of names.
The map then holds each name, and the result line repeats it.
The proof of `CSRFile` has 143 such lines, one for each output of the library module that the reference lacks.

#### A child with ports of one side

> The proof of a child (section 4.15) can have ports of one side.
> In the parent, each such port is a pin of the instance on its side only.
> The miter asserts that a tied pin equals the value of its tie in each step from step 0 on.
> The miter asserts nothing of an input pin of a `free` line.
> A pin of a `same-clock` line and the pin of its clock must be one net in the parent.
> No cell can be between them.
> The tool checks this net with no engine, or it refuses the stand-in.
> An output pin of a `constant` line reads the value of the constant on its side.
> Each output pin of a `drop` line of the proof has its own free value on its side in each step.
> The check of a cycle (section 4.8) has a node for each pin of one side.
> The graph holds the paths of the text of the pin.
> The record of the proof holds each port of one side with its line.
> Thus the digest of section 4.15 covers them.

#### Soundness

The claim of a pair with lines of the five kinds has this form.
Take each input sequence in which each tied input holds its value in each step.
A free input can have any value in each step.
In it, each `same-clock` input equals its clock.
Take each pair of power-on states that the lines of registers permit, and the reset of section 4.1 at the start.
Then each output with a partner is equal on the two sides from step 0 on.
Each `constant` output holds its value.
The claim says nothing about an output of a `drop` line, and the result line names each such output.

- **A tie.**
  The tied input is no free input of the miter.
  Thus the miter has only the traces of the claim.
  The result line names each tie, so a `PASS` names its weaker claim.
  It says that the two sides are equal where these inputs hold these values.
  A tie adds no assumption, and the cover still needs a trace to cycle 2 (section 4.1).
- **A free input.**
  The free value can take each value of the input in each step.
  Thus the miter has each trace of the side, and a `PASS` holds for each value of the input.
  This claim is stronger than the claim with a tie, which holds for one value only.
  Where the side reads the input into an output or into a paired register, the free value makes the pair fail.
  A tie of such an input can hide the read: the pair passes when the side is correct at the value of the tie.
  The other side has no partner of the input, so no value of the other side can share it.
  Thus a `free` line fits an input that the other side does not have and that no claim depends on.
  An input that the other side gives a constant in its text needs a tie with that constant.
- **A `same-clock` input.**
  In each step, the input has the value of its clock, so it has the same edges.
  Thus a register on the input changes in the steps of a register on its clock.
  This holds in cycles and in steps.
  The reading of the side takes the input as a clock.
  Thus the checks of sections 4.10 and 4.12 apply to it.
  The pair keeps its clocks of the keys `clock` and `clocks`, so the pairing by position stays.
  A pair with one such clock and no other cause of steps stays in cycles.
- **A constant.**
  The engine proves the assertion in each trace of the miter.
  Take a real trace of the side of the output with the ties and with the first reset.
  Give the other side the same inputs, and a copy of each paired power-on bit.
  This gives a real trace of the other side.
  Each line of registers pairs bits one to one (section 4.13).
  Thus the two traces are a trace of the miter.
  The output then holds its value in each real trace of its side.
  This holds also with a `shared` line (section 4.7).

In a parent, the induction of section 4.15 holds with these changes.
Fact 2 also says that each tied pin of a stand-in held its value in each cycle before `t`.

- **A free pin.**
  The proof holds for each value of the pin in each step.
  Thus each value from the parent gives the child an input sequence of its claim.
  The parent proves nothing of the pin.
- **A tied pin.**
  The engine proves the pin equal to its value in each step.
  It does the same for an input pin and its partner.
  Thus each child gets an input sequence of the claim of its proof.
  The assertion is the hypothesis of the proof, and no assumption takes its place.
  A check of the net with no engine would refuse a parent that makes the value with logic.
  The assertion has no such false `FAIL`.
  A parent fails on the pin where it drives the pin with 1, with a register, or with the reset.
  It also fails where it drives the value on one path of a multiplexer only.
- **A `same-clock` pin.**
  The check with no engine shows that the pin and the pin of its clock are one net.
  Thus the two pins have one value in each step, which the proof assumes.
  An assertion in the miter cannot show this in cycles.
  There, the engines read each clock as 0 (section 4.12).
- **A constant pin.**
  The proof shows that the real output holds its value in each step.
  This needs the ties and the reset of cycle 0, and the parent proves both.
  Thus the real value of the pin is the value of the constant.
  The check of a cycle has the paths of the pin.
  Thus the input pins that it reads come first in the order of the cycle.
- **A free pin of one side.**
  The free value can take the real value in each step.
  Thus each real trace stays a trace of the miter.
  The other side has no partner of the pin, so no value of the other side can share it.
  A parent fails where the pin reaches an output or a paired register.
  There, the free value differs from the other side.
  A fixed value in place of the free value removes real traces.
  Then the engine could prove a parent that depends on the pin.
  A pin can reach only a register that no output and no line reads.
  Such a pair gives `PASS`, and the claim holds: the outputs do not depend on the pin.
- **The check of a cycle.**
  The graph has the paths of each pin of one side.
  An edge more can only add a cycle.

#### The parts of the rule

- **A tie on a port with a partner.**
  The tool refuses it.
  Such a tie removes inputs that both sides read.
  This is an assumption on the environment of the pair.
  Section 6.2 lists such assumptions, and this rule adds none.
- **A clock.**
  A tie on a clock of the keys `clock` and `clocks` names no data port.
  Thus the first check refuses it.
  A register on a tied input is on no clock.
  Thus check 1 of section 4.10 refuses the side (`proven_lone_clock_tie`).
- **Other rules.**
  The rule changes no line of registers.
- **`cargo xtask cosim`.**
  The simulation drives each tied input with its value.
  It drives each free input with a new random value in each step.
  It drives each `same-clock` input with its clock.
  It does not compare an output of one side.
  It checks each `constant` in each step, and a difference is a mismatch.
  Thus a pair with a `PASS` then gives an `ERROR`.

#### False `FAIL` results

These classes of correct pairs fail, or the tool refuses them.
None of them can make two different designs pass.

- A tie on a port with a partner, also where the two sides are equal with the tie.
- A buffer cell between a `same-clock` pin and the pin of its clock.
- A parent that reads an output of one side with no claim, also where its value is a constant.
- A cycle of the graph through a pin of one side, where no real value flows (`lone_cycle`).

#### Attack pairs

Each pair below must fail, or the tool must refuse it.
Each pair gave the same verdict in both modes.
The modes are one step in each cycle, and steps with a scratch switch.

| Pair | The attack | Result |
| -- | -- | -- |
| `lone_drive_one` | The parent drives a pin of a tie to 0 with the bit 1 in place of the tie. | `FAIL` in cycle 0, on the pin |
| `lone_drive_register` | The parent drives the pin with a register that the reset clears. | `FAIL` in cycle 0, on the pin |
| `lone_drive_reset` | The parent drives the pin with the reset, which is 0 after the reset. | `FAIL` in cycle 0, on the pin |
| `lone_drive_mux` | The parent ties the pin to 0 on one path of a multiplexer only. | `FAIL` in cycle 0, on the pin |
| `proven_lone_false` | A `constant` line of an output that shows a register | `FAIL` in cycle 0, on the output |
| `lone_free_output` | An output of one side with no claim reaches an output of the parent. | `FAIL` in cycle 0, on the output |
| `lone_free_shared` | An output of one side with no claim reaches a register of the parent with a `shared` line. | `FAIL` in cycle 1, on the pair |
| `lone_need` | The parent is correct only where a `constant` output with the value 0 has another value. | `FAIL` in cycle 0, on the output |
| `lone_clock_net` | The parent drives a `same-clock` pin with a second clock. | Refused |
| `lone_clock_gate` | The parent drives a `same-clock` pin through a gate. | Refused |
| `proven_lone_both` | A tie on a port with a partner | Refused |
| `proven_lone_expr` | A tie to an input in place of a value | Refused |
| `proven_lone_untied` | An input of one side with no line | Refused |
| `proven_lone_side` | A tie on the side that does not have the port | Refused |
| `proven_lone_clock_tie` | A tie on a pin of a clock | Refused |
| `proven_lone_clock_none` | A second clock pin of one side with no line | Refused |
| `drop_renamed` | Each side has an output under another name and with another value, and the map has no `drop` line. | Refused |
| `drop_reference`, `drop_subject` | An output of one side, and the map has no `drop` line | Refused |
| `lone_two_proofs` | Two proofs of one child with ties of two values, and the parent gives both pins the first value | `FAIL` in cycle 0, on the pin |
| `lone_cycle` | An output of one side gives a path back to an input of its child. | Refused |
| `free_input_output` | A free input reaches an output with a partner. | `FAIL` in cycle 0, on the output |
| `free_input_shared` | A free input reaches a register with a `shared` line. | `FAIL`, on the pair |
| `free_input_partner` | A `free` line on a port with a partner | Refused |
| `lone_parent_mutant`, `lone_parent_clock_mutant` | A mutant of the parent | `FAIL` |
| `proven_lone_mutant`, `proven_lone_clock_mutant`, `lone_parent_child`, `lone_parent_clock_child` | A mutant of the child, and the parents that name its proof | `FAIL`, or refused |

These pairs are correct, and each passes.
The pairs `drop_renamed_line`, `drop_reference_line`, and `drop_subject_line` pass with a `drop` line, and their result lines name the outputs.
They are `proven_lone`, `proven_lone_e1`, `proven_lone_clock`, `lone_parent`, `lone_parent_clock`, and `lone_free_dead`.
The pair `proven_lone` is at the top level.
It has two ties, a constant, and two outputs of one side with no claim.
The pair `lone_free_dead` is correct.
In it, an output of one side with no claim reaches only a register that nothing reads.
The pair `free_input` is `proven_lone` with a `free` line for the input `e1`.
The pair `lone_parent_free` names it as the proof of a child, and its parent drives `e1` with an input.
The pair `free_input_tied` passes, and it shows the risk of a tie.
Its subject reads the tied input into an output, and it is correct only where the input has the value of the tie.

### 4.17 A module of a package as a top

> A Silicon side can name the file of a package as its file, with a dependency map that has the packages of its imports.
> The command `silicon build` then reads the package file as the root.
> The key `top` selects a module of the package with literal arguments.
> The normal form of a text (check 1 of section 4.8) leaves out the attribute `module`.
> The pass `flatten` of Yosys gives this attribute the name of the module of each instance that it puts into the text.

The compiler selects only a module of the root file as the top.
A package file can be the root, so the proof of a library module needs no wrapper file.
The command `silicon build` gives each module of a package a prefix with the name, the version, and the digest of the package.
A module of the root file has no prefix.
Thus the module of a package as a top has a name of its own, and so does each module that it holds.
The tool compares a text without the name of its module, so the top itself needs no change.
An instance inside the module, such as the child `ibuf` of `Rocket`, keeps the name of its module in the attribute `module`.
This attribute has no function, so the normal form leaves it out, as it leaves out the source positions.
The cells, their kinds, their parameters, and their connections stay in the text, so two texts with one netlist stay one text.

A scratch run on 2026-12-26 compared the text of `CSRFile` as a package top with its text in `Rocket`, and the two were equal.
The text of `IBuf` differed in one line only, the attribute `module` of its expander.
The pairs `proven_pkg`, `proven_pkg_ibuf`, and `proven_pkg_rocket` compare `RVCExpander`, `IBuf`, and `Rocket` with themselves in this way.
The pairs `proof_pkg`, `proof_pkg_ibuf`, and `proof_pkg_rocket` use them as stand-ins in a wrapper with an instance of the module, and each passes.
Thus the text of the instance equals the text of the module as a top.
Without the change of the normal form, the tool refused `proof_pkg_ibuf` while `IBuf` held its expander as an instance.
`IBuf` now calls the function `expand` and holds no instance, so `proof_pkg_rocket` covers the instances inside a package top.
A module with an argument that is no literal, such as the type of an element of `Queue`, still needs a wrapper.
A module with literal arguments can be the top, as `Counter(8)` of the test package `count` in the pair `counter_package`.
The pair `counter_package_width` selects `Counter(7)`, and the tool refuses it on the widths, so the argument reaches the module.

A module of the root file and a module of a package can have one name.
The command `silicon build` gives the module of the package the prefix of its package and its arguments, so the two modules get two names.
The key `top` selects only the module of the root file.
A scratch run on 2026-12-26 built a root module `Counter` with an instance of `Counter(8)` of the package `count`.
The output held two modules: `Counter`, and the module of the package with its prefix.
The text compare leaves out the names, so two such modules are one text exactly where their netlists are equal.

#### Evidence

A scratch run on 2026-12-26 compared the `Rocket` of `lib/rocket` with the reference `Rocket` of `TinyRocketConfig`, with six stand-ins.
The text of the reference is not in the repository (#673).
The subject side of each proof of a child is the library module as a package top, with no wrapper.
The proof of `CSRFile` uses the rule of the ports of one side (section 4.16).

| Pair | Ports of one side | Result | Time |
| -- | -- | -- | -- |
| `CSRFile` | One `same-clock` line, 17 ties to 0, a `constant` of `io_rw_stall`, and a `drop` line for each of the 143 other outputs of one side | `PASS` with 84 `shared` lines | 11.8 s |
| `RocketALU`, `BreakpointUnit`, `MulDiv`, `IBuf`, and `LLWBArbiter` | None | `PASS` | 3.1 s to 5.6 s each |
| `Rocket` with the six stand-ins | None | `PASS` with 133 `shared` lines | 22.4 s |
| A mutant of an output of `Rocket` | None | `FAIL` in cycle 0, on the output | 6.2 s |
| A mutant of the next value of a register of `Rocket` | None | `FAIL` in cycle 1, on its pair | 6.7 s |
| A mutant of an input pin of `csr` in `Rocket` | None | `FAIL` in cycle 0, on the input pin | 6.2 s |
| A mutant of a register of the reference `CSRFile` | As above | `FAIL` in cycle 1, on its pair, and the parent refuses the stand-in | 4.7 s |

- The flat proof of `Rocket` took 267 s.
  With five stand-ins and `csr` flat, it took 352 s.
- Without the rule of section 4.16, the tool refused the proof of `CSRFile` with no engine.
  The reason was a register on `io_ungated_clock`, or with that input in the key `clocks`, the count of the clocks.
- The command `cargo xtask cosim` agrees with the two pairs with `PASS`, and it finds the first two mutants.
  It misses the mutant of the input pin and the mutant of `CSRFile`, because an output shows them only after a read of a CSR.
- The run of the twelve pairs took 82 s, and the largest process used 1.0 GB.
- A review run of the same claim took 331 s.
  There, the base case of `smtbmc` reached its limit of 300 s, and `abc pdr` then proved the pair in 15 s.
- A second scratch run on 2026-12-26 measured the time of `Rocket` with other maps and engines.
  The map of the table ran on four hosts, and each other map ran once.
  With the 133 `shared` lines, `smtbmc` proved the pair in 22 s on each host, and `abc pdr` alone in 22 s.
  With 6 of these lines as `power-on` lines, the induction of `smtbmc` failed, and `abc pdr` proved the pair in 37 s.
  With the register file as `power-on` lines, it took 53 s, and with each line as a `power-on` line, 100 s.
  With each line as an `invariant` line, `smtbmc` proved the pair in 39 s.
- Thus the time depends on the map: a `shared` line for each register makes the induction of `smtbmc` succeed in one step.
  The run did not reproduce the 331 s, so its cause stays open.
  A pair file can set the key `engines` to `["abc pdr"]`, and then the engine of the run does not wait for `smtbmc`.

## 5. The engine

| Engine | In the pinned nixpkgs | What it proves | Result |
| -- | -- | -- | -- |
| `circt-lec` 1.160.0, as in `cargo xtask lec` | Yes, in the flake | Equal next-state and output functions, with the same registers by name on both sides. Sound, not complete. | It reads the reference queue. It cannot compare a `reg` array with registers. No power-on pairs. |
| `circt-bmc` 1.160.0 | Yes, in the flake | Assertions up to a bound of cycles. Not a proof for all time. | Not run. |
| Yosys 0.69 `equiv_make`, `equiv_simple`, `equiv_induct` | Yes | Points with equal names do not diverge after they were equal. No start state. Its help text calls this a weak definition. | Reference against itself: 76 of 76 points. Port: the outputs stay unproven. |
| SymbiYosys 0.69, `smtbmc` with Yices 2.7.0 | Yes | The miter by induction to a depth. Complete only when the property is inductive at that depth. | Section 11. |
| SymbiYosys 0.69, `abc pdr` | Yes | The miter for all time, with no depth. | Section 11. |
| ABC `dsec` | Yes (`abc-verifier`) | Sequential equivalence of two AIGER files from the all-zero state. | Correct on the queue and on a mutant of `Rocket` (70 s). It cannot take power-on pairs. |
| EQY; commercial tools | No; no tool on the path | Not evaluated. | Not run. |

The recommendation is SymbiYosys with a miter, because it can state the obligation of section 4.1. `cargo xtask lec` stays the oracle of the compiler. It is form 2 only, and it has no power-on pairs.

The evidence for the engine is small, and the text must say so:

- For two designs of different structure, the only proof is the queue with 2 entries and 6 storage registers. No evidence exists above this size.
- `abc pdr` found the relation between the two encodings with no state map only on this queue. It has no result for the invariants of `Rocket` or `DCache`.
- A comparison of a module with itself, with shared values, is a structural match. It shows that the flow reads the module and that the size is no problem. It is not a hard proof.
- `MulDiv` against a copy of AND gates reached the limit of 300 s in both engines. `RocketConfig` has an FPU with a multiplier of 53 by 53 bits. A port that writes this multiplier in a different structure is an open risk.

The Verilog reader of Yosys is the weak part:

- It rejected the SystemVerilog of `silicon build` and each emitted memory model. A local variable in an `always_ff` block was the cause in both. The lowering option `disallowLocalVariables` removes it, and Yosys now reads both texts (#697). The packed array of a model is not a cause.
- It rejects 8 files of the reference at or below `ChipTop`. With `disallowPackedArrays`, it reads each of them.
- The cause is one form: a constant table as a packed array with an assignment pattern, for example `wire [3:0][2:0] t = '{3'h6, 3'h1, 3'h7, 3'h2};`. The nix environment has no other reader of SystemVerilog for Yosys: no plugin `slang` and no `sv2v`. Thus `cargo xtask sec` writes such a table as a concatenation before Yosys reads the text. It does this only for an array `[N-1:0][W-1:0]` with N elements. Each element must be a literal `W'h...` whose value fits in W bits. Then the two forms have the same value. In IEEE 1800-2017, section 10.9.1 gives the first element of the pattern to the index N-1. Section 7.4.1 makes the element N-1 the most significant part. A concatenation puts its first operand there too. Each literal keeps its width W. Yosys rejects each other pattern of a packed array. It reads the pattern of an unpacked array, such as `wire [3:0] t [3:0]`. Its reading has an `x` constant that no output reads, so the pair `table_unpacked` passes, and `table_unpacked_mutant` fails. The rewrite is a part of the trusted reader. The pair `table_order` compares a table with a chain of selections, so a wrong order of the elements fails.

## 6. Composition, black boxes, and clocks

### 6.1 The composition theorem

Let each unit `M` of the reference have a Silicon unit. The theorem has these conditions:

1. **Trees.** The child black boxes of `M` and of its partner correspond one to one, by instance name, and corresponding instances have corresponding units.
2. **Obligations.** The obligation of section 4.1 holds for each unit. Its assumptions are the reset in cycle 0 and its power-on pairs, so it is always satisfiable. It has no other assumption on a state, and none on a signal inside the unit.
3. **Cycle 0.** The obligation of a child takes equal inputs from cycle 0 on. Item 6 of the parent proves them from cycle 0 on, and item 7 of the parent gives the reset in cycle 0.
4. **Combinational order.** Take the port dependencies of each unit on the reference side and on the Silicon side. The union of the two combinational graphs has no cycle. Rule `E008` covers only the Silicon side, so the tool must compute both sides and check the union.
5. **The state outside the obligations.** Section 6.2 lists it. The witness pairs its power-on values on the two sides.
6. **The clocks.**
   Each unit passes the clock checks of section 4.10.
   With more than one clock, the induction goes over the steps of section 4.10.

Then each output of the top equals its partner from cycle 0 on. It holds for each input sequence that the next section permits. It holds for each pair of start states that the power-on pairs of the units permit. The power-on pairs of the top are the union of the pairs of the units. Each set is one to one, and the instance trees correspond one to one, so the union is one to one too. The proof is an induction over the cycles. In one cycle, it goes over the combinational order of condition 4. The shared free value of a child output is sound there, because the inputs that this output reads are already equal.

No Lean proof covers this theorem. It is an argument on paper, so it gets the status Trusted. A proof over the step function of the core IR is small, and section 12 asks for it.

### 6.2 The assumptions of the claim for the top

The claim for the top has these assumptions. Each one is a part of the claim text:

- **Reset delivery.** One cycle exists in which each unit with a synchronous reset has its reset at 1, on both sides. This is cycle 0. In `TinyRocketConfig`, the resets come from `ResetCatchAndSync_d3`, which is reference text on both sides, with an asynchronous reset. No obligation can prove its output. The assumption says that the top holds its reset long enough for these chains.
- **The state of the shared modules.** Each `SAME` module and each black box with state has the same text on both sides. The witness pairs each of its state bits with its partner at power-on, so the two copies start in one state.
- **The macros.** The witness pairs the contents of each macro at power-on, in the same way. It also pairs the registers of the read path of each macro model.

The power-on pairs of these modules are a part of the witness of the top, and not an assumption on a reachable state. The claim trusts that the two copies of one text are the same function of their state and their inputs.

A reset sequence of N cycles changes two things. The reset-delivery assumption then names N cycles, and each unit takes its own number of them. Units that leave the reset in different cycles need a proof that an earlier unit does not disturb a later one. This document does not design that proof (section 12).

### 6.3 What must match

- **Modules.** The reference module names come from Chisel and from `firtool`, for example `Queue2_TLBundleD_a32d8s1k1z4u`. A module map gives each one an emitted name of the name map `PREFIX.names`. One Silicon instantiation can be the partner of more than one reference module. The instance names are equal on both sides.
- **Ports.** A port map gives the partner of each port. The `port` line of a map of `cargo xtask sec` is such a map (section 4.15). The clock and the reset of a Silicon module have the names `clock$0clk` and `clock$0rst`, and a struct leaf has a name such as `x$valid`. The reference has `clock`, `reset`, and `io_x_valid`. The widths and the directions must be equal.
- **Registers.** The emitted name of a register `r` is `reg$$r`. The reference names come from `firtool`: the two pointers of the queue are `wrap` and `wrap_1`.

`PREFIX.names` holds only modules. The method needs the emitted name of each port and of each register in a file, so that no tool guesses a name. `silicon build` writes it as `PREFIX.svnames`, the Verilog name map of the core IR spec, section 7.3 (issue #699). Each register line gives the clock, the reset input, and the reset value, or `-` for a register with no reset. A silent rename of a keyword (issue #685) then shows as a missing port, and the comparison fails.

The reference modules are not the modules of the generators. `firtool` removes what a context does not use, and it moves constants across borders. The queue above lost 1 input and 6 outputs, and its storage has 10 of 21 bits. `Arbiter3_LLWB` keeps 1 of its 3 arbiter inputs, which is 4 input ports. Its text is `io_out_valid = io_in_0_valid`, because the parent tied the two other inputs to 0. With `--disable-opt`, the queue has its full interface, and the text has three times the lines.

A library module of the port has the full interface. A free value for an input with no partner is wrong: a library arbiter with two free inputs is not equal to `Arbiter3_LLWB`. These rules apply:

- An input of `S` with no partner takes the constant that the reference parent gave it. The map names this constant. The obligation of the parent proves that the Silicon parent drives the input with it.
- An output of a child of `S` with no partner is a free input of the parent obligation, on the Silicon side only. The proof of the parent then shows that nothing reads it.
- If the constant is not known, the border moves up: the child goes into the unit of its parent.

Section 4.16 gives the rule of `cargo xtask sec` for these ports.

### 6.4 Memories

A memory macro of the reference has one port for read and write, a synchronous read, and often a write mask. A Silicon memory has one read port with a combinational read, one write port, and no mask. The source adds a response register.

- **Macros.** The comparison uses the border of the macro. The macro is a black box, and section 6.2 pairs its state at power-on. The Silicon side needs a wrapper module with the ports of the macro. A mask needs one Silicon memory for each mask lane.
- **The wrapper against the macro model.** This is one more obligation for each configuration. It was not measured, and it needs its own issue. A memory of 2048 words has 65,536 state bits as registers, so it probably needs the memory theory of the engine.
- **Direct reads.** The source language has no combinational read (issue #698), so a port writes such a memory as registers. The queue experiment did this.

`cargo xtask sec` reads each memory as registers (`memory_map` of Yosys, #766). The word `i` of the memory `m` is the register `m[i]`. A word has a reset exactly when the reset writes it, as for each other register. Each word has a free power-on value. A line `power-on m[i] w` of the map pairs it with a register `w` of the other side. The map needs no new assumption: the power-on pairs and their checks already cover a word. A memory module with one text on both sides can be a child stand-in instead (section 4.9). Then its words are not registers of the unit.

The map has these properties:

- **A read.** A combinational read decodes the address with multiplexers. A read in a clocked block gets the value before the write of the same edge, as in the text. A read outside the range has no driver, so it is a free value (section 4.5).
- **A write.** A write sets each word whose index equals the address, where the enable is 1. A write outside the range sets no word.
- **A word with no write.** It keeps its power-on value. Without a line, each side has its own value. Thus such a read against a constant fails (`memory_unwritten`).
- **Cost.** Each word is a register for the engine. A macro of 2048 words with 32 bits is 65,536 such bits.

A memory against itself with no map fails in cycle 0, because its output shows a word with no write (`memory`). With a `power-on` line for each word, the result is `PASS` (`memory_self`). Other pairs of `tests/sec/` must fail. They change the depth, the width, the read latency, or the polarity of the write enable. Others change the data of a read on the address of a write, or a write outside the range.

### 6.5 Clocks and asynchronous reset

Without its mode for more clocks, SymbiYosys steps each register in each cycle. A register on a wrong clock then passes. Thus the tool checks the clocks before the engine runs:

- Each register of a unit is on the rising edge of a clock port of the unit, on both sides.
  `cargo xtask lec` has such a check for the edge gate.
- A unit with more than one clock port runs in the mode for more clocks (section 4.10).
  Each clock then has a free value in each step.
  Thus `CSRFile` can be a unit of its own.
  A port that needs its two clocks tied goes into the unit of `Rocket`, which ties them.
- `TLDebugModuleInner` and `ChipTop` have two clocks that are not tied.
- A register with an asynchronous reset runs in the steps of section 4.10, also with one clock.
  Its reset must be a function of the inputs of the unit (section 4.11).

Silicon has no asynchronous reset, no inverted clock, and no latch. The plan for the first configuration:

- A module with an asynchronous reset is a `SAME` module: an `extern module` with the reference text on both sides.
- The choice of whole modules is costly. `TLDebugModuleInner` has 2,336 lines and 1,010 state bits, and it has one register with an asynchronous reset. The better cut is at the register: the asynchronous part goes into a small extern, and the rest gets an obligation. The reference text has no such module, so the instance trees then differ at that place, and the map must say so.
- `ChipTop` itself holds one such register, and the same cut applies.

The method cannot claim three properties. These are the behavior at the release of an asynchronous reset, a clock gate with no glitch, and a safe crossing between clocks.

## 7. Trust

The engine is outside Lean. Its result is "validated by an external tool". `doc/trust.md` gets these rows when the command exists:

| Part | Status | Oracle | Gap |
| -- | -- | -- | -- |
| The obligation of one unit (`cargo xtask sec`) | Validated | SymbiYosys `mode prove`, with a build record | The emitted SystemVerilog of one configuration, not the generators. |
| The claim for the top of a configuration | Trusted | None. It rests on the rows below. | The composition theorem and the assumptions of section 6.2 |
| The composition theorem of section 6.1 | Trusted | None | An argument on paper |
| The reading of the reference: `SYNTHESIS`, `x` as a free value, the options of `firtool`, JDK 17, and the rewrite of a constant table (section 5) | Trusted | None | Chipyard names OpenJDK 20. A read outside the range of a memory has the reading of Yosys. The rewrite is code of `xtask` with no second check. |
| The power-on pairs, the `shared` pairs, and their two checks | Trusted | The mechanical check of section 4.2 | The arguments of sections 4.7 and 13.2 are on paper. No Lean proof covers them. |
| Reset delivery, the state of the shared modules, and the contracts of the shared modules and the macros | Trusted | None | Section 6.2 |
| Yosys, its Verilog reader, the miter of the tool, `abc pdr`, `yosys-smtbmc`, and Yices | Trusted | None | The tools themselves. The two engines share the reader and the miter, so a second engine checks only the solver. |

The chain to the source meaning has one more link. The row "The Rust lowering and the CIRCT passes" validates only the designs of the corpora. The emitted SystemVerilog of the port is thus compared with the reference, but not with its own core IR.

A build record names these items:

- The Chipyard commit, the configuration, and the hash of each reference file.
- The versions of `firtool`, Yosys, SymbiYosys, ABC, and the solver, and each option.
- For each unit: the modules in it, the partner, the maps, the power-on pairs, the engine, the result, the reset cycles, and the cover.
- The `SAME` modules and the `EXEMPT` units, each with its lines and its state bits.

## 8. What "the first configuration passes" means

The criterion is mechanical. `cargo xtask sec --config TinyRocketConfig` exits with 0 only if each condition holds:

1. Each of the 275 modules is in exactly one unit or is a `SAME` module, and each unit has exactly one state: `PASS` or `EXEMPT`.
2. `PASS`: SymbiYosys `mode prove` gives `PASS` for the obligation, from an induction step or from `abc pdr`. A bounded run and `UNKNOWN` are never `PASS`. The cover of the record holds.
3. `SAME`: both sides use the same text, and the module is on a reviewed list.
4. `EXEMPT`: the unit is in an inventory file with a reason, as `tests/inventory/lec.txt` works today.
5. The checks with no engine pass: the trees, the two checks of the power-on pairs, the clocks, and the combinational order.
6. The assumptions of an obligation are the reset in cycle 0 and its power-on pairs. A unit that needs another assumption is `EXEMPT`.
7. The command writes the build record.

The claim text then reads as follows. Under the assumptions of section 6.2, each power-on state of one side has a partner on the other side. With it, the outputs of `ChipTop` are equal in each cycle from cycle 0 on. These items stay outside the claim, and the sizes are those of `TinyRocketConfig`:

- `TestHarness` and each simulation model.
- The 44 `TLMonitor` modules, with 139,613 declared state bits and no output.
- The contents of the macros: 165,184 bits in 5 instances. The wrapper obligation is outside until its issue closes.
- The 19 modules with an asynchronous reset, if each stays whole as a `SAME` module: 5,404 lines and 4,543 state bits. This is 25% of the 17,856 state bits outside the monitors. With the cut at the register, `TLDebugModuleInner` comes back.
- Each unit with two clocks that are not tied, and each `EXEMPT` unit.
- The clock gate `EICG_wrapper`, the IO cells, and `plusarg_reader`.
- Timing, area, and power.
- Each other configuration, and the generators for other parameters.

## 9. The main risk

The method closes only with a register map by name, at borders that are exact for each cycle. The evidence is direct:

- `Rocket` and `DCache` against themselves do not end in 600 s without shared values (old harness).
- `MulDiv` against a copy of another structure does not end in 300 s (old harness).
- The only proof for two designs of different structure is a queue with 2 entries.

Thus a port that is provable today copies the reference register by register and cycle by cycle. This conflicts with the goals a, b, and c of issue #678: a standard library and diplomacy in the style of Silicon itself. A library module with its own registers, its own pipeline depth, or its own module borders has no proof with this method.

Three options exist:

1. **Larger borders.** A whole subtree is one obligation, and the port is free inside it. The engine then does more work, and the evidence above says that it soon reaches its limit.
2. **State maps as expressions.** A pair can be a function of more registers, not only a name. This is a refinement map. It covers another state encoding, but not another timing.
3. **A port in two steps.** Step 1 is a faithful copy, proven against the reference with this method. Step 2 is an idiomatic version, proven against the copy inside Silicon and Lean, with contracts (ADR 0041). The proof tools of step 2 are those of the project.

This document takes option 3 as the default plan. The evidence gives no argument against it. It has one cost that the plan must name. The faithful copy is throwaway code in the style of the reference. Step 2 has no measurement yet. Options 1 and 2 stay as tools for single units.

## 10. The plan

1. Decide the questions of section 12.
2. Add `yosys`, `sby`, `yices`, and `abc-verifier` to the flake. Add `firtool` 1.75.0 as a pinned download, for the reference only.
3. Write `cargo xtask sec`: the miter of section 4.1, the checks with no engine, the black box stand-ins, and the record. The harness of section 11 is the model. The first version exists (#712), and `just ci` runs it on test pairs by hand. It has the miter, the power-on pairs with their two checks, the clock check, and the cover. It has pairs of the kinds `invariant` and `shared` (section 4.7). It has child stand-ins for a child with one text, also for a memory module (sections 4.8 and 4.9). It has a child with its own proof and a `port` line (section 4.15). It does not have a port with no partner. It reads an `x` as a free value and a memory as registers (#766). It has one reset cycle only, and it writes no build record file.
4. Put the reference text of the pilot modules into the repository, after issue #673 on the license.
5. Run the pilot of issue #666 as the first step of the main risk section. Its modules are `Queue2_TLBundleD_a32d8s1k1z4u`, `Arbiter3_LLWB`, and `rockettile_icache_tag_array_0` with its macro. The arbiter needs the constant rule. Put the queue into `just ci`, which closes the second done criterion of issue #668.

The issues, each with its evidence:

- **#696, a register with no reset value.** The port of the queue is not equivalent with a reset on its storage (section 4.4).
- **#697, Yosys rejects the emitted SystemVerilog.** The lowering option `disallowLocalVariables` closes this issue. With it, Yosys 0.69 reads each of the 387 designs of `cargo xtask svsim`. Its reading gives the vectors the same outputs in Verilator. Three things are not shown. No run of SymbiYosys is a part of the check. Yosys reads a memory model as one flat register, not as a memory (`$mem`). The start state is zero on both sides (#693). Before, the messages were "Invalid nesting of always blocks" for a design and "Failed to detect width of signal access" for a memory model.
- **#698, a combinational read of a memory.** The core IR has it, and the source does not. `TinyRocketConfig` has 18 such memories.
- **#699, the emitted names of ports and registers.** Section 6.3 gives the need. Issue #685 is a part of it.
- **#12, a write mask and a synchronous read.** 1 of 3 macros has a mask in `TinyRocketConfig`, and 6 of 7 in `RocketConfig`. Only `cc_banks_0_ext` has none.
- **#11, asynchronous reset.** 19 modules, the JTAG modules with their inverted clock, and one clock gate with a latch need shared text.
- **#693, vectors that depend on the zero start state.** The obligation has a free start state, so the pilot tests must start with a reset. A reset does not set a register without a reset value or a memory word. Thus a reset step does not remove the dependence of such state on the zero start ([ADR 0047](../adr/0047-a-register-can-have-no-reset-value.md), section 5).
- **No issue yet.** The wrapper of a macro against the macro model, and an obligation for a unit with more clocks.

## 11. Evidence

Each experiment ran on 2026-12-22 on a compute host, in a job directory that the job removed. The tools came from the nixpkgs revision `151fa4e8ddfd` of the flake. They are `Yosys 0.69`, `SymbiYosys 0.69`, `abc-verifier 0.62`, `Yices 2.7.0`, and `CIRCT 1.160.0`.

Each experiment of this section used an earlier form of section 4.1, with the start relation and the comparison from cycle 1. Section 13.6 gives the experiments of the power-on pairs.

Two harnesses made the results. The first one was scratch code, and it does not exist now. It had three faults against that form of section 4.1. It assumed the start relation in cycle 1. It let a value of cycle 0 reach cycle 1 through equal inputs. It compared a shared register only from cycle 2 on. A row with the mark "old harness" comes from it and was not checked again. Its Yosys, SymbiYosys, and `firtool` outputs were not kept.

The second harness has the corrected form. It is about 420 lines of Python. It exists next to the kept reference, with its inputs, a text on its model, and the result lines of each run. It is not in the repository. Its model:

- Cycle 0 only applies the reset. The update of cycle 0 of each register bit with no reset becomes a fresh value. A pair of the start relation takes one value on both sides, and a register with no pair takes its own value.
- Thus no value of cycle 0 reaches cycle 1. This covers the independent inputs and the independent start states of section 4.1, with more free values than the obligation needs.
- A register pair with equal names is a shared value. The engine proves that the two registers are equal from cycle 1 on.
- The checks with no engine are the one clock, plain registers, and the four rules of the start relation. The reset class of a bit comes from the register cells of Yosys.
- An `x` constant is a free value. Each result has a cover run that reaches cycle 2.
- It has no child stand-in and no port with no partner. A row that needs one is not checked again.

A form with separate start values and separate inputs for the two sides in cycle 0 was also run. `MulDiv` against itself then reached a limit of 90 s in both engines. The cause is the selection between the own value and the shared value in front of each reader.

### 11.1 The reference

```sh
git init chipyard && cd chipyard
git fetch --depth 1 https://github.com/ucb-bar/chipyard.git a7946ede9bd625204435715dc40c750e2f8a251f && git checkout FETCH_HEAD
G=generators; T=tools
git submodule update --init --depth 1 $G/testchipip $G/rocket-chip $G/boom $G/rocket-chip-blocks $G/rocket-chip-inclusive-cache \
  $G/icenet $G/constellation $G/bar-fetchers $G/shuttle $G/rerocc $G/hardfloat $G/diplomacy $G/pmu \
  $T/cde $T/firrtl2 $T/dsptools $T/fixedpoint $T/rocket-dsp-utils sims/firesim
# On the PATH: firtool 1.75.0 (the release binary of CIRCT), JDK 17, dtc 1.8.1, jq, GNU make 4.4.1, Python 3
export JAVA_TOOL_OPTIONS="-Xmx8G -Xss8M -Djava.io.tmpdir=$PWD/.java_tmp -Duser.home=$HOME"
make -C sims/verilator verilog CONFIG=TinyRocketConfig
```

- The generation needs no conda environment, no RISC-V toolchain, and no Verilator. It needs 19 of the 57 submodules, and network access to GitHub and Maven Central.
- The first run took 84 s for the jar and 32 s for the generation. The peak memory was 6.3 GB. `RocketConfig` and `DualRocketConfig` then took 17 s and 16 s. The clone with its caches used 947 MB.
- Two faults came first. `sbt` needs a directory `XDG_RUNTIME_DIR` that exists. The generator needs `-Duser.home`, because the sandbox user has no home entry.
- Chipyard names OpenJDK 20, and the run used JDK 17.
- The artifact is the directory `generated-src/chipyard.harness.TestHarness.<config>/` of each configuration, 198 MB for the three. It holds the FIRRTL file, the annotation file, and one SystemVerilog file for each module. It is not in the repository. A copy with a record of the commands exists outside it.

### 11.2 The options of `firtool`

`firtool` 1.75.0 ran again on the kept FIRRTL file of `TinyRocketConfig`, in 4 s to 7 s for each run. The outputs of these runs were not kept.

| Options | Files | Lines | The interface of the queue |
| -- | -- | -- | -- |
| As Chipyard | 310 | 77,243 | 11 inputs, 5 outputs |
| `-O=debug` | 319 | 159,087 | The same |
| `--no-dedup` | 1,277 | 134,347 | The same |
| `--disable-opt` | 329 | 228,822 | 12 inputs, 11 outputs, with `io_count` |
| `--disable-all-randomization` | 310 | 61,132 | The same as Chipyard, with no random start value |
| `--disable-all-randomization` and `disallowPackedArrays` | 310 | 66,692 | The same as Chipyard |

Yosys with `-DSYNTHESIS` rejects 14 of the 329 files of the Chipyard output. Eight are modules of `ChipTop` and have an assignment pattern, and six are in the harness. With the last row, it rejects only the 5 files of the harness.

### 11.3 The queue

The reference is `Queue2_TLBundleD_a32d8s1k1z4u` with `ram_2x10` as one unit. The second design is a port by hand in Silicon, with the storage as six registers. `silicon build` at `da32d955` made its SystemVerilog. A script moved its local variables out of the `always_ff` block, so that Yosys reads it. The state map has the three control registers by name and the two words of the storage.

The rows of this table are from the second harness. The cover passed in each row with an engine.

| Pair | Checks with no engine | `smtbmc` with Yices | `abc pdr` |
| -- | -- | -- | -- |
| Reference, port with no reset on the storage, the full map | Pass | `PASS`, 0.5 s | `PASS`, 0.4 s |
| The same, only the two storage pairs of the start relation | Pass | `UNKNOWN` | `PASS`, 0.3 s |
| Reference, port with a reset on each register | `FAIL`: rule 4, twice | Not run | Not run |
| Reference, reference | Pass | `PASS`, 0.5 s | `PASS`, 0.5 s |
| Reference, mutant of the control (`maybe_full`) | Pass | `FAIL`, 0.5 s | `FAIL`, 0.9 s |
| Reference, mutant of the data in a full queue | Pass | `FAIL`, 0.7 s | `FAIL`, 0.7 s |
| The pair of section 4.2 with the next values `d` and `~d` | Pass | `FAIL`, 0.5 s | `FAIL`, 0.7 s |

- The full map has the three control registers as shared values and the two storage words as pairs of the start relation. The storage has 20 bits with no reset.

- The port with no reset on the storage came from an edited `.sil` file through `silicon verilog`.

- In the old harness, the port with a reset on each register gave a counterexample from the engine. In it, the reset is 1 again while a write comes. The second harness stops this pair before the engine.

- `circt-verilog` 1.160.0 reads the reference queue, and `--externalize-registers` gives the ports `wrap_state`, `wrap_1_state`, `maybe_full_state`, and `ram_ext/Memory_state`.

- The Yosys `equiv` passes proved 76 of 76 points for the reference against itself, and left `maybe_full` unproven for the mutant. For the port, they left the outputs unproven.

- ABC `dsec` gave "Networks are equivalent" for the reference against itself and "NOT EQUIVALENT" for the mutant, each in 0.1 s.

### 11.4 Larger modules

No second implementation exists for these modules. Each row is a flattened subtree: the named module with each module below it, not one module with black-box children. Only the memory macros are stand-ins. `Rocket` alone declares 806 state bits, and `RocketTile` alone declares 1. Each row compares a subtree with itself, with a copy that Yosys mapped to AND gates, or with a mutant. The state map is by name. The times are for `smtbmc` with Yices, then for `abc pdr`.

| Pair | State bits | Registers as shared values | Registers as invariants only | Harness |
| -- | -- | -- | -- | -- |
| `MulDiv`, itself | 116 | `PASS`, 0.5 s and 0.7 s | Not run | Second |
| `Rocket`, itself | 2,535 | `PASS`, 2.6 s and 14.6 s | Not run | Second |
| `Rocket`, mutant for one operand value | 2,535 | `FAIL`, 2.0 s and 16.3 s | Not run | Second |
| `CSRFile` alone, itself | 795 | `FAIL` with no engine: two clocks | Not run | Second |
| `RocketALU`, copy of AND gates | 0 | `PASS`, 5.2 s and 0.6 s | The same proof | Old harness, not checked |
| `MulDiv`, copy of AND gates | 116 | Not possible | Limit of 300 s, both engines | Old harness, not checked |
| `Rocket`, itself | 2,535 | See above | Limit of 600 s with Yices | Old harness, not checked |
| `DCache`, itself, its macro as a stand-in | 455 | `PASS`, 0.6 s and 1.6 s | Limit of 600 s with Yices | Old harness, not checked |
| `RocketTile`, itself, its 5 macros as stand-ins | 3,717 | `PASS`, 4.5 s and 38.2 s | Not run | Old harness, not checked |

- In the flattened `Rocket`, 2,226 of the 2,535 state bits have no reset. The second harness gave each of them a shared start value.
- The rows of the second harness read an `x` as a free value. The rows of the old harness read it as zero.
- A comparison of a subtree with itself has equal structure on both sides. It measures the flow and the size, not a hard proof. The two rows with a copy of AND gates have different structure.
- The copy of AND gates has one cell for each register bit, so the first harness did not share its registers. For `Rocket`, Yosys also removed 31 register bits of the copy. That pair failed, and the cause was not found.
- The stand-in of a macro gives each output a free value on both sides, and the miter proves equal inputs. `DCache` has 2 such outputs and 12 such inputs.
- The flattened `ChipTop` with its 5 macros as stand-ins has about 15,500 state bits after Yosys removes dead logic. Yosys builds its miter in 17 s. SymbiYosys then stops, because registers use both edges of `jtag_TCK`. The mode of SymbiYosys for more clocks gave no valid result.
- ABC `dsec` found the mutant of `Rocket` in 70 s. For a synthesized copy, it stopped with "Networks have different number of primary inputs".

## 12. Open questions for the owner

01. **The claim for a register with no reset.** Does the language get a register with no reset value? Recommendation of the review: add it (#696). A weaker claim drops the reachable second reset, and almost each output reads storage with no reset.
02. **The reference text.** Is the reference the output of Chipyard as it is, with removed ports (section 6.3)? Or is it the same FIRRTL through `firtool --disable-opt`? Recommendation of the review: the default output of Chipyard is the reference. The output of `--disable-opt` is a derived reference. A mechanical run with a register map proves it equal to the default, so `firtool` stays untrusted.
03. **The options that the engine needs.** Can the reference use `disallowPackedArrays` (`ENABLE_YOSYS_FLOW`) and `--disable-all-randomization`? Recommendation of the review: yes, with the same mechanical run against the default output.
04. **A visible `x`.** Is zero the reading where an `x` of the reference reaches a border? Recommendation of the review: no global zero. Move the border so that the `x` is inside (section 4.5). Zero is only a listed exemption.
05. **The `SAME` modules.** Can the first configuration pass with shared reference text for the asynchronous reset modules, JTAG, and the clock gate? Recommendation of the review: yes. The claim lists each module with its size, and it lists their state and the reset delivery as assumptions.
06. **The reference in the repository.** `just ci` needs the reference text of the pilot modules. Does issue #673 permit a copy? Recommendation of the review: copy the pilot files with attribution and hashes when #673 permits. No network access in CI.
07. **The composition theorem.** Is an argument on paper sufficient for the first configuration? Recommendation of the review: no. A Lean proof over the step function of the core IR is small, and the milestone claim needs it.
08. **The scope of the claim.** The result is for one configuration. It says nothing about the generators with other parameters. Is this the claim that issue #678 means? Recommendation of the review: yes, and the claim text says so.
09. **Memory macros.** The witness pairs the contents of each macro at power-on (section 6.2). Is this acceptable for the first configuration? Recommendation: yes. The obligation of the macro model is an issue. It is not outside the claim for all time.
10. **The direction of the relation.** Is equivalence in both directions necessary for each unit, or is one direction sufficient where the port has a reset (section 4.3)? The review gave no recommendation. This document recommends both directions, with question 1.
11. **The reset protocol of the top.** How many cycles does the top hold its reset, and do all units leave the reset in one cycle (section 6.2)? The review gave no recommendation. This document recommends a statement of the protocol in the claim text, from the harness of Chipyard.
12. **Borders that are exact for each cycle.** Must each border of the port match the reference in each cycle, or can a subtree be one obligation (section 9)? The review gave no recommendation. This document recommends exact borders for step 1 of the port in two steps.
13. **State maps as expressions.** Does the map permit a function of more registers (section 9)? The review gave no recommendation. This document recommends pairs only, until a unit needs more.

## 13. Power-on state, and a proposal for memories and proof by parts

- Status: rule A and the `shared` pairs of rule C are a part of the design. So are the child stand-ins of rule C (sections 4.8 and 4.15) and the third case of rule B. The cases 1 and 2 of rule B are a proposal that waits for the owner.
- Date: 2026-12-24

This section gives three rules for the three structural problems of #762 and #766. Rule A (section 13.2) takes the recommendation of decisions 1, 2, and 7 of section 13.5 as the default. Sections 2 to 8 state it. Section 4.7 states the `shared` pairs of rule C. Section 4.8 states its child stand-ins for a child with one text, and section 4.15 states a child with its own proof. Section 4.9 states the third case of rule B. The other parts of rules B and C change no rule of sections 1 to 12 until the owner accepts them. Section 13.6 gives the experiments, and section 13.5 gives the slices and the decisions.

### 13.1 The claim

A design with free start states has a set of behaviors. A behavior is the sequence of the outputs for one start state and one input sequence. Take each input sequence with the reset at 1 in cycle 0. The equivalence of C1 says that `R` and `S` have the same set of behaviors for it.

The engines prove a statement "for each trace of the miter". Equivalence also needs "there is a start state of the other side". A proof of it needs a witness: for each start state of one side, a start state of the other side with the same behavior.

The start relation of an earlier form of section 4.2 tried to give this witness in cycle 1. That place is wrong. The shared value of cycle 1 replaces a real update. Thus the miter trace of a side is not always a real trace of that side (#762). Rule A gives the witness at power-on, before the first update. Then each trace of the miter is a real trace of each side.

### 13.2 A: power-on pairs

#### The rule

> A `power-on` line of the map pairs a register of `R` with a register of `S`. The two registers have one free value at power-on, before cycle 0. Each other register bit has its own free value at power-on. The inputs are equal on the two sides in each cycle from cycle 0 on. The reset is 1 in cycle 0. The engine proves each output equal from cycle 0 on. The tool checks two conditions with no engine. First, the lines pair the bits one to one. No bit is in two lines, and the two registers of a line have the same width. The pairs that `invariant` lines imply count as lines in this check. Second, no paired bit has a start value on its side, from an `initial` block or from the init of a declaration. The tool has this check today as the fault "a register has a start value", and the rule keeps it.

The `power-on` line replaces the `start` line of the earlier form. The class `CONDITIONAL`, the fresh values of cycle 1, and the four rules of the start relation go away. The miter states the line as an assumption on the start state in cycle 0. The cover of section 4.1 stays. A line names whole registers or parts of them (section 4.13). A `shared` line (section 4.7) implies its `power-on` line, and its pairs count in the check too.

#### Soundness

Let `P_R` and `P_S` be the paired parts of the two sides. Let `L` be the one-to-one map of bits from `P_S` to `P_R` that the lines give. The engines prove this statement:

- Take each start state `r0` of `R` and each start state `s0` of `S` with `r0|P_R = L(s0|P_S)`.
- Take each input sequence with the reset at 1 in cycle 0 and a free reset after it.
- Take each choice of each `x` on each side.
- Then the outputs of the two sides are equal in each cycle `t ≥ 0`.

This is stronger than "for each start state of one side, a start state of the other side with the same behavior exists". That statement follows from it in both directions. For a start state `r0` of `R`, copy the paired bits into `s0` and give each other bit of `s0` any value. `L` is one to one, so such an `s0` exists, and the reverse is the same.

A bit with no partner is free on its side, and it is independent of each bit of the other side. The statement assumes nothing about a physical chip. The pairing only chooses the witness, and it is not a claim about a reachable state. The only assumption on an input stays the reset in cycle 0.

The two checks with no engine keep the argument true. A line that is not one to one makes the copy impossible for some start states. A paired bit with a start value has one value only, so the line forces its partner to that value. Then the miter removes each behavior of the other side with another value of the partner.

#### What the claim assumes and what the engine proves

- **Assumed:** the reset is 1 in cycle 0, and the top gets the same inputs on the two sides. The second item is the definition of the equivalence, and not a gap.
- **Chosen, not assumed:** the pairs of the power-on state. A wrong pair can make a correct pair of designs fail, but it cannot make two different designs pass.
- **Proven:** each output in each cycle from cycle 0 on.

#### The inputs of cycle 0

An earlier form of section 4.1 gave the two sides independent inputs in cycle 0. Section 11 says that shared inputs are sound only because no value of cycle 0 reaches cycle 1. The rule changes both statements:

- **Shared inputs at the top are sound.** The equivalence compares the two sides on one input sequence, and cycle 0 is a part of it.
- **Shared inputs of a child are sound only with a proof.** The parent obligation must prove the inputs of each child equal from cycle 0 on. Thus the obligation compares from cycle 0, not from cycle 1 (section 13.4).
- **Separate inputs in cycle 0 are not complete.** The update of cycle 0 then reads different inputs on the two sides. A register `if (en) st <= d` with no reset fails against itself (experiment `a8`). So does the unit `mdu` against itself (`m5`). Thus the speed of this form does not matter: it fails correct pairs.

#### Attack pairs

Each pair must not pass. The experiments of section 13.6 ran each one.

- **The power-on value through a register with a reset** (`power_on_read_in_reset`, #762). `R` computes `st` from `y` in cycle 0, and the reset then clears `y`. `S` has no `y`. With the line `power-on st st`, both engines give `FAIL` (`a1`). The witness copies `st` at power-on, and the update of cycle 0 then differs.
- **The next values `d` and `~d`** (`vacuous`). Both engines give `FAIL` (`a6`).
- **A line that is not one to one.** `R` shows `a ^ b` of two registers until a write, and `S` always gives 0. The lines `power-on a c` and `power-on b c` make `a` and `b` equal at power-on. Both engines then give `PASS` (`a7`). Thus the check with no engine is necessary.
- **A start value on one side.** `R` has `reg a = 1'b0; always @(posedge clock) a <= a; assign q = a;`. `S` has the same text with no start value, and the map has the line `power-on a a`. Without the start value check, both engines give `PASS`, but `S` can show 1 (the review of #775). The check stops the pair before the engine.
- **A register with a reset and no line.** `power_on` against itself with only `st` paired fails (`a3`). The power-on value of `y` reaches `st` in cycle 0 on each side. With both registers paired, it passes (`a2`). Thus a map pairs each register, also a register with a reset.

#### The options

| Option | Sound | Complete for the Rocket shape | Engine cost | Written by hand |
| -- | -- | -- | -- | -- |
| 1. Power-on pairs, shared inputs from cycle 0 (this rule) | Yes, with the one-to-one check | Yes, when each register has a partner | Each of `a1` to `a8` ends in 0.5 s or less | Nothing: the name map gives the lines (section 13.4) |
| 2. Equivalence from each two independent power-on states, after the reset | Yes | No. It fails each design whose output reads its power-on state | Low | Nothing |
| 3. A taint bit for each power-on value | Yes, if the taint covers each path | No, for the same designs as option 2 | One more bit for each state bit. Not measured. | Nothing |
| 4. Register invariants, with the power-on of option 2 | Yes | No. The base case fails on a register with no reset that keeps its power-on value. | Section 13.4 | Nothing, with the name map |

Option 2 is the special case of option 1 with no line. It fails `hold` against itself (`a5`), `mdu` against itself (`m1`), and a queue against itself (`f3`). These failures are real: two chips with these designs can show different outputs. A queue of Chisel shows the data of an empty entry, and software can read a register of `rf_31x32` before it writes it. Thus "written before read" is false for the outputs of the Rocket shape. A tool can show it only with an invariant for each register, and for these registers no such invariant holds.

Option 3 removes nothing of this problem. The outputs of these designs depend on the power-on state, so a precise taint reaches them. The result is then the result of option 2. Taint is a diagnostic: it can name the outputs that read the power-on state.

Option 4 is a part of the recommendation, but with the power-on of option 1 (section 13.4).

**Recommendation:** option 1, with the rule text above.

#### What #696 must deliver

The rule does not remove the need for #696. A reset can come again after cycle 0. Take a port with a reset on a register that the reference does not reset. A second reset clears the register of the port, and the reference keeps its value (section 4.4). The witness cannot hide this difference. Thus #696 must deliver these items, and no more:

1. A source register with no reset value, and its core IR register with a free start value. The core IR has it already.
2. A read before the first write gives the power-on value, and the value stays until a write. It is not a new free value in each cycle, and it is not an `x`.
3. The emitted SystemVerilog of such a register has no reset branch.
4. Its line in `PREFIX.svnames` has `-` as its reset (section 6.3). The tool makes the `power-on` line from it.

Under option 2 or 3, #696 must deliver the same items. These options fail the reference against itself, so they do not change the need. Without #696, a unit whose reference has a register with no reset and a reachable second reset stays `EXEMPT`.

### 13.3 B: a memory as one object

#### The rule

> A memory of a unit is a child of the unit, with the kind `memory`. In the parent obligation, each read data output of the memory is one free value that both sides share in each cycle. The parent proves the equalities of the inputs of the memory from cycle 0 on. These are the write enable, and the write address, the data, and the mask when the write enable is 1. They are also the read enable of a synchronous read port and its read address when the enable is 1. A combinational read port has its read address in each cycle. These conditional equalities are the contract of the memory. A memory child is permitted only in one of three cases. First, a memory obligation proves the contract for the two implementations. Second, the memory is a macro model with the same text on both sides. The contract of the model is then a Trusted assumption of the claim. Third, the memory has the same text on both sides, and the parent compares each input in each cycle, with no condition. The memory obligation is a unit with the contract as its assumption on its inputs. In it, each word is a register, and the tool pairs the words with `power-on` lines.

#### Soundness

The argument is the composition of section 6.1, with one change: a child gets a conditional equality of its inputs. The memory obligation proves equal read data for each input sequence that keeps the equalities. It starts from each power-on state that the lines of the words permit. The parent proves the equalities. By induction over the cycles, the read data of the two sides are equal in each cycle. Thus the shared free value of the parent stands for a value that the real designs give. The memory obligation has a second assumption, on its inputs. Some trace keeps it, because the inputs are free. Condition 6 of section 8 must permit it for the kind `memory`.

The conditional equality is necessary in general. In the Yosys reading of the reference, a write port has an `x` address and `x` data when its enable is 0 (section 4.5). Each side then has its own free value there, so an equality in each cycle would fail the reference against itself. A memory that reads an address with the enable at 0 fails its memory obligation, so the condition hides no difference.

The same text alone does not prove the contract. Take a child with `ra_q <= raddr`, with no read enable, and `rdata = m[ra_q]`. Parent `R` drives `raddr = ren ? a : 0`, and parent `S` drives `raddr = ren ? a : 1`. The output is `rdata`. Let the parent compare the read address only when `ren` is 1. Then the parent obligation passes in both engines, but the flat pair fails (the review of #775). The memory obligation of this child under the contract fails, which is right. With a comparison in each cycle, the parent obligation fails, which is right too.

The third case needs no obligation. Two copies of one text with no free value inside are the same function of their power-on state and their inputs. The parent proves equal inputs in each cycle, and the `child` line pairs the words. Thus the read data are equal in each cycle. A text with an `x` is not such a text, for example a memory module of section 4.5 (section 4.9).

The cases of the problem statement:

- **A read of a word with no write.** The `power-on` line of the word gives the two memories one value. Without the line, a memory against itself fails (`memory`).
- **A read and a write of one word in one cycle.** The memory obligation compares the two implementations. A memory that keeps the read address in a register gives the new data. It fails against a memory that keeps the read data, which gives the old data (`r3`).
- **Two implementations.** A memory of 32 bits with a byte mask passes against four memories of 8 bits, one for each lane (`r1`). The lines pair each word with the concatenation of the four lanes. This is the form of a Silicon memory with a mask (section 6.4).
- **A macro.** Section 6.4 compares at the border of the macro, and the macro is a black box on both sides. Thus the memory child has the same text on both sides. Its contents get `power-on` lines, so the assumption of equal contents in cycle 1 goes away. A conditional comparison of its inputs needs the contract of its model, which the Trusted row below states.

Attack pairs: the pair with `ra_q` above must not pass, so a same-text child gets a comparison in each cycle or an obligation. `memory_enable_low` changes the polarity of the write enable, so the parent fails on the write enable. `r3` fails in the memory obligation. A parent that writes another address when the enable is 1 fails on the address.

`doc/trust.md` would get this row. This proposal does not change that file.

| Part | Status | Oracle | Gap |
| -- | -- | -- | -- |
| The contract of a macro model | Trusted | None | With equal enables, and equal addresses, data, and masks where an enable is 1, the read data of the model are equal. No obligation proves it for a depth above the scaling limit. |

#### The options of Yosys

| Reading | What the engines get | Result |
| -- | -- | -- |
| `memory_map` (today) | One register for each word | Exact. With lines, 64 words pass in 31 s (`r1`). At 256 words and more, both engines reach 300 s in each form (`r4`, `r5`, `r7`, `r8`). |
| `memory_collect` without a map, `smtbmc` | One `$mem_v2` cell. `write_smt2` gives it as an SMT array (`r6`). | The bounded check works. The miter cannot state a `power-on` line or an invariant over an array. Thus an induction proof of a memory with no reset is not possible in this form. |
| The same, `abc pdr` | An AIGER file, which has no arrays | `abc pdr` ran and gave `FAIL` on the memory with no lines (`r6`). |
| `memory_nordff` | The read register of a port stays outside the memory cell | Not run. It moves the read register, and it does not remove a word. |

The parent with the memory as a child is cheap. A queue of 1,024 words passes in 0.3 s with the memory as a child (`f2`). As one flat unit, it reaches the limit of 300 s (`f1`).

A memory obligation holds for one depth, one width, and one set of ports. It does not carry over to another shape. A memory against registers has no child pair, so its unit is flat, and the words are registers of the unit.

The scaling limit of a memory obligation in `memory_map` form is low. 64 words of 32 bits pass in 31 s (`r1`). 256 words pass only with `abc pdr` against the same text, in 278 s (`r7`). 256 words against four lanes, and each memory of 1,024 or 2,048 words, reach the limit of 300 s (`r4`, `r5`, `r8`).

**Recommendation:** the memory child of the rule. Run one memory obligation in `memory_map` form for each pair of memory implementations, not for each instance. For `TinyRocketConfig`, this means:

- Each module with a direct read has 31 words or fewer: `rf_31x32`, and modules `ram_2x*` and `ram_8x*`. Their obligations are below the limit.
- The 3 macros have 2,048, 512, and 64 words. They have the same text on both sides. The parent compares their inputs in each cycle, or the claim lists the contract of the macro model as Trusted. The macro of 64 words is below the limit, so its obligation can run.
- The parent loses each word. `RocketTile` then has about 400 registers on each side, in place of 17,917 (#766).

A large memory needs another form of the memory obligation when it has a conditional comparison or another implementation. An example is one tracked word at a free address. This section does not design it, and no experiment measured it.

### 13.4 C: a proof by parts

#### The rule

> A pair of registers has one of two kinds. A `shared` pair reads one free value on both sides in each cycle, and the engine proves its two next values equal. An `invariant` pair keeps its two registers, and the engine proves them equal in each cycle. Each pair implies its `power-on` line. A child unit is a stand-in, as in section 6.1. Its parent proves the inputs of the child equal from cycle 0 on. A child with one text needs no proof of its reset. The parent compares its reset pin as an input in each cycle (section 4.8). A child with its own proof assumes its reset at 1 in cycle 0. Thus the parent also proves this reset, as item 7 of section 4.1 says. Without this proof, the tool does not permit the stand-in of such a child. Take the port dependencies of the children on the two sides. The union of the two combinational graphs must have no cycle (condition 4 of section 6.1). The tool makes the pairs, the port map, and the module map from `PREFIX.svnames` and the netlist of the reference. A map file can change the kind of a pair.

Section 4.7 makes the `shared` pair a part of the design, with its obligation and its argument. The tool also keeps the `power-on` line as a third kind, for a pair that only chooses the witness. Section 4.8 makes the child stand-in a part of the design for a child with one text. Section 4.15 does the same for a child with its own proof, with the exact rules of its reset, its window, and its paths. The map from `PREFIX.svnames` stays a proposal.

#### Soundness

- **A `shared` pair.** The two registers are equal at power-on, by the line. Let them be equal in a cycle. The engine proved their next values equal for each shared value, in each trace of the cut miter. Each real trace is such a trace, so they are equal in the next cycle, by induction over all pairs together (section 4.7). The shared value covers more states than the design reaches, so a correct pair can fail, but two different designs cannot pass.
- **An `invariant` pair.** The base case is the power-on line and the reset. The induction of the engine proves the step from reachable states.
- **A child.** The proof of the child holds for each input sequence with equal inputs from cycle 0 on. It is not limited to the sequences that the parent gives, so the stand-in is sound in each parent. The parent proves that its sequences are in this set. The port map pairs each port of the child and each port of the stand-in; the tool checks it with no engine.
- **The reset of a child.** The proof of the child assumes its reset at 1 in cycle 0. Thus the stand-in is sound only where the parent proves that reset. Without the condition, this pair passes by parts and fails flat (the review of #775). Child `R` has `ok <= reset ? 1 : ok` and `o = (ok | reset) ? d : ~d`, and child `S` has `o = d`. The child obligation passes. Each parent gives the child its reset through a register `rq <= reset`, so the child reset is not 1 in cycle 0.
- **The combinational order.** The induction over one cycle goes over the children in an order. If the union of the two graphs has a cycle, two stand-ins can each assume the output of the other, and the argument fails.
- **The power-on lines of the top** are the union of the lines of the units. Each set is one to one, and the instance trees correspond one to one (section 6.1), so the union is one to one too.

The obligation compares from cycle 0. In cycle 0, a child output is then a shared free value only after the child obligation proved it equal in cycle 0. A register with no partner that an output reads in cycle 0 makes the obligation fail. In a port that keeps each register of the reference, no such register exists.

Rule A already gives section 6.1 its form for cycle 0. A child gets equal inputs also in cycle 0, and the parent proves them from cycle 0 on (item 6 of section 4.1).

A child stand-in is a contract of the simplest kind: it requires equal inputs and ensures equal outputs. A contract of ADR 0041 can require a protocol and ensure a relation between other outputs. Such a contract lets a port have other state inside a child. Step 2 of section 9 needs it, and step 1 does not.

#### What the port must keep

The rule closes only when the port keeps these items of the reference:

- The module borders after the deduplication of `firtool`, with equal instance names.
- The registers: the name, the width, the clock, and the presence of a reset.
- The next-state function of each register, up to the reachable states for an `invariant` pair.
- The port names and widths, with the rename rules of section 6.3.

This is a port that has the shape of the Chisel reference. Section 9 named it the faithful copy of step 1. The constraint is acceptable for step 1 only. A port that does not keep these items needs the Lean proof of step 2 against the faithful copy.

#### The options

| Option | Status |
| -- | -- |
| Whole subtrees with outputs only | Rejected. The flat unit of 24 copies of `mdu` (2,640 register bits) ends `UNKNOWN` (`c1`). |
| `invariant` pairs for each register | Sound, and it passed each correct pair. It is slow: 104 s and 223 s for 2,640 bits (`c2`). It stays the fallback kind. |
| `shared` pairs for each register | Recommended as the default kind. The same unit passes in 1.5 s (`c3`), and the mutant fails in 1.2 s (`c7`). A copy of 8 units in single gates passes too (`c6`). |
| Children as stand-ins | Recommended at each border of the reference. The parent of the 24 units has 72 bits, and its proof takes 0.5 s (`c4`). The child proof is `m3` or `m4`. |
| A refinement map with expressions | Kept for one unit at a time (section 12, question 13). |
| k-induction with more depth | Rejected as the method. At depth 5, the flat unit ends `UNKNOWN` (`c1`). A greater depth was not measured. |

The rules give false `FAIL` results in two known classes. A correct pair can fail, but a different pair cannot pass:

- **A retimed pair.** A witness that only copies bits cannot prove `r <= d + 1; q = r` against `r <= d; q = r + 1`. The two registers hold different values, and no line pairs them.
- **A `shared` pair that needs a reachable state.** The shared value covers states that the design never reaches. Such a pair fails as `shared`, and it passes with `power-on` lines and outputs only, or as `invariant`.

**Recommendation:** `shared` pairs from the name map by default. Use an `invariant` pair where a `shared` pair fails on a correct port. Use a stand-in for each child at each border of the reference.

### 13.5 D: slices, milestone, and decisions

Each slice is one pull request. The tool changes in `xtask/`, and the test pairs change in their own commit.

| Slice | Content | Done when |
| -- | -- | -- |
| 1 | `power-on` lines replace `start` lines. The miter compares from cycle 0. The one-to-one check replaces rules 1 to 4. | `power_on_read_in_reset`, `vacuous`, and a new pair with a line that is not one to one give `FAIL`. `reset_none_self` and `memory_self` give `PASS`. The inventory has no `CONDITIONAL` line. |
| 2 | The kind `shared` | `multiply_self` gives `PASS` with `shared` pairs. Each mutant pair gives `FAIL`. A new correct pair that needs a reachable state fails as `shared` and passes as `invariant`. |
| 3 | The map from `PREFIX.svnames` and the reference netlist, with the rename rules of section 6.3 | A Silicon queue against a reference queue in `tests/sec/` passes with no map file. |
| 4 | Child stand-ins with inputs compared from cycle 0, and a record with the child results | A pair with a child mutant fails in the child obligation. A pair with a parent that drives a child input in another way fails in the parent obligation. |
| 5 | The memory child, its three cases, and the memory obligation | A queue with a same-text memory of 1,024 words passes with its inputs compared in each cycle. A memory obligation of 64 words passes. The pair with `ra_q`, `r3`, `memory_enable_low`, and `memory_unwritten` without lines fail. |
| 6 | The first real units, by hand outside `just ci` (#673) | `MulDiv` gives `PASS` against itself. Then `Rocket` does, with each child as a stand-in, except `CSRFile`, which is in its unit (section 6.5). |

The first milestone is the end of slice 2. `MulDiv` against itself then gives `PASS` with `power-on` and `shared` pairs by name, and the inventory has no `CONDITIONAL` line. The run of `MulDiv` is by hand until #673 permits its text in the repository. Slices 1 and 2 need neither #696 nor #699. The second milestone is `Rocket` against itself by parts, after slice 4.

The list below gives the decisions for the owner. Decisions 1, 2, and 7 have their recommendation as the default, and sections 2 to 8 state them. The other decisions wait for the owner.

1. **The claim.** Does the equivalence of C1 use a power-on witness, with the `power-on` line in place of the `start` line and the class `CONDITIONAL`? Recommendation: yes. Consequence: the claim text says "for each power-on state of one side, a power-on state of the other side gives equal outputs". Section 6.2 loses the assumption on the contents of the macros.
2. **The first compared cycle.** Does the obligation compare from cycle 0, and not from cycle 1 as an earlier form of C5 said? Recommendation: yes. Consequence: a register with no partner that an output reads in cycle 0 fails the unit, and the composition needs no rule for cycle 0. The outputs in the reset cycle count, so a port that encodes a state register with a reset in another way fails.
3. **A register with no reset value (#696).** Recommendation: accept it with the four items of section 13.2 and no more. Consequence: the queue of the pilot passes with no restriction, and the vectors of #693 must start with a reset. That reset step does not set a register without a reset value. Thus the dependence on the zero start stays (ADR 0047, section 5).
4. **The memory child.** Is a memory a child in the three cases of section 13.3? Recommendation: yes. Consequence: a parent obligation loses its words. A conditional comparison needs a memory obligation or a Trusted contract, and a same-text memory without one gets its inputs compared in each cycle.
5. **The shape of the port.** Must step 1 of the port keep the module borders, the instance names, and the registers of the reference? Recommendation: yes, for step 1 only. Consequence: the port of step 1 is throwaway code in the shape of Chisel, and step 2 needs the contracts of ADR 0041.
6. **The proof of the rules.** Must Lean prove the witness argument and the composition of section 13.4 before the milestone claim? Recommendation: yes, as question 7 asks for the composition. Consequence: until then, the rules have the status Trusted in `doc/trust.md`.
7. **False `FAIL` results.** Does the method accept that a witness that only copies bits fails a correct retimed or re-encoded port? Recommendation: yes. Consequence: such a unit is `EXEMPT` or needs a refinement map (question 13).
8. **The contract of a macro model.** Is the contract of section 13.3 for a macro model a Trusted assumption of the claim? Recommendation: yes, with a row in `doc/trust.md`. Consequence: the macros of 512 and 2,048 words need no memory obligation, and the claim lists their contracts.

### 13.6 Evidence

Each experiment ran on 2026-12-24 on a compute host with the tools of section 11, in a job directory that the job removed. A script of about 280 lines of Python wrote each miter with Yosys and SymbiYosys, and it is not in the repository. Each design is new for this experiment, or it comes from `tests/sec/designs/`. The experiments used no reference text of Chipyard.

The miter has the forms of this section. The time limit of each engine was 300 s. `smtbmc` used a depth of 5, except where a row names depth 1. Yosys gave the registers with `expose -dff`, and with `expose -dff -cut` for `shared` pairs.

- `mdu` is a unit for multiply and divide of 32 bits, one bit in each cycle. It has 107 register bits, and only its state of 2 bits has a reset. Its result shows the state also when it is not valid. It is easier than `MulDiv` of the reference: `abc pdr` proves it against itself with outputs only (`m2`).
- `cluster` puts 24 units of `mdu` behind a dispatcher, with 2,640 register bits. This is about the size of `Rocket`.
- A copy in single gates comes from `proc`, `techmap`, and `aigmap` of Yosys. It has another structure, and it keeps the names of the registers.
- Each pair compares a design with itself, with a copy in gates, or with a mutant. Only `r1` and `r3` have another structure on the two sides. Thus the times show the cost for a faithful copy, not for a port with another structure.
- `ram` has one write port with a byte mask and one synchronous read port. `fifo` is a queue on `ram`, and it shows the read data also when it is empty.

| # | Pair | Form | Register bits of each side | `smtbmc` | `abc pdr` |
| -- | -- | -- | -- | -- | -- |
| `a1` | `power_on` against `power_on_plain`, the line `power-on st st` | Power-on | 3, 2 | `FAIL`, 0.4 s | `FAIL`, 0.5 s |
| `a1b` | The same, compared from cycle 1 | Power-on | 3, 2 | `FAIL`, 0.4 s | `FAIL`, 0.4 s |
| `a2` | `power_on` against itself, a line for each register | Power-on | 3, 3 | `PASS`, 0.4 s | `PASS`, 0.3 s |
| `a3` | `power_on` against itself, only the line for `st` | Power-on | 3, 3 | `FAIL`, 0.4 s | `FAIL`, 0.4 s |
| `a4` | `hold` against itself, with its line | Power-on | 4, 4 | `PASS`, 0.4 s | `PASS`, 0.3 s |
| `a5` | `hold` against itself, no line | Option 2 | 4, 4 | `FAIL`, 0.3 s | `FAIL`, 0.5 s |
| `a6` | The next values `d` and `~d` | Power-on | 1, 1 | `FAIL`, 0.4 s | `FAIL`, 0.5 s |
| `a7` | `a ^ b` against 0, lines that are not one to one | Power-on | 2, 1 | `PASS`, 0.4 s | `PASS`, 0.3 s |
| `a8` | `hold` against itself, separate inputs in cycle 0 | Power-on | 4, 4 | `FAIL`, 0.3 s | `FAIL`, 0.3 s |
| `m1` | `mdu` against itself, no line | Option 2 | 107 | `FAIL`, 0.5 s | `FAIL`, 0.7 s |
| `m2` | `mdu` against itself, outputs only | Power-on | 107 | `UNKNOWN`, 0.6 s | `PASS`, 3.2 s |
| `m3` | `mdu` against itself | `invariant` | 107 | `PASS`, 0.6 s | `PASS`, 0.7 s |
| `m4` | `mdu` against itself | `shared` | 107 | `PASS`, 0.4 s | `PASS`, 0.5 s |
| `m5` | `mdu` against itself, separate inputs in cycle 0 | `invariant` | 107 | `FAIL`, 0.5 s | `FAIL`, 0.7 s |
| `m6` | `mdu` against its copy in gates, outputs only | Power-on | 107 | `UNKNOWN`, 1.3 s | `PASS`, 3.4 s |
| `m7` | `mdu` against its copy in gates | `invariant` | 107 | `PASS`, 1.1 s | `PASS`, 1.1 s |
| `m8` | `mdu` against its copy in gates | `shared` | 107 | `PASS`, 1.1 s | `PASS`, 0.8 s |
| `m9` | `mdu` against a mutant of the divide step | `invariant` | 107 | `FAIL`, 0.5 s | `FAIL`, 0.7 s |
| `m10` | The same mutant | `shared` | 107 | `FAIL`, 0.4 s | `FAIL`, 0.6 s |
| `c1` | `cluster` against itself, outputs only | Power-on | 2,640 | `UNKNOWN`, 3.8 s | Limit |
| `c2` | `cluster` against itself | `invariant` | 2,640 | `PASS`, 104 s | `PASS`, 223 s |
| `c3` | `cluster` against itself | `shared` | 2,640 | `PASS`, 1.5 s | `PASS`, 18 s |
| `c4` | The parent of `cluster` with 24 stand-ins | `invariant` | 72 | `PASS`, 0.5 s | `PASS`, 0.6 s |
| `c5` | `cluster` of 8 units against its copy in gates | `invariant` | 928 | `PASS`, 16 s | `PASS`, 22 s |
| `c6` | The same | `shared` | 928 | `PASS`, 31 s | `PASS`, 5.9 s |
| `c7` | `cluster` against the mutant | `shared` | 2,640 | `FAIL`, 1.2 s | `FAIL`, 4.0 s |
| `r1` | `ram` of 64 words against four lanes of 8 bits | `invariant` | 2,080 | `PASS`, 31 s | `PASS`, 22 s |
| `r3` | `ram` against `ram_addr`, 64 words | `invariant` | 2,080, 2,054 | `FAIL`, 3.1 s | `FAIL`, 4.0 s |
| `r4` | `ram` of 1,024 words against itself, at depth 5 and at depth 1 | `invariant`, `shared` | 32,800 | Limit | Limit |
| `r5` | `ram` of 256 words against four lanes, at depth 5 and at depth 1 | `invariant` | 8,224 | Limit | Limit |
| `r7` | `ram` of 256 words against itself, at depth 1 | `invariant`, `shared` | 8,224 | Limit | `PASS` with `shared`, 278 s. Limit with `invariant`. |
| `r8` | `ram` of 2,048 words against itself, at depth 1 | `shared` | 65,568 | Limit | Limit |
| `r6` | `ram` of 64 words against itself, as an array, no line | Option 2 | 0 | `FAIL`, 0.5 s | `FAIL`, 2.0 s |
| `f1` | `fifo` of 1,024 words, flat, at depth 5 and at depth 1 | `invariant` | 32,823 | Limit | Limit |
| `f2` | `fifo` of 1,024 words with the memory as a child | `invariant` | 23 | `PASS`, 0.3 s | `PASS`, 0.4 s |
| `f3` | `fifo` of 1,024 words, no line | Option 2 | 32,823 | `FAIL`, 55 s | `FAIL`, 72 s |
| `f4` | `fifo` of 64 words against itself, outputs only | Power-on | 2,095 | `UNKNOWN`, 4.7 s | Limit |

- "Limit" is the limit of 300 s. "Outputs only" is a miter with `power-on` lines and no other pair.
- The cover of `a1`, `a2`, `a4`, and `m2` reached cycle 2, so the `power-on` assumption removed no trace.
- `r3` gives the new data on a read of the written word, and `ram` gives the old data.
- In `r6`, the SMT-LIB text of the model names an array 12 times. The miter has no line for an array, so the pair fails.
- `cluster` reads the ready of a unit with a loop over the units. A first form read it with an index outside the range, and `abc pdr` then stopped with no result. The cause was not examined.
