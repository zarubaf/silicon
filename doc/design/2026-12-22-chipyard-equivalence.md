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

Section 13 is a proposal that waits for the owner. It replaces the start relation with a power-on witness, makes a memory one object, and gives a proof by parts.

## 2. Decisions and defaults

| # | Question | State |
| -- | -- | -- |
| C1 | The relation | Sequential equivalence in both directions. The owner decided the relation. Section 4.3 gives the condition for both directions. |
| C2 | The reference | Chipyard at commit `a7946ede9bd625204435715dc40c750e2f8a251f`, with the submodules of that commit. The owner decided this. |
| C3 | The configurations | `TinyRocketConfig`, then `RocketConfig`, then `DualRocketConfig`. Each one generates at the pinned commit (section 11.1). |
| C4 | The border | One result for each unit of the reference at or below `ChipTop`. A unit is a module with the children that section 4.5 puts into it. |
| C5 | The start | Cycle 0 is the reset cycle of the unit. The comparison starts in cycle 1 (section 4.1). |
| C6 | A register with no reset | In cycle 1, it takes one fresh value that both sides share (section 4.2). A result with such a pair is `CONDITIONAL`: it holds only if both registers hold equal values in cycle 1. Silicon cannot write such a register today (section 4.4). |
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

Take a unit `R` of the reference and its port `S`. A port map gives each port of `R` its partner in `S`. A state map gives a part of a register of `R` its partner in `S`. The obligation has this form:

1. Take each start state of `R` and each start state of `S`. The two are independent.
2. In cycle 0, the reset is 1 on both sides. Each other input is independent on the two sides.
3. In cycle 1, each pair of the start relation takes one fresh value that both sides share. This value replaces the update of cycle 0.
4. From cycle 1 on, the inputs are equal on both sides. The reset is a free input, so it can be 1 again.
5. Prove that each output of `R` equals its partner, in each cycle from cycle 1 on.
6. Prove that each input of each child black box of `R` equals its partner, in the same cycles.
7. Prove that each child black box gets the reset at 1 in cycle 0 on both sides.

The parts of the obligation:

- **The start states are free.** This is the free initial state of the core IR spec, section 5.2. Thus the claim does not depend on a value before the reset.
- **The reset cycle.** A register with a synchronous reset holds its reset value in cycle 1 on each side. The engine proves that the two values are equal. This is the base case. It is not an assumption.
- **The start relation.** Section 4.2 defines it. It is a fresh shared value, not an assumption on state.
- **Child black boxes.** In each cycle, one free value drives an output of a child on both sides. Item 6 proves the inputs (section 6.1).

The only assumption of the obligation is the reset at 1 in cycle 0. It is an assumption on a free input, so some trace always satisfies it. The record of each result still holds a cover: the engine shows a trace that reaches cycle 2.

A unit can need more reset cycles. Then cycle 0 stands for N cycles with the reset at 1, the inputs are independent in each of them, and the record holds N.

### 4.2 The start relation

A register that the reset does not set has no known value in cycle 1. The start relation is a part of the state map: it pairs each such register of `R` with one of `S`.

An earlier form of this document assumed that each pair is equal in cycle 1. That form is wrong. Let `R` have a register `r` with the next value `d`, and let `S` have the next value `~d`. No trace has equal values in cycle 1, so the assumption removes each trace, and the proof passes. The form of section 4.1 has no such assumption. With it, both registers take the shared value in cycle 1, they differ in cycle 2, and the proof fails.

The tool checks four rules for the start relation, with no engine:

1. It is a function: a register of `R` has at most one partner.
2. It is injective: no register of `S` is the partner of two registers.
3. The two registers of a pair have the same width.
4. The reset does not set either register of a pair.

A relation that breaks a rule gives `FAIL`, or the unit is `EXEMPT` with a reason. Thus a broken rule never gives `PASS`. A relation that keeps the four rules goes to the engine, and its best result is `CONDITIONAL`.

The check of rule 4 looks at the structure first. The cone of a register is the set of wires that its next value reads. It goes through cells and connections, up to the outputs of registers. The tool finds the cone on the flat netlist of the side, after `proc` and `flatten` of Yosys. The cone holds whole wires, and it holds each input of a cell that drives a wire of the cone. Thus the cone holds each wire on which the next value depends, and more. The clock input of the register is in the cone too. If the reset is not in the cone, the next value does not depend on it. It is the same function of the state and the other inputs, with the reset at 0 or 1. Then the reset does not set the register, and the rule holds with no solver. A side with no reset input has no reset in a cone, so each of its registers keeps the rule (section 4.6).

If the reset is in the cone, the check is one SAT query for each register of a pair. Two copies of the unit share the state and each input of cycle 0 other than the reset. The reset is active in one copy only. The query asks if the next values of the register in the two copies can differ. A model, a time-out, or no answer is a fault. The query covers all bits of the register together, so a reset that joins two bits is a fault too.

The structure decides `MulDiv` of the reference. Its reset sets only the state of 3 bits. Before, the query for each of its 116 register bits reached the time limit (247 s, #766). The pairs `multiply_*` of `tests/sec/` have a multiplier of this form. In `multiply_enable`, the reset reaches the datapath through an enable, so the query runs and finds a model. In `multiply_flush`, the reset reaches the product only through a register. Rule 4 holds, and the engine finds the difference in cycle 2.

Rule 4 is a necessary check, and not a proof of the condition below. When the reset does not change the next value of cycle 0, the value of cycle 1 is a usual update from a free state. Thus the shared fresh value of section 4.1 hides no reset value of the register itself. But no engine checks that update. It can read the free start value of another register, which later holds a reset value. Then each side can reach values in cycle 1 that the other side cannot reach (the pair `start_power_on`). Thus the engine proves only a conditional statement. If each start pair holds equal values in cycle 1, the outputs are equal from cycle 1 on. The tool gives such a result the class `CONDITIONAL`, and no check discharges the condition. A reset can still reach the register through another register. Then the reset value arrives in cycle 2 or later, and the engine compares it there. A register with the same reset on both sides breaks rule 4 too: it needs no start pair, because the engine compares its reset value.

### 4.3 The direction of the relation

The obligation is symmetric when the start relation covers each register with no reset on both sides. Then each behavior of `R` from cycle 1 on is a behavior of `S`, and the reverse holds too. This holds under the condition of section 4.2: each start pair holds equal values in cycle 1. Without a proof of that condition, the result is not the equivalence of C1.

A register with no reset and no partner stays free on its own side. The proof then shows that no output depends on it.

A narrowed relation gives one direction only. The example is a port with a reset on a register that has none in the reference. Each behavior of the port is then a behavior of the reference, and not the reverse. The obligation of section 4.1 cannot state this, so such a unit is `EXEMPT`. A proof of the one direction is a refinement proof, and it needs its own design.

### 4.4 The uses of the state map, and each Silicon register has a reset

Three forms of the proof are possible:

1. A miter with induction and no state map. The engine must find each relation between the two state encodings.
2. A full register map. The proof is then a combinational comparison of the next-state functions and the output functions. `cargo xtask lec` works this way.
3. A mix: a map where names match, and the engine for the rest.

This document selects one miter that covers the three forms, and the tool has a part of it (see below). Outside the start relation, a pair of the state map has one of two uses:

- **A shared value.** From cycle 1 on, both sides read the register from one free value. The engine proves that the two registers are equal in each cycle from cycle 1 on. Cycle 1 is the base case, with the reset values. Each later cycle compares the two next values. This is form 2 for that pair. It holds for each state, not only for each state that the design can reach, so it can fail on a correct pair.
- **An invariant.** The engine proves that the pair is equal from cycle 1 on, together with the outputs. This use is for a pair that fails as a shared value, and for a part of a register.

The first version of `cargo xtask sec` does not build the shared value. Its map has two kinds of line. A `start` line is a pair of the start relation. Both registers read as one fresh value in cycle 1 only. Then each side goes on alone. An `invariant` line is an assertion from cycle 1 on, and it makes the induction step stronger. Thus the times of section 11 for shared values do not carry over to the tool, for example 2.6 s for `Rocket` against itself.

A wrong pair in one of these two uses makes the proof fail. It cannot make a wrong design pass, because the engine proves the pair. A pair of the start relation is different: it is a part of the claim, and the record lists it. The four rules of section 4.2 guard it.

The source language requires a reset value for each register. The reference does not: about 80% of its state bits have no reset. The queue experiment shows the result (section 11.3). The port with a reset on its storage is not equivalent to the reference. In the counterexample of the old harness, the reset is 1 again while a write comes. The reference stores the word, and the port clears its storage. The core IR has a register with no reset, and a port from an edited `.sil` file with such registers passes.

An earlier form of this document offered a weaker claim for such a port: a restricted start, and no reset after cycle 0. This document removes it. Without a later reset, a shared value does not compare the reset values after cycle 1, and rule 4 fails. Thus C6 needs a source register with no reset value (issue #696), or the unit is `EXEMPT`.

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
- Each child that needs two clocks which the parent ties together, for example `CSRFile` in `Rocket` (section 6.5).

No reading of `x` as zero is a default. A unit with a visible `x` at its border is `EXEMPT` with zero as its listed reading. The reading of Yosys for a read outside the range was not examined, and it is a part of the trusted reader.

### 4.6 A unit with no reset

33 modules of `TinyRocketConfig` have state and no reset input (#766). Examples are `ClockCrossingReg_w15` and a synchronizer with no reset. The memory modules have no reset either. Each word of a memory is a register, and it has a reset only when a reset writes it (section 6.4). The obligation of section 4.1 then has no reset cycle. The tool accepts a side with no reset only when the other side has none too.

With no reset, no register bit has a reset value. Thus each register bit takes a fresh value in cycle 1, and the two sides are independent in it. A pair of the start relation shares one fresh value, and rule 4 holds for each register, because the side has no reset. Cycle 0 then has no function: no value of cycle 0 reaches cycle 1.

Thus a pair with no reset and no start line proves this. From each two power-on states, the outputs are equal from cycle 1 on. Only designs whose outputs do not read the power-on state pass. An example is a register that no output reads (`reset_none_unread`). A register `if (en) st <= d` against itself gives `FAIL` with no start line, in cycle 1 (`reset_none_free`). This is right: two chips with this register can show different values until `en` is 1. With the line `start st st`, the result is `CONDITIONAL` (`reset_none_self`). It holds if the two registers hold equal values in cycle 1. That condition is the claim of a register with no reset, and no check discharges it. A register with no partner stays free on its own side, so a design that shows its power-on state fails (`reset_none_power_on`).

## 5. The engine

| Engine | In the pinned nixpkgs | What it proves | Result |
| -- | -- | -- | -- |
| `circt-lec` 1.160.0, as in `cargo xtask lec` | Yes, in the flake | Equal next-state and output functions, with the same registers by name on both sides. Sound, not complete. | It reads the reference queue. It cannot compare a `reg` array with registers. No start relation. |
| `circt-bmc` 1.160.0 | Yes, in the flake | Assertions up to a bound of cycles. Not a proof for all time. | Not run. |
| Yosys 0.69 `equiv_make`, `equiv_simple`, `equiv_induct` | Yes | Points with equal names do not diverge after they were equal. No start state. Its help text calls this a weak definition. | Reference against itself: 76 of 76 points. Port: the outputs stay unproven. |
| SymbiYosys 0.69, `smtbmc` with Yices 2.7.0 | Yes | The miter by induction to a depth. Complete only when the property is inductive at that depth. | Section 11. |
| SymbiYosys 0.69, `abc pdr` | Yes | The miter for all time, with no depth. | Section 11. |
| ABC `dsec` | Yes (`abc-verifier`) | Sequential equivalence of two AIGER files from the all-zero state. | Correct on the queue and on a mutant of `Rocket` (70 s). It cannot take a start relation. |
| EQY; commercial tools | No; no tool on the path | Not evaluated. | Not run. |

The recommendation is SymbiYosys with a miter, because it can state the obligation of section 4.1. `cargo xtask lec` stays the oracle of the compiler. It is form 2 only, and it has no start relation.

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
2. **Obligations.** The obligation of section 4.1 holds for each unit. Its only assumption is on a free input, so it is always satisfiable. It has no assumption on a state and none on a signal inside the unit.
3. **Cycle 0.** The obligation of a child lets its inputs differ in cycle 0, except for the reset. Item 7 of the parent gives the reset. Thus the parent owes the child nothing more in cycle 0.
4. **Combinational order.** Take the port dependencies of each unit on the reference side and on the Silicon side. The union of the two combinational graphs has no cycle. Rule `E008` covers only the Silicon side, so the tool must compute both sides and check the union.
5. **The state outside the obligations.** Section 6.2 lists it. It is equal on both sides in cycle 1.
6. **One clock.** Each unit has one clock, or it passes the clock check of section 6.5.

Then each output of the top equals its partner from cycle 1 on. This holds for each start state and each input sequence that the next section permits. The proof is an induction over the cycles. In one cycle, it goes over the combinational order of condition 4. The shared free value of a child output is sound there, because the inputs that this output reads are already equal.

No Lean proof covers this theorem. It is an argument on paper, so it gets the status Trusted. A proof over the step function of the core IR is small, and section 12 asks for it.

### 6.2 The assumptions of the claim for the top

The claim for the top has these assumptions. Each one is a part of the claim text:

- **Reset delivery.** One cycle exists in which each unit with a synchronous reset has its reset at 1, on both sides. This is cycle 0. In `TinyRocketConfig`, the resets come from `ResetCatchAndSync_d3`, which is reference text on both sides, with an asynchronous reset. No obligation can prove its output. The assumption says that the top holds its reset long enough for these chains.
- **The state of the shared modules.** The state of each `SAME` module and of each black box with state is equal on both sides in cycle 1. These modules have the same text on both sides, so equal states exist.
- **The macros.** The contents of each macro are equal on both sides in cycle 1. The registers of the read path of each macro model are equal too.

Thus the start relation of a unit is not the only statement about state. For a unit, it is a shared value. For the three items above, it is an assumption on state, and no result of this method discharges it.

A reset sequence of N cycles changes two things. The reset-delivery assumption then names N cycles, and each unit takes its own number of them. Units that leave the reset in different cycles need a proof that an earlier unit does not disturb a later one. This document does not design that proof (section 12).

### 6.3 What must match

- **Modules.** The reference module names come from Chisel and from `firtool`, for example `Queue2_TLBundleD_a32d8s1k1z4u`. A module map gives each one an emitted name of the name map `PREFIX.names`. One Silicon instantiation can be the partner of more than one reference module. The instance names are equal on both sides.
- **Ports.** A port map gives the partner of each port. The clock and the reset of a Silicon module have the names `clock$0clk` and `clock$0rst`, and a struct leaf has a name such as `x$valid`. The reference has `clock`, `reset`, and `io_x_valid`. The widths and the directions must be equal.
- **Registers.** The emitted name of a register `r` is `reg$$r`. The reference names come from `firtool`: the two pointers of the queue are `wrap` and `wrap_1`.

`PREFIX.names` holds only modules. The method needs the emitted name of each port and of each register in a file, so that no tool guesses a name. `silicon build` writes it as `PREFIX.svnames`, the Verilog name map of the core IR spec, section 7.3 (issue #699). Each register line gives the clock, the reset input, and the reset value, or `-` for a register with no reset. A silent rename of a keyword (issue #685) then shows as a missing port, and the comparison fails.

The reference modules are not the modules of the generators. `firtool` removes what a context does not use, and it moves constants across borders. The queue above lost 1 input and 6 outputs, and its storage has 10 of 21 bits. `Arbiter3_LLWB` keeps 1 of its 3 arbiter inputs, which is 4 input ports. Its text is `io_out_valid = io_in_0_valid`, because the parent tied the two other inputs to 0. With `--disable-opt`, the queue has its full interface, and the text has three times the lines.

A library module of the port has the full interface. A free value for an input with no partner is wrong: a library arbiter with two free inputs is not equal to `Arbiter3_LLWB`. These rules apply:

- An input of `S` with no partner takes the constant that the reference parent gave it. The map names this constant. The obligation of the parent proves that the Silicon parent drives the input with it.
- An output of a child of `S` with no partner is a free input of the parent obligation, on the Silicon side only. The proof of the parent then shows that nothing reads it.
- If the constant is not known, the border moves up: the child goes into the unit of its parent.

No experiment used these rules.

### 6.4 Memories

A memory macro of the reference has one port for read and write, a synchronous read, and often a write mask. A Silicon memory has one read port with a combinational read, one write port, and no mask. The source adds a response register.

- **Macros.** The comparison uses the border of the macro. The macro is a black box, and section 6.2 assumes its state. The Silicon side needs a wrapper module with the ports of the macro. A mask needs one Silicon memory for each mask lane.
- **The wrapper against the macro model.** This is one more obligation for each configuration. It was not measured, and it needs its own issue. A memory of 2048 words has 65,536 state bits as registers, so it probably needs the memory theory of the engine.
- **Direct reads.** The source language has no combinational read (issue #698), so a port writes such a memory as registers. The queue experiment did this.

`cargo xtask sec` reads each memory as registers (`memory_map` of Yosys, #766). The word `i` of the memory `m` is the register `m[i]`. A word has a reset exactly when the reset writes it, as for each other register. A word that no reset writes takes a fresh value in cycle 1, as section 4.6 gives. A line `start m[i] w` of the map pairs it with a register `w` of the other side, and the result is then `CONDITIONAL`. The other choice was a memory as a shared black box with equal outputs for equal input histories. It needs a proof that the two instances get equal inputs in each cycle. The child stand-in of section 6.1 gives that proof, and it does not exist yet. The map needs no new assumption: the start relation and its four rules already cover a word.

The map has these properties:

- **A read.** A combinational read decodes the address with multiplexers. A read in a clocked block gets the value before the write of the same edge, as in the text. A read outside the range has no driver, so it is a free value (section 4.5).
- **A write.** A write sets each word whose index equals the address, where the enable is 1. A write outside the range sets no word.
- **A word with no write.** It keeps its power-on value, the fresh value of cycle 1. Without a start pair, each side has its own value. Thus such a read against a constant fails (`memory_unwritten`).
- **Cost.** Each word is a register for the engine. A macro of 2048 words with 32 bits is 65,536 such bits.

A memory against itself with no map fails in cycle 1, because its output shows a word with no write (`memory`). With a start line for each word, the result is `CONDITIONAL` (`memory_self`). Other pairs of `tests/sec/` must fail. They change the depth, the width, the read latency, or the polarity of the write enable. Others change the data of a read on the address of a write, or a write outside the range.

### 6.5 Clocks and asynchronous reset

Without its mode for more clocks, SymbiYosys steps each register in each cycle. A register on a wrong clock then passes. Thus the tool checks the clocks before the engine runs:

- Each register of a unit has a clock that is the one clock port of the unit, on both sides. `cargo xtask lec` has such a check for the edge gate.
- A unit with two clock ports fails this check. `CSRFile` is the example. It goes into the unit of `Rocket`, which ties its two clocks together.
- A unit with two clocks that are not tied needs an obligation with an event for each clock. This document does not design it. `TLDebugModuleInner` and `ChipTop` are such units.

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
| The start relation and its four rules | Trusted | The mechanical check of section 4.2 | Rule 4 is a necessary check, and not a proof that each start pair holds equal values in cycle 1. No check discharges that condition, so a result with a start pair is `CONDITIONAL`. |
| Reset delivery, the state of the shared modules, and the contracts of the shared modules and the macros | Trusted | None | Section 6.2 |
| Yosys, its Verilog reader, the miter of the tool, `abc pdr`, `yosys-smtbmc`, and Yices | Trusted | None | The tools themselves. The two engines share the reader and the miter, so a second engine checks only the solver. |

The chain to the source meaning has one more link. The row "The Rust lowering and the CIRCT passes" validates only the designs of the corpora. The emitted SystemVerilog of the port is thus compared with the reference, but not with its own core IR.

A build record names these items:

- The Chipyard commit, the configuration, and the hash of each reference file.
- The versions of `firtool`, Yosys, SymbiYosys, ABC, and the solver, and each option.
- For each unit: the modules in it, the partner, the maps, the start relation, the engine, the result, the reset cycles, and the cover.
- The `SAME` modules and the `EXEMPT` units, each with its lines and its state bits.

## 8. What "the first configuration passes" means

The criterion is mechanical. `cargo xtask sec --config TinyRocketConfig` exits with 0 only if each condition holds:

1. Each of the 275 modules is in exactly one unit or is a `SAME` module, and each unit has exactly one state: `PASS` or `EXEMPT`. A `CONDITIONAL` unit does not meet this condition.
2. `PASS`: SymbiYosys `mode prove` gives `PASS` for the obligation, from an induction step or from `abc pdr`. A bounded run and `UNKNOWN` are never `PASS`. The cover of the record holds.
3. `SAME`: both sides use the same text, and the module is on a reviewed list.
4. `EXEMPT`: the unit is in an inventory file with a reason, as `tests/inventory/lec.txt` works today.
5. The checks with no engine pass: the trees, the four rules of the start relation, the clocks, and the combinational order.
6. The only assumption of an obligation is the reset in cycle 0. A unit that needs another assumption is `EXEMPT`.
7. The command writes the build record.

The claim text then reads: under the assumptions of section 6.2, each output of `ChipTop` equals its partner from cycle 1 on. These items stay outside the claim, and the sizes are those of `TinyRocketConfig`:

- `TestHarness` and each simulation model.
- The 44 `TLMonitor` modules, with 139,613 declared state bits and no output.
- The contents of the macros: 165,184 bits in 5 instances. The wrapper obligation is outside until its issue closes.
- The 19 modules with an asynchronous reset, if each stays whole as a `SAME` module: 5,404 lines and 4,543 state bits. This is 25% of the 17,856 state bits outside the monitors. With the cut at the register, `TLDebugModuleInner` comes back.
- Each unit with two clocks that are not tied, and each `EXEMPT` unit.
- The clock gate `EICG_wrapper`, the IO cells, and `plusarg_reader`.
- The behavior before cycle 1, timing, area, and power.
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
3. Write `cargo xtask sec`: the miter of section 4.1, the checks with no engine, the black box stand-ins, and the record. The harness of section 11 is the model. The first version exists (#712), and `just ci` runs it on test pairs by hand. It has the miter, the start relation with its four rules, the clock check, the cover, and pairs of the kind `invariant`. It does not have the black box stand-ins, a port with no partner, or the shared value of section 4.4. It reads an `x` as a free value and a memory as registers (#766). It has one reset cycle only, and it writes no build record file.
4. Put the reference text of the pilot modules into the repository, after issue #673 on the license.
5. Run the pilot of issue #666 as the first step of the main risk section. Its modules are `Queue2_TLBundleD_a32d8s1k1z4u`, `Arbiter3_LLWB`, and `rockettile_icache_tag_array_0` with its macro. The arbiter needs the constant rule. Put the queue into `just ci`, which closes the second done criterion of issue #668.

The issues, each with its evidence:

- **#696, a register with no reset value.** The port of the queue is not equivalent with a reset on its storage (section 4.4).
- **#697, Yosys rejects the emitted SystemVerilog.** The lowering option `disallowLocalVariables` closes this issue. With it, Yosys 0.69 reads each of the 387 designs of `cargo xtask svsim`. Its reading gives the vectors the same outputs in Verilator. Three things are not shown. No run of SymbiYosys is a part of the check. Yosys reads a memory model as one flat register, not as a memory (`$mem`). The start state is zero on both sides (#693). Before, the messages were "Invalid nesting of always blocks" for a design and "Failed to detect width of signal access" for a memory model.
- **#698, a combinational read of a memory.** The core IR has it, and the source does not. `TinyRocketConfig` has 18 such memories.
- **#699, the emitted names of ports and registers.** Section 6.3 gives the need. Issue #685 is a part of it.
- **#12, a write mask and a synchronous read.** 1 of 3 macros has a mask in `TinyRocketConfig`, and 6 of 7 in `RocketConfig`. Only `cc_banks_0_ext` has none.
- **#11, asynchronous reset.** 19 modules, the JTAG modules with their inverted clock, and one clock gate with a latch need shared text.
- **#693, vectors that depend on the zero start state.** The obligation has a free start state, so the pilot tests must start with a reset.
- **No issue yet.** The wrapper of a macro against the macro model, and an obligation for a unit with more clocks.

## 11. Evidence

Each experiment ran on 2026-12-22 on a compute host, in a job directory that the job removed. The tools came from the nixpkgs revision `151fa4e8ddfd` of the flake. They are `Yosys 0.69`, `SymbiYosys 0.69`, `abc-verifier 0.62`, `Yices 2.7.0`, and `CIRCT 1.160.0`.

Two harnesses made the results. The first one was scratch code, and it does not exist now. It had three faults against section 4.1. It assumed the start relation in cycle 1. It let a value of cycle 0 reach cycle 1 through equal inputs. It compared a shared register only from cycle 2 on. A row with the mark "old harness" comes from it and was not checked again. Its Yosys, SymbiYosys, and `firtool` outputs were not kept.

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
09. **Memory macros.** Is equal contents in cycle 1 acceptable? Recommendation of the review: yes, with the contents in the assumptions of section 6.2. The obligation of the macro model is an issue. It is not outside the claim for all time.
10. **The direction of the relation.** Is equivalence in both directions necessary for each unit, or is one direction sufficient where the port has a reset (section 4.3)? The review gave no recommendation. This document recommends both directions, with question 1.
11. **The reset protocol of the top.** How many cycles does the top hold its reset, and do all units leave the reset in one cycle (section 6.2)? The review gave no recommendation. This document recommends a statement of the protocol in the claim text, from the harness of Chipyard.
12. **Borders that are exact for each cycle.** Must each border of the port match the reference in each cycle, or can a subtree be one obligation (section 9)? The review gave no recommendation. This document recommends exact borders for step 1 of the port in two steps.
13. **State maps as expressions.** Does the map permit a function of more registers (section 9)? The review gave no recommendation. This document recommends pairs only, until a unit needs more.

## 13. Proposal: power-on state, memories, and proof by parts

- Status: proposal. It waits for the owner.
- Date: 2026-12-24

This section proposes three rules for the three structural problems of #762 and #766. It changes no rule of sections 1 to 12 until the owner accepts it. Section 13.6 gives the experiments, and section 13.5 gives the slices and the decisions.

### 13.1 The claim

A design with free start states has a set of behaviors. A behavior is the sequence of the outputs for one start state and one input sequence. Take each input sequence with the reset at 1 in cycle 0. The equivalence of C1 says that `R` and `S` have the same set of behaviors for it.

The engines prove a statement "for each trace of the miter". Equivalence also needs "there is a start state of the other side". A proof of it needs a witness: for each start state of one side, a start state of the other side with the same behavior.

The start relation of section 4.2 tried to give this witness in cycle 1. That place is wrong. The shared value of cycle 1 replaces a real update. Thus the miter trace of a side is not always a real trace of that side (#762). The proposal gives the witness at power-on, before the first update. Then each trace of the miter is a real trace of each side.

### 13.2 A: power-on pairs

#### The rule

> A `power-on` line of the map pairs a part of a register of `R` with a part of a register of `S`. The two parts have one free value at power-on, before cycle 0. Each other register bit has its own free value at power-on. The inputs are equal on the two sides in each cycle from cycle 0 on. The reset is 1 in cycle 0. The engine proves each output equal from cycle 0 on. The tool checks two conditions with no engine. First, the lines pair the bits one to one. No bit is in two lines, and the two parts of a line have the same width. The pairs that `shared` and `invariant` lines imply count as lines in this check. Second, no paired bit has a start value on its side, from an `initial` block or from the init of a declaration. The tool has this check today as the fault "a register has a start value", and the rule keeps it.

The `power-on` line replaces the `start` line. The class `CONDITIONAL`, the fresh values of cycle 1, and rule 4 of section 4.2 go away. The miter states the line as an assumption on the start state in cycle 0. The cover of section 4.1 stays.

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

Section 4.1 gives the two sides independent inputs in cycle 0. Section 11 says that shared inputs are sound only because no value of cycle 0 reaches cycle 1. The proposal changes both statements:

- **Shared inputs at the top are sound.** The equivalence compares the two sides on one input sequence, and cycle 0 is a part of it.
- **Shared inputs of a child are sound only with a proof.** The parent obligation must prove the inputs of each child equal from cycle 0 on. Thus the obligation compares from cycle 0, not from cycle 1 (section 13.4).
- **Separate inputs in cycle 0 are not complete.** The update of cycle 0 then reads different inputs on the two sides. A register `if (en) st <= d` with no reset fails against itself (experiment `a8`). So does the unit `mdu` against itself (`m5`). Thus the speed of this form does not matter: it fails correct pairs.

#### Attack pairs

Each pair must not pass. The experiments of section 13.6 ran each one.

- **The power-on value through a register with a reset** (`start_power_on`, #762). `R` computes `st` from `y` in cycle 0, and the reset then clears `y`. `S` has no `y`. With the line `power-on st st`, both engines give `FAIL` (`a1`). The witness copies `st` at power-on, and the update of cycle 0 then differs.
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

The third case needs no obligation. Two copies of one text are the same function of their power-on state and their inputs. The parent proves equal inputs in each cycle, and the `power-on` lines pair the words. Thus the read data are equal in each cycle.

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

> A pair of registers has one of two kinds. A `shared` pair reads one free value on both sides in each cycle, and the engine proves its two next values equal. An `invariant` pair keeps its two registers, and the engine proves them equal in each cycle. Each pair implies its `power-on` line. A child unit is a stand-in, as in section 6.1. Its parent proves the inputs of the child equal from cycle 0 on. The parent also proves that the reset of the child is 1 in cycle 0, as item 7 of section 4.1 says. Without this proof, the tool does not permit the stand-in. Take the port dependencies of the children on the two sides. The union of the two combinational graphs must have no cycle (condition 4 of section 6.1). The tool makes the pairs, the port map, and the module map from `PREFIX.svnames` and the netlist of the reference. A map file can change the kind of a pair.

#### Soundness

- **A `shared` pair.** The two registers are equal at power-on, by the line. Let them be equal in a cycle. The engine proved their next values equal for each shared value and each value of the other state. Thus they are equal in the next cycle, by induction. The shared value covers more states than the design reaches, so a correct pair can fail, but two different designs cannot pass.
- **An `invariant` pair.** The base case is the power-on line and the reset. The induction of the engine proves the step from reachable states.
- **A child.** The proof of the child holds for each input sequence with equal inputs from cycle 0 on. It is not limited to the sequences that the parent gives, so the stand-in is sound in each parent. The parent proves that its sequences are in this set. The port map pairs each port of the child and each port of the stand-in; the tool checks it with no engine.
- **The reset of a child.** The proof of the child assumes its reset at 1 in cycle 0. Thus the stand-in is sound only where the parent proves that reset. Without the condition, this pair passes by parts and fails flat (the review of #775). Child `R` has `ok <= reset ? 1 : ok` and `o = (ok | reset) ? d : ~d`, and child `S` has `o = d`. The child obligation passes. Each parent gives the child its reset through a register `rq <= reset`, so the child reset is not 1 in cycle 0.
- **The combinational order.** The induction over one cycle goes over the children in an order. If the union of the two graphs has a cycle, two stand-ins can each assume the output of the other, and the argument fails.
- **The power-on lines of the top** are the union of the lines of the units. Each set is one to one, and the instance trees correspond one to one (section 6.1), so the union is one to one too.

The obligation compares from cycle 0. In cycle 0, a child output is then a shared free value only after the child obligation proved it equal in cycle 0. A register with no partner that an output reads in cycle 0 makes the obligation fail. In a port that keeps each register of the reference, no such register exists.

The rule differs from section 6.1 in two items. Condition 3 goes away: a child gets equal inputs also in cycle 0, and the parent proves them. Item 6 of section 4.1 starts in cycle 0.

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
| 1 | `power-on` lines replace `start` lines. The miter compares from cycle 0. The one-to-one check replaces rules 1 to 4. | `start_power_on`, `vacuous`, and a new pair with a line that is not one to one give `FAIL`. `reset_none_self` and `memory_self` give `PASS`. The inventory has no `CONDITIONAL` line. |
| 2 | The kind `shared` | `multiply_self` gives `PASS` with `shared` pairs. Each mutant pair gives `FAIL`. A new correct pair that needs a reachable state fails as `shared` and passes as `invariant`. |
| 3 | The map from `PREFIX.svnames` and the reference netlist, with the rename rules of section 6.3 | A Silicon queue against a reference queue in `tests/sec/` passes with no map file. |
| 4 | Child stand-ins with inputs compared from cycle 0, and a record with the child results | A pair with a child mutant fails in the child obligation. A pair with a parent that drives a child input in another way fails in the parent obligation. |
| 5 | The memory child, its three cases, and the memory obligation | A queue with a same-text memory of 1,024 words passes with its inputs compared in each cycle. A memory obligation of 64 words passes. The pair with `ra_q`, `r3`, `memory_enable_low`, and `memory_unwritten` without lines fail. |
| 6 | The first real units, by hand outside `just ci` (#673) | `MulDiv` gives `PASS` against itself. Then `Rocket` does, with each child as a stand-in, except `CSRFile`, which is in its unit (section 6.5). |

The first milestone is the end of slice 2. `MulDiv` against itself then gives `PASS` with `power-on` and `shared` pairs by name, and the inventory has no `CONDITIONAL` line. The run of `MulDiv` is by hand until #673 permits its text in the repository. Slices 1 and 2 need neither #696 nor #699. The second milestone is `Rocket` against itself by parts, after slice 4.

The decisions for the owner:

1. **The claim.** Does the equivalence of C1 use a power-on witness, with the `power-on` line in place of the `start` line and the class `CONDITIONAL`? Recommendation: yes. Consequence: the claim text says "for each power-on state of one side, a power-on state of the other side gives equal outputs". Section 6.2 loses the assumption on the contents of the macros.
2. **The first compared cycle.** Does the obligation compare from cycle 0, and not from cycle 1 as C5 says? Recommendation: yes. Consequence: a register with no partner that an output reads in cycle 0 fails the unit, and the composition needs no rule for cycle 0. The outputs in the reset cycle count, so a port that encodes a state register with a reset in another way fails.
3. **A register with no reset value (#696).** Recommendation: accept it with the four items of section 13.2 and no more. Consequence: the queue of the pilot passes with no restriction, and the vectors of #693 must start with a reset.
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
