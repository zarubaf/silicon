# Chipyard equivalence

- Status: draft
- Date: 2026-12-22

## 1. Purpose and scope

This document defines the method that compares the Silicon port of Chipyard with its reference. Issue #668 asks for it, and issue #678 tracks the port. The method gives one sequential equivalence result for each module of the reference. A composition rule makes these results a result for the top.

This document is a design with measurements. It adds no tool and no command. Section 10 gives each experiment, and section 11 lists the questions for the owner. The measurements changed three defaults of the issue: see sections 4.3, 6.2, and 6.3.

## 2. Decisions and defaults

| #   | Question                 | State                                                                                                                              |
| --- | ------------------------ | ---------------------------------------------------------------------------------------------------------------------------------- |
| C1  | The relation             | Sequential equivalence. The owner decided this.                                                                                    |
| C2  | The reference            | Chipyard at commit `a7946ede9bd625204435715dc40c750e2f8a251f`, with the submodules of that commit. The owner decided this.         |
| C3  | The configurations       | `TinyRocketConfig`, then `RocketConfig`, then `DualRocketConfig`. Each one generates at the pinned commit (section 10.1).          |
| C4  | The border               | One result for each module of the reference below `ChipTop`. Child modules and memories are black boxes (section 6).               |
| C5  | The start                | The comparison starts in the first cycle after the reset cycle (section 4.1).                                                      |
| C6  | A register with no reset | It is free and equal on both sides at the start. Silicon cannot write such a register today (section 4.3). This default has a gap. |
| C7  | The 2-state reading      | The macro `SYNTHESIS` is set, and no other macro. An `x` constant of the reference is a free value (section 4.4).                  |
| C8  | The engine               | SymbiYosys with a miter. `cargo xtask lec` cannot state the obligation (section 5).                                                |
| C9  | Simulation               | Equal traces are a test. This document never calls them a proof.                                                                   |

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
- Deduplication and the optimizations are on. Two modules with the same body become one module. Ports and constants go away across module borders (section 6.2).

The output guards each simulation construct with a macro. With `SYNTHESIS` set, the text has no `initial` block, no random value, no assertion, and no print. The module `plusarg_reader` then gives its default value. `SYNTHESIS` is the reading of this document.

### 3.2 What is in it

The device under comparison is `ChipTop`. `TestHarness` and its simulation models stay outside. Section 10.1 gives the commands.

| Measure                                      | `TinyRocketConfig` | `RocketConfig` | `DualRocketConfig` |
| -------------------------------------------- | ------------------ | -------------- | ------------------ |
| Files of SystemVerilog and Verilog           | 329                | 476            | 476                |
| Lines in these files                         | 80,964             | 128,265        | 129,351            |
| Module instances below `ChipTop`             | 984                | 1,240          | 1,423              |
| Different modules below `ChipTop`            | 275                | 425            | 425                |
| Memory macros (`*_ext`): configurations      | 3                  | 7              | 7                  |
| Memory macros with a write mask              | 1                  | 5              | 5                  |
| Modules with a `reg` array and a direct read | 18                 | 34             | 34                 |
| `always` blocks with an asynchronous reset   | 22                 | 22             | 22                 |
| Kept size with the FIRRTL file               | 47 MB              | 70 MB          | 82 MB              |

More facts of `TinyRocketConfig`:

- The largest modules are `TLDebugModuleInner` (2,336 lines), `DCache` (1,286), `RocketTile` (1,099), `Rocket` (1,095), and `DigitalTop` (1,015). The 44 `TLMonitor` modules hold only assertions, so they are empty with `SYNTHESIS`.
- The three macros have 2048 words of 32 bits, 64 words of 21 bits, and 512 words of 32 bits. The first one has a mask for each byte. Each one has one port that reads and writes, and the read is synchronous.
- These modules come from Verilog source, not from Chisel: `plusarg_reader` (93 instances), `EICG_wrapper` (1), `GenericDigitalInIOCell` (41), and `GenericDigitalOutIOCell` (37). `SimJTAG`, `SimTSI`, `SimUART`, and `ClockSourceAtFreqMHz` are in the harness only.
- `ChipTop` has three clock inputs: `clock_uncore`, `jtag_TCK`, and `serial_tl_0_clock_in`. The JTAG modules use both edges of `jtag_TCK`. `EICG_wrapper` is a clock gate with a latch, for the clock of the debug module. This configuration has no clock divider.
- 19 modules have an asynchronous reset: the reset registers, the reset synchronizers, the asynchronous queues, the JTAG modules, the debug modules, and `ChipTop`.
- The flattened `ChipTop` has about 15,500 state bits outside the macros. About 80% of them are in registers with no reset.

## 4. The proof obligation

### 4.1 One module

Take a module `R` of the reference and its port `S`. A port map gives each port of `R` its partner in `S`. A state map gives a part of a register of `R` its partner in `S`. The obligation has this form:

1. Take each start state of `R`, each start state of `S`, and each input sequence.
2. Assume that the inputs are equal on both sides, and that the reset is 1 in cycle 0.
3. Assume the start relation in cycle 1.
4. Prove that each output of `R` equals its partner, in each cycle from cycle 1 on.
5. Prove that each input of each child black box of `R` equals its partner, in the same cycles.

The parts of the obligation:

- **The start states are free.** This is the free initial state of the core IR spec, section 5.2. Thus the claim does not depend on a value before the reset.
- **The reset cycle.** Cycle 0 has the reset at 1. A register with a synchronous reset then holds its reset value in cycle 1 on each side. The engine proves this. It is not an assumption.
- **The start relation.** A register that the reset does not set has no known value in cycle 1. The relation says that such a register of `R` equals its partner in cycle 1. This is the only assumption about state.
- **Child black boxes.** The obligation assumes that a child gives equal outputs on both sides. It proves that the child gets equal inputs (section 6.1).

A module that needs more reset cycles gets a larger number in its record. The reset can go to 1 again after cycle 0, and the claim then still holds.

### 4.2 Three uses of the state map

Three forms of the proof are possible:

1. A miter with induction and no state map. The engine must find each relation between the two state encodings.
2. A full register map. The proof is then a combinational comparison of the next-state functions and the output functions. `cargo xtask lec` works this way.
3. A mix: a map where names match, and the engine for the rest.

This document selects one miter that covers the three forms. A pair of the state map has one of two uses:

- **A shared value.** Both sides read the register from one free value, and the engine proves that the two next values are equal. This is form 2 for that pair. It holds for each state, not only for each state that the design can reach, so it can fail on a correct pair.
- **An invariant.** The engine proves that the pair is equal from cycle 1 on, together with the outputs. This use is for a pair that fails as a shared value, and for a part of a register.

A wrong pair makes the proof fail in both uses. It cannot make a wrong design pass. A register with no pair is the work of the engine, and this is form 1.

The shared value is the fast use. For `DCache`, it takes 0.6 s, and the invariants alone reach the limit of 600 s (section 10.4). Thus the port keeps the registers of the reference where it can, and the map is by name.

Only the start relation of section 4.1 is an assumption, and it has two mechanical rules. The partner of a register with no reset must itself have no reset. No register of `S` is the partner of two registers. A pair that breaks a rule narrows the free values of the reference, and the record must list it as a restricted start.

### 4.3 Each Silicon register has a reset

The source language requires a reset value for each register. The reference does not: about 80% of its state bits have no reset (section 3.2). The queue experiment shows the result (section 10.3):

- The port with a reset on its storage is not equivalent to the reference. In the counterexample, the reset is 1 again while a write comes. The reference stores the word, and the port clears its storage.
- The same port passes with two more assumptions. The storage of the reference starts at the reset value of the port. The reset stays at 0 after cycle 0. This is a weaker claim than C6.
- The core IR has a register with no reset. A port from an edited `.sil` file with such registers passes with the start relation only.

Thus the default C6 needs a source register with no reset value, or the owner accepts the weaker claim (section 11).

### 4.4 Two states

The reference has three sources of `x`:

- **Random initial values.** `SYNTHESIS` removes them. The free start state of the obligation replaces them.
- **An `x` constant.** `TinyRocketConfig` has 23, each of the form `enable ? memory[address] : 'bx` in a memory module.
- **A read outside the range of a memory.** The register file `rf_31x32` has 31 words and an address of 5 bits.

This document reads an `x` constant as a free value, on the reference side. The port has no such value. Thus the obligation fails when an `x` reaches an output or a register, and a small experiment confirmed this failure. The obligation passes when no `x` is visible. The queue and `Rocket` pass, because each parent drives the enable with 1 (section 10).

A module with a visible `x` needs a weaker reading, for example zero, and the record lists it as an exemption. The reading of Yosys for a read outside the range was not examined. It is a part of the trusted reader.

## 5. The engine

| Engine                                                  | In the pinned nixpkgs   | What it proves                                                                                                            | Result                                                                                           |
| ------------------------------------------------------- | ----------------------- | ------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------ |
| `circt-lec` 1.160.0, as in `cargo xtask lec`            | Yes, in the flake       | Equal next-state and output functions, with the same registers by name on both sides. Sound, not complete.                | It reads the reference queue. It cannot compare a `reg` array with registers. No start relation. |
| `circt-bmc` 1.160.0                                     | Yes, in the flake       | Assertions up to a bound of cycles. Not a proof for all time.                                                             | Not run.                                                                                         |
| Yosys 0.69 `equiv_make`, `equiv_simple`, `equiv_induct` | Yes                     | Points with equal names do not diverge after they were equal. No start state. Its help text calls this a weak definition. | Reference against itself: 76 of 76 points. Port: the outputs stay unproven.                      |
| SymbiYosys 0.69, `smtbmc` with Yices 2.7.0              | Yes                     | The miter by induction to a depth. Complete only when the property is inductive at that depth.                            | Passes the queue with the state map, and `DCache` with shared values. `UNKNOWN` with no map.     |
| SymbiYosys 0.69, `abc pdr`                              | Yes                     | The miter for all time, with no depth.                                                                                    | Passes the queue with no map in 0.4 s.                                                           |
| ABC `dsec`                                              | Yes (`abc-verifier`)    | Sequential equivalence of two AIGER files from the all-zero state.                                                        | Correct on the queue and on a mutant of `Rocket` (70 s). It cannot take a start relation.        |
| EQY; commercial tools                                   | No; no tool on the path | Not evaluated.                                                                                                            | Not run.                                                                                         |

The recommendation is SymbiYosys with a miter. It states the obligation of section 4.1 exactly. Its two engines cover both ends: induction for a full map, and `abc pdr` for the rest. ABC is in reach through `abc pdr`. `cargo xtask lec` stays the oracle of the compiler. It is form 2 only, and it has no start relation.

The size in reach is one module with its registers as shared values. `RocketTile` with 3,717 state bits passes in 4.5 s (section 10.4). A multiplier in two different structures is not: `MulDiv` against a copy of AND gates reached the limit of 300 s in both engines.

The Verilog reader of Yosys is the weak part:

- It rejects the SystemVerilog of `silicon build`. A local variable in an `always_ff` block is the cause. It also rejects each emitted memory model, which has a packed array.
- It rejects 8 files of the reference below `ChipTop`. With `disallowPackedArrays`, it reads each file below `ChipTop`.

## 6. Black boxes and composition

### 6.1 The composition rule

Let each module `M` of the reference have a Silicon module, and let these facts hold:

1. The instances of `M` and of its partner correspond one to one, and corresponding instances have corresponding modules.
2. The obligation of `M` holds, with each child as a black box.
3. For each child, the parent proves the environment that the obligation of the child assumes. This is the reset at 1 in cycle 0, or the larger number of the child.
4. No combinational cycle goes through a child. Rule `E008` gives this on the Silicon side.

Then the obligation of the top holds with each child expanded. The proof is an induction over the cycles, and in a cycle over the combinational order. The start relation of the top is the union of the start relations of its modules.

No Lean proof covers this rule. It is an argument on paper, so it gets the status Trusted.

### 6.2 What must match

- **Modules.** The reference module names come from Chisel and from `firtool`, for example `Queue2_TLBundleD_a32d8s1k1z4u`. A module map gives each one an emitted name of the name map `PREFIX.names`. One Silicon instantiation can be the partner of more than one reference module. The instance names are equal on both sides.
- **Ports.** A port map gives the partner of each port. The clock and the reset of a Silicon module have the names `clock$0clk` and `clock$0rst`, and a struct leaf has a name such as `x$valid`. The reference has `clock`, `reset`, and `io_x_valid`. The widths and the directions must be equal.
- **Registers.** The emitted name of a register `r` is `reg$$r`. The reference names come from `firtool`: the two pointers of the queue are `wrap` and `wrap_1`.

`PREFIX.names` holds only modules today. The method needs the emitted name of each port and of each register in a file, so that no tool guesses a name. A silent rename of a keyword (issue #685) then shows as a missing port, and the comparison fails.

The reference modules are not the modules of the generators. `firtool` removes what a context does not use. The queue above lost 1 input and 6 outputs, and its storage has 10 of 21 bits. `Arbiter3_LLWB` has one input port left. With `--disable-opt`, the queue has its full interface, and the text has three times the lines. A library module of the port has the full interface. Two rules make the default reference usable:

- An input of `S` with no partner is free in the obligation.
- An output of a child of `S` with no partner is a free input of the parent obligation, on the Silicon side only. The proof of the parent then shows that nothing reads it. The harness has both rules, and no experiment used them.

### 6.3 Memories

A memory macro of the reference has one port for read and write, a synchronous read, and often a write mask. A Silicon memory has one read port with a combinational read, one write port, and no mask. The source adds a response register.

- **Macros.** The comparison uses the border of the macro, and the macro itself is a black box with equal contents at the start. The Silicon side needs a wrapper module with the ports of the macro. A mask needs one Silicon memory for each mask lane.
- **The wrapper against the macro model.** This is one more obligation for each configuration. It was not measured. A memory of 2048 words has 65,536 state bits as registers, so it probably needs the memory theory of the engine.
- **Direct reads.** The source language has no combinational read, so a port writes such a memory as registers. The queue experiment did this.

### 6.4 Asynchronous reset, clock gates, and more clocks

Silicon has no asynchronous reset, no inverted clock, and no latch. The plan for the first configuration:

- The modules with an asynchronous reset and `EICG_wrapper` are `extern module` items. Both sides use the reference text, so they are equal by identity. `ChipTop` itself holds one such register, so its port needs an exemption.
- A module with one clock and a synchronous reset has the obligation of section 4.1.
- A module with more clocks needs an obligation with an event for each clock. This document does not design it. The flattened `ChipTop` shows the need (section 10.4).

The method cannot claim three properties. These are the behavior at the release of an asynchronous reset, a clock gate with no glitch, and a safe crossing between clocks.

## 7. Trust

The engine is outside Lean. Its result is "validated by an external tool". `doc/trust.md` gets three rows when the command exists:

| Part                                                                  | Status    | Oracle                                         | Gap                                                                                                                         |
| --------------------------------------------------------------------- | --------- | ---------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- |
| The port of a configuration against its reference (`cargo xtask sec`) | Validated | SymbiYosys on each module, with a build record | The assumptions of the record. The claim is about the emitted SystemVerilog of one configuration, not about the generators. |
| Yosys, its Verilog reader, `abc pdr`, `yosys-smtbmc`, and Yices       | Trusted   | None                                           | The tools themselves. A second engine on each module reduces the risk.                                                      |
| The composition rule of section 6.1                                   | Trusted   | None                                           | An argument on paper                                                                                                        |

The chain to the source meaning has one more link. The row "The Rust lowering and the CIRCT passes" validates only the designs of the corpora. The emitted SystemVerilog of the port is thus compared with the reference, but not with its own core IR.

A build record names these items:

- The Chipyard commit, the configuration, and the hash of each reference file.
- The versions of `firtool`, Yosys, SymbiYosys, ABC, and the solver, and each option.
- The 2-state reading: `SYNTHESIS`, and each exemption for a visible `x`.
- For each module: the partner, the maps, the engine, the result, the reset cycles, and each assumption.
- The black boxes that are equal by identity, and the exemptions.

The owner must accept five items as trusted. These are the tools, the composition rule, the reading of the reference, the start relation, and the contract of each black box.

## 8. What "the first configuration passes" means

The criterion is mechanical. `cargo xtask sec --config TinyRocketConfig` exits with 0 only if each condition holds:

1. Each of the 275 modules below `ChipTop` has exactly one state: `PASS`, `SAME`, or `EXEMPT`.
2. `PASS`: the obligation holds for all time, from an engine with no bound.
3. `SAME`: both sides use the same text, and the module is on a reviewed list.
4. `EXEMPT`: the module is in an inventory file with a reason, as `tests/inventory/lec.txt` works today.
5. The instance tree of the port equals the instance tree of the reference under the maps.
6. No obligation has an assumption other than the reset cycles, the start relation, and the child black boxes.
7. The command writes the build record.

These items stay outside the claim:

- `TestHarness`, each simulation model, the assertions, and the `TLMonitor` modules.
- The contents of a memory macro, and the wrapper obligation until a measurement exists.
- Each `SAME` module, thus the asynchronous resets, the clock gate, and JTAG.
- The behavior before the reset cycle, timing, area, and power.
- Each other configuration, and the generators for other parameters.

## 9. The plan

1. Decide the questions of section 11.
2. Add `yosys`, `sby`, `yices`, and `abc-verifier` to the flake. Add `firtool` 1.75.0 as a pinned download, for the reference only.
3. Write `cargo xtask sec`: the miter, the two uses of the state map, the black box stand-ins, and the record. The scratch harness of section 10 is the model. It is about 450 lines of Python.
4. Put the reference text of the pilot modules into the repository, after issue #673 on the license.
5. Run the pilot of issue #666 on three leaf modules: `Queue2_TLBundleD_a32d8s1k1z4u`, `Arbiter3_LLWB`, and `rockettile_icache_tag_array_0` with its macro of 64 words. Put the queue into `just ci`, which closes the second done criterion of issue #668.

Candidate issues, each with its evidence:

- **Language: a register with no reset value.** The port of the queue is not equivalent with a reset on its storage (section 4.3).
- **Backend: no local variable in an `always_ff` block.** Yosys 0.69 rejects the output of `silicon build` with "Invalid nesting of always blocks".
- **Backend: a memory model that Yosys reads.** Yosys rejects the emitted model with "Failed to detect width of signal access".
- **Language: a combinational read of a memory.** The core IR has it, and the source does not. `TinyRocketConfig` has 18 such memories.
- **Names: the emitted names of ports and registers in the name map.** Section 6.2 gives the need. Issue #685 is a part of it.
- **Memories: a write mask and a synchronous read (#12).** 1 of 3 macros has a mask in `TinyRocketConfig`, and 5 of 7 in `RocketConfig`.
- **Asynchronous reset (#11), an inverted clock, and a latch.** 19 modules, the JTAG modules, and one clock gate need them.

## 10. Evidence

Each experiment ran on 2026-12-22 on a compute host, in a job directory that the job removed. The tools came from the nixpkgs revision `151fa4e8ddfd` of the flake. They are `Yosys 0.69`, `SymbiYosys 0.69`, `abc-verifier 0.62`, `Yices 2.7.0`, and `CIRCT 1.160.0`. The harness is scratch code and is not in the repository.

### 10.1 The reference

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
- Chipyard names OpenJDK 20, and the run used JDK 17. The kept files are in `.scratch/chipyard-ref/`, outside the repository. They have 198 MB for the three configurations.

### 10.2 The options of `firtool`

`firtool` 1.75.0 ran again on the kept FIRRTL file of `TinyRocketConfig`, in 4 s to 7 s for each run.

| Options                                                  | Files | Lines   | The interface of the queue                       |
| -------------------------------------------------------- | ----- | ------- | ------------------------------------------------ |
| As Chipyard                                              | 310   | 77,243  | 11 inputs, 5 outputs                             |
| `-O=debug`                                               | 319   | 159,087 | The same                                         |
| `--no-dedup`                                             | 1,277 | 134,347 | The same                                         |
| `--disable-opt`                                          | 329   | 228,822 | 12 inputs, 11 outputs, with `io_count`           |
| `--disable-all-randomization`                            | 310   | 61,132  | The same as Chipyard, with no random start value |
| `--disable-all-randomization` and `disallowPackedArrays` | 310   | 66,692  | The same as Chipyard                             |

Yosys with `-DSYNTHESIS` rejects 14 of the 329 files of the Chipyard output. Eight are below `ChipTop` and have an assignment pattern, and six are in the harness. With the last row, it rejects only the 5 files of the harness.

### 10.3 The queue

The reference is `Queue2_TLBundleD_a32d8s1k1z4u` with `ram_2x10`. The second design is a port by hand in Silicon, with the storage as six registers. `silicon build` at `da32d955` made its SystemVerilog. A script moved its local variables out of the `always_ff` block, so that Yosys reads it. The miter gives both sides the same inputs, assumes the reset in cycle 0, and compares the 5 outputs from cycle 1 on. The state map has the three control registers by name and the two words of the storage.

| Pair                                            | Assumptions                              | `smtbmc` with Yices        | `abc pdr`     |
| ----------------------------------------------- | ---------------------------------------- | -------------------------- | ------------- |
| Reference, port with a reset on each register   | None                                     | `FAIL`                     | `FAIL`        |
| The same                                        | Start relation                           | `FAIL`                     | `FAIL`        |
| The same                                        | Start relation, reset at 0 after cycle 0 | `PASS` with the map, 0.4 s | `PASS`, 0.4 s |
| Reference, port with no reset on the storage    | Start relation                           | `PASS` with the map, 0.5 s | `PASS`, 0.5 s |
| Reference, reference                            | None                                     | `FAIL`                     | `FAIL`        |
| Reference, reference                            | Start relation                           | `PASS` with the map, 0.4 s | `PASS`, 0.3 s |
| Reference, mutant of the control (`maybe_full`) | Start relation                           | `FAIL`                     | `FAIL`        |
| Reference, mutant of the data in a full queue   | Start relation                           | `FAIL`                     | `FAIL`        |

- With no map as invariants, `smtbmc` gave `UNKNOWN` at depth 20 for each pair that `abc pdr` passed.
- The port with no reset on the storage came from an edited `.sil` file through `silicon verilog`. A memory of the language reads one cycle late, so it cannot be the storage of this queue.
- `circt-verilog` 1.160.0 reads the reference queue, and `--externalize-registers` gives the ports `wrap_state`, `wrap_1_state`, `maybe_full_state`, and `ram_ext/Memory_state`.
- The Yosys `equiv` passes proved 76 of 76 points for the reference against itself, and left `maybe_full` unproven for the mutant. For the port, they left the outputs unproven.
- ABC `dsec` gave "Networks are equivalent" for the reference against itself and "NOT EQUIVALENT" for the mutant, each in 0.1 s.

### 10.4 Larger modules

No second implementation exists for these modules. Each row compares a reference module with itself, with a copy that Yosys mapped to AND gates, or with a mutant. The state map is by name. The times are for `smtbmc` with Yices, then for `abc pdr`.

| Pair                                            | State bits | Registers as shared values | Registers as invariants only |
| ----------------------------------------------- | ---------- | -------------------------- | ---------------------------- |
| `RocketALU`, copy of AND gates                  | 0          | `PASS`, 5.2 s and 0.6 s    | The same proof               |
| `MulDiv`, itself                                | 116        | `PASS`, 0.4 s and 0.6 s    | Not run                      |
| `MulDiv`, copy of AND gates                     | 116        | Not possible               | Limit of 300 s, both engines |
| `Rocket`, itself                                | 2,535      | `PASS`, 2.7 s and 18.1 s   | Limit of 600 s with Yices    |
| `Rocket`, mutant for one operand value          | 2,535      | `FAIL`, 1.7 s and 6.7 s    | `FAIL`, 4.5 s and 16.4 s     |
| `DCache`, itself, its macro as a stand-in       | 455        | `PASS`, 0.6 s and 1.6 s    | Limit of 600 s with Yices    |
| `RocketTile`, itself, its 5 macros as stand-ins | 3,717      | `PASS`, 4.5 s and 38.2 s   | Not run                      |

- A comparison of a module with itself has equal structure on both sides. It measures the flow and the size, not a hard proof. The two rows with a copy of AND gates have different structure.
- The copy of AND gates has one cell for each register bit, so the harness cannot share its registers. For `Rocket`, Yosys also removed 31 register bits of the copy. That pair failed, and the cause was not found.
- The stand-in of a macro gives each output a free value. The miter assumes equal outputs on both sides and proves equal inputs: 2 outputs and 12 inputs for `DCache`.
- The flattened `ChipTop` with its 5 macros as stand-ins has about 15,500 state bits. Yosys builds its miter in 17 s. SymbiYosys then stops, because registers use both edges of `jtag_TCK`. The mode of SymbiYosys for more clocks gave no valid result for `ChipTop`. The harness has no model of a register on a second clock or with an asynchronous reset.
- The rows used zero for an `x`. `Rocket` and `MulDiv` against themselves pass with a free value too, in the same times. The queue table is equal for both readings.
- ABC `dsec` found the mutant of `Rocket` in 70 s. For a synthesized copy, it stopped with "Networks have different number of primary inputs".

## 11. Open questions for the owner

1. **The claim for a register with no reset.** Does the language get a register with no reset value? If not, is the weaker claim of section 4.3 acceptable: a restricted start, and no second reset?
2. **The reference text.** Is the reference the output of Chipyard as it is, with removed ports (section 6.2)? Or is it the same FIRRTL through `firtool --disable-opt`, with full interfaces and three times the text?
3. **The options that the engine needs.** Can the reference use `disallowPackedArrays` (`ENABLE_YOSYS_FLOW`) and `--disable-all-randomization`? Both must change only the text, not the circuit.
4. **A visible `x`.** Is zero the reading for a module where an `x` of the reference reaches an output (section 4.4)?
5. **The `SAME` modules.** Can the first configuration pass with shared reference text for the asynchronous reset modules, JTAG, and the clock gate?
6. **The reference in the repository.** `just ci` needs the reference text of the pilot modules. Does issue #673 permit a copy? The other way is a generation in CI: 2 minutes, 950 MB, and network access.
7. **The composition rule.** Is an argument on paper sufficient for the first configuration? Or does the milestone need a Lean proof of section 6.1?
8. **The scope of the claim.** The result is for one configuration. It says nothing about the generators with other parameters. Is this the claim that issue #678 means?
9. **Memory macros.** Is equal contents at the start acceptable, with the macro model outside the claim until section 6.3 has a measurement?
