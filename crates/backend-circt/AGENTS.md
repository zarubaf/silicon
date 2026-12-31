# Backend CIRCT

## Purpose

The `backend-circt` crate lowers a checked core IR design to MLIR text in the CIRCT dialects `hw`, `comb`, and `seq`. It also makes one memory model for each memory configuration, and it exports Verilog through CIRCT. Section 7.3 of the core IR design gives the rules. A Lean reference lowering emits MLIR for the same designs, and LEC compares the two. Thus the names, the port order, and the memory interfaces must follow the spec exactly.

## Owns

This crate owns the MLIR text of a design and the memory models. It also owns the names and the port lists of the memory modules. It writes text only. It does not link the MLIR C API. It runs `firtool` as a process for the Verilog.

## Invariants

- Each lowered design parses with `circt-opt`. Check: `cargo nextest run -p backend-circt`.
- A module keeps the port order of its source. The clock port has the type `!seq.clock`. Check: `cargo nextest run -p backend-circt`.
- A register has the MLIR name `reg$$<name>`. Check: `cargo nextest run -p backend-circt`.
- The lowering drops a register that no output, instance input, or memory write port reads, also through other registers. A register or a binding with a `read` form stays. Check: `cargo nextest run -p backend-circt`.
- A memory is an instance of `mem$$<D>x<W>_r<R>w<P>`, with the ports of spec section 7.3. The read ports follow the order of the `read` forms in the canonical text. Check: `cargo nextest run -p backend-circt`.
- Each name that this crate makes contains `$$`, so it never equals a core name (spec section 3.4). Silicon reserves no user name. Check: `cargo nextest run -p backend-circt`.
- The guards for an access out of range stay in the parent module. Check: `cargo nextest run -p backend-circt`.
- A memory model is one `seq.compreg` with the name `reg$$mem` and one word for each address. A read is combinational, and a higher write port wins. The model has no guard. Check: `cargo nextest run -p backend-circt`.
- The Verilog of a design keeps each core name of a module, an extern, a port, an instance, and a memory. A SystemVerilog keyword is an escaped identifier (spec section 7.3). The placeholder `kw$$<n>` is such a name only in the input of `firtool`. The Verilog holds it only inside the name of a wire that `firtool` makes, and `lower` does not make it. Check: `cargo nextest run -p backend-circt`.
- Verilator reads each reserved word as a name of the Verilog, except the names of the tables of `src/names/verilator.rs` (#705). The word list follows the `firtool` version of `FIRTOOL_VERSION`. Check: `cargo nextest run -p backend-circt`.
- No process of the Verilog declares a variable, so the Verilog reader of Yosys accepts the text (#697). Check: `cargo nextest run -p backend-circt` and `cargo xtask svsim`.
- `verilog_names` gives the Verilog name map of section 7.3: each module, port, register, memory, and instance of the Verilog, with its core name. Each Verilog name comes from `names::verilog` or `names::register`. Check: `cargo nextest run -p backend-circt` and `cargo xtask svnames`.
- The Verilog has no random initialization. A missing CIRCT tool is an error that names the tool. Check: `cargo nextest run -p backend-circt`.
- A shift amount of the width or more gives 0, or the sign fill for `shrs`. CIRCT 1.160 gives `comb` shifts this meaning, so the lowering adds no guard. Check: `cargo nextest run -p backend-circt`.
- The code has no `unwrap`, no `expect`, and no panic on user input. The input is a checked design, and its invariants are preconditions. Check: `just clippy`.

## Dependencies

This crate depends on `core-ir`. In the pipeline, it comes after `core-ir` and before `driver`. The Verilog needs `firtool` on the `PATH`. The tests run `circt-opt`, `circt-verilog`, `circt-lec`, and `verilator` from the development shell, and `circt-lec` needs the Z3 library in `SILICON_Z3_LIB`.

## How to test

Run `cargo nextest run -p backend-circt` in the development shell, then `just check` from the repository root.
