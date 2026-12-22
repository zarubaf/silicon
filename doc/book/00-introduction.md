# Introduction

## What Silicon is

Silicon is a hardware description language for synchronous digital logic. A Silicon design is a set of modules with registers, memories, and combinational logic. The compiler writes SystemVerilog, so a Silicon design goes through the usual synthesis and simulation tools.

Three decisions make Silicon different from SystemVerilog:

- **The source describes a circuit, not a simulation.** A module has no process and no sensitivity list. Each statement adds a part to the circuit: a port, a register, a wire, or a connection.
- **Each value has two states.** A bit is 0 or 1. The language has no `X` and no `Z`. An operator is thus a total function, and two tools cannot disagree about an unknown value.
- **The language has a formal meaning.** A Lean 4 program defines what each design does. The compiler is a Rust program. For each build, the Lean program elaborates the same source and compares its core IR with the core IR of the compiler. The step from the core IR to SystemVerilog has its own checks on a corpus of designs, not on each build. [The trust boundary](../trust.md) gives the status of each part.

The third decision does not change how you write a module. You do not write Lean in this book before the chapter on contracts. You only see the effect: the command `build` prints `validated`.

Silicon is strict where SystemVerilog is permissive. These rules surprise a new user most:

- An operator does not change a width. The operands of `+%` have one type, and the result has that type.
- A `Bool` is not a 1-bit integer. A condition is a `Bool`.
- Each wire, register, and output has exactly one connection. No statement overrides an earlier statement.
- A register declares its reset value. The clock and the reset are not in the source of a module with one clock.

Each rule removes a class of defects that a lint tool finds in SystemVerilog. Chapter 2 shows each rule with the error that you get when you break it.

A Silicon program also runs before the hardware exists. Parameters, loops, and functions run in the compiler and build the circuit. This step is elaboration, and the keyword `comptime` marks the code that only elaboration runs. Chapter 3 starts this topic.

## The reader

You know digital design: registers, combinational logic, clocks, and resets. You wrote modules in one hardware description language, for example SystemVerilog, VHDL, or Chisel. The book compares Silicon with SystemVerilog where the comparison helps.

You do not need Lean. The chapters before contracts use no Lean. You do not need Rust either. You only use the Rust tools to build the compiler.

## How to read the book

Read the chapters in order. Each chapter uses the constructs of the chapters before it. Appendix A gives a table for a reader who comes from SystemVerilog and looks for one construct.

Run the examples. Each example is a file in [`tests/source/book/`](../../tests/source/book), in the directory of its chapter. The text names the file of each example. [Chapter 1](01-getting-started.md) shows the commands.

An example of an error shows the full file with two comment lines above the faulty line. The first line starts with `expected-error`. It gives the error code and the distance to the faulty line in lines. The second line starts with `expected-message` and gives the message. These lines are directives of the test of the example. A test thus fails if a front end reports another code or another message. [Chapter 1](01-getting-started.md#a-first-error) shows the first such file.

The book teaches the language that the compiler accepts today. The compiler grows in slices, and the v0.1 language proposal describes more than the compiler has. A note tells you where the compiler departs from the proposal.

Some words have a fixed meaning in the project. [`CONTEXT.md`](../../CONTEXT.md) is the glossary. The book uses its terms, for example elaboration, instantiation, and top selection.
