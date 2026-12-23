# Getting started

This chapter builds the compiler, then takes one counter through the three commands that you use most. `elab` shows the circuit, `run` simulates it, and `build` writes SystemVerilog.

## The setup

The repository pins each tool with Nix. Install [Nix](https://nixos.org/download/) first. Then get the source and open the development shell:

```sh
git clone https://github.com/zarubaf/silicon.git
cd silicon
nix develop
```

The first start of the shell downloads the tools, so it takes some minutes. With direnv, `direnv allow` loads the same shell when you enter the directory.

Two programs make the compiler. `silicon` is the Rust compiler. `silicon-check` is the Lean checker, which holds the normative meaning of the language. Build both in the development shell:

```sh
cargo build -p driver
lake -d lean build silicon-check
```

Put `silicon` on the search path of the shell:

```sh
export PATH="$PWD/target/debug:$PATH"
```

The development shell already tells `silicon` where `silicon-check` is. It sets the variable `SILICON_CHECK`. Run each command of this book from the root of the repository.

## A first counter

The file [`tests/source/book/ch01/counter.si`](../../tests/source/book/ch01/counter.si) holds this module:

```si ch01/counter.si#counter
module Counter() {
    input enable: Bool;
    output value: UInt[4];
    reg count: UInt[4] = 0;
    count := if (enable) { count +% 1 } else { count };
    value := count;
}
```

Read it line by line:

- `module Counter()` starts a module. The parentheses hold the parameters, and this module has none.
- `input enable: Bool;` declares an input port. `Bool` is the type of a condition.
- `output value: UInt[4];` declares an output port. `UInt[4]` is an unsigned integer of 4 bits.
- `reg count: UInt[4] = 0;` declares a register of 4 bits. The value after `=` is its reset value.
- `count := ...;` gives the register its next value. The operator `:=` connects a value to a register, a wire, or an output.
- `if (enable) { count +% 1 } else { count }` is a multiplexer. The operator `+%` is the addition that wraps: the count goes from 15 to 0.
- `value := count;` connects the register to the output.

The module names no clock and no reset. A module has one clock domain if the source gives no other instruction. The compiler adds the clock input and the reset input of that domain. The reset is synchronous and active high. Chapter 11 shows a module with more than one clock domain.

The order of the statements has no effect on the circuit. Each statement describes one part, and the parts exist at the same time. A name must only have its declaration before its first use.

## `elab`: see the circuit

The command `elab` elaborates a design and prints its core IR. The core IR is the small language of the compiler that has a formal meaning. `--top` gives the top selection: the top module and its arguments.

```sh
silicon elab tests/source/book/ch01/counter.si --top 'Counter()'
```

```text
(design Counter
  (module Counter
    (input clock$0clk clock)
    (input clock$0rst (bits 1))
    (input enable (bits 1))
    (output value (bits 4))
    (reg count (bits 4) clock$0clk (reset sync clock$0rst (const 4 0)))
    (next count (mux enable (add count (const 4 1)) count))
    (assign value count)))
```

The output shows what the source left out. The domain `clock` gives the two inputs `clock$0clk` and `clock$0rst`. The register names its clock, its reset, and its reset value. The hardware `if` is a `mux`.

You do not write core IR. Read it when you want to know what a construct means. It is also the text that the Lean checker compares.

## `run`: simulate the circuit

The command `run` reads one line for each clock cycle and prints the outputs of that cycle. A line is a source vector. It lists the reset of the domain first, then each input in the order of the names.

```sh
silicon run tests/source/book/ch01/counter.si --top 'Counter()' <<'EOF'
in=(clock$0rst true enable false)
in=(clock$0rst false enable true)
in=(clock$0rst false enable true)
in=(clock$0rst false enable false)
in=(clock$0rst false enable true)
EOF
```

```text
out=(value 0)
out=(value 0)
out=(value 1)
out=(value 2)
out=(value 2)
```

An output line shows the outputs before the clock edge of its cycle. The second cycle has `enable` true, and its line still shows 0. The register takes the value 1 at the edge, so the third line shows 1. The fourth cycle has `enable` false, so the fifth line shows 2 again.

The first cycle applies the reset. `run` starts each register at zero, but that start is only a convention of the tool. A real register has no known value before its first reset. Apply the reset first in each test.

## `build`: write SystemVerilog

The command `build` writes the artifacts of a design. It makes the SystemVerilog with CIRCT, the open-source compiler framework for hardware that also holds the tool `firtool`. `--out` gives the path of the artifacts without an extension. The command makes the directory `out/` if it does not exist.

```sh
silicon build tests/source/book/ch01/counter.si --top 'Counter()' --out out/counter
```

```text
validated
```

The command writes three files:

| File                | Content                                               |
| ------------------- | ----------------------------------------------------- |
| `out/counter.sil`   | The core IR, the same text that `elab` prints         |
| `out/counter.names` | The name map: the emitted name of each instantiation  |
| `out/counter.sv`    | The SystemVerilog, which CIRCT makes from the core IR |

A design with a memory gets one more file, `out/counter.models.sv`. [Chapter 6](06-memories.md#what-the-compiler-builds) shows it.

The word `validated` is the important part. The Rust compiler made the core IR. Then `silicon-check` elaborated the same source with the Lean definition of the language and compared the two results. A defect of the Rust front end thus cannot change the meaning of your design without an error. The flag `--no-validate` skips this step, and the command then prints `not validated`.

`out/counter.sv` holds this module:

```systemverilog
// Generated by CIRCT refs/tags/firtool-1.160.0
module Counter(
  input        clock$0clk,
               clock$0rst,
               enable,
  output [3:0] value
);

  reg [3:0] reg$$count;
  always_ff @(posedge clock$0clk) begin
    if (clock$0rst)
      reg$$count <= 4'h0;
    else
      reg$$count <= enable ? reg$$count + 4'h1 : reg$$count;
  end // always_ff @(posedge)
  assign value = reg$$count;
endmodule
```

Each port keeps its name of the core IR. The register `count` has the name `reg$$count`, because the backend puts `reg$$` before the name of each register. The character `$` is legal in a SystemVerilog name, and no Silicon name holds it. A generated name thus cannot collide with a name of the source.

## A first error

The file [`tests/source/book/ch01/counter_unbound.si`](../../tests/source/book/ch01/counter_unbound.si) is the counter without the last statement:

```si ch01/counter_unbound.si
// Chapter 1: the first error of the book. The output `value` has no binding.
// TOP Counter()
module Counter() {
    input enable: Bool;
    // expected-error S018 @+2
    // expected-message: `value` has no binding; bind it with `value := ...;`, or remove its declaration
    output value: UInt[4];
    reg count: UInt[4] = 0;
    count := if (enable) { count +% 1 } else { count };
}
```

```sh
silicon elab tests/source/book/ch01/counter_unbound.si --top 'Counter()'
```

```text
error[S018]: 7:5: `value` has no binding; bind it with `value := ...;`, or remove its declaration
```

Each error has this form: a code, a line, a column, and a message. `S018` is the code of the binding rule. Each output, wire, and register needs exactly one `:=`. SystemVerilog leaves such an output without a driver, and the defect shows later in simulation. Silicon stops here. Each command stops at the first error, and `build` then writes no file.

The exit code of a command tells a script what happened:

| Exit code | Meaning                                                   |
| --------- | --------------------------------------------------------- |
| 0         | Success                                                   |
| 1         | An error of the design, with a line `error[...]`          |
| 2         | A usage error, for example a missing file or a wrong flag |
| 3         | A defect of the compiler                                  |

## The examples are tests

Each example file of this book has comment lines that a test reads. These comment lines are directives. The file of the first error above shows three of them:

- `TOP` gives the top selection.
- `expected-error` gives the code of the first error and the distance to its line. `@+2` is two lines below the directive.
- `expected-message` gives the exact message.

The file of the counter has the fourth directive. `STEP` gives one cycle: the input line and the output line that `run` must print. These are the `STEP` lines of [`counter.si`](../../tests/source/book/ch01/counter.si), the same vectors as in the section on `run`:

```si ch01/counter.si#steps
// STEP in=(clock$0rst true enable false) out=(value 0)
// STEP in=(clock$0rst false enable true) out=(value 0)
// STEP in=(clock$0rst false enable true) out=(value 1)
// STEP in=(clock$0rst false enable false) out=(value 2)
// STEP in=(clock$0rst false enable true) out=(value 2)
```

A file has `STEP` lines or one expected error. This command runs each example of the book with the Rust front end and with the Lean front end:

```sh
cargo nextest run -p driver --test suites source::book
```

Change an example and run the command again. It is the fastest way to try the language.
