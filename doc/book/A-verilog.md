# Appendix A: For SystemVerilog users

This appendix is a map for a reader who knows SystemVerilog and looks for one construct. Each row gives a SystemVerilog form, the Silicon form that does the same work, and the chapter that teaches it. Each Silicon form is a line, or a part of a line, of a tested example of the book.

The two languages do not match form for form. The column "What changes" gives the difference that matters most. Read the chapter before you rely on a row.

## Modules, ports, and types

| SystemVerilog                                | Silicon                                | What changes                                                                                                      | Chapter                                    |
| -------------------------------------------- | -------------------------------------- | ----------------------------------------------------------------------------------------------------------------- | ------------------------------------------ |
| `module counter (...); ... endmodule`        | `module Counter() {`                   | The parentheses hold the parameters. The ports are statements of the body                                         | [1](01-getting-started.md#a-first-counter) |
| `input logic enable`                         | `input enable: Bool;`                  | A condition has the type `Bool`, not a 1-bit vector                                                               | [1](01-getting-started.md#a-first-counter) |
| `output logic [3:0] value`                   | `output value: UInt[4];`               | The type gives the width and the sign                                                                             | [1](01-getting-started.md#a-first-counter) |
| `input logic signed [7:0] delta`             | `input delta: SInt[8];`                | The sign is a part of the type. No operator mixes `UInt` and `SInt`                                               | [2](02-hardware-basics.md#three-types)     |
| A 1-bit vector as a condition, `sel ? a : b` | `y := if (sel == 1) { a } else { b };` | A `UInt[1]` is not a `Bool`. A comparison makes the `Bool`                                                        | [2](02-hardware-basics.md#three-types)     |
| `input clk, rst`                             | No statement                           | A module has one clock domain if the source gives no other instruction. The compiler adds the clock and the reset | [1](01-getting-started.md#a-first-counter) |

## Logic and state

| SystemVerilog                                  | Silicon                                               | What changes                                                                    | Chapter                                               |
| ---------------------------------------------- | ----------------------------------------------------- | ------------------------------------------------------------------------------- | ----------------------------------------------------- |
| `assign value = count;`                        | `value := count;`                                     | Each output, wire, and register has exactly one `:=`                            | [1](01-getting-started.md#a-first-counter)            |
| `logic signed [10:0] wide;` with one `assign`  | `wire wide: SInt[11];`                                | A wire has a declaration and one `:=`                                           | [2](02-hardware-basics.md#wires)                      |
| `always_ff @(posedge clk)` with a reset branch | `reg count: UInt[4] = 0;`                             | The declaration gives the reset value. The reset is synchronous and active high | [1](01-getting-started.md#a-first-counter)            |
| `count <= enable ? count + 1 : count;`         | `count := if (enable) { count +% 1 } else { count };` | One `:=` gives the next value. No process and no blocking assignment exist      | [1](01-getting-started.md#a-first-counter)            |
| `enable ? a : b`                               | `if (enable) { count +% 1 } else { count }`           | The `if` is an expression with two arms of one type                             | [2](02-hardware-basics.md#the-hardware-if)            |
| `a - b`, `a * b`                               | `difference := a -% b;`                               | Both operands have one type, and the result has that type and wraps             | [2](02-hardware-basics.md#operators)                  |
| A size cast such as `12'(sample)`              | `resize(UInt[12], sample)`                            | An operator and a `:=` do not change a width. `resize` does                     | [2](02-hardware-basics.md#one-type-for-both-operands) |
| `$unsigned(s)`                                 | `pattern := reinterpret(UInt[8], s);`                 | `resize` keeps the sign, and `reinterpret` changes it                           | [2](02-hardware-basics.md#one-type-for-both-operands) |

## Parameters and generation

| SystemVerilog                                         | Silicon                                                           | What changes                                                                             | Chapter                                  |
| ----------------------------------------------------- | ----------------------------------------------------------------- | ---------------------------------------------------------------------------------------- | ---------------------------------------- |
| `module divider #(parameter int N) (...)`             | `module Divider(comptime N: Nat) {`                               | A parameter is a `comptime` parameter with a type                                        | [3](03-comptime.md#parameters)           |
| `localparam int PERIOD = CLOCK_HZ / TICK_HZ;`         | `const PERIOD: Nat = CLOCK_HZ / TICK_HZ;`                         | A static integer has no width and does not wrap                                          | [3](03-comptime.md#constants)            |
| A constant function                                   | `comptime fn bits_for(n: Nat) -> Nat {`                           | The function runs only in the compiler                                                   | [3](03-comptime.md)                      |
| A `function automatic` with synthesizable logic       | `fn max(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] {`    | A call builds the hardware of the function in the module of the call                     | [3](03-comptime.md)                      |
| `if (REGISTERED) begin ... end` in a generate region  | `comptime if (Registered) {`                                      | Only the selected branch elaborates                                                      | [3](03-comptime.md)                      |
| `for (genvar i = 0; i < W; i++)` in a generate region | `comptime for i in 0..W {`                                        | The loop is a statement of the body. A `let mut` local carries a value from pass to pass | [3](03-comptime.md)                      |
| `$error("...")` as an elaboration task                | `static_assert(Period >= 1, "the period is at least one cycle");` | The error has the code `S014` and stops elaboration                                      | [3](03-comptime.md)                      |
| `$info("...")` as an elaboration task                 | `diagnostic("depth", DEPTH);`                                     | The call makes a record with a value. The command `observe` prints the records           | [13](13-trust.md#diagnostic-and-observe) |
| `parameter type T`                                    | `module Hold(comptime T: Type) {`                                 | A type is a static value, so a usual parameter takes it                                  | [5](05-aggregates.md#types-are-values)   |

## Hierarchy

| SystemVerilog                    | Silicon                        | What changes                                                                                            | Chapter                          |
| -------------------------------- | ------------------------------ | ------------------------------------------------------------------------------------------------------- | -------------------------------- |
| `divider #(.N(3)) first (...);`  | `instance first = Divider(3);` | The arguments stand in parentheses after the module name. The compiler connects the clock and the reset | [4](04-hierarchy.md#an-instance) |
| `.enable(enable)` in a port list | `first.enable := enable;`      | An input of a child is a `:=` target of the parent. An input without a binding is the error `S018`      | [4](04-hierarchy.md#an-instance) |
| `.tick(fast)` in a port list     | `fast := first.tick;`          | An output of a child is a value of the parent                                                           | [4](04-hierarchy.md#an-instance) |

## Aggregates, memories, and enums

| SystemVerilog                                         | Silicon                                                       | What changes                                                                                    | Chapter                                   |
| ----------------------------------------------------- | ------------------------------------------------------------- | ----------------------------------------------------------------------------------------------- | ----------------------------------------- |
| `typedef struct packed { ... } pixel_t;`              | `struct Pixel {`                                              | The declaration lists each field with its type. The name of the struct is its constructor       | [5](05-aggregates.md#structs)             |
| An assignment pattern `'{a.red, b.green, b.blue}`     | `mix := Pixel(a.red, b.green, b.blue);`                       | The name of the struct is the constructor                                                       | [5](05-aggregates.md#structs)             |
| `input logic [7:0] taps [4]`                          | `input taps: [UInt[8]; 4];`                                   | An index of an array is static. A selection by a signal is a helper that you write              | [5](05-aggregates.md#arrays)              |
| `logic [7:0] store [16];` with a write in `always_ff` | `mem store: [UInt[8]; 16];`                                   | A memory is its own kind of part, not an array of registers                                     | [6](06-memories.md#a-memory)              |
| A registered read of that array                       | `let response = read_port(store, read_address, read_enable);` | The read takes one cycle. The response has the fields `data` and `valid`                        | [6](06-memories.md#a-memory)              |
| A write of that array                                 | `write_port(store, write_address, write_data, write_enable);` | Each memory has exactly one read port and one write port                                        | [6](06-memories.md#a-memory)              |
| `typedef enum logic [1:0] { ... } command_t;`         | `enum Command: UInt[2] {`                                     | Each variant has an explicit tag value. An enum has no `==`                                     | [7](07-enums.md#an-enum)                  |
| A tagged union                                        | `Load(SInt[8]) = 1,`                                          | A variant can have a payload                                                                    | [7](07-enums.md#a-variant-with-a-payload) |
| `unique case (command)`                               | `sum := match (command) {`                                    | The `match` is an expression. The compiler checks at elaboration that the arms cover each value | [7](07-enums.md#the-coverage-rule)        |

## Packages, black boxes, and clock domains

| SystemVerilog                                        | Silicon                                                             | What changes                                                                                             | Chapter                                           |
| ---------------------------------------------------- | ------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------- | ------------------------------------------------- |
| An unpacked array port, `input logic [7:0] word [4]` | `input word[k]: UInt[8];`                                           | A port family is a set of separate ports with keys. It is not one array                                  | [9](09-keys.md#a-family-is-not-an-array)          |
| `import counters::*;`                                | `import counters as c;`                                             | The dependency map lists each package. A path such as `c::Divider(4)` names an item with `pub`           | [10](10-packages.md#import-and-paths)             |
| A module without a body for a macro                  | `extern module Sram() = "vendor::sram_16x8" {`                      | The dependency map gives the external name and the clock port. `run` does not simulate a design with one | [10](10-packages.md#an-extern-module)             |
| A second clock, `always_ff @(posedge clk_slow)`      | `reg b: UInt[4] in slow = 0;`                                       | The module names its domains with `domains(fast, slow)`. Each port and each register names its domain    | [11](11-clock-domains.md#two-domains)             |
| A clock connection of an instance, `.clk(clk_fast)`  | `instance a = Counter() with { clock = fast };`                     | A domain map gives each domain of the child a domain of the parent                                       | [11](11-clock-domains.md)                         |
| A synchronizer between two clocks                    | `instance bridge = Sync() with { sender = fast, receiver = slow };` | A value crosses to another domain only at an input of an extern that the map names as a crossing         | [11](11-clock-domains.md#a-crossing-at-an-extern) |

## Verification

| SystemVerilog                                                   | Silicon                                                   | What changes                                                                                                           | Chapter                    |
| --------------------------------------------------------------- | --------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------- | -------------------------- |
| A testbench that drives vectors                                 | `// STEP in=(clock$0rst false enable true) out=(value 1)` | The command `run` reads one input line for each cycle and prints the outputs before the clock edge                     | [1](01-getting-started.md) |
| A property that a formal tool proves, such as `assert property` | `conforms spec::Count(W) using spec::CountProof(W) {`     | A contract is a whole second machine in Lean, with a proof that the Lean kernel checks. It is not a list of properties | [12](12-contracts.md)      |

## Forms without a partner

Some SystemVerilog forms have no Silicon form, by decision:

- **`X` and `Z`.** Each bit of Silicon is 0 or 1. The language has no tri-state value and no unknown value.
- **Processes.** Silicon has no `always` block, no sensitivity list, and no difference between a blocking and a nonblocking assignment. Each statement adds a part to the circuit, and the order of the statements has no effect on the circuit.
- **`initial` blocks and delays.** A Silicon source describes a circuit, not a simulation.
- **A later assignment that overrides.** In an `always_comb` block, a later assignment to a variable overrides an earlier one. Silicon has exactly one `:=` for each target. A default with an override is thus one `if` expression.
- **Implicit width changes.** An assignment does not cut or extend a value. A static integer converts to the type of its place only if it fits.
