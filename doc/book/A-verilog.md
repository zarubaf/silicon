# Appendix A: For SystemVerilog users

This appendix is a map for a reader who knows SystemVerilog and looks for one construct. Each row gives a SystemVerilog form, the Silicon form that does the same work, and the chapter that teaches it. Each Silicon form is a line, or a part of a line, of a tested example of the book.

The two languages do not match form for form. The column "What changes" gives the difference that matters most. Read the chapter before you rely on a row.

## Modules, ports, and types

| SystemVerilog | Silicon | What changes | Chapter |
| -- | -- | -- | -- |
| `module counter (...); ... endmodule` | `module Counter() {` | The parentheses hold the parameters. The ports are statements of the body | [1](01-getting-started.md#a-first-counter) |
| `input logic enable` | `input enable: Bool;` | A condition has the type `Bool`, not a 1-bit vector | [1](01-getting-started.md#a-first-counter) |
| `output logic [3:0] value` | `output value: UInt[4];` | The type gives the width and the sign | [1](01-getting-started.md#a-first-counter) |
| `input logic signed [7:0] delta` | `input delta: SInt[8];` | The sign is a part of the type. No operator mixes `UInt` and `SInt` | [2](02-hardware-basics.md#three-types) |
| A 1-bit vector as a condition, `sel ? a : b` | `y := if (sel == 1) { a } else { b };` | A `UInt[1]` is not a `Bool`. A comparison makes the `Bool` | [2](02-hardware-basics.md#three-types) |
| `input clk, rst` | No statement | A module has one clock domain if the source gives no other instruction. The compiler adds the clock and the reset | [1](01-getting-started.md#a-first-counter) |

A name can be a SystemVerilog keyword, for example `edge` or `byte`. The SystemVerilog output keeps such a name of a module, a port, or an instance as an escaped identifier. For example, the port `byte` of the sender of chapter 7 is `\byte ` in the output. An escaped identifier is the same name as the simple one, so a tool connects the port as `byte`. In SystemVerilog code of your own, write `.\byte (value)` with a space after the name. Verilator 5.052 does not read each such name. It rejects a port `this` or `super`. It also rejects a port of its top module with the name of a C++ keyword, for example `int`. [The trust model](../trust.md#a-name-that-is-a-systemverilog-keyword) gives the words.

## Logic and state

| SystemVerilog | Silicon | What changes | Chapter |
| -- | -- | -- | -- |
| `assign value = count;` | `value := count;` | Each output, wire, and register has exactly one `:=` | [1](01-getting-started.md#a-first-counter) |
| `logic signed [10:0] wide;` with one `assign` | `wire wide: SInt[11];` | A wire has a declaration and one `:=` | [2](02-hardware-basics.md#wires) |
| `always_ff @(posedge clk)` with a reset branch | `reg count: UInt[4] = 0;` | The declaration gives the reset value. The reset is synchronous and active high | [1](01-getting-started.md#a-first-counter) |
| `count <= enable ? count + 1 : count;` | `count := if (enable) { count +% 1 } else { count };` | One `:=` gives the next value. No process and no blocking assignment exist | [1](01-getting-started.md#a-first-counter) |
| `enable ? a : b` | `if (enable) { count +% 1 } else { count }` | The `if` is an expression with two arms of one type | [2](02-hardware-basics.md#the-hardware-if) |
| `a - b`, `a * b` | `difference := a -% b;` | Both operands have one type, and the result has that type and wraps | [2](02-hardware-basics.md#operators) |
| A size cast such as `12'(sample)` | `resize(UInt[12], sample)` | An operator and a `:=` do not change a width. `resize` does | [2](02-hardware-basics.md#one-type-for-both-operands) |
| `$unsigned(s)` | `pattern := reinterpret(UInt[8], s);` | `resize` keeps the sign, and `reinterpret` changes it | [2](02-hardware-basics.md#one-type-for-both-operands) |
| A sized literal such as `32'd3` | `3.u(32)` | A literal has no width. `v.u(W)` and `v.s(W)` give one where no use gives the type | [2](02-hardware-basics.md#a-literal-with-a-width) |
| `32'hFFFF_F000` | `page := address & 0xFFFF_F000;` | The operand gives the literal its type. `_` groups the digits | [2](02-hardware-basics.md#a-literal-with-a-width) |
| A part select `word[15:12]` and a bit select `word[15]` | `opcode := word[15:12];` | A bit index gives a `Bool`. Only a `UInt` takes the forms | [2](02-hardware-basics.md#bit-ranges-and-concatenation) |
| A concatenation `{a, b}` | `swapped := word[7:0] ## word[15:8];` | The first operand gives the high bits. A literal operand needs a width | [2](02-hardware-basics.md#bit-ranges-and-concatenation) |

## Parameters and generation

| SystemVerilog | Silicon | What changes | Chapter |
| -- | -- | -- | -- |
| `module divider #(parameter int N) (...)` | `module Divider(comptime N: Nat) {` | A parameter is a `comptime` parameter with a type | [3](03-comptime.md#parameters) |
| `localparam int PERIOD = CLOCK_HZ / TICK_HZ;` | `const PERIOD: Nat = CLOCK_HZ / TICK_HZ;` | A static integer has no width and does not wrap | [3](03-comptime.md#constants) |
| A constant function | `comptime fn bits_for(n: Nat) -> Nat {` | The function runs only in the compiler | [3](03-comptime.md) |
| A `function automatic` with synthesizable logic | `fn max(comptime W: Nat, a: UInt[W], b: UInt[W]) -> UInt[W] {` | A call builds the hardware of the function in the module of the call. [A module or a function](04-hierarchy.md#a-module-or-a-function) compares it with an instance | [3](03-comptime.md) |
| `if (REGISTERED) begin ... end` in a generate region | `comptime if (Registered) {` | Only the selected branch elaborates | [3](03-comptime.md) |
| `for (genvar i = 0; i < W; i++)` in a generate region | `comptime for i in 0..W {` | The loop is a statement of the body. A `let mut` local carries a value from pass to pass | [3](03-comptime.md) |
| `$error("...")` as an elaboration task | `static_assert(Period >= 1, "the period is at least one cycle");` | The error has the code `S014` and stops elaboration | [3](03-comptime.md) |
| `$info("...")` as an elaboration task | `diagnostic("depth", DEPTH);` | The call makes a record with a value. The command `observe` prints the records | [13](13-trust.md#diagnostic-and-observe) |
| `parameter type T` | `module Hold(comptime T: Type) {` | A type is a static value, so a usual parameter takes it | [5](05-aggregates.md#types-are-values) |

## Hierarchy

| SystemVerilog | Silicon | What changes | Chapter |
| -- | -- | -- | -- |
| `divider #(.N(3)) first (...);` | `instance first = Divider(3);` | The arguments stand in parentheses after the module name. The compiler connects the clock and the reset. [A module or a function](04-hierarchy.md#a-module-or-a-function) compares it with a call | [4](04-hierarchy.md#an-instance) |
| `.enable(enable)` in a port list | `first.enable := enable;` | An input of a child is a `:=` target of the parent. An input without a binding is the error `S018` | [4](04-hierarchy.md#an-instance) |
| `.tick(fast)` in a port list | `fast := first.tick;` | An output of a child is a value of the parent | [4](04-hierarchy.md#an-instance) |

## Aggregates, memories, and enums

| SystemVerilog | Silicon | What changes | Chapter |
| -- | -- | -- | -- |
| `typedef struct packed { ... } pixel_t;` | `struct Pixel {` | The declaration lists each field with its type. The name of the struct is its constructor | [5](05-aggregates.md#structs) |
| An assignment pattern `'{red: a.red, green: b.green, blue: b.blue}` | `mix := Pixel { red: a.red, green: b.green, blue: b.blue };` | A record literal names the struct and each field. A missing field is an error | [5](05-aggregates.md#structs) |
| A copy with one changed field | `Slope { value: r.value +% r.step, ..r }` | `..r` takes the other fields from `r` | [5](05-aggregates.md#record-literals) |
| `always_ff` that assigns some fields of a struct register | `r.count := if (hit) { r.count +% 1 } else { r.count };` | Each field has exactly one binding. A field without a binding does not hold | [5](05-aggregates.md#a-part-of-a-record-register) |
| `input logic [7:0] taps [4]` | `input taps: [UInt[8]; 4];` | An index of an array is static. A selection by a signal is a helper that you write. [An array port or a port family](09-keys.md#an-array-port-or-a-port-family) compares it with a port family | [5](05-aggregates.md#arrays) |
| `logic [7:0] store [16];` with a write in `always_ff` | `mem store: [UInt[8]; 16];` | A memory is its own kind of part, not an array of registers | [6](06-memories.md#a-memory) |
| A registered read of that array | `let response = read_port(store, read_address, read_enable);` | The read takes one cycle. The response has the fields `data` and `valid` | [6](06-memories.md#a-memory) |
| A write of that array | `write_port(store, write_address, write_data, write_enable);` | Each memory has exactly one read port and one write port | [6](06-memories.md#a-memory) |
| `typedef enum logic [1:0] { ... } command_t;` | `enum Command: UInt[2] {` | Each variant has an explicit tag value. An enum has no `==` | [7](07-enums.md#an-enum) |
| A tagged union | `Load(SInt[8]) = 1,` | A variant can have a payload | [7](07-enums.md#a-variant-with-a-payload) |
| `unique case (command)` | `sum := match (command) {` | The `match` is an expression. The compiler checks at elaboration that the arms cover each value | [7](07-enums.md#the-coverage-rule) |

## Packages, black boxes, and clock domains

| SystemVerilog | Silicon | What changes | Chapter |
| -- | -- | -- | -- |
| Ports with a number in the name, `word_0` and `word_1` | `input word[k]: UInt[8];` | A port family is a set of separate ports with keys. It is not one array: the row of `input logic [7:0] taps [4]` above gives the array port. [An array port or a port family](09-keys.md#an-array-port-or-a-port-family) tells you when to use each form | [9](09-keys.md#a-family-is-not-an-array) |
| `import counters::*;` | `import counters as c;` | The dependency map lists each package. A path such as `c::Divider(4)` names an item with `pub` | [10](10-packages.md#import-and-paths) |
| A file list of a library, with one global namespace for all modules | A package directory `timer/` with the files `time.si` and `seconds.si` | Each file is a namespace. Another file of the package writes `time::Time`, and a user of the package writes `t::Time` | [10](10-packages.md#a-package-with-more-than-one-file) |
| A module without a body for a macro | `extern module Sram() = "vendor::sram_16x8" {` | The dependency map gives the external name and the clock port. `run` does not simulate a design with one | [10](10-packages.md#an-extern-module) |
| A second clock, `always_ff @(posedge clk_slow)` | `reg b: UInt[4] in slow = 0;` | The module names its domains with `domains(fast, slow)`. Each port and each register names its domain | [11](11-clock-domains.md#two-domains) |
| A clock connection of an instance, `.clk(clk_fast)` | `instance a = Counter() with { clock = fast };` | A domain map gives each domain of the child a domain of the parent | [11](11-clock-domains.md) |
| A synchronizer between two clocks | `instance bridge = Sync() with { sender = fast, receiver = slow };` | A value crosses to another domain only at an input of an extern that the map names as a crossing | [11](11-clock-domains.md#a-crossing-at-an-extern) |

## Verification

| SystemVerilog | Silicon | What changes | Chapter |
| -- | -- | -- | -- |
| A testbench that drives vectors | `// STEP in=(clock$0rst false enable true) out=(value 1)` | The command `run` reads one input line for each cycle and prints the outputs before the clock edge | [1](01-getting-started.md) |
| A property that a formal tool proves, such as `assert property` | `conforms spec::Count(W) using spec::CountProof(W) {` | A contract is a whole second machine in Lean, with a proof that the Lean kernel checks. It is not a list of properties | [12](12-contracts.md) |

## Forms without a partner

Some SystemVerilog forms have no Silicon form, by decision:

- **`X` and `Z`.** Each bit of Silicon is 0 or 1. The language has no tri-state value and no unknown value.
- **Processes.** Silicon has no `always` block, no sensitivity list, and no difference between a blocking and a nonblocking assignment. Each statement adds a part to the circuit, and the order of the statements has no effect on the circuit.
- **`initial` blocks and delays.** A Silicon source describes a circuit, not a simulation.
- **A later assignment that overrides.** In an `always_comb` block, a later assignment to a variable overrides an earlier one. Silicon has exactly one `:=` for each target. A default with an override is thus one `if` expression.
- **Implicit width changes.** An assignment does not cut or extend a value. A static integer converts to the type of its place only if it fits.
