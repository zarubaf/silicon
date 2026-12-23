# The Silicon book

This book teaches the Silicon hardware description language. It starts with one module and ends with contracts. Each chapter adds one part of the language to the parts before it.

The book is a tutorial. It explains why a rule exists, and it shows the errors that a new user gets. The specs stay the normative text: [the front-end spec](../design/2026-10-09-frontend.md) and [the v0.1 language proposal](../reference/SILICON_SPEC.md). When the book and a spec disagree, the spec is right, and the book has a defect.

## Chapters

| No. | Chapter                                  | Content                                                                                                                                             |
| --- | ---------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------- |
| 0   | [Introduction](00-introduction.md)       | What Silicon is, the reader, how to read the book                                                                                                   |
| 1   | [Getting started](01-getting-started.md) | The setup, a first counter, the commands `elab`, `run`, and `build`                                                                                 |
| 2   | [Hardware basics](02-hardware-basics.md) | Ports, `reg`, `wire`, `:=`, `Bool`, `UInt`, `SInt`, operators, widths, `resize`, hardware `if`, implicit reads                                      |
| 3   | [Comptime](03-comptime.md)               | `const`, `let`, `comptime` parameters, `comptime if`, `comptime for`, `fn`, `comptime fn`, `static_assert`, `error`, the stages static and hardware |
| 4   | [Modules and hierarchy](04-hierarchy.md) | `instance`, static arguments, emitted names, the budgets and `cost`                                                                                 |
| 5   | [Aggregates and types](05-aggregates.md) | Tuples, arrays, `struct`, `Type` values, generic modules, `String`, `List`, receiver calls, `mut` formals, function values                          |
| 6   | [Memories](06-memories.md)               | `mem`, `read_port`, `write_port`                                                                                                                    |
| 7   | [Enums and `match`](07-enums.md)         | Tags, payloads, patterns, the coverage rule                                                                                                         |
| 8   | [Generators](08-generators.md)           | Handles, `read(h)`, handles in containers, helpers that declare hardware, ports in helpers                                                          |
| 9   | [Port families and builtins](09-keys.md) | Families, keys, `as`, `@TypeOf`, `@field`                                                                                                           |
| 10  | [Packages and externs](10-packages.md)   | `import`, `pub`, the dependency map, the package `base`, `extern module`                                                                            |
| 11  | [Clock domains](11-clock-domains.md)     | `domains`, `in d`, `reset(d)`, domain maps, the tag check, a crossing at an extern                                                                  |
| 12  | [Contracts](12-contracts.md)             | `conforms`, `using`, the binding schema, `certify`                                                                                                  |
| 13  | [Diagnostics and trust](13-trust.md)     | `diagnostic`, `observe`, the error codes, validation, what `doc/trust.md` says                                                                      |
| A   | [For SystemVerilog users](A-verilog.md)  | A table of SystemVerilog forms and their Silicon forms                                                                                              |
| B   | [Error codes](B-error-codes.md)          | Each code with one example and a link to its chapter                                                                                                |
| C   | [The package `base`](C-base.md)          | A tested example for each function of the first package of the standard library                                                                     |

## The examples

Each Silicon code block of the book is a file, or a marked region of a file, in [`tests/source/book/`](../../tests/source/book). The tests run each file with the Rust front end and with the Lean front end. A check compares each code block with its file. Thus an example in the book elaborates, and an error in the book is the error that both front ends report.

[The testing guide](../guide/testing.md#examples-of-the-book) gives the rules for a new example.
