# Appendix B: Error codes

This appendix lists each error code that a design can get. A row gives the rule of the code in one line, one example of the book, and each chapter that shows the code. [The front-end spec](../design/2026-10-09-frontend.md), section 6.1, is the normative list of the `S` codes. [The contracts spec](../design/2026-12-19-contracts.md), section 8.6, is the normative list of the `C` codes. A check of the repository fails when a spec has a code that this appendix does not list.

[Chapter 13](13-trust.md#how-to-read-an-error-line) shows how to read an error line and which error comes first.

## The codes of the source

A command gives one of these codes when the source or its dependency map breaks a rule. The number 009 has no code.

| Code | Rule | Example | Chapter |
| -- | -- | -- | -- |
| `S001` | The text matches the grammar, stays in the syntax depth, and has no number literal of 2^65536 or more | [`width_minus.si`](../../tests/source/book/ch02/width_minus.si) | [2](02-hardware-basics.md), [13](13-trust.md#the-budgets) |
| `S002` | A name is unique in its scope. A module name and a `pub` name are unique in a package | [`pass_order.si`](../../tests/source/book/ch13/pass_order.si) | [10](10-packages.md#errors-in-the-files-of-a-package), [13](13-trust.md#which-error-comes-first) |
| `S003` | Each name resolves to a declaration of the kind that its place needs | [`unknown.si`](../../tests/source/book/ch13/unknown.si) | [10](10-packages.md), [12](12-contracts.md#a-path-without-its-package), [13](13-trust.md#six-more-codes) |
| `S004` | The syntax is a form that the compiler has | [`no_generic_enum.si`](../../tests/source/book/ch13/no_generic_enum.si) | [12](12-contracts.md#limits), [13](13-trust.md#six-more-codes) |
| `S005` | A static position does not name a port, a register, a wire, a memory, or an instance | [`stage_port.si`](../../tests/source/book/ch03/stage_port.si) | [3](03-comptime.md), [4](04-hierarchy.md), [5](05-aggregates.md), [6](06-memories.md), [8](08-generators.md), [9](09-keys.md) |
| `S006` | Placement: a module body has no `return`, and a `comptime fn` declares no hardware and has no `:=` | [`placement.si`](../../tests/source/book/ch13/placement.si) | [13](13-trust.md#six-more-codes) |
| `S007` | A call, an instance, a type, and a constructor have the number of arguments of their declaration. A record literal gives each field one value | [`arity.si`](../../tests/source/book/ch13/arity.si) | [5](05-aggregates.md#record-literals), [13](13-trust.md#six-more-codes) |
| `S008` | An argument for a `mut` parameter is a place that can change, and no other change of it is in progress | [`mut_window.si`](../../tests/source/book/ch05/mut_window.si) | [5](05-aggregates.md#mut-parameters) |
| `S010` | Type rule: operands, conditions, arguments, and bindings have the required types | [`mixed_widths.si`](../../tests/source/book/ch02/mixed_widths.si) | [2](02-hardware-basics.md), [3](03-comptime.md), [4](04-hierarchy.md), [5](05-aggregates.md), [6](06-memories.md), [7](07-enums.md), [8](08-generators.md), [9](09-keys.md), [10](10-packages.md#a-message-names-an-item-as-you-write-it) |
| `S011` | Stage rule: a static position gets a static value, and a `comptime fn` makes no hardware | [`stage.si`](../../tests/source/book/ch03/stage.si) | [2](02-hardware-basics.md), [3](03-comptime.md#the-stage-rule), [5](05-aggregates.md), [7](07-enums.md#a-match-on-a-number), [8](08-generators.md) |
| `S012` | Fit rule: a value fits its type, a `Nat` is not negative, and a width or a depth is in its range | [`literal_fit.si`](../../tests/source/book/ch02/literal_fit.si) | [2](02-hardware-basics.md), [3](03-comptime.md) |
| `S013` | Static fault: no division by zero, no negative shift count, no index out of range, no `pop` of an empty list. A bit range is in order and inside the width | [`divide.si`](../../tests/source/book/ch13/divide.si) | [2](02-hardware-basics.md#bit-ranges-and-concatenation), [9](09-keys.md#a-family-is-not-an-array), [13](13-trust.md#six-more-codes) |
| `S014` | A `static_assert` condition is true, and no `error` call executes | [`static_assert.si`](../../tests/source/book/ch03/static_assert.si) | [3](03-comptime.md), [5](05-aggregates.md), [13](13-trust.md#the-records-before-an-error) |
| `S015` | Elaboration stays in its fuel and its nesting depth, and a static value stays in the size limit | [`bits_depth.si`](../../tests/source/book/ch04/bits_depth.si) | [4](04-hierarchy.md), [13](13-trust.md#the-budgets) |
| `S016` | Effect rule: an arm of a hardware `if` or `match` and a structural context, such as a width, have no graph effect | [`read_in_arm.si`](../../tests/source/book/ch06/read_in_arm.si) | [6](06-memories.md), [8](08-generators.md) |
| `S017` | Resource rule: a `:=` target is a wire, a register, an own output, a child input, or a part of one | [`child_output.si`](../../tests/source/book/ch04/child_output.si) | [4](04-hierarchy.md), [5](05-aggregates.md), [6](06-memories.md), [8](08-generators.md) |
| `S018` | Binding rule: each leaf of each wire, register, output, and child input has exactly one binding | [`counter_unbound.si`](../../tests/source/book/ch01/counter_unbound.si) | [1](01-getting-started.md#a-first-error), [2](02-hardware-basics.md), [4](04-hierarchy.md), [5](05-aggregates.md#a-part-of-a-record-register), [6](06-memories.md), [8](08-generators.md) |
| `S019` | Identity rule: an instantiation does not depend on itself, and two identities do not share a name | [`chain_self.si`](../../tests/source/book/ch04/chain_self.si) | [4](04-hierarchy.md), [8](08-generators.md) |
| `S020` | The design has no combinational cycle | [`wire_loop.si`](../../tests/source/book/ch02/wire_loop.si) | [2](02-hardware-basics.md#no-combinational-cycle) |
| `S021` | A `match` covers each value, each arm matches a value that no earlier arm matches, and each variant has its own tag | [`handshake_open.si`](../../tests/source/book/ch07/handshake_open.si) | [7](07-enums.md#the-coverage-rule) |
| `S022` | Name rule: a computed port name or field name is an identifier that is not a keyword, and a field name is unique | [`keyed_name.si`](../../tests/source/book/ch09/keyed_name.si) | [9](09-keys.md) |
| `S023` | Map rule: the map has its form, each digest fits its file or its directory, and an extern entry fits its declaration | [`stale.si`](../../tests/source/book/ch10/stale.si) | [10](10-packages.md#a-changed-member) |
| `S024` | Domain rule: a declaration of a module with two or more domains has a domain, and no node mixes two | [`crossing.si`](../../tests/source/book/ch11/crossing.si) | [11](11-clock-domains.md#the-tag-check) |

## The codes of the checker

Only the commands `certify` and `schema --lean` give these codes. [Chapter 12](12-contracts.md#when-the-checker-says-no) gives the full table. A code without an example of its own has its row in that table.

| Code | Rule | Example | Chapter |
| -- | -- | -- | -- |
| `C001` | The top of `certify` has an attachment | [`no_contract.si`](../../tests/source/book/ch12/no_contract.si) | [12](12-contracts.md#a-top-without-an-attachment) |
| `C002` | The design of the top reaches no `extern module` | In the table of the codes | [12](12-contracts.md#the-eight-codes) |
| `C003` | Each Lean file of the map builds and passes the second check of the kernel | [`changed.si`](../../tests/source/book/ch12/changed.si) | [12](12-contracts.md#a-design-that-changed) |
| `C004` | The actual module has the values of the validated design | In the table of the codes | [12](12-contracts.md#the-eight-codes) |
| `C005` | The contract is a `Spec` of the schema of the top | [`flagged.si`](../../tests/source/book/ch12/flagged.si) | [12](12-contracts.md#a-contract-with-another-schema) |
| `C006` | The proof is a `Cycle` of the contract and the actual machine | [`counter_wide.si`](../../tests/source/book/ch12/counter_wide.si) | [12](12-contracts.md#a-proof-for-another-width) |
| `C007` | The contract module imports no actual module, no proof, and no core semantics | In the table of the codes | [12](12-contracts.md#the-eight-codes) |
| `C008` | The proof uses only the axioms of the evidence policy | [`unfinished.si`](../../tests/source/book/ch12/unfinished.si) | [12](12-contracts.md#a-proof-that-is-not-done) |
