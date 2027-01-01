# Testing

This guide is the single map of the tests. Each layer has one oracle. An oracle is a tool or a model that can say "wrong" mechanically. Each agent works against an oracle.

[The testing spec](../design/2026-10-10-testing.md) and [ADR 0015](../adr/0015-unified-exhaustive-testing.md) give the decisions. Each language spec keeps only what is special to its language:

- [The core IR spec](../design/2026-10-08-core-ir.md), section 9, for the `.sil` suites.
- [The front-end spec](../design/2026-10-09-frontend.md), section 11.3, for the `.si` suites.

## Status

The core suites are in `tests/core/`. The inventories of LEC and the differential tests are `tests/inventory/lec.txt` and `tests/inventory/diff.txt`. The source suites are in `tests/source/`.

- Spec coverage is issue #105.
- Code coverage is issue #106.
- Mutation testing is issue #107.
- The suites `llm` and the metamorphic tests wait for #116 and #117.

## Oracles

| Layer | Oracle | Command |
| -- | -- | -- |
| Rust crates | Unit tests and `insta` snapshot tests; `proptest` property tests | `just test` |
| `lean/` | The Lean kernel, with warnings as errors. `xtask` rejects `sorry`, new `axiom`, and `native_decide` outside the allowlist. | `just lean`, `cargo xtask check` |
| Checker and interpreter against Lean | The shared files of the suites run with `silicon` and with `silicon-check` | `just lean-check`, in `just ci` |
| Compiler against Lean | Translation validation (build step 2) | Not in `just ci` yet |
| Implementations together | The differential tests: the two corpora and random designs through the Lean interpreter, `silicon run`, and `arcilator` | `just diff`, in `just ci` |
| Emitted Verilog | LEC with `circt-lec` against the Lean reference MLIR, on the two corpora | `just lec`, in `just ci` |
| Emitted files of `build` | Verilator simulates the emitted files of each `run`, `book`, and `lib` design alone, against its `STEP` vectors. Yosys reads the files, and Verilator simulates that reading too | `just svsim`, in `just ci` |
| The Verilog name map of `build` | The map against a scan of the declarations of `PREFIX.sv`, in both directions, for each design of the suites `corpus`, `run`, `book`, and `lib` | `just svnames`, in `just ci` |
| Two modules, sequentially | SymbiYosys proves each pair of `tests/sec/` equivalent or gives a counterexample, against the inventory `tests/inventory/sec.txt` | `just sec`, in `just ci` |
| Two modules, at random | Verilator simulates the two sides of each pair of `tests/sec/` with random inputs and a random start state, against the inventory `tests/inventory/cosim.txt`. No mismatch is no proof | `just cosim`, in `just ci` |
| Actual modules | The Lean kernel checks `checkK` of each source corpus design without an extern, and `checkK_sound` gives `accepts` | `just actual`, in `just ci` |

## Suites

Each language has one tree. A suite is one directory of a tree. The directory selects the command, and the crate `testkit` runs it. The suites use no shell `RUN:` lines. They find their files on their own, so a new file needs no change to `Cargo.toml`.

| Suite | Command | Oracle | Directives |
| -- | -- | -- | -- |
| `tests/core/check/` | The Rust checker and the Lean checker | The same first code and line in both | `expected-error`, `expected-message` |
| `tests/core/run/` | The Rust interpreter and the Lean interpreter | The expected outputs in both | `STEP` |
| `tests/core/lower/` | `silicon lower` | LLVM `FileCheck` | `CHECK` lines |
| `tests/core/corpus/` | LEC and the differential tests | `circt-lec`, the interpreters, `arcilator` | None |
| `tests/source/parse/` | `parse` in Rust and in Lean | Equal AST dumps, or the same first code and line | `expected-error` |
| `tests/source/check/` | `elab` in Rust and in Lean | The same first code, line, and column in both | `TOP`, `expected-error`, `expected-message` |
| `tests/source/run/` | `run` in Rust and in Lean | The expected outputs in both | `TOP`, `STEP` |
| `tests/source/elab/` | `elab`, then `FileCheck` on both outputs | Equal outputs, then LLVM `FileCheck` on both | `TOP`, `CHECK` lines, `OBSERVE` lines |
| `tests/source/budget/` | `elab` with the budgets of the file | Success at the limit, failure one unit below | `TOP`, `FUEL`, `DEPTH`, `SYNTAX-DEPTH` |
| `tests/source/scaling/` | `elab` at five sizes, with the work counters of the crate `elab` | Work within `c * B` at the whole fuel and at fractions of it, and no growth of the work for each unit of fuel | `SCALE`, `TOP` |
| `tests/source/corpus/` | `validate`, then LEC and the differential tests | `silicon-check`, `circt-lec`, the interpreters | `TOP` |
| `tests/source/book/` | `run` or `elab` in Rust and in Lean, as `run` or `check` | The expected outputs, or the expected first error and message, in both | `TOP`, `STEP`, `expected-error`, `expected-message` |
| `tests/source/lib/` | `run` in Rust and in Lean, as `run` | The expected outputs, or the expected first error and message, in both | `TOP`, `STEP`, `expected-error`, `expected-message`, `DEPS` |
| `tests/source/llm/` | `elab`, and the quality loop of the front-end spec, section 6.3 | The expected first error, and a fixed version | `TOP`, `expected-error` |

The suites `elab`, `run`, `check`, and `budget` also compare the observation records of `observe` (front-end spec, section 8.2). They do this for each file whose text holds `diagnostic`. A `budget` file runs at its limit, with its budget flags. The record lines must be equal byte for byte in both front ends. A final error line compares by code, line, and column.

The `corpus` suites keep their smoke checks: `silicon check` accepts each file, `circt-opt` parses the output of `silicon lower`, and `silicon verilog` succeeds with and without `--models`.

`commit-check` treats each file of a suite as a test expectation. See [the commits guide](commits.md).

A scaling template has the placeholder `{N}` for the size of the run, and `{N2}` for N times N. A block between `// REPEAT i COUNT` and `// END` repeats COUNT times, and `{i}` is the number of the copy. The text `NEST{open|core|close}` nests a construct to the depth N in one line. It writes `open` N times, then `core`, then `close` N times. For example, `NEST{[|r|]}` at N = 2 is `[[r]]`, and `NEST{|a|[z()]}` is `a[z()][z()]`. The three parts hold no `{`, `}`, or `|`. The build of a nested value costs fuel in its depth. Thus a template that tests a walk along a nest repeats the walk N times in a `REPEAT` block. Then the fuel of the build cannot hide a walk from the root at each step. The map of a `DEPS` line expands by the same rules, so a map can grow with N. The map of a template has no package entry, because the harness reads no package file. Thus no template has a `lean` entry or an attachment (slice 6a). The harness also writes the schema and the actual module of each template, and the counter `actual` counts their walks. The actual module has one projection for each `reg` and `mem` statement, not one for each instance path (#624). The templates `actual_register_chain` and `actual_shared_child` grow a chain with a register in each module and a child with state that two instances share at each level. A unit test with the work counters of the crate `elab` covers the walk of the arguments of an attachment. Pass 0 charges no fuel, so the crate `package` has its own test of the maps. It runs each `DEPS` map that grows with N through pass 0 at the sizes of the template, with the work counters of the crate `package`. It also runs a chain, a wide root table, a ladder of shared packages, and long strings. The counters cover steps 2 to 5 of pass 0 and the build of the workspace, but not the file reads and the digests. The work must stay within a constant times the bytes of the map. At the largest size, the work for each byte must be at most two times the work for each byte at the smallest size. Lean has no work counter for pass 0. The work counters exist only in Rust, so no test measures the work of the Lean front end against the bound of section 11.4.

## Tests of the library

`tests/source/lib/` holds the tests of the packages of `lib/`, with one directory for each package, for example `base/`. Each file names the map of its package in its `DEPS` line, for example `lib/base.deps`. The suite `lib` runs a file as the suite `run` does. A file with `STEP` lines is a design, and `cargo xtask svsim` simulates it. A file with `expected-error` pins a limit of a function, with the code, the position, and the message. No rule ties these files to the book.

One oracle does not read the suite: the compare of the tag check in `crates/elab/src/tests_tags.rs` reads `check`, `elab`, `run`, and `corpus`, and it cannot load a package file. [Issue #720](https://github.com/zarubaf/silicon/issues/720) tracks it.

## Examples of the book

[The Silicon book](../book/README.md) shows each example from a file of `tests/source/book/`. The directory has one directory for each chapter, for example `ch02/`. An example of an error has an `expected-message` line too.

The pattern of the suite `book` takes each `.si` file and each `.deps` file of the directory. `book::run` of the crate `testkit` checks a file by its kind:

- **An example.** A `.si` file of a chapter directory runs as a file of the suite `run`. It has `STEP` lines or one `expected-error`. Its `DEPS` line can name a dependency map, with a path relative to the file.
- **An example with an extern.** The interpreters reject an extern (`E014`), so such an example cannot run. A file with an `extern module` item runs as a file of the suite `check`. Both front ends must give the same design, or the expected error. The runner `check` does not read `STEP` lines, so a `STEP` line in such a file fails the test.
- **A dependency map.** A `.deps` file passes only if the `DEPS` line of an example of its chapter names it. A map that no example names fails, because no command reads it.
- **A package file.** A `.si` file in a directory below a chapter directory, for example `ch12/spec/lib.si`, is the file of a package. It has no top selection. It passes only if an example of its chapter without an `expected-error` lists it in its map, by its path relative to the map. A member of a package directory, for example `ch10/timer/time.si`, is listed by the entry of its directory, `"timer/"` ([ADR 0051](../adr/0051-a-package-is-a-directory-and-each-file-is-a-namespace.md), section 3.1). A file whose name starts with `.` or `_` is no member, so that entry does not list it. That example elaborates. Thus both front ends compare the digest of the file, parse it, and check each of its items. An example that expects an error does not count, because an error of pass 0 comes before the parse of a package file.

The unit tests of `crates/testkit/src/book.rs` have a negative case for each of the last three kinds.

The rule `book-examples` of `cargo xtask check` reads each code block with the language `si` or `lean` in a Markdown file of `doc/book/`. The opening fence names the file of the block, relative to `tests/source/book/`:

````text
```si ch01/counter.si
```si ch01/counter.si#counter
```lean ch12/spec/CounterSpec/Contract.lean#contract
````

- The first form shows the whole file without its marker lines.
- The second form shows a region of the file. The region `counter` is the lines between the comment lines `// BEGIN counter` and `// END counter`.
- The third form shows a region of a Lean module. A marker line of a Lean file starts with `--` in the place of `//`, for example `-- BEGIN contract`.
- A marker line holds `// BEGIN` or `// END`, one space, and one name of ASCII letters, digits, `_`, and `-`. A comment with other text is a usual line of the file.
- A region holds no other region, and a file has each name once.
- The block must equal the shown lines exactly, also in its indent.
- The file can be a dependency map, for example `ch10/blink.deps`. The fence still has the language `si`. A chapter thus shows a map with its real digests.

The rule accepts one form of a code block in `doc/book/`, for each language. A fence is three or more backticks at the start of its line. Thus the rule reads each block as a Markdown renderer does, and no block escapes the compare. The rule fails in these cases:

- A fence has tildes, or it comes after an indent or a `>`.
- A fence has no closing fence.
- A `si` or `lean` block names no file, or it has more than one word after its language.
- The first word of the info string looks like `si` or `lean`, and it is not that word. Examples are `si,ignore`, `Lean`, `{.lean}`, and `lean4`. A renderer or a reader takes such a block for the language, and the rule does not compare it.
- Git does not track the file.
- The file has no region with the name, or its marker lines break a rule above.
- The block differs from the shown lines. The failure gives the first line that differs.
- No block shows a `.si` file of `tests/source/book/`. A `.lean` file and a `.deps` file need no block.

Write an example of an error without regions and show the whole file. The line of the error message is then the line that the reader counts in the block. Show the vectors of an example with a region around its `STEP` lines. Give an output of a command, for example of `elab`, in a `text` block. No check compares a `text` block, so copy it from a real run. A `systemverilog` block shows a part of a file of `build`, of `PREFIX.sv` or of `PREFIX.models.sv`. No check compares it either, so it is such a copy too. An output with a digest, for example of `contract`, stays such a copy. Run the command again when a file of its example changes. The rule cannot make such an output from a file, because an error line holds a column that no directive gives. Do not copy a directive or a message into a `text` block. Show it from its file with a `si` block.

The examples of chapter 12 are also tests of the checker of contracts. `cargo xtask certify` runs each `.si` file that stands directly in `tests/source/book/ch12/` through `silicon certify`, as it runs the files of `tests/source/certify/`. Such a file has `CERT` lines or one `expected-error`. LLVM `FileCheck` checks the certificate against the `CERT` lines. A `DETAIL` line names a text that the output must hold ([the contracts spec](../design/2026-12-19-contracts.md), section 8.6). A file in a directory below `ch12/` belongs to a package, and the checker does not run it as a test.

Lake does not build a Lean module below `tests/source/book/`. Only the checker builds it, when a `certify` run reads a dependency map that lists it. Thus the rule `lean-layout` requires a build for each `.lean` file there. An example directly in `ch12/` must list the file in the map of its `DEPS` line. That example must expect a certificate or a code `C003` to `C008`. The checker builds no Lean module before `C003`. A `lean` block thus cannot show a file that no tool builds. A unit test of `xtask/src/lean.rs` has the negative cases.

An example that expects a code `C001` to `C008` has no source error, so `run` cannot report its code. For such a file directly in `ch12/`, `book::run` requires only that both front ends elaborate it to one design, and `certify` checks the code. In each other directory, `book::run` fails for such a file, because no test checks its code. A unit test has this negative case.

[Appendix B of the book](../book/B-error-codes.md) has one table row for each error code. The rule `arch-codes` reads the first table below the heading "The codes of the source" and the first table below "The codes of the checker". It compares the first cell of each row with a code table of a spec. The first table goes with the front-end spec, section 6.1. The second table goes with the contracts spec, section 8.6. It fails when a spec has a code that the appendix lacks. It also fails when the appendix has a code that no spec has, and when a code has two rows. A first cell that is not exactly one code in backticks fails too.

## Budget checklist

Each Rust task of a front-end phase that adds or changes evaluation work follows this list. The review checks each item.

1. **Charge before work.** Each operation charges its cost before it does the work, as [the cost spec of the front end](../design/2026-12-22-frontend-cost.md), section C2, gives. The charge is known before the work. The work of the charge itself stays within the charge.
2. **Linear walks.** A walk goes once from the root. No step walks again from the root.
3. **Indices, not copies.** A check stores an index or a symbol. It copies a name or a text only at the error that wins.
4. **Work counters.** The module `counters` of the crate `elab` counts each new walk. A test of the crate checks the counts. The module `counters` of the crate `package` counts the work of pass 0.
5. **A scaling template for each new walk.** A template in `tests/source/scaling/` makes the extreme shape of the walk. A walk along a nest also gets a nested-depth template (#317).

## Directives

A directive is a comment line that gives the expectation of a test file. Both languages use the same names. Only the comment marker differs: `;` in a `.sil` file, `//` in a `.si` file.

| Directive | Meaning |
| -- | -- |
| `expected-error CODE @+N` | The first error has the code `CODE` at N lines below the directive |
| `STEP in=(...) out=(...)` or `STEP in=(...) ev=(...) out=(...)` | One step: the inputs, the optional event, and the expected outputs. Without `ev=`, each clock has an edge. A `.si` file gets `ev=` only in slice 6b |
| All `FileCheck` directives, for example `CHECK:`, `CHECK-NEXT:`, and `CHECK-COUNT-2:` | LLVM `FileCheck` reads these lines and checks the output |
| `expected-message: TEXT` | Both front ends print exactly the message `TEXT` for the first error |
| `OBSERVE:` lines, with the other `FileCheck` suffixes such as `OBSERVE-COUNT-2:` | LLVM `FileCheck --check-prefix=OBSERVE` checks the `observe` output of each front end |
| `CONTRACT:` lines, with the other `FileCheck` suffixes | LLVM `FileCheck --check-prefix=CONTRACT` checks the `contract` output of each front end (slice 6a) |
| `CONTRACT-NONE` | The top has no attachment, so `contract` prints no line in both front ends (slice 6a) |
| `SCHEMA:` and `ACTUAL:` lines, with the other `FileCheck` suffixes | LLVM `FileCheck` checks the output of `schema` and of `schema --lean` of each front end (slice 6a) |
| `TOP M(args)` | The top selection of a source file |
| `FUEL N` | The file elaborates with the fuel N. With the fuel N - 1, it fails with `S015`. |
| `DEPTH N` | The file elaborates with the nesting depth N. With the depth N - 1, it fails with `S015`. |
| `SYNTAX-DEPTH N` | The file parses with the syntax depth N. With the depth N - 1, it fails with `S001`. |
| `DEPS PATH` | The dependency map of a source file, relative to the file (slice 5) |

A budget file passes only when both front ends meet both conditions. A budget file has no `expected-error`. At N, both front ends succeed with the same design. The `cost` command with the default budgets exits 0 in both and gives the same output. At N - 1, each front end gives the exact code with the error exit code 1: `S015` for `FUEL` and `DEPTH`, `S001` for `SYNTAX-DEPTH`. A crash, a signal, a timeout, or a usage error with exit code 2 fails the test and covers nothing.

Examples: `; expected-error E004 @+1`, `// expected-error S010 @+1`, and `; STEP in=(en 1 rst 0) out=(q 3)`.

- `@+1` means the next line. A `parse` or `check` file without `expected-error` must pass. A `run` file can also have `expected-error`, for an error that only `run` reports. An `llm` file has `expected-error` for its first error.
- `expected-message` comes on the line directly after `expected-error`. The directive pins the message. A code can have a row in a message table of section 6.2 of the front-end spec. For such a code, the `parse`, `check`, `run`, and `budget` runners compare the full report of both front ends. They do this also without the directive. A second directive, or a directive without `expected-error`, is an error of the file.
- Write each `OBSERVE` line by hand from the front-end spec, section 8.2. Do not copy it from an output. Use the `{{...}}` patterns of `FileCheck` for a digest name and an encoded core name. For an exact count, write `OBSERVE-COUNT-<n>:`, then `OBSERVE-NOT:`.
- `DEPS` gives the flag `--deps` to each command of both front ends. A position in a dependency file prints its file, and the runners compare the file too. An `expected-error` with `@+N` or `@-N` names a line of the file itself. For an error in a dependency file, write `expected-error CODE @PATH:N`, where `PATH` is the path of the file in the map and `N` is its line. An `S023` of pass 0 prints without a file, so its `@+N` or `@-N` gives the line of the map. A file has at most one `DEPS` line.
- A file whose text holds `conforms` gets the compare of `contract` in the `check`, `run`, `elab`, `budget`, and `corpus` runners. The two front ends must print the same line. `CONTRACT` lines then pin that line with `FileCheck`. A top without an attachment prints no line, and the file must pin this with `CONTRACT-NONE`. The runner fails on an empty line without this pin. Write each `CONTRACT` line by hand from section 8 of the front-end spec.
- A file whose design elaborates gets the compare of `schema` and `schema --lean` in the `check`, `run`, `elab`, `budget`, and `corpus` runners. The two front ends must print the same text. A `check` file that expects a code `Cxxx` of the checker runs `schema --lean` in the place of `elab`.
- The harness uses the real LLVM `FileCheck` from Nix.

## Measures

Three measures find a missing test. Each has an inventory of known gaps in `tests/inventory/`.

| Measure | Question | Tool | Command |
| -- | -- | -- | -- |
| Spec coverage | Does each item of the spec have a test? | `testkit` | `cargo xtask coverage`, in `just ci` |
| Code coverage | Does a test run each line of Rust? | `cargo-llvm-cov` | `just coverage`, in `just ci` |
| Mutation testing | Does a test find each change of the code? | `cargo-mutants` | On each pull request, and in a weekly CI job |

### Spec coverage

`cargo xtask coverage` requires these tests:

- **Error code.** At least 2 different files in the suite whose command reports the code. This suite is `check`, except for `E014`, which only `run` reports. The codes come from the code tables of the two specs, as rule `arch-codes` reads them. The intent is a minimal case and a case in another context. The review checks the intent.
- **Construct.** At least 1 file in each behavior suite. These are `run` and `lower` for the core IR, and `run` and `elab` for the source.
- **Command.** At least 1 suite or CLI test for each command of `silicon` and `silicon-check`.
- **Budget.** For each budget of the cost spec, section C2, a file that passes at the limit and fails one unit below it.

A construct ID is `LANG:Enum::Variant`, for example `core:BinOp::Shrs` or `source:Item::Fn`. The enums are `Item`, `Stmt`, `Expr`, `UnOp`, `BinOp`, and `Pred` of `core-ir`, and `Item`, `Stmt`, `Expr`, `TypeExpr`, `UnOp`, and `BinOp` of `parse`. Each operator variant is a separate construct.

`testkit` writes a record for each check that ran and passed. `cargo xtask coverage` runs the tests and reads the records:

- A check that failed or printed SKIP covers nothing.
- A file covers constructs only when it passes and has no `expected-error`. A `run` file needs at least one `STEP`.
- A file covers only the constructs in the code that its top reaches. For the core IR, this is the top module and the modules that it instantiates, transitively. For the source, it is the items that `TOP` reaches through instances, calls, and constant uses, transitively. The reachability is syntactic: both branches of a reached `comptime if` count. An operator in an unused module thus stays uncovered.
- An `expected-error` line covers its code, also in a file that does not parse. A `run` file that expects `E014` thus covers `E014`, but no construct.
- A suite covers the command of its table row. A CLI test of `driver` starts its command through one `testkit` function that names the command.
- A file has no hand-written coverage tags.

A failure prints the item and the suite that has no test for it. The testing spec, section 6, gives the full rules.

### Code coverage

- `just coverage` runs all Rust tests with instrumentation, also the tests that start `silicon`.
- The measure is the line coverage of each crate. `xtask` is exempt.
- CI fails when a crate goes below its floor. The target is 90 % for each compiler crate.
- A floor can rise in any commit. A commit that lowers a floor changes nothing else.
- The run is deterministic: `just coverage` sets a fixed seed and a fixed case count for `proptest`.
- The unit tests and the `proptest` tests of the crates count toward code coverage only. A CLI test of `driver` also covers its command.

### Mutation testing

`cargo-mutants` changes the code, for example it replaces a condition with `true`. Each changed program is a mutant. A test kills a mutant when the test fails on it.

- On each pull request, `cargo mutants --in-diff` makes mutants on the changed lines.
- A weekly CI job makes mutants on all compiler crates.
- A surviving mutant fails, unless the inventory lists it.
- A pull request run checks only the entries of the mutants that it made. The weekly run checks the full inventory.
- Each mutant has a timeout, and the pull request job has a runtime limit. A mutant that runs into its timeout does not survive.

### Lean

Lean has no coverage tool and no mutation tool. The shared files cover Lean, because each file runs through both front ends.

## Inventories

A SKIP hides a check, and a vanished check hides a bug. Thus each tool compares its results with a reviewed inventory in `tests/inventory/`. There are three kinds of inventory:

| Kind | Files | Rule |
| -- | -- | -- |
| Exact result | `lec.txt`, `diff.txt` | Each result must equal its line. A missing line, an extra line, and a changed line all fail. A fixed gap forces its line to change. |
| Gap | `coverage.txt`, `mutants.txt` | Each line is an accepted gap. A stale line fails: an item that has its test, or a mutant that a test now kills. |
| Threshold | `llvm-cov.txt` | Each measured value must be at or above its floor. The tool does not compare the value for equality. |

| File | Tool | Line format |
| -- | -- | -- |
| `lec.txt` | `just lec` | `FILE CHECK PASS` or `FILE CHECK SKIP TAG` |
| `diff.txt` | `cargo xtask diff` | `FILE CHECK PASS` or `FILE CHECK SKIP TAG` |
| `coverage.txt` | `cargo xtask coverage` | `ITEM SUITE SKIP TAG` |
| `llvm-cov.txt` | `just coverage` | `CRATE FLOOR` |
| `mutants.txt` | `cargo-mutants` | `#ISSUE MUTANT`, or `EQUIV MUTANT` and a reason line |

The fields:

- `FILE` is the corpus file. A model check of LEC uses `-`, because it belongs to a memory configuration, not to a file.
- `CHECK` is the name in the output line, and it may hold spaces. `diff` uses `run`.
- `TAG` is `#ISSUE` or an error code such as `E014`. It must equal the tag that the tool reports. `cargo xtask check` requires that `doc/trust.md` names the tag as a gap (rule `arch-skips`).
- `ITEM` is an error code, a construct ID, a command, or a budget, as the failure of `cargo xtask coverage` prints it. A new feature removes its exception.
- `SUITE` is the suite that has no test. It is `-` for an error code, a command, and a budget. An exception covers one item in one suite only, and the stale check runs for each pair. Examples: `core:Item::Extern run SKIP E014`, which keeps the extern required in `lower`, and `S016 - SKIP #11`.
- `CRATE` is a crate name, and `FLOOR` is its line coverage in percent. The first floors are the values of rollout step 4, rounded down.
- `MUTANT` is the name of a mutant, as `cargo-mutants` prints it. `#ISSUE` names the issue for the missing test. `EQUIV` marks a mutant with the same behavior as the original code. The next line gives the reason in one line.

`lec.txt` and `diff.txt` also fail when they run no comparison. A run with only SKIP lines, or with an empty corpus, fails. `diff` fails on an empty corpus for each `--count`, because the random designs stay outside the inventory.

## Rust crates

- Each compiler stage has snapshot tests with `insta`. A snapshot file is compiler output. The test compares it byte for byte.
- In CI, `insta` writes no snapshot files. GitHub Actions sets `CI=true`, and `insta` then compares only.
- `cargo nextest` shows failures only.
- A test expectation changes in its own commit. A `refactor` commit does not change test expectations. See [the commits guide](commits.md).

## Lean kernel

- `lake -d lean build --wfail` treats warnings as errors.
- `cargo xtask check` rejects `sorry`, a new `axiom`, and `native_decide` outside `lean/allowlist.toml`.

## LEC

`just lec` runs `circt-lec` on each file of `tests/core/corpus/` and `tests/source/corpus/`. It compares the emitted Verilog and the Rust MLIR with the Lean reference MLIR. It also compares each Rust memory model with the Lean memory model. [The core IR spec](../design/2026-10-08-core-ir.md), section 8.1, gives the flow. Run it in the development shell.

LEC does not compare a design with a register whose next value is the register itself. It prints `SKIP` with #20 for that design. It also skips a memory model without a write port. See [the trust model](../trust.md#a-register-whose-next-value-is-the-register-itself).

LEC and the differential tests read a source design as core IR. `silicon elab` makes the core IR from the `TOP` line of the file. The `corpus` suite shows that this output is equal to the Lean output. The report and the inventory use the path of the `.si` file. A source file that `silicon elab` rejects is an error, not a `SKIP`.

## Simulation of the emitted SystemVerilog

`cargo xtask svsim` simulates the files that `silicon build` writes. It is a test of the designs and the vectors of two suites. It is not a proof. LEC compares two texts of the tools. Thus it does not see a defect of a whole file, for example a module without a definition (#654). This check gives the emitted files alone to a simulator.

- **Corpus.** Each `.si` file of `tests/source/run/`, `tests/source/book/`, and `tests/source/lib/` with a `STEP` line. A file without a `STEP` line is not a design of the corpus. It expects an error, it is a package file, or it has an extern. An extern has no definition, and the interpreters reject it (`E014`). Thus such a file has no vectors.
- **Build.** `silicon build --no-validate` writes `PREFIX.sil`, `PREFIX.sv`, and, for a design with a memory, `PREFIX.models.sv`. The suites compare the elaboration with Lean, so this check does not validate it again.
- **Simulator.** Verilator from the development shell. It has its own parser and its own simulation code, and it shares no code with CIRCT. The simulation gets `PREFIX.sv`, `PREFIX.models.sv`, and the testbench, and no other file.
- **Names.** The top module has the name of the core top of `PREFIX.sil`, and each port has the name of its core port. The testbench takes the name of the top module and of each port from `backend_circt::names::verilog`, the rule of the emitted text. Thus a name that is a SystemVerilog keyword connects too (`sv_keyword_names.si`). Each entry of a vector must have the source name of its core port (front-end spec, sections 7.2 and 11.2). Examples are `p.a` for `p$a`, `v.3` for `v$3e`, `req[3]` for `req$3f`, and `add` for `add$0k`. An entry with another name is a failure.
- **Values.** `true` is 1, and `false` is 0, and each needs a port of one bit. A number must fit the width of its core port. A negative value is in two's complement, and it must fit the width as a signed value. The compare is on the bits of each output, at each width. The core port has no sign, so the suites check a value against its source type.
- **Warnings.** Each warning of Verilator is an error, and the run disables no class. A warning of the class `PINMISSING` shows a port that the core top does not have. A warning of a class `WIDTH*` shows a port with another width. Without this rule, such a port can pass: a new input stays at 0, and Verilator cuts or extends a value.
- **Steps.** For each line, the testbench sets the inputs with each clock low. It prints the outputs. Then it raises the clocks of the event in one time step, and it lowers them. A line without an event field raises each clock. A reset is a usual input.
- **Start state.** Verilator has two states. With `--x-initial 0`, each register and each memory word starts at 0. This is the start state of the interpreters (front-end spec, section 11.2). Thus the check compares each output of each step, and it skips no step. The emitted files give no register an initial value. The check thus covers behavior from the all-zero state only. In a review run with a random start state, 113 of 381 designs did not match their vectors. Most of them differ at step 1, before a reset, and all 23 designs with a memory were among them. A real register has no defined start value, so a design that works only from 0 passes here. Issue #693 tracks a second run with a random start state.
- **Zero start.** A design with a register without a reset value depends on the zero start, as a design with a memory does ([ADR 0047](../adr/0047-a-register-can-have-no-reset-value.md)). A reset step at the start of its vectors does not remove this dependence, because the reset does not set such a register. These files of `tests/source/run/` are such designs: `reg_no_reset_hold.si`, `reg_no_reset_counts_in_reset.si`, `reg_no_reset_queue.si`, and `reg_no_reset_instances.si`. In `tests/source/lib/util/`, each file of `Queue`, `delay`, and `round_robin_arbiter` with `STEP` lines is such a design too. So is `tests/source/lib/rocket/muldiv.si`. Issue #693 gives them their mark.
- **Yosys.** The equivalence method of the Chipyard port reads the emitted SystemVerilog with Yosys ([the design](../design/2026-12-22-chipyard-equivalence.md)). After the simulation of a design, Yosys from the development shell reads the two emitted files. The commands are `read_verilog -sv`, `hierarchy -check` with the core top, `proc`, and `check -assert`. The last command fails for a wire with no driver, a wire with two drivers, and a combinational loop. An error or a warning of Yosys is a failure. A missing Yosys is a failure of each design. The module is `xtask/src/svsim/yosys.rs`.
- **The reading of Yosys.** Yosys writes its reading as Verilog with `write_verilog -noattr`. Verilator simulates that text under the same testbench against the same vectors. Thus a reading that means another circuit shows as a wrong output of a step. A design passes only if both simulations pass. The text of Yosys must have no `initial` process and no variable with a start value. Thus Yosys does not decide the start state of the second simulation. The style of that text gives lint warnings, for example for a pin with no connection of an inner instance. A configuration file of Verilator turns the lint warnings off for that one file only. The testbench stays strict. Verilator reports a missing pin and a wrong width of the top at the instance of the testbench. Thus such a defect is still an error.
- **Kinds.** The corpus must have these kinds: a memory, two memory configurations, a memory in a child, a hierarchy, two domains, and a port family. The run fails if no design of a kind passes. The summary line counts each kind.
- **Known defects.** The table `KNOWN` of `xtask/src/svsim.rs` lists each design that fails for a known defect, with its issue and a text of its failure. Such a design must fail with that text. If it passes, or fails in another way, the run fails. The run also fails if a file of the table is not a design of the corpus. Thus the table can only shrink. A new mismatch is a finding: do not add it to the table without an issue. The table is empty now.
- **Cost.** Each design gets its own Verilator build, and the builds run on each processor. The first design compiles the runtime of Verilator, and each later design links those objects. The run of 383 designs took 25 s to 40 s on 4 processors before the step with Yosys. That step adds one run of Yosys and a second Verilator build for each design. On one compute host, two runs of 387 designs took 50 s and 64 s without the step. With the step, they took 49 s and 52 s. The first design compiles the runtime, and this compile is most of the time. Thus the cost of the step is below the noise of the measurement.

The check has these limits:

- It covers only the designs and the vectors of the two suites. It has no random designs and no random inputs.
- It covers behavior from the all-zero start state only (#693).
- It sees no memory with more than one write port, so it does not check which write port wins. The source language gives a memory one write port.
- It sees no register that reads another domain on a simultaneous edge. A crossing exists only at an extern, and an extern has no vectors.
- It simulates the memory models of `PREFIX.models.sv`. A flow with a memory macro uses another module, which this check does not see.
- It trusts Verilator, and it does not compare a second simulator.
- The step with Yosys is a parse and elaboration check, plus the vectors. It is no proof that Yosys and Verilator read each text the same. The start state of the reading is all zero too, and SymbiYosys gives a register without a reset a free start value (#693). A design with an extern is not in the corpus, and Yosys needs a definition or a black box for the module of an extern. Yosys reads a memory model as one flat register, so the check does not see its memory path (`$mem`). The check does not run SymbiYosys.

## The Verilog name map

`silicon build` writes `PREFIX.svnames`, the Verilog name map of `PREFIX.sv` ([the core IR spec](../design/2026-10-08-core-ir.md), section 7.3). `cargo xtask svnames` checks it. It builds each `.si` file of `tests/source/corpus/`, `tests/source/run/`, `tests/source/book/`, and `tests/source/lib/` that has a `TOP` line and no `expected-error` line. Then it compares the map with the declarations of `PREFIX.sv` in both directions. These are the modules, the ports in order with their widths, the registers with their widths, the memories, and the instances with their units. A register that `firtool` removed has the name `-` in the map, and the summary line counts these registers.

The scan of `PREFIX.sv` is not a parser. It reads the form of `firtool` 1.160. A header has one port on each line, a register is `reg [w:0] <name>;`, and an instance is `  <unit> <name> (`. A text of another form gives a difference, never a pass. The module is `xtask/src/svnames.rs`.

A pair of `cargo xtask sec` with the key `names = true` takes its register map from the name maps of its two Silicon sides. The module is `xtask/src/sec/names.rs`. A register of the flattened top pairs with the register of the same path as a `shared` pair. This is the default kind of the design (section 4.7). The pair gives the two registers one power-on value. Their readers read one free value in each cycle, and the engine proves their next values equal. A register without a reset value has `-` as its reset in the map (ADR 0047), and it pairs as each other register does. The top can hold only instances. The clock is the one clock of the top. Each register of the hierarchy with a reset must have the same reset input, and the top must have that input. A hierarchy with only registers without a reset value takes the reset of the pair file. The clock and the reset must equal those of the pair file. A line of the file `map` of the pair replaces each generated pair of its registers. Two equivalent designs that swap the meanings of two registers need such lines, because the generated pairs then fail. A `child` line of the file removes the generated pairs of each register below its instance. A pair that needs a fact of the reachable states needs an `invariant` line. The pairs `self_names`, `wrap_self`, `wrap_two`, `wrap_mutant`, and `wrap_two_mutant` of `tests/sec/` use it.

## Sequential equivalence

`cargo xtask sec` compares two modules for sequential equivalence. [The design of the Chipyard equivalence](../design/2026-12-22-chipyard-equivalence.md), section 4, defines the proof obligation. SymbiYosys validates each result. A result is not a proof in Lean. The module is `xtask/src/sec.rs`. Run it in the development shell. A missing tool is an error.

- **Pairs.** Each directory of `tests/sec/` with a file `pair.toml` is one pair. The file names a reference and a subject, each with the keys `file`, `top`, `clock`, and `reset`. A side with no reset has no key `reset`, and then the other side has none either. A reset port on one side only is a fault with no engine (`reset_none_one_side`). A register with a reset on one side only is no fault, and the engine finds its reset value in cycle 1 (`line_reset_one_side`). Cycle 0 of such a side has no reset (the design, section 4.6). A `.sv` file is SystemVerilog, and `top` is its module. The tool writes each constant table of `firtool` as a concatenation before Yosys reads the text (the design, section 5). `silicon build --no-validate` makes the SystemVerilog of a `.si` file or of a root directory, and `top` is then the top selection. The path of a root directory ends with `/`, for example `file = "../../../lib/rocket/"` ([ADR 0051](../adr/0051-a-package-is-a-directory-and-each-file-is-a-namespace.md), section 3.11). A path of a directory without the `/` is an error. The key `deps` of a Silicon side names its dependency map, so the side can import a package of `lib/`. The pairs `counter_members` and `counter_members_mutant` have a root directory of two members as a side. The key `map` names the register map. `tests/sec/designs/` holds the designs. Each design is written for this repository, and no text of a third party is there.
- **Ports.** The pair file names the clock and the reset of each side. Each other port pairs with a port of the other side by a `port` line of the map or by its name. The two ports have one width and one direction. A port with no partner is a port of one side (the design, section 4.16). A `tie` line gives such an input a constant. A `free` line, `free <side> <port>`, gives such an input a free value of its own in each cycle. Thus a `PASS` holds for each value of the input, and this claim is stronger than the claim with a tie. A tie of an input that a side reads makes the proof hold at that value only, with no sign (`free_input_tied`). An input that the other side does not have needs a `free` line. Where the other side gives it a constant in its text, tie it to that constant. A side that reads a free input into an output or into a paired register fails (`free_input_output`, `free_input_shared`). The proof of a child holds for each value of its free pins, so the parent proves nothing of them (`lone_parent_free`). A `same-clock` line puts such an input on the net of a clock of its side. Each output of one side needs a `drop` line, which leaves it out of the claim, or a `constant` line, which claims its value. A Silicon side can name the file of a package as its file. Its top is then a module of the package, for example `CSRFile()` (section 4.17). A Silicon module keeps the source name of a data port. Its clock and its reset are `clock$0clk` and `clock$0rst`.
- **The register map.** Each line has a kind, a register of the reference, and a register of the subject. The name of a register is the name of its wire after `flatten` of Yosys: `u.mem_q` for `mem_q` in the child `u`, and `reg$$count` for the Silicon register `count`. The kind `power-on` gives the two registers one free value at power-on, before cycle 0 (the design, section 4.2). Each other register bit has its own free value. The kind `invariant` pairs the power-on values too, and the engine proves that the pair is equal in each cycle. A wrong pair of this kind makes the proof fail. The kind `shared` pairs the power-on values too, and the readers of the two registers read one free value in each cycle, on both sides. The engine proves that the next values of the two registers are equal in each cycle (the design, section 4.7). A pair that needs a fact of the reachable states fails as `shared` and can pass as `invariant` (`count_shared`, `count_invariant`). A retimed pair fails with each kind (`retime_*`). A line only chooses the witness of the claim. Thus a wrong line can make a correct pair fail, but it cannot make two different designs pass. A map pairs each register that an output can read in cycle 0, also a register with a reset (`power_on_reset_shown`). A line `start` is an error that names the kind `power-on`. A side of a line of these three kinds can name parts of registers (the design, section 4.13). A part is a whole register, or a register with a range `[h:l]` after its name. A list of parts in braces, such as `{a, b[3:0]}`, puts the first part in the high bits. A line then pairs bits, bit for bit. A range counts in the declared indices of its register, so `w[8:5]` names the four high bits of `reg [8:1] w`. A word of a memory is the register `m[i]` with its declared address, so `m[i][7:0]` names bits of a word. A bit that no line names keeps its own power-on value, and the result line gives the number of such bits on each side. The pairs `slice_*` cover the rules.
- **A reset.** Yosys reads each side with the macro `SYNTHESIS`, then `proc` and `flatten` make each register one `$dff` cell. The pair file names the reset port of each side. The reset is 1 in cycle 0 and a free input after it. The key `reset_low = true` marks a reset that acts on a low level, and the miter then gives that side the inverse of its reset. The tool does not read which bits the reset sets. Each register has a free power-on value, and the engine compares the reset values from cycle 1 on. Thus a reset in a `case` statement, in arithmetic, in an enable, or through another register needs no reading of its own. The pairs `reset_active_low` and `reset_in_logic` pass. The pair `reset_wrong_level` fails, because its pair file says that the reset acts on 0 for the reference only. The pairs `power_on_reset_*` give the two sides other resets, and each one fails with a counterexample of an engine. The pair `power_on_reset_same` has one reset on both sides, and it passes.
- **More clocks.** The key `clocks` of a side names its other clock inputs, and the two sides pair them by position. With more than one clock, `sby` runs in the mode `multiclock on`, and the engine counts steps (the design, section 4.10). Each clock is a free input in each step, and no assumption relates two clocks. The reset is 1 in each step before the first rising edge of the first clock. The result line names this clock as the reset clock. The lines pair the power-on values in step 0. The pairs `clocks_*` cover the rules. Each pair that is correct only for a relation of the clocks fails.
- **An asynchronous reset.** A register can be a cell `$adff` or `$adffe` with a constant reset value. Its reset must be a function of the inputs of its side, with no register and no free value between (the design, section 4.11). An output pin of a child stand-in counts as an input there (`async_child_output`). In a child stand-in, it must be such a function of the pins of the child. A pair with such a register runs in steps, also with one clock, so a reset pulse between two edges shows (`async_sync`). The result line then names the reset clock. A line pairs such a register in step 0 only where neither reset is active, because an active reset hides the power-on value (`async_none`, `async_input`). The pairs `async_*` cover the rules.
- **Checks with no engine.** Each state cell must be a register on the rising edge of a clock of its side, and it must drive one whole wire. A register with a start value, a latch, an asynchronous load, and a gated clock are faults. In cycles, the engines read the clock as 0 (the design, section 4.12). Thus a clock can reach only clock pins there. A clock at an output or at a data pin of a child makes the pair run in steps, also through cells (`clock_output_one`). A register that reads a clock, also through cells, is a fault in each mode. So is a clock at a cell of an unknown kind. An `inout` port and a property cell of a side are faults too. A text that Yosys rejects is a fault, for example a wire with no driver. The line then has no text of Yosys, and the command prints that text before the line. The table `PLAIN` of `xtask/src/sec/rtlil.rs` lists each cell that is a function of two states, for example `$shift`, `$bmux`, and `$demux`. The table `FREE` lists each cell that can make an `x`, and the miter gives that `x` a free value. After `prep`, the script of `sby` fails when such a cell, `$divfloor`, `$modfloor`, or `$pow` has no module of the map around it. Each other cell is a fault, for example `$pow`, because `yosys-smtbmc` has no model of it. The lines of the map must pair the bits one to one (the pairs `line_*` and `slice_*`). A bit is in at most one line, also through an `invariant` or a `shared` line, and at most once in it. The two sides of a line have the same number of bits, and each range is inside its register. A fault gives `FAIL`. It gives `EXEMPT` when the pair file gives a reason with the key `exempt`. An exemption with no fault is an error.
- **Child stand-ins.** A map line `child u v` names an instance of each side by its path below the top, for example `m.u`. The reading removes the two instances before `flatten` and `memory_map`. Each output pin of the child is one free value in each cycle, on both sides. The engine proves each input pin equal on the two sides from cycle 0 on (the design, section 4.8). The line pairs the power-on state of the two instances. The checks with no engine refuse a child with two texts and a child with a free value inside. They also refuse a box and an output bit of the child with no driver. A clock pin of the child must be a clock of the side, and each pin needs a connection. A combinational cycle in the union of the two sides is a fault too. A memory module with one text can be such a child, and then its words are not registers (the design, section 4.9). The pairs `child_*` and `memory_child_*` cover the rules, and the result line lists the stand-ins. The module is `xtask/src/sec/child.rs`.
- **An `x` constant and a memory.** Yosys reads each memory as registers with `memory_map` (the design, section 6.4). The word `i` of the memory `m` is the register `m[i]`. It has a reset exactly when the reset writes it. A map line such as `power-on m[0] w0` pairs the power-on values of a word. A start value of a word is a fault (`memory_start_value`). A write outside the range sets no word. A read outside the range has no driver. Then `setundef -undriven -anyseq` gives each `x` bit of a constant and each wire with no driver its own free value in each cycle (the design, section 4.5). `check -assert` runs before the map, so a wire with no driver of the text is still a fault. A register with a public name keeps its cell, also when nothing reads it. The pairs `x_constant*` and `memory*` cover the rules. Each pair with an `x` that an output can show, or with a word that the two sides hold in different ways, must fail.
- **The miter.** `xtask/src/sec/miter.rs` writes the obligation as one Verilog module. Each register bit has a free value at power-on. The assumptions are in cycle 0: the reset is 1, and the two registers of each line are equal. From cycle 0 on, the inputs are equal, and each output and each pair of the kind `invariant` must be equal. The tool cuts each register in the RTLIL text of the flat miter, so the miter reads the value of the register. The readers of a register of a `shared` pair read the free value of its line, `$anyseq` in the miter. Each line has its own value. The two registers of the pair must be equal in each cycle, so the engine compares the next values of each cycle. Then Yosys runs `prep` once on the miter. The cover run and each engine run read its netlist, so the time limit of a run does not count `prep`. Each register cell with a public name, also each word of a memory, has the attribute `keep`. Thus no pass of Yosys merges two registers or replaces a register with its constant next value. The pairs `power_on_twin`, `power_on_constant_next`, and `power_on_constant_bits` must fail in cycle 0.
- **An `x` of a cell.** The map `FREE` of `xtask/src/sec/miter.rs` gives each `x` of a cell a free value in each cycle, as the design says for an `x` (#715). `techmap` replaces each cell of the table `FREE` with its module of the map. The module keeps the value of the cell where the value has no `x`, and it takes a value of `$anyseq` where it has one. These cells are `$shiftx` with an index outside its input, `$div` and `$mod` with a divisor of 0, and `$pmux` with two selects or more at 1. `firtool` writes a dynamic bit select as `x[i]`, which is a `$shiftx`, and a `case` statement gives a `$pmux`. Each cell has its own free value, so the two sides are independent in it. Thus an `x` that reaches an output makes the proof fail, also for a design against itself (`x_index_self`). A guard that hides the `x` makes the pair pass (`pick_self`, `x_divide_guard`). The pairs `x_index`, `x_index_pdr`, `x_case_overlap`, and `x_divide` give 0 or another value in place of the `x` on one side, and they fail. Without the map, `yosys-smtbmc` reads an `x` as 0, and `abc pdr` reads it as a free value. Then a pair can pass with one engine and fail with the other.
- **Engines.** A cover run must reach cycle 2. A cover run that reaches its time limit gives `UNKNOWN`. Then `smtbmc yices` runs in `mode prove` with a depth of 1. A `PASS` of this run has a bounded check of cycle 0 and an induction of one cycle. Thus it is a proof for all time, as a `PASS` with a depth of 5. A counterexample and an `UNKNOWN` of this run count for nothing. An error of `sby` in this run, such as a signal that ends it, is an `ERROR` of the pair, as in each other run. Then `smtbmc yices` runs in `mode prove` with a depth of 5: a `PASS` needs the bounded check and the induction step. Thus a counterexample and an `UNKNOWN` come from the run with a depth of 5. A pair with a `shared` line for each register is often inductive in one cycle (#978). Then the bounded check of the cycles 1 to 4 takes most of the time of the second run. If the induction step fails, `abc pdr` runs. A counterexample of an engine gives `FAIL` with the first output or pair that differs, and its cycle. For a `shared` pair, this is the first cycle in which its two registers differ, one cycle after the next values differ. No result gives `UNKNOWN`. The key `engines` of a pair file limits the engines. The cycle of a counterexample of `abc pdr` is not always the first one. The flake pins the tools, so the cycle is stable, and a new version of a tool can change it in the inventory.
- **Processes.** Each tool of the check runs with a time limit: 360 s for `sby` and 1,800 s for Yosys and `silicon build`. `sby` stops its engines at 300 s. At the limit, the tool gets `SIGTERM`, and 5 s later `SIGKILL`. A `sby` that the limit stops gives no result, also when its log holds one, as at its own limit. Each other tool that the limit stops gives `ERROR`. `sby` starts each engine in a process group of its own, so a kill of a process group can miss an engine (#817). Thus each process of a run carries a mark in its environment. When the tool ends, each process with the mark, and each descendant of such a process, gets `SIGKILL`. A thread reads each output pipe, and a pipe that stays open after the kill is an error. The status of `sby` comes from its last line `DONE`, and the code of this line must equal the exit code. A `sby` that a signal ends gives `ERROR`.
- **Outputs after the reset.** The key `after_reset` of a pair file lists outputs that the miter compares only after the reset of cycle 0 (the design, section 4.14). The window is each step in which the reset rule holds the reset at 1. Each other assertion stays from cycle 0 on, and the result line lists the outputs. A pair with no reset cannot have the key, and the key lists each output once. The window is only cycle 0, not each later cycle with the reset at 1. The pairs `window_*` cover the rule.
- **Results.** The command prints one line for each pair: the class, the engine, the cover, the mode, the power-on pairs, and the time. The line also gives the number of bits with no line on each side. A `PASS` holds for the witness that the power-on pairs give (the design, section 13.2). The last line counts each class. `just sec` and `just ci` fail only when a line differs from the inventory. The lines without the time must equal `tests/inventory/sec.txt`. Thus a changed class, a changed counterexample, and a vanished pair fail the run. An `EXEMPT` line is not evidence: no engine ran on its pair, so a change of the behavior of its design is invisible.
- **Edits.** A table `edit` of a side makes a mutant of a root directory with no copy of the directory in the repository. The table names a file of the directory, a text `find`, and a text `replace`. The tool copies the directory into the work directory of the pair, and it replaces the text in the copy. The text `find` must occur once in the file, or the pair gives `ERROR`. A `replace` equal to its `find` is an error. Thus a change of the file cannot give a mutant with no change. A run with no reference builds no mutant of an external set. Thus each run of `cargo xtask sec` applies the edits of each external set to the text of their files. It makes no copy and no build. A missing file is an error, and so is a `find` that does not occur once. The error names the pair, the file, and the count.
- **External sets.** A directory of `tests/sec/` with a file `reference.toml` is an external set. The reference of its pairs is not in the repository (#673). The manifest `reference.toml` gives the name and the SHA-256 of each file of the reference. It also gives the SHA-256 of the join of the files in their order. It also gives the recipe that makes the files. A side whose `file` is the manifest reads the join. `cargo xtask sec` and `cargo xtask cosim` run no pair of an external set.
- **The run with the reference.** `just sec-chipyard` runs `cargo xtask sec --external tests/sec/chipyard`. It reads the files from the directory that the variable `SILICON_CHIPYARD_REFERENCE` names. When the variable is unset, the run prints a line `SKIPPED` and exits with 0. `SKIPPED` is no evidence, because no pair ran. When the variable names no directory, the run fails with an error that names the path. Then the run checks the SHA-256 of each file before a tool reads it. A file with another SHA-256 is an error that names the file. The lines must equal `tests/inventory/sec-chipyard.txt`. At the end, the run prints its record for the table `run` of the manifest. The record has the date, the commit, the summary of the lines, and the digests of the guard. A `+` after the commit shows a tree with changes.
- **The guard of an external set.** The table `run` of the manifest is the record of the last run with the reference. The table `run.subjects` gives the SHA-256 of the Verilog of the subject of each pair with no edit. Each run of `cargo xtask sec` builds each distinct subject once, with no edit, and it compares each digest with the record. A mutant pair has no digest of its own: it must edit a subject that the guard builds, or the subject of the chain. Before the digest, the tool removes the digest of a package from each module name. That is the field `$0h…` after the version field of the package prefix. The digest of a package changes with each file of the package. The tool keeps each digest of the arguments of a module, because it tells two instantiations apart. The key `files` pins the pair files and the maps of the set, and the files of the proof of the chain. It also pins each map that a pair file names, and the inventory of the set. The tool takes the files of the set in the order of their paths, then the files of the proof. Then it takes each named map outside these directories, and last the inventory. It makes one line for each file, as `sha256sum` prints it. The key `files` is the SHA-256 of these lines. The manifest is not in it. The table `chain` of a manifest names a pair whose subject the guard does not build. It also names the pair `proof` of the normal run. That pair proves the subject equal to a subject that the guard builds. The tool checks that the proof has the subject of the pair as its subject, and a subject of the guard as its reference. The inventory `tests/inventory/sec.txt` must give `PASS` for the proof, and the audit of the normal run compares that inventory with the run. The two maps must give the same ports of the subject. Thus they have the same `drop`, `free`, and `tie` lines of the subject, and their `port` lines name the same subject ports. A problem names the first line with no partner. The run fails when a digest differs, with a line that names the pair or the files. A change of such a subject, of a map, or of a pair file thus needs a new run with the reference and its record. That is the intent: a weaker map cannot keep a record of a run with the old map. The run also fails when `result` differs from the summary of the inventory of the set. A change of `lib/base` or `lib/util` that a subject uses also trips the guard. So does a change of `silicon build` that changes the emitted Verilog of a subject. The remedy is a new run with the reference, never an edit of a digest alone.
- **The Chipyard set.** `tests/sec/chipyard/` compares the `Rocket` of `TinyRocketConfig` with two subjects, each child flat on both sides. The pair `frozen` has the frozen form [`rocket_flat.si`](../../tests/sec/designs/rocket_flat.si) with the children of the package. The pair `library` has the `Rocket` of the package. Seven mutant pairs edit `core.si`, and each one must fail. These nine pairs have `engines = ["abc pdr"]` only, because `smtbmc yices` gives no proof in the time limit (#978). The set also compares each child of `lib/rocket/` that has a module of its own in the reference with that module: `alu`, `muldiv`, `rvc`, `breakpoint`, `pmp`, `arbiter`, `ibuf`, and `csr`. Each of these pairs has a mutant pair that edits the child and must fail. They use the default engines, and `smtbmc yices` proves each one. In the runs of 2027-01-01, `csr` took 47 to 50 s, and each other pair of a child took 5 s or less. The time depends on the host. The decode of `Rocket` has no module of its own in the reference, so no such pair covers it. The guard builds the subject of `frozen` and of each pair of a child. The table `chain` names `library` and its proof `rocket_records`, so the guard does not build the package `Rocket`. The map of `library` has the `drop`, `free`, and `tie` lines of the map of `rocket_records`. Its `port` lines name the same ports of the subject. Thus `rocket_records` and `frozen` together compare each output that `library` compares, and a change of `core.si` alone needs no new run. The cover run still uses `smtbmc yices`. On a slow host, `frozen` or `library` can give `UNKNOWN` at the engine limit. That is no evidence either way, and the lines then differ from the inventory. Run again on a faster host. Never raise the limit, and never write the record of such a run (#978). [`doc/trust.md`](../trust.md) states what CI proves without the reference.
- **Silicon.** A Silicon register without a reset value (`= _`, ADR 0047) has no reset, as the storage of a reference can have none. Thus a later reset clears neither side, and the pair `silicon_reset_storage` passes. A leaf under a hole of a reset value (ADR 0056) has no reset either. The pair `partial_reset` compares such a record register with two registers and passes, and `partial_reset_mutant`, which resets the leaf, fails. The pairs `power_on_pair` and `self` cover the lines with modules by hand in SystemVerilog. The pairs `util_*` compare the queue and the arbiters of the package `util` with SystemVerilog that has the rules of the Chisel `Queue`, `Arbiter`, and `RRArbiter`. Each such pair has a mutant that fails.
- **Cost.** The pairs run one after the other. On one compute host, the 175 pairs took 127 s. Before the `power-on` lines, a design with 1,024 register bits and 32 lines took 2.5 s from its reading to the cover. A design with 4,992 bits and 156 lines took 10.6 s to the cover. Then both engines reached their limit of 300 s, and the pair was `UNKNOWN`. The steps of `xtask` grow with the size of the text, not with its square (#766). A test of `xtask` runs them on 50,000 registers in a few seconds. A search of the miter text for each register makes that test reach the time limit of the test runner. On one compute host, a synthetic design with 16,384 registers took 299 s against itself. The engines and their own passes of Yosys took 216 s of it. `RocketTile` with its memories as registers took 566 s before the cover run, and `prep` took 224 s of it. Then the cover run reached its limit of 300 s.

The check does not have these parts of the design:

- A child with its own proof, and a port with no partner with the constant rule.
- The conditional contract of a memory (the design, section 13.3), a `$pow` cell, and a reset sequence of more cycles.
- A gated clock, a falling edge, an asynchronous load, and an asynchronous reset from a register.
- A run in CI with the reference text of Chipyard. Only `just sec-chipyard` on a host with the files reads it.
- The composition of results. No Lean proof of the composition rule exists.

## Random simulation of the sec pairs

`cargo xtask cosim` simulates the two sides of each pair of `tests/sec/` in Verilator with random inputs (#814). It is a check beside `cargo xtask sec`, and it is no proof. A `PASS` of `sec` depends on the rules of the tool. Two false `PASS` results came from a wrong rule of the clock. A simulation of the two texts has no such rule. The module is `xtask/src/cosim.rs`.

- **Independence.** The command reads the pair file and the map with the parsers of `sec`, and it builds a Silicon side as `sec` does. It does not use the netlist of Yosys, the miter, the cut, or the clock rules of `sec`. Verilator reads each text with the macro `SYNTHESIS`. A `port` line of the map gives a port of the subject its partner. A `child` line with the proof of its child pairs no state of the child, because the two children have two texts.
- **Two testbenches.** Each side gets its own Verilator build and its own testbench, so two sides with one module name need no rename. One stimulus file drives the two testbenches.
- **The start state.** Verilator gives each variable a random start value (`--x-initial unique`), with another seed on each side. The testbench then gives the bits of each `power-on`, `shared`, and `invariant` line one random value on both sides. A line can name a range, a list in braces, or a word of a memory. The names are the names of the map as paths of the text. With `names = true`, they come from the name maps `PREFIX.svnames`, as in `sec`. A `child` line gives each variable that Verilator keeps below its two instances one random value on both sides. Thus a design that needs a start value of 0 shows a mismatch. The value of a line has the width of the line, which the testbench prints with the option `+widths`. The testbench writes the complement of each value first, and then the value. Thus an asynchronous reset from a register acts where its start value is active, on both sides.
- **The reset.** The reset is active in each step before the first rising edge of the first clock. After that edge, an odd seed has an active reset in a step with a chance of 5 percent (the option `--reset-percent`). An even seed has no reset after cycle 0 and five times the cycles (the option `--cycles`), so it reaches deep states.
- **Inputs.** Each input gets a new random value in each step. For each seed, each input gets one of four chances to keep its value in a step. The chances are 0, 1/2, 7/8, and 63/64, so some inputs hold for many steps.
- **Clocks.** With one clock, a step is a half of a cycle, so an output that shows its clock differs. With more clocks, each clock changes with a chance of 1/2 in each step, as in the steps of `sec`. A step sets the clocks first, so a rising edge takes the inputs of the step before.
- **Outputs.** Each output with a partner compares in each step. The testbench drives each tied input with its value. It drives each free input with a new random value of the seed of Verilator in each step. It drives each input of a `same-clock` line with its clock. It does not compare an output of a `drop` line. It checks the value of each `constant` line in each step. An input of one side with no such line stops the run of the pair. An output of `after_reset` does not compare in cycle 0. Verilator gives each `x` one random value when it builds the model (`--x-assign unique`). Thus an `x` keeps that value for the whole run on each side. A select past the width, a division by 0, and a `parallel_case` also get one fixed reading.
- **A mismatch.** The line gives the cycle or the step, the output, the seed, and the two values. Verilator writes a waveform of each side up to the mismatch into a directory below `target/cosim/`, and the command prints it. Each pair first removes its old directory, so only the waveforms of a mismatch stay. The same seed gives the same run.
- **Results.** Each line has a tag. `AGREE`: `sec` gives `PASS`, and the simulation finds no mismatch. `FOUND`: an engine of `sec` gives a counterexample, and the simulation finds a mismatch. `MISSED`: an engine gives a counterexample, and the simulation finds no mismatch. `INFO`: `sec` has no result of an engine. `ERROR`: `sec` gives `PASS`, and the simulation finds a mismatch or cannot run. An `ERROR` line fails the run, also when the inventory lists it. The lines must equal `tests/inventory/cosim.txt`.
- **The teeth test.** A run of each pair also runs the table `DEFECTS` of `xtask/src/cosim.rs`. Each entry puts a seeded defect into a pair with a `PASS` of `sec`, in a copy of its subject or of its pair file. The pairs have two clocks, an asynchronous reset, a memory, a child, a slice, and a Silicon side. Each defect must give a mismatch. The pair `window_listed` with no defect must give no mismatch, because its sides differ only at its outputs of `after_reset` in cycle 0. Without its key `after_reset`, it must give a mismatch. A wrong result fails the run.
- **Evidence.** The first runs had four `ERROR` lines, and each one was a defect of the check, not of `sec`. Verilator rejects the names `cell` and `cross`, which are keywords. Verilator merged two equal registers of `memory_child_two`. A start value made a rising edge of a reset on one side only (`async_child_output`). With the fixes, each `PASS` of `sec` has no mismatch. The run finds `clock_data_one` and `clock_output_one`, the two old false `PASS` results. It finds 159 of the 175 counterexamples of an engine, and 50 of the 56 mutants. Six missed mutants change an output for one input value or in one rare state. Seven misses differ only at a `shared` or `invariant` line or at an input of a child, which `sec` checks and the simulation does not (for example `count_shared` and `proof_window`). The even seeds find the deep states of `muldiv_mutant` and `memory_child_write`. Three misses need another reading of an `x`. The pair `power_on_wide` has a line of 4,200 bits, and the run finds a difference in its high bit.
- **Time limits and cost.** Each build of Verilator has a time limit of 600 s, and each run of a testbench has a limit of 60 s. At a limit, the command kills each process of the run, and the line of the pair is an `ERROR`. Each side gets a Verilator build, and the builds run on each processor. On one compute host, the run of 349 pairs took 59 s to 72 s.

The check has these limits:

- No mismatch is no proof. Random inputs miss rare values and deep states, and an engine finds them. In an odd seed, the reset chance of 5 percent in a step gives about 20 cycles between two resets. An even seed has 2,500 cycles with no reset, and a deeper state needs more cycles.
- It trusts Verilator, the testbench, and the names of the map as paths of the text. A wrong path is an error of Verilator, and the pair does not run.
- It compares the outputs only. A difference of a `shared` pair or of an input of a child shows only when an output shows it.
- It reads each `x` as one fixed value of Verilator for a run. Thus it misses a difference that only another value of the `x` shows (`x_index_self`, `x_divide_register`, and `x_case_overlap`).

## Differential tests

`cargo xtask diff` runs the designs of `tests/core/corpus/` and `tests/source/corpus/`, and random designs from the generator of `core-ir`, with random inputs and random events. It sends each design to the Lean interpreter, to `silicon run`, and to `arcilator` on the Lean reference MLIR. Each tool starts from the all-zero state. A disagreement is a failure. The failure prints the design and the input vectors as a `run` file.

- Each domain `d` of a source design gives its reset `d$0rst` as a usual input.
- The generator gives a module with a clock 1 to 3 clock inputs. A register or a memory takes any clock of its module, and a child connects each clock to any clock of its parent.
- Each input line has an event field `ev=(...)` with a random subset of the clock inputs of the top: no edge, one edge, or simultaneous edges. The Lean interpreter and `silicon run` read it. The `arcilator` testbench raises the clocks of the event in one evaluation (core IR spec, section 8.2).
- The success line counts the random designs whose top has more than one clock. It also counts the steps of these designs with no edge, with an edge on some clocks, and with an edge on each clock. A test of `xtask` keeps the counts of the default seeds above the floors: 60 designs, 150 empty events, 200 partial events, and 140 full events.
- A corpus design with an extern prints `SKIP`. The interpreters reject it with `E014`.
- The defaults are the seed 1 and 200 random designs. Use `--seed` and `--count` to change them.
- A failure prints its seed. `cargo xtask diff --seed N --count 1` repeats it.
- LEC covers the emitted Verilog, so the differential tests use no Verilator (core IR spec, section 8.2).

## Source differential tests

`cargo xtask diff-si` has five modes. Use `--mode lift`, `--mode typed`, `--mode lists`, `--mode mutation`, `--mode budget`, or `--mode all`. The default is `all`, which runs the five modes in this order. The run stops at the first failure.

The lists mode is the typed mode with the list odds of `typed_lists` of `srcgen` (ADR 0054). There an arm joins the list of the arm before it in one draw of 2, not of 16. The typed mode keeps its low odds, because each program with a list leaves the keep-text tests of `srcgen`. Its success line counts the `typed programs with many lists`. The success line of both modes counts the programs with lists of patterns and the lists.

The lift mode lifts random core designs to source programs. The generator of `core-ir` runs with the source configuration, which makes only designs that have a source form. `lift` of the crate `srcgen` writes each design as a source program. A shape tape groups adjacent ports into tuple, array, and record ports. A core memory with a registered read becomes a source memory. The success line counts the designs with a memory, an aggregate port, an aggregate register, an aggregate wire, and more clocks. The core interpreter runs the original design with random inputs. It is the oracle.

- `silicon run` and `silicon-check run` run the source program. Both must print the `out=` lines of the core interpreter. `silicon elab` writes the core IR of the program, and `silicon-check validate` must print `ok`.

One lifted design in four has two or three clocks (front-end spec, section 11.4, slice 6b). The generator of `core-ir` with more clocks lets a register of one clock read a value of another clock. The source rejects that as a crossing (`S024`). Thus the lift mode joins two or three designs, each with one clock or none, below one core top. The top has a clock and then a reset for each part, and it connects no part to another part. `lift` writes that top with one domain for each clock:

- A domain has the name of its clock. Its reset is the port after the clock, as in the port layout.
- Each instance with a clock gets the map `with { clock = d }`. A part with no clock goes to the first domain.
- Each port gets `in d` with the domain of its instance. A group of adjacent ports stays in one domain.

The core interpreter runs the joined design, so it stays the oracle. Each input line gets an event from `gen::events` of `core-ir`. The event is empty, one edge, each edge, or any subset of the edges. The source line lists the reset of each domain, then the inputs, then the event field. The lift has these limits:

- The top of a design with more clocks holds only instances and their connections, and each child has one domain or none. Thus a lifted module with more domains has no register, no wire, and no memory of its own.
- The lift makes no `reset(d)` and no `Domain` value.
- Each line of a design with more clocks has an event field. A line with no field on such a top comes only from the typed mode.
- A design with one clock keeps lines with no event field, and it steps with the full event only.

The typed mode builds random typed source programs. The builder is `typed()` of the crate `srcgen`. A program has parameters, `const` items, `comptime` functions, helpers, `comptime if`, `comptime for`, and instances. It also has the forms of slice 2: static containers, records, strings, lists, functions with a `mut` formal, function values, and `diagnostic` statements. A function that runs a `diagnostic` is effectful. The builder calls it only at a statement of a module body. The typed mode checks these oracles of the front-end spec, section 11.4:

- `silicon-check validate` accepts the output of `silicon elab`.
- The probe `eval` gives the same value in the static evaluator of the generator, in `silicon eval`, and in `silicon-check eval`.
- `silicon cost` and `silicon-check cost` both exit 0 and print equal output.
- `silicon schema` and `silicon-check schema` print the text of `Program::schema()` of the generator, byte for byte. The generator writes the schema from the contracts spec, section 4. It gives the emitted name of the top, the domain `clock` and its reset for a clocked top, and each port in the port layout. A top port is a `Bool`, a finite integer, an enum, or `()`. An empty port stays in the schema as `(tuple)`.
- `silicon observe` and `silicon-check observe` print equal output, with no error line. The record lines equal `Program::records()` of the generator, byte for byte and in order. A line holds the line and the column of the `diagnostic` statement, the emitted module name, the call frames, the message `dK`, and the value, for example `(record 12 5 M1$2 ((call k0 30 19)) (string "d3") (int 5))`. Both front ends accept each program, so the records before an error line have no prediction. A frame is the call of a function with a `mut` formal. A function can call an earlier one. A record then has several frames, outermost first. A value is any static value. It is an integer, a Boolean, a string, a tuple, an array, a record, a list, a function value, or a finite integer. A module parameter can have the type `UInt[N]` or `SInt[N]`. Its argument is a plain integer or a conversion. Both give one instantiation and one emitted name (#188). The compare of the two outputs uses `compare_observe` of the crate `testkit`.
- The twin of the program gives the same `out=` lines as the program, in `silicon run` and in `silicon-check run`, on the same input lines. The twin writes out each comptime construct, so it has no static computation. The twin shows an error in the static part of the elaboration of each front end. It does not check the hardware semantics.

One program in two moves into a dependency. `Program::workspace()` of the crate `srcgen` gives the workspace: a root file, the package file, and the dependency map with the SHA-256 of the package file. The root file has a `DEPS` line, so each command of both front ends gets `--deps`. The root file holds a module with the name and the parameters of the top. That module instantiates the top of the package and forwards each port. The top selection, the input lines, and the twin thus stay those of the program in one file. The probe `eval` runs on the program in one file, because it names the items of the file scope. The other oracles run on the workspace. The records then carry the package prefix of ADR 0035, the package token, and the field `(file "<path>")` of section 8.2. The workspace also has these forms:

- The module of the root calls a function of the package with a `mut` formal of type `Int` that runs a `diagnostic`, if the program has one. The record of that call is in the package, but its frame is in the root, so the frame has no file field.
- In one workspace in two, the root instantiates the top of a second package `mid`. `mid` imports the package with its own alias table and forwards its top. This is a chain of two packages.
- The package name is `lib`, `axi`, or `dma2`. The path of the package file varies with it, and one path in three holds a space.
- Each program also gets a second workspace with an `extern module` in the root file and its entry in the map. The extern has the inputs `a` and `b` and the output `y`. The module of the root instantiates the extern, binds both inputs, and reads `y` into an output `ey`. The digest of the package draws the port type (`Bool`, `UInt[w]`, or `SInt[w]`), the `deps` form (`(y (a))`, `(y ())`, or no entry), and the reset name. An input that `y` does not depend on reads `y`. That is legal only if the check reads the listed inputs exactly. An extern with no domain has `domains()` and the entry `(clock) (reset)`. A top with no clock always gets one, and a top with a clock gets one in half of the programs. Only `validate --names` checks this workspace, with `cost` and the name map of both front ends. The interpreters reject an extern with `E014`, so the twin and `run` skip it.
- Each program also gets a third workspace with an attachment, from `Program::contract_workspace()`. The module of the root gets `conforms a::C0(...) using a::P0(...)`, and the map gets the `lean` entry of the package. The contract takes each parameter of the top that has a type of F55. The digest of the package draws the Lean namespace and the literals of the proof. It also draws whether the entry lists a Lean module. The Lean module is a comment, because the front end does not see the Lean constants. The generator makes no proof. Both front ends must print the line of `contract` that the generator predicts, and the predicted schema. They must agree on `cost`, and `validate` must accept the elaboration. An attachment has one domain or none.

The success line states that each program ran with its schema and an attachment. Then it has eight counts. The first two are the programs with a dependency and the programs with a frame from the root into it. The next three are the programs of each `deps` form of the extern. The last three count the externs by domain. They count the domain `clk`, no domain in a top with a clock, and no domain in a top with no clock.

The workspace has these limits. Each one keeps `srcgen` below its size limit (rule `srcgen-size`, #413):

- The workspace has no path of `std`.
- The root file holds only the module of the top, and the extern of the extern workspace. All items of the program stay in the package.
- A chain has two packages at most, and the second package holds only the forward of the top.
- A path of the map holds no non-ASCII character.

The input lines come from `lines()`. They follow the ports of the top. The reset of the domain is likely in the first cycle and rare after it, in both modes. Thus the state of a design lives for several cycles.

One program in four gets a top with two or three domains (front-end spec, section 11.4, slice 6b). The top `Doms` has the parameters of `M0` and the clause `domains(ea, eb)` or `domains(ea, eb, ec)`. It instantiates `M0` in one domain, with a map for a clocked `M0`. It forwards each port of `M0` with the loop of the wrapper and `in d`. Each domain gets inputs, a register, and an output, each with `in d`. The top can also have these forms:

- A wire with `in d` or with no annotation.
- A local that holds a domain, `let dml0 = eb;`. The annotations of a register and a wire, the maps, and `reset` then use the local. A port keeps the formal, which the schema names.
- `reset(d)` as the condition of an `if`, and the helper `dmh0` with a parameter of type `Domain` that reads `reset(d)`.
- The child `Ek0` with two formals and a map. The map can give both formals one domain.
- The combinational child `Ec0`. Each of its two outputs reads one input, so each path can be in another domain.

A value reads only values of its own domain, so the generator makes no mix and no crossing. The twin keeps the clause, the annotations, the maps, and the local. The predicted schema lists each domain, each event, each reset, and the domain of each port. An input line of such a top lists the reset of each domain, then the inputs, then an event field. One line in four has an empty event, and one line in four has the edge of one domain. The other lines have the edge of each domain. Half of the lines with the edge of each domain have no event field, which gives each domain an edge too. The success line counts the programs with two or more domains and the events of each kind.

A top with domains runs in one file. The workspaces forward a top with one domain or none, so a top with domains gets no dependency, no extern, and no attachment. Thus one typed seed in four has no check of a workspace. These forms of slice 6b have no generator. The corpus files of `tests/source/` are their only tests:

- A `mem` with `in d`, a valid `reset()`, and a helper that declares a resource with `in d`.
- An extern with domains or with a `crossing` field. The interpreters reject an extern (`E014`).
- A contract on a top with domains. The generator makes no proof (F67).
- The texts "Not a domain", "Domain mapped twice", "Reset without a default domain", and "Mixed domains". No generated program and no mutant has a mix. The kind `DropArg` makes `reset()` from `reset(d)` in the top frame of `Doms`. It predicts only the code `S024` of "Reset without a default domain", not the text.

The mutation mode changes one site of a typed program and sends the mutant to both front ends. `mutate` of the crate `srcgen` makes the mutant. The kind and the site come from the tape, so they shrink with it. The kinds are `Delete`, `Duplicate`, `Rename`, `DropArg`, `AddArg`, `Widen`, `ZeroWidth`, `Fault`, and seven kinds for `S008` and `S016`. A kind with no site gives way to the next kind. The seven kinds are:

- `Immutable` changes the `let mut` root of a `mut` actual to `let`. The prediction is `S008` if a named function, a `push`, or a `pop` has the root as its `mut` actual. A call through a function value gives no prediction. An assignment to the root gives no prediction, even with a named `mut` actual.
- `Window` changes an argument of a receiver call on a list to a `pop` of the receiver. The prediction is `S008` (pass 4). `ValueWindow` does the same in a call through a function value. Pass 5 finds that window when the call runs. The prediction is `S008` where the call always runs.
- `ArmEffect` and `TypeEffect` change a static operand of an arm, or a width, to a call of a function that runs a `diagnostic`. The mutant adds that function. The prediction is `S016`.
- `ArmMutation` and `TypeMutation` change the same sites to a call that takes a `let mut` static `Int` from before the site as its `mut` actual. The mutant adds a function with a `mut` formal. The prediction is `S016`, by the write-back.

A prediction of these four kinds holds only where the site always runs, in the top frame of a module. A site in a branch, a loop, a lazy operand, a helper, or a struct has no prediction. An arm counts as run only if the condition of its `if` is a port, a register, or the negation of one. The front ends fold any other condition that is static by value, and that `if` takes one arm.

- `silicon elab` and `silicon-check elab` run the mutant. The oracle is `agree` of `testkit`. Both must exit 0 with the same design, or both must exit 1 with the same first code, line, and column. Any other exit code is a failure.
- Where the pass order makes the first code certain, `srcgen` predicts it. It is a third trace. If both front ends agree on another code, the failure names `gen`.
- A mutant that holds a `diagnostic` call also runs `observe` in both front ends. The compare is `compare_observe` of `testkit`: the records before the error line must be equal, byte for byte, and the first error must agree. A difference is a failure that names the kind of the mutant and prints both outputs. The success line counts these mutants as `with records`. A mutant without `diagnostic` keeps the cheap compare.
- One draw in four of the mutation mode changes the workspace of a program whose top has one domain or none. `mutate_workspace` of the crate `srcgen` makes the top of the package private. Or it makes the root file import `q0`, which the map does not hold. Or it binds the input `a` of the extern to its output `y`, under the `deps` entry `(y (a))` or with no entry, so the design has a combinational loop. The generator predicts the first line of the report of both front ends. For the first two kinds, this line holds the code `S003`, the file, the line, and the column. It also holds the text of section 6.2, "Private item" or "Unknown dependency". For the loop, the line holds the code `S020` and the position of the `instance` statement of the extern, the first core node on the cycle. It holds no text, because the spec gives none. The text and the position come from the code of the generator, not from a front end. The prediction of the loop is a position, so both front ends must print a first line that starts with it. A longer column or another code fails. The text of the first two kinds must match the whole line. The kind comes from the site, one third each. Three seeds in four have such a top, so one seed in about 5 gets a mutant of a workspace. Of 256 seeds, each kind gets at least 10 mutants, about 16 on average, and a test of `xtask` checks it. The success line counts the three kinds. The reproducer of a mutant of a workspace also prints the package files and the map.
- Three draws in 16 of the mutation mode change the attachment of the third workspace, for a top with one domain or none. The proof path gets three parts, one part, or a first part that is no import alias. Or the map loses its `lean` entry. Or the first argument of the proof becomes the type `Bool`. The generator predicts the whole first line of the report. The first two kinds give `S003` in pass 3, with the text "Contract path" or "Contract without Lean modules". The third kind gives `S010` "Contract argument type" at the argument. The arguments evaluate at the start of the top instantiation, so this site always runs. Of 256 seeds, each of these kinds gets at least 5 mutants, and a test of `xtask` checks it. The success line counts the three kinds.
- A top with domains has no workspace. Thus the draws of a workspace and of an attachment, 7 of 16, give it a mutant of `S024`. One draw of its program mutants in four gives it a mutant of `S024` too. The site picks one of four kinds. A kind with no site gives way to the next kind. Of 256 seeds, each kind gets at least 5 mutants, and a test of `xtask` checks it. The seeds 1 to 100 of `just ci` draw each kind at least once. A second success line counts the four kinds. Of the seeds 1 to 256, 128 give a mutant of the program, 50 of a workspace, 41 of an attachment, and 37 of `S024`. Each kind changes the top frame of `Doms`, which always runs, and the mutant has no other error. Thus the generator predicts the whole first line of the report:
  - `Annotation` removes `in d` from an input, an output, or a register. The line has "Declaration without a domain" at the statement.
  - `Unknown` adds the entry `ez = ea` at the end of a map. The line has "Unknown domain of the child" at `ez`.
  - `Missing` removes one entry of a map. The line has "Missing domain map entry" at the `instance` statement, for the formal of that entry.
  - `Crossing` gives a register, an output, or an input of `Ek0` an input of another domain as its value. The line has "Crossing" at the `:=` statement. A wire and an input of `Ec0` pass their value to other nodes, so they are no site.
- Some errors of an attachment have no mutation kind. This is a gap. The corpus files of `tests/source/` are their only tests:
  - `S004` "Contract on an extern".
  - `S003` of a name of the body in an argument, and `S011` and `S016` of an argument. No resource is in scope in an argument, so `S005` does not occur there.
  - `S010` "Contract argument type" for a tuple of one element, also inside another value.
  - `S003` "Contract path" on the contract path. Only the proof path gets a mutant.
  - Each `S023` text of a `lean` entry.
  - The codes `C001` to `C008` belong to `certify`. The generator makes no proof, so it reaches none of them.
- Both front ends can accept a mutant, and the run counts it. The success line counts the mutants by code, for example `diff-si: 100 mutants agree (seeds 1 to 100): 88 rejected (S002 12, S003 30), 12 accepted, 90 with records`. Read it to see a drop in the rejections.
- The kinds reach `S008` and `S016`, but not all codes. Issue #130 tracks the codes of slice 1 that no mutation reaches yet. The mutation mode thus does not cover all rejections.

The budget mode checks the fuel and the depth on a typed program. `silicon cost` and `silicon-check cost` must agree, and the first line gives `total N`. Then `elab` runs in both front ends with these limits:

- `--fuel N` must succeed.
- `--fuel N - 1` must give `S015`.
- Each run compares the full report of the two front ends for `S015`. It also compares it for each code with a row in a message table of section 6.2.
- A random fuel from 1 to `N - 1` must give `S015`. It tests the order of the charges, which `cost` does not show.
- A random `--depth` from 1 to 8 must give the same outcome in both front ends. Success and `S015` are the only allowed outcomes. The success line counts both outcomes, for example `diff-si: 100 budgets agree (seeds 1 to 100): depth success 53, depth S015 47`. The tally counts outcomes only, and `S015` also comes from call depth and instantiation depth. The coverage test of `srcgen` shows that programs with containers have a value depth of 2 or more.

These rules apply to all modes:

- The defaults are the seed 1 and 100 cases for each mode. Use `--seed` and `--count` to change them. The count applies to each mode.
- `just ci` runs `diff-si` with the defaults.
- A failure prints its seed and its mode. `cargo xtask diff-si --mode MODE --seed N --count 1` repeats it. `MODE` is `lift`, `typed`, `lists`, `mutation`, or `budget`.
- A failure shrinks first. The shrink makes at most 256 test runs. A tooling error, for example a missing tool, stops the shrink and the run.
- A fault of the builder and a static name in a twin are tooling errors with the seed, not failures. The checks of the builder exclude both, so each is a defect of the generator.
- A failure prints a reproducer. In the lift and typed modes, the reproducer is a file for the `run` suite of `tests/source`, with a `// TOP` line and `// STEP` lines. In the lift mode, the outputs of the steps come from the core interpreter, and the failure also prints the core design. In the typed mode, the outputs come from `silicon-check run`, and the failure also prints the twin and the probe. A spawn or run error of `silicon-check run` is a tooling error with the seed, not a failure.
- In the mutation mode, the reproducer is a file for the `check` suite. It has the `// TOP` line, a `// mutation:` comment, the `// expected-error` directive from the Lean report, and the mutant. If `silicon-check` gives no report, a comment that tells why replaces the directive.
- In the budget mode, the reproducer is a file for the `budget` suite if the failing run is at the fuel `N` or `N - 1`, or if `cost` fails. The file has the `// TOP` line, the `// FUEL` line, and the program. A budget file checks only these runs. For a failure at a random fuel or at a random depth, the budget mode prints no budget file. It prints the failing command of each front end, the two outputs, and the program. The message names the flag and the value of the failing run.
- A disagreement in the mutation or budget mode is a finding, not a skip. Add the reproducer to the suite and fix the front end. A budget file goes to `tests/source/budget/`. The commands of a random fuel or depth become a test in `crates/driver/tests/cli.rs` that compares the front ends with `agree`. A failure of the typed mode is a defect of the generator or of a front end. If both front ends agree with each other and not with the generator, examine the failure. Do not fix the generator before you know the cause. The two front ends can share a misreading of the language (front-end spec, section 10.4). Lean is normative. A change of the language goes through the human gate.

## Later oracles

Fuzzing and translation validation join `just ci` in build step 2, when their oracles exist. See [the build order](../architecture.md).

- Translation validation: each compiler run emits the core IR as a `.sil` file. The Lean checker `silicon-check` confirms it.
