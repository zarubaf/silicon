# Driver

## Purpose

The `driver` crate builds the binary `silicon`. It is the command-line front end of the compiler. The Lean tool `silicon-check` follows the same contract.

## Owns

This crate owns the commands `check`, `fmt`, `run`, `lower`, `verilog`, `parse`, `eval`, `cost`, `elab`, `observe`, `validate`, and `build`, the output bytes of each, and the exit codes. It owns no logic of the language: it calls `core-ir`, `backend-circt`, `package`, `parse`, `resolve`, `typeck`, and `elab`.

## Invariants

- Exit code 0 means success, and 1 means a design error. 2 means a usage error or an input or output error, and 3 means a defect of the elaborator. A defect prints its message on stderr. Check: `cargo nextest run -p driver`.
- A design error prints as `error[Exxx]: L:C: message` on stdout. Check: `cargo nextest run -p driver`.
- Each source command takes `--deps MAP`. These are `parse`, `eval`, `cost`, `elab`, `observe`, `validate`, `build`, and `run` with `--top`. Pass 0 (`package::check`) then runs in the order of design section 6.2. It reads the map file and checks the map. Then it reads the root file and the package files in index order, and checks the digests. A missing file and a file that is not valid UTF-8 are usage errors. A path of the map is relative to the directory of the map. Each of the passes 1 to 4 runs over all files in index order. An error in a dependency file prints the path of its file in the map: `error[Sxxx]: PATH:L:C: message`. An `S023` prints without a file. `validate` reads `OUT` after pass 0, as Lean does, and `build` gives the map to `silicon-check`. Check: the source suites with a `DEPS` line.
- `run` prints the `out=` lines before a bad input line, then exits with 2. Check: `cargo nextest run -p driver`.
- A missing CIRCT tool is a usage error with exit code 2, and the message names the tool. Check: `cargo nextest run -p driver`.
- `lower` and `verilog` read the file once, check it with Rust, and then give the same bytes to `silicon-check check`. They fail when it rejects them. A rejection prints the Lean error line and exits with 1. A missing or failing checker is a usage error that names `--no-validate`. `--no-validate` prints `not validated` on stderr. Check: `cargo nextest run -p driver`.
- `parse` prints the AST dump, or the first syntax error as `error[S0xx]: L:C: message` with exit code 1. `--syntax-depth N` sets the syntax depth from 1 to 65536, and another value is a usage error. The front end runs on a thread with a stack for the depth. If the machine cannot give the stack, the command exits with 2 before it parses. Check: `cargo nextest run -p driver`.
- `eval F.si EXPR` prints the serialization of the value, or the first error of the file, then of the expression, with exit code 1. `--fuel N` and `--depth N` take the digits of a natural number with one `_` between two digits, as `silicon-check` does. The output and the exit code equal those of `silicon-check eval`, and only the message text can differ. Check: `cargo nextest run -p driver`.
- `cost F.si --top T` prints `total <units>`, then one line `<emitted name> <units>` for each instantiation, sorted by name, or the first error with exit code 1. A top selection that is not a module name with literal arguments is a usage error. The lines equal those of `silicon-check cost`, with the charges of the lowering. Check: `cargo nextest run -p driver`.
- `elab F.si --top T` prints the canonical core IR, or the first error with exit code 1. `validate F.si OUT --top T` prints `ok`, or the first line that differs from `OUT`, or the first error of `OUT`, with exit code 1. `run F.si --top T` reads source vectors. The output and the exit code equal those of `silicon-check`, and only the message text can differ. Check: `cargo nextest run -p driver`.
- `observe F.si --top T` prints the records of `diagnostic` in evaluation order, one line each, and then the first error as `error[Exxx]: L:C: message` with exit code 1. It takes `--fuel`, `--depth`, and `--syntax-depth`. The records before an error stay. The output and the exit code equal those of `silicon-check observe`, and only the message text of an error can differ. Check: `cargo nextest run -p driver`.
- `build F.si --top T` writes `F.sil` and `F.sv` next to the source, or `PREFIX.sil` and `PREFIX.sv` with `--out PREFIX`. It prints `validated` or `not validated`, or the first error with exit code 1 and no file. Lean validates the elaboration of the same bytes, and the Verilog comes from the text that Lean checks. The command writes `PREFIX.sil`, then Lean validates, and then the backend runs and writes `PREFIX.sv`. `--no-validate` keeps this order without the validation. Each exit leaves at most the pair of one build, if no other build writes the same prefix at the same time. The write of `PREFIX.sil` removes an old `PREFIX.sv`, and a later failure, also of the backend, removes both files. An artifact is written to a `.tmp` file and then renamed, so no artifact is partial. If an artifact path or its `.tmp` file is the input file, by link or by spelling, the command touches no file. This is a usage error. A Lean rejection or mismatch is a defect of the Rust front end. The Lean line goes to stderr, the command deletes `PREFIX.sil`, and the exit code is 3. A missing or failing checker is a usage error that names `--no-validate`. An artifact path that is not writable is also a usage error. Both have exit code 2. Check: `cargo nextest run -p driver`.
- The code has no `unwrap`, no `expect`, and no panic on user input. Check: `just clippy`.

## Dependencies

This crate depends on `core-ir`, `backend-circt`, `package`, `parse`, `resolve`, `typeck`, `elab`, and `clap`. The tests also use `testkit`, as a development dependency only. The command `verilog` runs `firtool`, and the tests run `circt-verilog` and `FileCheck`, from the development shell. The files of `tests/core/lower/` hold `; CHECK:` lines for `FileCheck`. The variable `SILICON_CHECK` names the checker, else the search path finds `silicon-check`. The tests use `lean/.lake/build/bin/silicon-check`, which `just check` builds. It is the last stage of the pipeline.

## How to test

A fresh clone needs `lake -d lean build` (or `just check`) before `just test`. Run `cargo nextest run -p driver`, then `just check` from the repository root. The test target `suites` runs the file suites of `tests/` through `testkit`. A test name starts with the tree and the suite, for example `core::check::`. `cargo xtask lean-check` uses this prefix to select the `check` and `run` suites.
