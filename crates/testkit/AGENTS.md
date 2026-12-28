# Testkit

## Purpose

The `testkit` crate holds the helpers that the test suites of the compiler share. It is a development tool. No shipped binary depends on it.

## Owns

This crate owns the parser of the directive `expected-error XNNN @+N` for both comment markers, and of the directives `TOP`, `DEPS`, and `LEAN`. It owns the parser of the report `error[XNNN]: L:C: message` and the check of the outcome of a `parse` or `elab` command. It also picks the binary under test and the checker. A helper runs a command with a given standard input. The agreement rule `agree` compares the outcomes of the two front ends. The suites and `diff-si` share it. The module `texts` reads the message tables of section 6.2 of the front-end spec. Its function `same_text` compares the full reports of the two front ends for a code with a row there. The source runners, the rule `spec-texts`, and `diff-si` share it.

It also owns one runner for each suite. The harness in `driver` is the table of suites. `root(tree, suite)` gives the folder `tests/<tree>/<suite>` of a suite. The runners are `core::{check, run, lower, corpus}`, `source::{parse, check, run, elab, budget, corpus}`, and `book::run`. `book::run` takes each `.si` and `.deps` file of `tests/source/book/`. An example goes to `source::run`, or to `source::check` if it has an `extern module`, and such an example has no `STEP` line. The `DEPS` line of an example must name each dependency map. An example without an `expected-error` must list each package file in its map, or the package directory of a member with a last `/`. A runner takes the path of the `silicon` binary and the path of a file. Each source runner runs the Rust front end and the Lean `silicon-check` on the file in one test. The oracle is equal output, and for a rejection the equal first code, line, and column. For a file with a `DEPS` line, the `check`, `run`, `elab`, and `budget` runners also run `names` in both front ends, and the two must agree (`agree`). For a file whose text holds `conforms`, these runners also run `contract` in both front ends, and the two must agree. If the file has `CONTRACT` lines, each front end must also pass `FileCheck` with the prefix `CONTRACT` on its output (slice 6a). An empty line passes only with `CONTRACT-NONE`, which then forbids a line. For a file whose design elaborates, the `check`, `run`, `elab`, `budget`, and `corpus` runners also run `schema` and `schema --lean` in both front ends, and the two must print the same text. `SCHEMA` lines and `ACTUAL` lines pin each text with `FileCheck`. A `check` file that expects a code `Cxxx` of the checker runs `schema --lean` in the place of `elab` (slice 6a). The `corpus` runner gives the name map of `silicon names` to `silicon-check validate --names`.

## Invariants

- Only `[dev-dependencies]` and `xtask` name this crate. Check: `cargo xtask check` (rule `workspace-dev-only`).
- A file has at most one `expected-error` directive. A second directive and a malformed directive are errors. A file has at most one `expected-message` line, directly after its `expected-error` line, and the `check` and `run` runners then compare the message in both front ends. For a code with a row in section 6.2, the `parse`, `check`, `run`, and `budget` runners require the same report in both front ends, also without `expected-message`. A `.si` file of the `check` suite has exactly one `TOP` line. Check: `cargo nextest run -p testkit`.
- A `.si` file has at most one `DEPS` line. Each source runner then passes `--deps` with its path, relative to the file, to each command of both front ends. The outcome and the report keep the file of a position in a dependency, so the front ends must agree on it. An `expected-error` with `@+N` or `@-N` matches only an error in the file itself. The form `expected-error XNNN @PATH:N` matches an error on the line N of the dependency file with the path `PATH` of the map. An `S023` of pass 0 prints without a file, so its directive names the line of the map with `@+N` or `@-N`. Check: `cargo nextest run -p testkit`.
- A `.si` file has at most one `LEAN` line. Its path names the directory of the Lean package of the file, relative to the file (`source::lean_package`). No suite uses it yet. Check: `cargo nextest run -p testkit`.
- `SILICON_BIN` names the binary under test, else the caller gives a default. `SILICON_CHECK` names the checker, else the Lean package output. Check: `cargo nextest run -p testkit`.
- The outcome check accepts only exit 0 and exit 1 with a valid diagnostic. A signal and every other exit code fail. Check: `cargo nextest run -p testkit`.
- The `elab`, `run`, `check`, and `budget` runners compare the records of `observe` in both front ends for each file whose text holds `diagnostic`. For `budget`, they run at the limit with the budget flags. A record line must be equal byte for byte. A final error line compares by code, line, and column (`agree`). If a file has `OBSERVE`, `OBSERVE-NEXT`, `OBSERVE-NOT`, or `OBSERVE-COUNT-N` lines, each front end must also pass `FileCheck` with the prefix `OBSERVE` on its `observe` output. Check: `cargo nextest run -p testkit`.
- Each suite root holds at least one file of the suite. Check: `cargo nextest run -p driver --test suites`. An empty root makes `datatest-stable` panic with "no test cases found".
- The code has no `unwrap`, no `expect`, and no panic on user input. Check: `just clippy`.

## Dependencies

This crate depends on the standard library and on `datatest-stable`, for the result type of the runners. It sits after `backend-circt` and before `driver` in the layer order. See [the testing design](../../doc/design/2026-10-10-testing.md).

## How to test

Run `cargo nextest run -p testkit`, then `just check` from the repository root.
