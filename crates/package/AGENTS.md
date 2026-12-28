# Package

## Purpose

The `package` crate holds the packages of the Rust front end. It comes after `srcgen` and before `parse` in the layer order. See [the front end design](../../doc/design/2026-10-09-frontend.md), section 4.4, and [ADR 0034](../../doc/adr/0034-packages-reach-the-compiler-as-a-dependency-map.md).

## Owns

This crate owns SHA-256 for the digest names of section 7.1, the workspace of section 9.7, and the `PackageId`. `PackageId::serialize` gives the package token of section 7.1. It owns the dependency map of section 11.6 with its own lexer and parser. It also owns the checks of pass 0 and the code `S023` (section 6.2). The Lean modules `Source.Sha256` and `Source.Package` are the normative definitions. The crate reads no file: the driver reads the map and the package files and gives their bytes. The `lean` entries of slice 6a come after the package entries of the map, and the extern entries of slice 5b come last. The workspace carries the extern entries by key.

## Invariants

- The digest equals the test vectors of FIPS 180-4. Check: `cargo nextest run -p package`.
- The digest of a package directory is the SHA-256 of its listing (`listing`), as Lean `Package.listing`. `is_member` and `member_form` give rules 2 and 3 of the discovery of section 11.6. Check: `cargo nextest run -p package`.
- Each `S023` of pass 0 has the code, the position, and the text of Lean `Package.check` and `Package.checkDigests`, in the order of section 6.2. The checks of the `lean` entries come after the package entries, then the four extern checks. The digests of the Lean modules come after those of the package files. The tests hold the maps of the Lean tests. Check: `cargo nextest run -p package` and the source suites.
- Pass 0 is linear in the bytes of the map. The cycle check is a depth-first walk with its own stack, so a long chain of packages uses no call stack. The test counters of `counters.rs` count the work of pass 0. `tests_scaling.rs` keeps it within a constant times the bytes of each map of `tests/source/scaling/` and of a chain. Check: `cargo nextest run -p package`.
- `mark` puts the mark of its package before the name of an item of a package, as Lean `Package.mark`. The mark is U+0001, the number of the package, and U+0002. `Workspace::table` gives the package of each file. The root has no mark. `Workspace::expand` replaces each mark in a message with a prefix. The prefix has the lowest level that tells the packages apart: the name, then `@` and the version, then the source. The rest of a cut mark prints nothing, and the text after it stays. The lexer rejects each control character, so a source text holds no mark. Check: `cargo nextest run -p package`.
- The crate comes after `srcgen` in the layer order, so the generator cannot use its code. Check: `cargo xtask check` (rule `workspace-layers`).
- Non-test code has no `unwrap`, no `expect`, and no panic on user input. Check: `just clippy`.

## Dependencies

This crate uses `syntax` for the position `Pos`, the identifier rule, the keywords, and the prelude type names, and `core-ir` for the core keywords of an extern name. `elab` uses it for the digest names, `resolve` for the workspace, and `driver` for pass 0.

## How to test

Run `cargo nextest run -p package`, then `just check` from the repository root.
