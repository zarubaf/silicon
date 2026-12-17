# Package

## Purpose

The `package` crate holds the packages of the Rust front end. It comes after `srcgen` and before `parse` in the layer order. See [the front end design](../../doc/design/2026-10-09-frontend.md), section 4.4, and [ADR 0034](../../doc/adr/0034-packages-reach-the-compiler-as-a-dependency-map.md).

## Owns

This crate owns SHA-256 for the digest names of section 7.1. The Lean module `Source.Sha256` is the normative definition.

## Invariants

- The digest equals the test vectors of FIPS 180-4. Check: `cargo nextest run -p package`.
- The crate comes after `srcgen` in the layer order, so the generator cannot use its code. Check: `cargo xtask check` (rule `workspace-layers`).
- Non-test code has no `unwrap`, no `expect`, and no panic on user input. Check: `just clippy`.

## Dependencies

This crate depends on the standard library only. `elab` uses it for the digest names.

## How to test

Run `cargo nextest run -p package`, then `just check` from the repository root.
