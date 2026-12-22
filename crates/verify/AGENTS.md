# Verify

## Purpose

The `verify` crate holds the compositional contract verifier for Silicon. It comes after `backend-circt` and before `testkit` in the layer order.

## Owns

This crate owns strict opacity validation for `requires` and `ensures`, two-key content-addressed proof caching (`InterfaceHash` and `ProofKey`), standalone Lean 4 obligation emission, the persistent `silicon-check serve` JSON-RPC client, the opaque native 2-state bitvector engine, contract-checked simulation and fuzzing, and `.si` span diagnostic rendering.

## Invariants

- Every `requires` clause reads only input ports (including resets) and local contract `let`s (plus pure `let`s whose transitive dependencies stay inside those ports). Every `ensures` clause reads only input and output ports and local contract `let`s (plus pure `let`s over ports). Violations fail with `V002`. Check: `cargo nextest run -p verify`.
- `ChildContractView` carries no `stmts`, `regs`, or `invariants`. Parent Lean emission and parent verification never read child RTL. Check: `cargo nextest run -p verify`.
- `InterfaceHash` depends only on module name, ports, and canonical position-erased `requires`/`ensures`. `ProofKey` binds `InterfaceHash`, RTL body, invariants, child interface hashes, toolchain, and optional script digest. Check: `cargo nextest run -p verify`.
- The cache stores canonical deterministic certificates and verifies `proof_key`, `interface_hash`, and `toolchain` on lookup. Check: `cargo nextest run -p verify`.
- Non-test code obeys `[workspace.lints]`: no `unsafe`, no `unwrap`, no `expect`, no `println!`. Check: `cargo clippy -p verify --all-targets -- -D warnings`.

## Dependencies

This crate uses `core-ir`, `elab`, `num-bigint`, `package` (`sha256`), `parse`, and `syntax`. `driver` uses it for `silicon verify` and `silicon run --check-contracts`.

## How to test

Run `cargo test -p verify`, then `cargo xtask check` from the repository root.
