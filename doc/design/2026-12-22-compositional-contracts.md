# Compositional contracts and unified verification engine

- Status: draft (prototype)
- Date: 2026-12-22

## 1. Purpose and scope

This design describes a prototype evolution of Silicon inspired by Rattle. Modules carry first-class behavioral contracts on their interfaces. Proofs compose strictly through child interfaces, and representation transport simplifies equivalence proofs. A persistent Rust-to-Lean engine removes CLI stitching and temp files. Two-key content-addressed caching keeps parent proofs valid when a child changes only its internal RTL.

The prototype preserves Silicon's synchronous, 2-state semantics and keeps the Lean 4 normative specification as the single source of truth. Existing `conforms ... using ...` attachments and `silicon-check certify` remain untouched.

## 2. First-class inline contracts and opacity

### 2.1 Syntax

Modules may declare contract clauses inside the module body:

```silicon
requires <bool-expr>;
ensures <bool-expr>;
invariant <bool-expr>;
```

Each clause parses as `Stmt::Contract { pos, kind, cond }`, resolves in the module scope, pre-checks in `typeck`, and elaborates in `elab` as a `Bool` expression.

### 2.2 Clean RTL erasure

Elaboration records lowered contracts on `Lowered::contracts()` in a side table alongside `Lowered::design`. Temporary `let` bindings created while lowering a contract expression stay inside `LoweredContract::lets`. `Lowered::design` contains no contract statements, so `.sil` output and `backend-circt` Verilog are byte-for-byte identical with or without contracts.

### 2.3 Strict module opacity

`crates/verify::opacity` enforces two invariants before any proof runs:

- `requires` clauses reference only input ports and resets (never outputs, registers, wires, memories, or child outputs).
- `ensures` clauses reference only input ports, resets, and output ports (never internal registers, wires, memories, or child outputs).
- `invariant` clauses may reference internal registers and ports.

When verifying a parent module, each child instance enters as an opaque `ChildContractView` holding only its ports, `requires`, `ensures`, and `interface_hash`. Child `stmts`, registers, and invariants never appear in the parent verification unit.

`extern module` declarations may declare `requires` and `ensures` (but not `invariant`). Elaboration lowers them into `Lowered::contracts()` under the extern core name and erases them from `Lowered::design`. Parents prove each extern `requires` at the call site and assume each extern `ensures`. Passing `--emit-sva <file>` emits non-synthesizable `` `ifndef SYNTHESIS `` SVA checkers and `bind` directives for every module and extern with `requires` or `ensures`.

### 2.4 Executable contract simulation and fuzzing

`ContractSim` wraps `core_ir::interp::Sim` to evaluate `requires`, `invariant`, and `ensures` at every cycle during simulation. `fuzz_contracts` runs deterministic seeded input streams that satisfy `requires` across reset and N cycles, reporting the first violation with its cycle and `.si` source position.

## 3. Equivalence and representation transport

`lean/Silicon/Contract/Transport.lean` defines cubical-style equivalence helpers without leaving Lean 4's kernel:

- `WireEquiv α β` bundles `toFun`, `invFun`, `left_inv`, and `right_inv` with `refl`, `symm`, `trans`, `prodCongr`, `prodSwap`, `prodAssoc`, `unitRight`, and `packBitVec`.
- `SchemaEquiv σ₁ σ₂` lifts wire equivalences across inputs, outputs, and reset predicates.
- `Spec.transport`, `Machine.transport`, `Cycle.transport`, `ModuleContract.transport`, and `SatisfiesContract.transport` move proofs across isomorphic representations.
- `RetimedCycle latency S A` states output stream equivalence between a pipelined hardware machine and a single-cycle specification up to `latency` cycles.

## 4. Unified Rust and Lean 4 engine boundary

`crates/verify` defines a `VerificationEngine` trait with two backends:

- `LeanDaemonEngine`: spawns a persistent `silicon-check serve` worker over stdio line-delimited JSON-RPC. During `handshake`, the worker checks protocol version `1` and the Lean version. It checks emitted Lean modules in memory with `Lean.Elab.processHeader` and `Lean.Elab.IO.processCommands`. It replays each new constant with `Certify.replay` and returns structured results with zero temp files. Its axiom audit allows the base policy and typed `bv_decide` LRAT reflection axioms (`verifyBVExpr _ _ = true`). It rejects `sorryAx`, user axioms, and `native_decide`. Existing `silicon-check certify` stays strictly on the base policy (`propext`, `Quot.sound`, `Classical.choice`).
- `NativeBvEngine`: exact 2-state bitvector checker implementing strict child opacity by quantifying over all child outputs satisfying `Child.ensures`. It performs exhaustive checks when total free bits are at most 14 (`NativeExhaustive`) and deterministic seeded sampling with boundary vectors for wider modules (`NativeBounded`).

`lean/Silicon/Contract/Actual/Opaque.lean` and `lean/Silicon/Contract/Proof/Opaque.lean` bridge opaque child views to the normative `Silicon.Core.Semantics` model. They define `checkOpaqueK_sound`, `constChildren`, `opaque_solution_eq`, `silicon_kernel_rfl`, `step_outVal_eq`, `step_nextReg_eq`, `satisfiesContract_of_step`, and kernel-reducible schema bridge helpers (`schemaInVal`, `schemaEvent`, and `schemaOutTuple`). `lean/Silicon/Contract/Proof/Hierarchy.lean` adds `PortContract`, `ComponentSatisfies`, `OpaqueModuleObligations`, `opaque_module_sound`, `hierarchical_satisfies`, and `hierarchical_step_trace_ensures` over `Core.Semantics.step` for nested modules and externs.

Every proof result carries an explicit `EvidenceMode`:

| Mode               | Meaning                                                            |
| ------------------ | ------------------------------------------------------------------ |
| `LeanKernel`       | Checked by the Lean 4 kernel through `silicon-check serve`         |
| `NativeExhaustive` | Exhaustively checked across all bitvector inputs and child outputs |
| `NativeBounded`    | Checked on deterministic boundary and random bitvector samples     |
| `Unproved`         | Skipped explicitly with `--unproved`                               |

Failures map directly back to `.si` source spans through `diag.rs`, showing the failing line, caret underline, contract clause, and concrete signal counterexample.

## 5. Two-key content-addressed proof caching

Each `OpaqueModuleUnit` computes two deterministic SHA-256 keys:

1. `interface_hash` (`silicon-iface-v1`): covers canonical port signatures and position-erased canonical `requires` and `ensures` ASTs. It excludes internal RTL, registers, wires, invariants, and child implementations.
2. `proof_key` (`silicon-impl-v1`): covers `interface_hash`, canonical module RTL body, canonical `invariant`s, sorted `(inst_name, child_interface_hash)` pairs, the toolchain fingerprint, and any external proof script digest.

The cache stores deterministic S-expression certificates at `<cache-dir>/v1/<proof_key>.cert` using atomic write-and-rename. Changing a child's internal RTL without altering its contract changes only that child's `proof_key`. The child's `interface_hash` stays unchanged, so all upstream parent and SoC proofs remain cache hits.

## 6. Automated and agent-friendly proof workflow

`lean_emit.rs` emits one standalone, context-minimal `.lean` file per module with `-- @silicon-span <file>:<line>:<col> <obligation_id>` markers. Each file emits the canonical `Silicon.Core.Design` (with child instances turned into `Decl.ext` carrying `deps`), proves `design_checked` via `checkOpaqueK_sound (by decide +kernel)`, and proves RTL evaluation equations via pure kernel `Eq.refl` (`silicon_kernel_rfl`). Child `requires` obligations follow a topological order over combinational dataflow edges and assume only strictly earlier children's `ensures`. Reset invariant proofs omit child `ensures`. Routine combinational and single-cycle obligations prove over `Silicon.Core.Semantics.step` with `bv_decide`. Flat schema-fitting modules also emit `SatisfiesContract (Actual.machine ...)`. Multi-cycle temporal invariants and SoC composition stay cleanly separated in `Silicon.Contract.Compositional` and `Silicon.Contract.Proof.Hierarchy`. Parallel agents can author and verify independent module proofs using only a module's contract and its children's opaque interfaces.

This removes `lean_emit.rs` from the RTL-semantics trust boundary: if the emitter changes an RTL expression, the Lean kernel rejects the `silicon_kernel_rfl` lemma. Contract clause AST translation from lowered expressions to Lean remains follow-up work. External Verilog IP needs separate checks, for example with the SVA monitors that `--emit-sva` emits.
