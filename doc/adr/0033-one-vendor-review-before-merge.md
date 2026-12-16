# 33. A fresh Opus reviewer reviews each branch before merge

- Status: accepted
- Date: 2026-12-16

## Context

[ADR 0009](0009-cross-vendor-review-before-merge.md) requires a review by a model from a different vendor before merge. A Codex review covered the branches of Claude, and an Opus review covered the branches of Codex. [ADR 0013](0013-continuous-architecture-review.md) and [ADR 0008](0008-nix-pins-toolchain.md) also name Codex.

The project now uses the models of one vendor. On 2026-12-16, the user removed the Codex review and the Codex settings from the repository.

## Decision

- No review by a model from a different vendor occurs.
- **Review before merge.** A fresh Opus reviewer subagent reviews each branch before merge. It gets the diff and the spec, not the reasoning of the author.
- One reviewer does this review. The review step of the Superpowers workflow dispatches it. The repository defines no role file and no new tool for it.
- The orchestrator rebase-merges a pull request only after CI passes and the review passes.
- This ADR replaces all of ADR 0009.
- In ADR 0013, the reviewer of an architecture review is a fresh Opus reviewer subagent, not a reviewer from a different vendor. One such reviewer does the milestone review. The other parts of ADR 0013 stay, also the human gate areas.
- In ADR 0008, the consequence about Codex has no replacement. [The agents guide](../guide/agents.md) gives the rules for the development shell of Claude Code.
- `cargo xtask review`, `just review`, `.codex/config.toml`, and the Codex plugin leave the repository.

## Consequences

- The author and the reviewer come from one model family. They can share blind spots. The loss of vendor diversity is an accepted risk.
- A shared blind spot in the code still meets oracles that do not come from a reviewer:
  - The Lean reference. The Lean front end and the Lean core are normative, and the shared test files compare the Rust tools with them.
  - Translation validation. LEC compares the emitted design with its core IR.
  - The differential suites. `just diff` and `just diff-si` compare the tools on random designs and programs.
- These oracles do not find an error that the spec and the two implementations share. The human gate areas of ADR 0013 and the independent oracles of the front-end spec cover that risk.
- The review stays advisory until a GitHub check exists. The pull request template has a checkbox for it.
- The rule of the review is the second item of the decision. A change of the reviewer needs a new ADR that supersedes this one. The agents guide changes with it.
