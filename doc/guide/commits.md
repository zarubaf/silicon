# Commits

This guide gives the branch, commit, and merge conventions. [The foundation spec](../design/2026-10-08-repo-foundation.md), section 7, is the source.

## Task lifecycle

1. **Issue.** The issue template has three fields: Goal, Done criteria (mechanical), and Area.
2. **Worktree.** Claude Code creates it at `.claude/worktrees/<branch>`. The branch name is `<type>/<issue>-<slug>`, for example `feat/42-core-ir-memories`.
3. **Work.** Temporary notes and plans go to `.scratch/`. Git ignores this directory, and it dies with the worktree. GitHub issues hold the status of the work.
4. **Pull request.** The pull request must pass `just ci` and the review before merge ([ADR 0033](../adr/0033-one-vendor-review-before-merge.md)). The orchestrator then rebase-merges it. History stays linear, and each commit stays separate.
5. **Cleanup.** The orchestrator deletes the worktree and the branch.

The repository has no merge queue. The orchestrator merges only after CI passes on the pull request.

## Commit rules

1. The format is Conventional Commits: `type(scope): subject`.
2. The type is one of `feat`, `fix`, `refactor`, `perf`, `test`, `docs`, `build`, `ci`, `chore`, `style`, `revert`.
3. The scope is a crate name or one of `lean`, `doc`, `adr`, `ci`, `xtask`, `design`. A commit can have no scope.
4. The subject is imperative and has 72 characters or fewer.
5. The body states why and what the change means. It does not list files.
6. One commit holds one logical change.
7. A breaking change uses `!` and a `BREAKING CHANGE:` footer. No check enforces the footer. This rule is advisory.
8. No AI attribution: no `Co-Authored-By` trailer for an agent, no `Claude-Session` trailer, no "Generated with" line.

Refactor first, then change behavior. Put the refactor in its own commit before the behavior change.

## Reverts and fixups

`commit-check` rejects the subjects that git writes for `git revert`, `git commit --fixup`, and `git commit --squash`:

- `Revert "<subject>"`
- `fixup! <subject>`
- `squash! <subject>`

Write a revert as `revert: <subject>`. Squash the fixup commits before the push.

## Checks

`cargo xtask commit-check` checks each commit in a range. CI runs it on each commit of a pull request. `just ci` runs it through `just commit-check`. Each violation prints its rule id:

| Rule id                        | Rejects                                                                                   |
| ------------------------------ | ----------------------------------------------------------------------------------------- |
| `commit-subject`               | A subject that is not a Conventional Commit, including revert and fixup forms             |
| `commit-scope`                 | A scope that is not in the allowed list                                                   |
| `commit-length`                | A subject with more than 72 characters                                                    |
| `commit-attribution`           | An agent `Co-Authored-By` trailer, a `Claude-Session` trailer, or a "Generated with" line |
| `commit-refactor-expectations` | A `refactor` commit that changes test expectations                                        |
| `commit-spec-impl`             | A commit that changes `lean/` and `crates/` together                                      |
| `commit-expectations-code`     | A commit that changes test expectations and non-test code together                        |

Test expectations are the paths that match one of these patterns:

- Any file with a path component `snapshots`.
- A Rust file named `tests.rs`, wherever it is.
- A Rust file whose name starts with `tests_`, wherever it is.
- A Rust file below any `tests` directory.
- Any file below a `tests/core/`, `tests/source/`, or `tests/inventory/` directory, at any depth.

A fix and its change to a `tests.rs` file go in two commits: the test commit has only test files. A `refactor` commit cannot change these files either. Other files below a `tests` directory are test code. They are not expectations, and they can go in either commit.

A test region holds tests inside a file that the patterns do not name. The test regions are:

- Each file below `lean/Silicon/Core/Test/` or `lean/Silicon/Source/Test/`.
- Each item with `#[cfg(test)]` in another Rust file, for example a `mod tests` block.

The two rules also read the lines of a test region. A value is a string literal, a number, an error code such as `S004`, `true`, `false`, or an assertion word (`assert…`, `#guard`). A commit removes a value when a removed line of a test region holds it. An added line of a test region of the same file can hold it again, and then the commit keeps it. A `refactor` commit must not remove a value. A commit that removes a value must not change non-test code. An added test does not remove a value, so a feature commit can add tests next to its code. A renamed helper or a new argument keeps each value, so a `refactor` commit can change these call sites in its tests. To change or delete a value, put the change of the test region in its own `test` commit after the code commit.

Each file below `tests/core/`, `tests/source/`, or `tests/inventory/` is an oracle: an input with its expectation. An addition, a deletion, or an edit of one of these files counts, whatever the line. A change to a `Cargo.toml`, such as a `[[test]]` entry, is non-test code and goes in its own commit. The suites find their files on their own.

## Frozen ADRs and API lists

An accepted ADR changes only in its `- Status:` line, and the status can become only `accepted, partly superseded by ADR NNNN` or `superseded by ADR NNNN`. To change a decision, write a new ADR. The rule `adr-frozen` compares each ADR with its text at the merge base with `origin/main`, and it skips when the clone has no `origin/main`. Each library crate lists its public items in `crates/<crate>/api.txt`. The rule `api-allowlist` fails when an item is public and not in the list, and when a list entry has no item. When the change is on purpose, run `cargo xtask api-list`, read the diff of the lists, and commit the lists with the change.

## Hooks

`lefthook` runs the git hooks. Nix pins it. Run `just setup` once in each clone to install them. `lefthook.yml` calls `just` recipes only:

| Hook         | Recipe            |
| ------------ | ----------------- |
| `pre-commit` | `just fmt-check`  |
| `pre-commit` | `just prose`      |
| `pre-commit` | `just clippy`     |
| `commit-msg` | `just commit-msg` |
| `pre-push`   | `just ci main`    |

The `pre-commit` hook runs `just prose` on the staged Markdown and Lean files, and `just clippy` when the commit changes a Rust file. It does not run `lake build` or the test suites. The hook has no bypass flag.

The `commit-msg` hook runs the message rules: `commit-subject`, `commit-scope`, `commit-length`, and `commit-attribution`. The rules for changed paths run in `commit-check` only.
