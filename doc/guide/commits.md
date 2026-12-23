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
| `commit-size`                  | A range with more than 1,500 changed lines and no exemption                               |

Test expectations are the paths that match one of these patterns:

- Any file with a path component `snapshots`.
- A Rust file named `tests.rs`, wherever it is.
- A Rust file whose name starts with `tests_`, wherever it is.
- A Rust file below any `tests` directory.
- Any file below a `tests/core/`, `tests/source/`, `tests/inventory/`, or `tests/sec/` directory, at any depth.

A fix and its change to a `tests.rs` file go in two commits: the test commit has only test files. A `refactor` commit cannot change these files either. Other files below a `tests` directory are test code. They are not expectations, and they can go in either commit.

A test region holds tests inside a file that the patterns do not name. The test regions are:

- Each file below `lean/Silicon/Core/Test/` or `lean/Silicon/Source/Test/`.
- Each item, statement, or expression with `#[cfg(test)]` in another Rust file, for example a `mod tests` block. A Rust file that does not parse or is not UTF-8 is a test region in full, and it is non-test code too.

The two rules also read the lines of a test region. Only these values count:

- A string literal or a character literal. A string that spans lines is one value. A changed, added, or deleted line inside it changes the value.
- A number, or an error code such as `S004`.
- The words `true` and `false`.
- An assertion word (`assert…`, `#guard`) or a test attribute (`test`, `ignore`, `should_panic`).

The scan skips comments, so an assertion that a commit puts in a comment is lost. The rule counts each value in the removed lines and in the added lines of the test regions of a commit. A commit loses a value when the removed lines hold it more often. These lines can be in different files, so a test that moves to another test region keeps its values. Thus a value that a commit removes in one place and adds in another place passes. A test that moves into a `tests.rs` file fails, because the path rule applies to that file. An added `ignore` or `should_panic` weakens a test, so it is a loss too. A `refactor` commit must not lose a value. A commit that loses a value must not change non-test code.

An added test does not lose a value, so a feature commit can add tests next to its code. A renamed helper or a new argument keeps each value, so a `refactor` commit can change these call sites in its tests. To change or delete a value, put the change of the test region in its own `test` commit after the code commit. The tests of the code commit then do not build or do not pass. The path rule for a `tests.rs` file has the same cost.

The rule is a heuristic, and the review still reads each change of a test. A changed name passes: for example `is_ok` to `is_err`, `Kind::A` to `Kind::B`, or a new expression of a `#guard` with the same literals. A swap of two expected values passes too.

These changes cause known false alarms. Put the change of the test region in a `test` commit after the code commit:

- A new test with `#[ignore]` or `#[should_panic]` in a `feat` commit.
- A change from `assert!(a == b)` to `assert_eq!(a, b)`.
- A literal argument that a commit removes from many test calls.
- A `refactor` commit that deletes a dead module with its tests.

Each file below `tests/core/`, `tests/source/`, `tests/inventory/`, or `tests/sec/` is an oracle: an input with its expectation. An addition, a deletion, or an edit of one of these files counts, whatever the line. A change to a `Cargo.toml`, such as a `[[test]]` entry, is non-test code and goes in its own commit. The suites find their files on their own.

## Size of a pull request

`commit-check` also counts the changed lines of the range as one change. The count is the added lines plus the deleted lines. It starts at the merge base of the base and `HEAD`, and it ends at `HEAD`. The limit is 1,500 lines. A range above the limit fails the rule `commit-size`. The message gives the count, the limit, and the five largest files. Then split the change into smaller pull requests.

Deleted lines count. Thus the removal of a large dead module needs an exemption. A file that only moves counts 0. A file that moves with an edit counts its changed lines.

These files do not count, because they are test data or a tool writes them:

- Each file below `tests/source/`, `tests/core/`, `tests/inventory/`, or `tests/sec/` at the root.
- Each file below a `snapshots` directory.
- `Cargo.lock`, `flake.lock`, and `lean/lake-manifest.json`.
- `crates/*/api.txt`.
- `crates/*/proptest-regressions/*`.

A file that moves with an edit does not count only when its old path and its new path are in this list. All other files count. Thus documentation counts. Test code counts too: a `tests.rs` file, a Rust file below a `tests` directory, and a test region inside a source file. This list is smaller than the list of test expectations, because a reviewer reads test code line by line.

Some changes have no good split. For such a change, state an exemption: add the trailer `Size-Exempt: #123 <reason>` to the message of one commit of the range. The value starts with the number of an issue, and the reason follows it. The issue lets a person find the cause of each exemption. The check then passes and prints the value. Git finds the trailer, so the line must be in the last paragraph of the message. A trailer with no issue or with no reason fails.

When the base is empty or all zeros, the range has no merge base. The rule then does not run, and the check prints one line that tells you so.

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
