# 34. Packages reach the compiler as a dependency map

- Status: accepted, partly superseded by ADR 0037 and ADR 0051
- Date: 2026-12-17

## Context

Slice 5 of the front end adds `import`, `pub`, and packages. [ADR 0006](0006-lattice-resolves-silicon-defines.md) says that Lattice resolves the packages and that Silicon receives a resolved dependency map. No Lattice tool exists in the repository yet. Thus no format of this map exists.

Issue #431 asked these questions about the input of the package graph:

- **Q1.** Which input gives the package graph?
- **Q2.** How many source namespaces does a package have in slice 5?
- **Q6.** Which code do the rules of the map give?
- **Q13.** Which Rust crate owns the map?

The user delegated the decisions on 2026-12-17, and each question took its recommended option. The architecture review of #350 and issue #430 corrected the layer of Q13.

## Decision

- Silicon defines the format of the dependency map. It is an S-expression file, as the core IR text and the serialization are. Each command takes it with the flag `--deps`. Lattice writes it later. Until then, a test writes it by hand.
- The map lists the aliases of the root and each package. From slice 5b on, it also lists each extern key. A package entry has an index, the name, the version, and the source identity. It also has the SHA-256 of the bytes of its file, the path of its file, and its own alias table.
- The root file comes from the command line. It has no entry and no `PackageId`.
- A package has one source namespace, one file, in slice 5. `import a as b;` names one dependency. A longer path is `S004`.
- A new pass 0 checks the map before the parse. A new code `S023` reports each rule of the map. The rules cover the syntax, the indices of the entries, one index for each `PackageId`, the aliases, and the cycles. They also cover the names, the versions, the paths, and the digests. The index order alone fixes the order of the files, so the entries need no sort. Pass 5 uses `S023` for the extern entries.
- A missing file and a file that is not valid UTF-8 stay usage errors with exit code 2.
- Pass 0 runs first. Each of the passes 1 to 4 runs over all files in index order before the next pass starts. Then the first file with an error wins.
- The cycle check is an iterative walk with its own stack, so a long chain of packages uses no call stack.
- A new crate `package` owns the map parser, pass 0, the code type of `S023`, the `PackageId`, and SHA-256. SHA-256 moves from `elab`. The crate comes after `srcgen` and before `parse` in the layer order: `core-ir < syntax < srcgen < package < parse`. This adds a layer to the list of [ADR 0012](0012-front-end-layer-order.md), so this ADR partly supersedes it.
- `Pos` with a file index moves from `parse` to `syntax`, so pass 0 has a position type.

## Consequences

- Silicon resolves no version, as ADR 0006 requires. Lattice adopts the format of the map.
- Lean needs no TOML parser. Both front ends already read S-expressions.
- A stale lock is a user error with a code, a position, and a fix, not a usage error.
- `srcgen` comes before `package`, so the generator cannot import the serialization of a `PackageId` that it checks ([ADR 0018](0018-source-generator-crate.md)).
- A later default namespace has the empty path, so the names of slice 5 stay valid when source namespaces come.
- A second edition adds an edition field to the map. Slice 5 has one edition and no such field.
- The front-end spec records these points in decision rows F40, F41, and F44, and in sections 4.4 and 11.6.
