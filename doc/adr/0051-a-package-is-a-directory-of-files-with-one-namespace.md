# 51. A package is a directory of `.si` files with one namespace

- Status: proposed
- Date: 2026-12-26

## Context

A package is one file today. [Chapter 10 of the book](../book/10-packages.md) says so, and an `import` with a path of more than one part is `S004`. `lib/rocket/lib.si` has 3,007 lines and ten modules. The next unit of the port is several times larger.

The owner decided on 2026-12-26 in #840: "Start ADR, look at good languages how they handle this. This really needs to be more solid." The owner wants a module system that stays solid, not a patch that joins files. The standing direction of the owner applies to each choice below:

- orthogonal concepts, and one concept where two overlap;
- few keywords;
- a mistake must not be silent;
- a form that is useful beyond one design, with Rust and modern proof languages as the inspiration.

This ADR surveys how other languages structure source. It states the requirements of Silicon, works out five candidates on `lib/rocket`, and recommends one. It then gives the rules, three examples, and the slices.

### What exists today

An LSF job ran small sources in both front ends on `main` at `9a13ec15`. Both front ends gave the same result in each case. The other rows come from the code and the specs.

| Fact                                                      | Evidence                                                                                                                                                                                     |
| --------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| A package entry of the map names one file.                | The path `"counters/"` gives `S023` "the path `counters/` names no file" at the path, in both front ends.                                                                                    |
| A path of the map that names a directory fails as a read. | The path `"counters"` gives a usage error with exit code 2 in both front ends: "Is a directory" and "inappropriate type".                                                                    |
| The root is one file.                                     | A directory as the root argument gives the same usage error with exit code 2.                                                                                                                |
| An import has one part.                                   | `import counters::inner as c;` gives `S004` "Import path" at `1:16`, in both front ends.                                                                                                     |
| The order of items in a file has no effect.               | A module that uses a later `fn`, a later `const`, and a later `struct` elaborates.                                                                                                           |
| Functions can call each other in a cycle.                 | Two `comptime fn` that call each other elaborate to a constant.                                                                                                                              |
| A module cycle and a type cycle are `S019`.               | `A` instantiates `B`, and `B` instantiates `A`: "the instantiation of `A` depends on itself". Two structs that hold each other: "the specialization P is in progress".                       |
| Two items with one name are `S002`.                       | "`f` is already declared in this scope", at the second item.                                                                                                                                 |
| An error in a package file names the file.                | `error[S003]: counters/lib.si:3:63: ...`. An error of the root file has no path (`report_line` in `crates/driver/src/cli.rs`, `errorLine` in `Source/Cli.lean`).                             |
| A package file can be the root.                           | `names lib/rocket/lib.si --top 'RocketALU()' --deps lib/rocket.deps` gives `(module RocketALU root RocketALU () root 208 5)`. Pull request #834 uses this form for `sec`.                    |
| The name map names the file of each module.               | Field 5 is `"rocket/lib.si"` for a module of `rocket`, and `root` for the root.                                                                                                              |
| The file index of a position is the package identity.     | Lean: `Package.Token.ofFile`, and `Package.mark x.pos.file` in `Eval.lean` and `Eval/Spec.lean`. Rust: `PackageToken::of_file` and `InstantiationId::of_file` in `crates/elab/src/value.rs`. |
| Each file has one item table.                             | Rust: `walk::run` in `crates/resolve/src/walk.rs` pushes one table for each file. Lean: `Resolve.space` and `Resolve.scope`.                                                                 |
| No test expectation pins a digest of `lib/`.              | `git grep` finds the five digests only in `lib/*.deps`. No expectation holds an emitted prefix of a package of `lib/`.                                                                       |
| Lean can read a directory and a link.                     | `Source/Certify/Paths.lean` uses `readDir` and `symlinkMetadata`.                                                                                                                            |

The v0.1 proposal is input, not the specification. Its section 6 makes each file a source namespace, with `import pkg::module as local;` and a manifest of the exported namespaces. [ADR 0034](0034-packages-reach-the-compiler-as-a-dependency-map.md) kept one namespace for each package, and it gave a later default namespace the empty path. The proposal also says: "Imports cannot escape package roots, including via symlinks."

### Where the code lives

| Part                       | Lean                                                  | Rust                                                                        |
| -------------------------- | ----------------------------------------------------- | --------------------------------------------------------------------------- |
| Map grammar and path rules | `Package.packageEntry`, `Package.check`               | `crates/package/src/map.rs`, `check` in `check.rs`                          |
| Digests                    | `Package.checkDigests`                                | `Map::check_digests`                                                        |
| Workspace                  | `Package.Workspace`, `Package.workspace`              | `package::Workspace`, `Map::workspace`                                      |
| File reads                 | `Cli.loadInputs`, `Cli.withFiles`                     | `read_files`, `named_inputs`, `map_inputs` in `crates/driver/src/cli.rs`    |
| Item tables                | `Resolve.space`, `Resolve.scope`, `Resolve.resolve`   | `resolve_files` in `crates/resolve/src/lib.rs`, `walk::run`                 |
| Package of a file          | `Package.Token.ofFile`, the callers of `Package.mark` | `PackageToken::of_file`, `InstantiationId::of_file`, `Evaluator::item_text` |
| Error line                 | `Cli.errorLine`                                       | `error_line`, `report_line`                                                 |
| File field of the name map | `path? i.pos.file` in `Elab.lean`                     | `i.pos.file` in `crates/elab/src/eval/inst/design.rs`                       |
| Generator of packages      | none                                                  | `crates/srcgen/src/package.rs`, which writes `lib.si` packages              |
| `sec` side                 | none                                                  | `xtask/src/sec.rs`: a side with `deps` must be a `.si` file                 |

## Survey

The survey covers the unit of compilation, the map from files to namespaces, names across files, cycles, and what the build tool must know. Each row comes from the knowledge of the author, not from a test in this repository.

### Software languages

| Language    | Unit                                                                             | Files and namespaces                                                                                                | Names across files                                                                                                                                                 | Cycles                                                                    | What the build tool knows                                                                                                          |
| ----------- | -------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------- |
| Rust        | The crate: a root file and the module tree that `mod` declarations grow from it. | Each `mod m;` loads `m.rs` or `m/mod.rs`. A file is a module, but only a declaration adds it.                       | Private items are visible in their module and below. `pub(crate)`, `pub(super)`, and `pub` widen this. `pub use` re-exports.                                       | Free between the modules of a crate. Crates form a graph without cycles.  | `Cargo.toml` names the dependencies. The compiler finds the files through `mod`. `Cargo.lock` pins the versions and the checksums. |
| Go          | The package: one directory.                                                      | Each `.go` file of the directory is in the package scope. Each file repeats the `package` clause.                   | An exported name starts with a capital letter. Other names are visible in the whole package. Imports are file scope. An `internal` directory limits its importers. | Free inside a package. An import cycle between packages is an error.      | The directory and `go.mod`. No file list. `go.sum` pins a hash of each module.                                                     |
| Zig         | The file: a file is a struct type.                                               | `@import("x.zig")` gives the struct of the file as a value.                                                         | `pub` makes a declaration visible to an importer. Other declarations are file-private.                                                                             | Files can import each other in a cycle, because analysis is lazy.         | `build.zig`, a Zig program, names the root files. `build.zig.zon` pins a hash of each package.                                     |
| OCaml       | The compilation unit: one file `m.ml` gives the module `M`.                      | Each file is a module. An interface file `m.mli` is its signature. Submodules and functors nest inside a file.      | The `.mli` alone fixes what leaves the file. No keyword marks it.                                                                                                  | Units cannot form a cycle. The build must compile in a topological order. | `dune` takes all modules of a directory as a library. A wrapped library puts each module under the library name.                   |
| Standard ML | No file unit in the language.                                                    | Structures, signatures, and functors. A file is only text.                                                          | The signature of a structure hides its parts.                                                                                                                      | The top level is sequential, so a name must come before its use.          | CM or MLB files list the source files in order.                                                                                    |
| Haskell     | The module: one file.                                                            | The name `Data.Map` maps to the path `Data/Map.hs`.                                                                 | An export list selects the names. An import can name its module as a prefix, or select names.                                                                      | Forbidden, except through `.hs-boot` files.                               | The `.cabal` file lists `exposed-modules` and `other-modules` by hand.                                                             |
| Lean 4      | The module: one file, with its name from its path.                               | Namespaces are separate from files. `namespace N ... end N` opens a namespace in any file.                          | `open` brings names into scope. `private` hides a name outside its file. `protected` needs the full name even after `open`.                                        | The imports of files form a graph without cycles.                         | Lake derives the module from the path and builds each file on its own.                                                             |
| Swift       | The module: one build target.                                                    | All files of a target share one namespace. A file imports no other file of its target.                              | `open`, `public`, `package`, `internal` (the default), `fileprivate`, and `private`.                                                                               | Free inside a module.                                                     | SwiftPM takes the files of the target directory. Xcode lists each file in its project file.                                        |
| Kotlin      | The module: one Gradle or Maven unit.                                            | Each file declares its `package`, which need not match the directory.                                               | `public` is the default. `internal` is the module, and a top-level `private` is the file.                                                                          | Free inside a module.                                                     | The build file names the source directories.                                                                                       |
| Python      | The module: one file. A package is a directory.                                  | `__init__.py` makes a directory a package. Python 3.3 also permits packages without it.                             | A leading `_` is a convention, not a rule. `__all__` selects the names of a wildcard import.                                                                       | An import runs the module. A cycle can see a module before its end.       | `sys.path` gives a search path, and the first match wins.                                                                          |
| Java        | The class, inside a package.                                                     | Each file declares its `package`, and the directory follows the package. One public class has the name of its file. | `public`, `protected`, package-private (the default), and `private`. Java 9 modules add `exports`.                                                                 | Free between packages.                                                    | The class path, an ordered search path.                                                                                            |
| Scala       | The class and the package, as in Java.                                           | Scala 2 needed a package object for a definition outside a class. Scala 3 permits top-level definitions.            | As in Java, with `private[pkg]` for a named scope.                                                                                                                 | Free.                                                                     | sbt or Mill name the source directories.                                                                                           |

### Hardware languages

| Language               | Unit                                                                                       | Files and namespaces                                                                                       | Names across files                                                                                                | Cycles                                                | What the build tool knows                                                                                                         |
| ---------------------- | ------------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------- |
| SystemVerilog          | The compilation unit: a set of files that one tool run reads.                              | All modules share one global namespace. A `package` holds types, functions, and parameters, but no module. | `import pkg::*` and `pkg::x`. Each module of each file is visible everywhere. Macros of `` `define `` are global. | A package must come before each file that imports it. | A file list in the right order. `` `include `` pastes text. The `$unit` scope depends on whether files compile together or apart. |
| VHDL                   | The design unit: `entity`, `architecture`, `package`, `package body`, and `configuration`. | Each unit goes into a library, by default `work`.                                                          | `library ieee; use ieee.std_logic_1164.all;`. A package body hides its parts.                                     | A unit must come after the units that it uses.        | An analysis order, or a tool that computes it.                                                                                    |
| Chisel                 | A Scala class, inside a Scala package.                                                     | As in Scala. Hardware is a run of a Scala program.                                                         | As in Scala. The Verilog name is the class name, with a counter for each copy.                                    | As in Scala.                                          | sbt or Mill.                                                                                                                      |
| Bluespec SystemVerilog | The package: one file, with the name of the file.                                          | One package for each file.                                                                                 | `import P::*;` and an `export` list. `export P::*` re-exports.                                                    | Packages cannot import each other in a cycle.         | A search path with the option `-p`.                                                                                               |
| SpinalHDL              | A Scala class, as in Chisel.                                                               | As in Scala.                                                                                               | As in Scala. The Verilog name is the class name, with a suffix for each copy.                                     | As in Scala.                                          | sbt or Mill.                                                                                                                      |
| Amaranth               | A Python class.                                                                            | As in Python. Hardware is a run of a Python program.                                                       | As in Python. The output names come from the Python names, with a suffix for each copy.                           | As in Python.                                         | As in Python.                                                                                                                     |

### Regrets

- **Rust.** The 2015 paths confused users. A `use` path started at the crate root, and each other path started at the current module. A dependency also needed `extern crate`. The 2018 edition made each path start in the current scope, added `crate::`, dropped `extern crate`, and permitted `m.rs` next to a directory `m/`. Users still confuse `mod`, which adds a file, with `use`, which adds a name. `macro_rules!` has a textual scope, the one place where the order of items counts. A crate is a large unit, so an edit can compile much code again.
- **Go.** Go has a package scope with no file scope. Thus a helper of one file is visible in the others, and the authors accepted this. The order of `init` functions follows the order of the file names, so a rename can change the behavior. Build tags and file suffixes such as `_linux.go` make the set of files depend on the target. A capital letter marks an export, so a change of the export renames each use. The years before modules had no versions and no pins.
- **Zig.** Analysis is lazy, so an error in an unused function stays silent until a use. The build description is a program, which a reader must run to know the build.
- **OCaml.** A cycle between files is forbidden, so authors move shared types into a file of their own. Before `dune`, a library put its modules into one global namespace, and two libraries could clash. Makefiles once listed the files in the order of compilation. Each `.mli` repeats the types of its `.ml`.
- **Standard ML.** The order of the file list fixes the meaning, and each build tool has its own list format.
- **Haskell.** A cycle needs a `.hs-boot` file. The `.cabal` list of modules goes out of step with the directory, and a missing entry fails only at the link.
- **Lean 4.** The graph without cycles forces a definition into a low file, even when its topic belongs higher. Each `private` name is lost to other files, also to their proofs. Recent Lean versions add an opt-in module system with explicit public parts, because each edit of a file built its importers again.
- **Swift.** Swift 3 added `fileprivate` and gave `private` the scope of a block (SE-0025). Swift 4 widened `private` again (SE-0169). Many users see two file levels as one level too many. The project file of Xcode lists each file, and two branches that add files clash in it.
- **Kotlin.** A package need not match its directory, so a reader cannot find a file from a name.
- **Python.** An import runs code, so a cycle can see a half-built module. A local file `random.py` hides the standard module of that name, because the search path wins.
- **Java and Scala.** The class path is an ordered search path, and two copies of a class give the first match. Java 9 modules added `exports`, because package-private was not enough. Scala 3 deprecates package objects.
- **SystemVerilog.** Two libraries with a module `fifo` clash, because modules have no namespace. A wrong file order gives an error, or worse, another meaning through a macro. The scope `$unit` differs between tools.
- **VHDL.** The order of analysis needs a tool or a manual list. The default library `work` confuses new users.
- **Bluespec.** One package for each file forces a large file or many packages. The search path picks the first match.
- **Chisel, SpinalHDL, and Amaranth.** A counter or a suffix makes the Verilog names unique, so a name changes when another copy appears. A host program builds the hardware, so an import can run code.

### Lessons

The survey gives these properties of a solid system:

1. **One source of the file set.** The directory gives it (Go, SwiftPM, `dune`), or declarations in the source give it (Rust). A list by hand goes out of step: `.cabal`, Xcode, and the file lists of SystemVerilog.
2. **No order.** The meaning does not depend on the order of files, of compilation, or of items. Order causes regret in SystemVerilog, Standard ML, VHDL, OCaml makefiles, Go `init`, and `macro_rules!`.
3. **Free references inside the unit, no cycle between units.** Go, Rust, and Swift do this. A graph of files without cycles (OCaml, Haskell, Lean) forces a file of shared types and extra boot files.
4. **Few visibility levels with a clear unit.** "This package" and "exported" cover most needs (Go). Each extra level costs: `fileprivate` churned in Swift, and `pub(in path)` is rare in Rust.
5. **One obvious place.** Each item has one file, and each name has one meaning in its unit.
6. **No search path.** A dependency comes from a pin with a content hash: `go.sum`, `Cargo.lock`, and the hash of `build.zig.zon`. The first match of a path (Python, Java, Bluespec) causes regret.
7. **A digest over a sorted list of files.** Go hashes a module as the SHA-256 of sorted lines. Each line holds the SHA-256 of a file and its name. The hash of a Zig package also covers sorted paths and contents.
8. **No code at import, and a check of each item.** Python runs code at import, and Zig leaves unused code unchecked. Silicon already checks each item of each file (section 4.2 of the front-end spec).
9. **Hardware names need the identity of the package.** The global module namespace of SystemVerilog and the counters of Chisel cause regret. [ADR 0007](0007-mandatory-uniquification.md) and [ADR 0035](0035-grammar-of-emitted-module-names.md) already solve this in Silicon.

The causes of regret are the inverse. These are a list by hand, an order, a search path, too many levels, code at import, and a file graph inside one unit.

## Requirements

Silicon needs these properties. The candidates below must meet them.

- **R1. Size.** A library of several thousand lines holds hardware modules, functions, types, and constants. `lib/rocket` wants one file for each ported module with its helpers, and shared types such as the decode records.
- **R2. Generic modules.** A module with static parameters works across files, as in one file.
- **R3. Two visibility levels.** A public surface for the users, and helpers for each file of the package but for no user.
- **R4. A pin of the whole package.** The digest covers each file. The digest is a part of the emitted names and of the proof records. It does not depend on the order of a directory listing or on the host.
- **R5. Equal enumeration.** Both front ends find the same files in the same order. No order of the file system, no glob surprise, no link, and no clash on a file system that ignores case.
- **R6. A top in a package.** `silicon build` can build a module of a package with several files.
- **R7. Pairs.** A `sec` or `cosim` pair can name a module of a package as its top.
- **R8. The book.** Each example of the book is one file and stays as easy as now.
- **R9. Messages.** An error message names the file.
- **R10. No scripts.** No shell script and no build script (a repository rule).
- **R11. No silent mistake.** A file that is missing, extra, or changed stops the build with a message.
- **R12. Room.** Nested namespaces, re-exports, and editions can come later with no change of meaning for an existing package.

## Candidates

### The example: `lib/rocket` in eleven files

Each candidate splits `lib/rocket/lib.si` into these files. The line ranges are those of `lib.si` at `9a13ec15`.

| File            | Contents                                                                   | Lines today           |
| --------------- | -------------------------------------------------------------------------- | --------------------- |
| `types.si`      | `IntCtrlSigs`, the constants of `Consts.scala`, `CMD_*`, and `PMP_ENTRIES` | parts of 525 to 2,012 |
| `muldiv.si`     | `Phase`, `Operation`, `operation`, and `MulDiv`                            | 17 to 197             |
| `alu.si`        | `word_of` and `RocketALU`                                                  | 198 to 280            |
| `breakpoint.si` | `address_match` and `BreakpointUnit`                                       | 281 to 333            |
| `rvc.si`        | `Expanded`, the encoders, the quadrants, and `RVCExpander`                 | 334 to 524            |
| `pmp.si`        | `PmpEntry`, `Permissions`, `pmp_entry`, `pmp_hit`, and `PMPChecker`        | 525 to 621            |
| `ibuf.si`       | `IBuf`, which instantiates `RVCExpander`                                   | 622 to 731            |
| `arbiter.si`    | The cache records, their port functions, and `HellaCacheArbiter`           | 732 to 1,089          |
| `csr.si`        | The CSR constants and helpers, and `CSRFile`                               | 1,090 to 1,895        |
| `decode.si`     | The encodings, the decode tables, `decode`, and `decode_completed`         | 1,896 to 2,245        |
| `core.si`       | The pipeline helpers, `LLWBArbiter`, and `Rocket`                          | 2,246 to 3,007        |

Each section of today uses `b::`, the package `base`. Only the section of the core uses `u::`, the package `util`. `Rocket` instantiates six modules of other sections, and `IBuf` instantiates `RVCExpander`. The decode reads `CMD_SYSTEM` to `CMD_CLEAR` of the CSR section (`CSR_I = CMD_SYSTEM`, line 2,007). Thus the sections use each other in both directions through types and constants. Only the modules form a graph without cycles.

### A. The Go model: a package is a directory with one namespace

The map names the directory. Each `.si` file of the directory is a part of the package. All files share one item namespace, and `pub` exports from the package. No declaration in the source lists the files.

```text
// lib/rocket/core.si
// SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
import base as b;
import util as u;
pub module Rocket() {
    ...
    instance csr = CSRFile();                   // csr.si, no path
    ...
    let id_ctrl = decode_completed(id_inst);    // decode.si, no path
    ...
}
```

- **A name of another file.** `core.si` names `decode_completed`, `CSRFile`, and `FN_ADD` without a path or an import, as `Rocket` does today (lines 2,556 and 2,566).
- **A private helper.** `gate` in `csr.si` has no `pub`, so each file of `rocket` sees it, and no user does.
- **A user and a test.** `import rocket as r;` and `instance c = r::Rocket();`, as today.
- **The map.** `(package 2 "rocket" "0.1.0" "path+rocket" <digest> "rocket/" (aliases (base 0) (util 1)))`.
- **Grammar.** No change. `S004` "Import path" stays.
- **Resolver.** One item table for each package, and one alias scope for each file. Rust: `walk::run` and `Paths::tables`. Lean: `Resolve.space` and `Resolve.scope`.
- **Identity.** The package of a position comes from a table from file to package, not from the file index. This changes the callers of `Token.ofFile`, `PackageToken::of_file`, and `InstantiationId::of_file`.
- **Digest.** The SHA-256 of the sorted list of files, each with the SHA-256 of its bytes.
- **Cycles.** Free inside the package, as inside one file today. `S019` still rejects a module, a type, or a constant that depends on itself.
- **Incremental compilation.** The unit of a digest is the package. The front ends cache nothing today, so nothing changes.
- **Emitted names.** No change of the grammar. The prefix changes once, because the digest changes.
- **Guidance and tree rules.** No rule changes. `tree-spdx` already applies to each `.si` file below `lib/`, so each new file gets the license of its own upstream file.
- **Migration.** Each package of `lib/` keeps its `lib.si` and gets a path with `/`. The split of `rocket` moves text only, and it needs no new name.

### B. The Rust model: a root file declares its sub-namespaces

`lib.si` declares each file with a new word, for example `mod decode;`. Each file is a namespace. A new visibility level, for example `pub(package)`, gives a helper to the other files. The root re-exports the public surface.

```text
// lib/rocket/lib.si
mod types; mod muldiv; mod alu; mod breakpoint; mod rvc; mod pmp;
mod ibuf; mod arbiter; mod csr; mod decode; mod core;
pub use core::Rocket;   // a re-export

// lib/rocket/core.si
import base as b;
pub module Rocket() {
    instance csr = csr::CSRFile();
    let id_ctrl = decode::decode_completed(id_inst);
}

// lib/rocket/csr.si
pub(package) fn gate(c: Bool, x: UInt[32]) -> UInt[32] { ... }
```

- **A user.** `r::Rocket()` through the re-export, or `r::core::Rocket()`.
- **The map.** The path names `rocket/lib.si`, as today. The digest must cover each file that a `mod` reaches.
- **Grammar.** Two new forms: `mod NAME;` and `pub(package)`. A re-export `pub use`, or `pub import`, which is `S001` today. The word `module` names hardware, so the namespace needs another word.
- **Resolver.** A tree of namespaces, paths of three and four parts, and relative paths. The 2018 reform of Rust shows how many rules this needs.
- **Emitted names.** The `ModuleId` gets a namespace path. The grammar of [ADR 0035](0035-grammar-of-emitted-module-names.md) needs a new field, and the generator must predict it.
- **Cycles.** Free between the namespaces of a package, as in Rust.
- **Diagnostics.** `S004` "Path of four parts" goes away. New texts for a missing file, a file without `mod`, and a private namespace.
- **Migration.** Each name of another file needs a path, so the split changes many lines of the core.

### C. The Zig and OCaml model: a file is a namespace that a file imports

Each file is a namespace. A file imports another file of its package by name, as the v0.1 proposal describes. The package exports the files that a manifest lists.

```text
// lib/rocket/core.si
import base as b;
import rocket::decode as d;   // a file of the own package
import rocket::csr as c;
pub module Rocket() {
    instance csr = c::CSRFile();
    let id_ctrl = d::decode_completed(id_inst);
}
```

- **A private helper.** A helper needs `pub` to reach another file, and then each user sees it too. A third level is necessary, or the manifest hides whole files.
- **A user.** `import rocket::core as rc;` and `rc::Rocket()`.
- **Grammar.** No new word, but an import of two parts becomes valid, and a path of the own package needs a rule.
- **Cycles.** OCaml forbids a cycle between files, so `types.si` must hold each shared type and constant. Zig permits it, with lazy analysis.
- **Emitted names.** As in B: the namespace enters the `ModuleId`.
- **Migration.** Each file of `rocket` gets the imports of its neighbours, and each name of another file gets a prefix.

### D. A manifest: the map lists the files

The map lists each file of a package with its digest. The source does not change, and the namespace rules are those of A.

```text
(package 2 "rocket" "0.1.0" "path+rocket" <digest of the list>
  (files ("alu.si" <64 hex>) ("arbiter.si" <64 hex>) ... ("types.si" <64 hex>))
  (aliases (base 0) (util 1)))
```

- **Grammar of the source.** No change. The map grammar gets a `files` field.
- **The file set.** A new file that the list does not name is not compiled, and no message tells the author. Its items give `S003` only at a use. This is the drift of a list by hand (lesson 1).
- **Digest.** Each file has its own digest, so `sha256sum` alone gives each line.
- **Migration.** As in A, and each edit of a file changes one line of the map.

### E. The Lean model: files with explicit imports, namespaces apart from files

Each file is a compilation unit, and it imports the files of its package that it uses. A namespace is a block in a file, separate from the file.

```text
// lib/rocket/core.si
import rocket.decode;
import rocket.csr;
namespace Rocket { ... }
```

- **Grammar.** New words `namespace`, `open`, and `end`, and a second form of `import`.
- **Cycles.** The imports of files form a graph without cycles. Thus an item that two files use in both directions must move to a third file, such as `types.si` (lesson 3).
- **Incremental compilation.** Good: each file builds on its own. The front ends cache nothing, so this has no value today.
- **Emitted names.** A namespace path enters the `ModuleId`, as in B.

### F. A with subdirectories as nested namespaces

This is A now, and a later step makes each subdirectory a nested namespace with the path `rocket::csr`. It adds no rule today. Section 2 of the decision keeps room for it.

### Comparison

| Requirement                   | A                                 | B                                   | C                                       | D                                     | E                                       |
| ----------------------------- | --------------------------------- | ----------------------------------- | --------------------------------------- | ------------------------------------- | --------------------------------------- |
| R1. Size                      | Yes                               | Yes                                 | Yes                                     | Yes                                   | Yes                                     |
| R3. Two levels                | Yes, with `pub`                   | A third level `pub(package)`        | A third level or a manifest             | Yes                                   | `private` and `protected`               |
| R4. Whole pin                 | Digest of the list                | Digest of each reached file         | Digest of the list                      | Digest of the list                    | Digest of the list                      |
| R5. Equal enumeration         | Sort by bytes, no link, lowercase | Follows `mod`                       | Follows imports                         | The list                              | Follows imports                         |
| R11. No silent mistake        | Each file counts                  | A file without `mod` does not count | A file without an import does not count | A file not in the list does not count | A file without an import does not count |
| New keywords                  | 0                                 | 2 or more                           | 0                                       | 0                                     | 3                                       |
| Order or cycle limits         | None                              | None                                | A graph of files (OCaml)                | None                                  | A graph of files                        |
| Emitted name grammar          | No change                         | New field                           | New field                               | No change                             | New field                               |
| Lines of `rocket` that change | Moves only                        | Each name of another file           | Each name of another file               | Moves only                            | Each name of another file               |

## Decision

### 1. The recommendation: candidate A

A package is a file or a directory. A package directory holds `.si` files that share one item namespace. The reasons, against "solid" first:

- **No order.** The files sort by the bytes of their names, and the order of items has no effect, as today. Both front ends sort the same way.
- **One obvious place.** Each item has one file, and each name has one meaning in its package. A second item with one name is `S002`, with both files in the message.
- **Clear visibility.** Two levels: the package and `pub`. A user sees what `pub` exports, as today.
- **Reproducible digests.** The digest of a directory is the SHA-256 of a sorted list, as the `h1:` hash of Go. Standard tools compute it, and the host does not change it.
- **No silent mistake.** Each `.si` file of the directory is a member. A new file thus changes the digest and stops a stale build. A name that breaks the file rules stops the build too.
- **The rules fit on one page.** Section 3 holds them.

Then orthogonality and keywords:

- **Files and namespaces stay one concept.** A file is a unit of text, and the package is the unit of names. Nothing in the source names a file, so a file can move between packages with no edit.
- **No keyword and no contextual word.** The 31 keywords stay, as section 12 of the front-end spec requires.
- **The smallest change.** No grammar change, no emitted-name grammar change, and no new error code. The resolver gets one table for each package in place of each file.

Candidate B is the model of Rust, which the owner names as an inspiration. Its strength is the file-private default and nested namespaces. Its cost here is a new word next to `module`, a third visibility level, a re-export, and a new field in each emitted name. Section 2 keeps the room to add nested namespaces later, through subdirectories (candidate F).

### 2. What this ADR does not build

| Feature                       | Why not now                                                                                          | The room that stays                                                                                                                               |
| ----------------------------- | ---------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------- |
| Nested namespaces             | `lib/rocket` needs none, and they change the `ModuleId` and the emitted names.                       | Subdirectories are not part of a package. A later ADR can make each one a namespace `pkg::sub`, and `import pkg::sub as x;` is `S004` until then. |
| A file-private level          | Swift shows the cost of two file levels. A clash between helpers of two files is `S002`, not silent. | A later mark can narrow an item. No form uses it today.                                                                                           |
| Re-exports                    | A package has one namespace, so each `pub` item is already at the top.                               | `pub import` stays `S001`.                                                                                                                        |
| Conditional files             | Build tags of Go make the file set depend on the target.                                             | Each `.si` file of the directory counts, with no exception.                                                                                       |
| A registry and version ranges | Lattice owns them ([ADR 0006](0006-lattice-resolves-silicon-defines.md)).                            | The map keeps its fields. Lattice computes the digest of a directory.                                                                             |
| Tests inside a package        | `tests/source/lib/<package>/` holds them, and the suites find them there.                            | A subdirectory `tests/` of a package is not a part of it.                                                                                         |
| An edition field              | One edition exists ([ADR 0034](0034-packages-reach-the-compiler-as-a-dependency-map.md)).            | The map can get the field later.                                                                                                                  |

### 3. The rules

These rules complete section 11.6 and section 5.6 of the front-end spec.

**3.1 Package files and package directories.**

- A package entry has a path. A path that ends with `/` names a **package directory**. Each other path names a **package file**, as today.
- A path of a package directory has at least one part before the `/`. Its last part before the `/` is not `.`. The rules of today for `..` and absolute paths stay.
- The **root argument** of a command is a file or a directory. A directory is a **root directory**. The front end asks the file system whether the argument is a directory. It follows a link of the argument itself.

**3.2 File discovery.** The files of a package directory and of a root directory follow these rules:

1. The front end reads the entries of the directory itself, not of its subdirectories.
2. An entry whose name ends with `.si` is a **member**. Each other entry is not a part of the package, for example `README.md`, `tests/`, or `alu.si~`.
3. The name of each member matches `[a-z][a-z0-9_]*\.si`. Thus no two names differ only in case, and each name is ASCII.
4. Each member is a regular file. The front end reads its type without following a link, so a link, a directory, and a device are errors.
5. The directory has at least one member.
6. The members sort by the bytes of their names. This order is the **file order** of the package.
7. A member must be valid UTF-8, as each source file is today.

A violation of rules 3 to 5 or 7 is a usage error with exit code 2, as a missing file is today. The message names the path. Both front ends must give exit code 2, and the texts can differ.

**3.3 Files and names.**

- A package has one item namespace: the items of all its members. A member has no namespace of its own.
- Each member has its own import aliases. The scope of a member holds the items of its package and its own aliases. The prelude comes below, as today.
- An item of another member needs no import and no path.
- The alias table of the map belongs to the package. Each member can import each alias of the table.
- Two members can use one alias name for two different dependencies.
- The order of the members and the order of the items have no effect on the meaning.

**3.4 Visibility.** Two levels:

- An item without `pub` is visible in each member of its package.
- An item with `pub` is also visible to each importer of the package, through a path `a::x`.
- `pub` in the root package still has no effect. The top selection can name each module of each root file.

**3.5 Imports.** No import names a member or another part of the own package. `import x as y;` names a dependency of the alias table, as today. A path `a::x` names a `pub` item in any member of the package of `a`. An import with a path of more parts stays `S004` "Import path".

**3.6 Cycles.** Items of a package can name each other across members in any order, also in a cycle of function calls. The rules of `S019` still reject a module, a type, or a constant that depends on itself. A cycle between packages stays `S023` "Dependency cycle".

**3.7 Clashes.**

- Two items with one name in one member keep the text of today.
- Two items with one name in two members are `S002` "Item in two files". The error stands at the later item, in file order. The text names the file and the position of the earlier item.
- An import alias with the name of an item of another member is `S002` "Import alias and item", at the alias. An alias and an item of one member keep the text "Second import alias" of today.

**3.8 The digest.**

- The digest of a package file stays the SHA-256 of its bytes.
- The digest of a package directory is the SHA-256 of its **listing**. The listing has one line for each member, in file order. A line is the 64 lowercase hexadecimal digits of the SHA-256 of the bytes of the member, two spaces, the name, and LF.
- The digest covers the names and the bytes of the members. It does not cover the path of the directory, other entries, times, modes, the host, or the order of the listing of the file system.
- A user computes it with standard tools: `(cd lib/rocket && LC_ALL=C sha256sum -- *.si) | sha256sum`. The rules of 3.2 make the glob give the members in file order.
- The digest is the digest field of the `PackageId`. The emitted prefix keeps the grammar of [ADR 0035](0035-grammar-of-emitted-module-names.md).

**3.9 The dependency map.** The grammar does not change. Only the path of a package entry can now end with `/`. The `lean` and `extern` entries keep their form.

Before, `lib/rocket.deps` at `9a13ec15`:

```text
(deps
  (root (aliases (base 0) (util 1) (rocket 2)))
  (package 0 "base" "0.1.0" "path+base" 87cbd731b8c504bd2c45f6f1aca80ee98e4259b51cf4f4b0f49ef9d60e28581b "base/lib.si" (aliases))
  (package 1 "util" "0.1.0" "path+util" d5947c5c9f11b7c697ec20742552643ebc15a933f11f97242ca90ee2bf2779dd "util/lib.si" (aliases (base 0)))
  (package 2 "rocket" "0.1.0" "path+rocket" fb8086145f930ddd63a8d5b94828ffdf99c6110992940fd6cc681d3f5f4f9e7a "rocket/lib.si" (aliases (base 0) (util 1))))
```

After the split, with `<b>`, `<u>`, and `<r>` for the digests of the three listings:

```text
(deps
  (root (aliases (base 0) (util 1) (rocket 2)))
  (package 0 "base" "0.1.0" "path+base" <b> "base/" (aliases))
  (package 1 "util" "0.1.0" "path+util" <u> "util/" (aliases (base 0)))
  (package 2 "rocket" "0.1.0" "path+rocket" <r> "rocket/" (aliases (base 0) (util 1))))
```

**3.10 Top selection.** `--top` names a module of the root package, in any root file. Examples:

```sh
silicon build lib/rocket/ --top 'Rocket()' --deps lib/rocket.deps --out out/rocket
silicon elab tests/source/book/ch10/blink.si --top 'Blink()' --deps tests/source/book/ch10/blink.deps
```

A `sec` or `cosim` side can name a directory as its `file`, for example `file = "../../../lib/rocket/"` with `top = "CSRFile()"`.

**3.11 Files, positions, and messages.**

- Each file of a workspace has a file index. The root files come first, in file order. The members of each package follow, in index order and then in file order.
- A position holds the file index. The package of a position comes from a table from file index to package, not from the file index itself.
- The first error is the error at the least position, by file index, line, and column, as today.
- An error line names the file. A one-file root has no prefix, as today. A file of a root directory has its name, for example `csr.si:12:5`. A member of a package directory has the path of the entry and its name, for example `rocket/csr.si:12:5`.
- Field 5 of the name map follows the same rule. It is `root` for a one-file root, `"csr.si"` for a root directory, and `"rocket/csr.si"` for a package directory.
- `certify` refuses an output path that names a member of a package directory, as it refuses a package file today.

**3.12 Diagnostics.** No new code. These rows join section 6.2 of the front-end spec:

<!-- vale off -->

| Code   | Case                  | Message                                                                                                                                           |
| ------ | --------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------- |
| `S002` | Item in two files     | `{x}` is declared here and in `{f}` at {b}; rename one of the two items                                                                           |
| `S002` | Import alias and item | the import alias `{z}` is also an item of this package in `{f}` at {b}; rename the import alias or the item                                       |
| `S023` | Path without a file   | the path `{f}` names no file and no directory; give the path of a package file, such as `fifo/lib.si`, or of a package directory, such as `fifo/` |
| `S023` | Digest of a directory | the files of `{f}` have the digest {c}, but the map gives {l}; lock the packages again, or restore the files                                      |

<!-- vale on -->

The row "Path without a file" replaces the row of today. In the `S002` rows, `{f}` is the path of the other file as an error line prints it, and `{b}` is `line:column` in that file. In the `S023` rows, `{f}` is the path of the map entry, as today. The usage errors of section 3.2 have no row.

### 4. Three examples

**Example 1: a package directory.** The package `timer` of chapter 10 in two files. `timer/time.si`:

```si
// The package `timer`: the time value and the bounds of its digits.
pub struct Time {
    ones: UInt[4],
    tens: UInt[4],
}
const ONES: Nat = 10;
const TENS: Nat = 6;
```

`timer/seconds.si`:

```si
// The package `timer`: a counter of seconds from two dividers of `counters`.
import counters as c;
pub module Seconds() {
    input enable: Bool;
    output now: Time;
    output minute: Bool;
    instance ones = c::Divider(ONES);
    instance tens = c::Divider(TENS);
    ones.enable := enable;
    tens.enable := ones.tick;
    now := Time(ones.value, tens.value);
    minute := tens.tick;
}
```

The listing and the digest:

```text
$ (cd timer && LC_ALL=C sha256sum -- *.si)
6fc8f23bca9727f9d839cea43b17d6a3a5d0857ac80ddb3a05176a6ba1e51a9f  seconds.si
376f7aa985ff9278566154d30fd73bfe9afa62b10f7850172f67a40380dce1bf  time.si
$ (cd timer && LC_ALL=C sha256sum -- *.si) | sha256sum
f1d2d4628acd32cc93fe3a1a27441bf83a3a75f544ccec0d765ab158d58342a9  -
```

The map, and the root file `watch.si` of chapter 10 with no change:

```text
(deps
  (root (aliases (counters 0) (timer 1)))
  (package 0 "counters" "1.0.0" "path+counters" 7dae6572817d538bc3fa35513090f55e1452e39b80616816add91963bb89d0ce "counters/lib.si" (aliases))
  (package 1 "timer" "0.3.0" "path+timer" f1d2d4628acd32cc93fe3a1a27441bf83a3a75f544ccec0d765ab158d58342a9 "timer/" (aliases (counters 0))))
```

`seconds.si` names `Time`, `ONES`, and `TENS` of `time.si` without a path. `ONES` and `TENS` have no `pub`, so `watch.si` cannot name them. The one-file form of the same items elaborates in both front ends today, with the expected name map.

**Example 2: a root directory.** `blink/blink.si`:

```si
// The root directory `blink`: the top module.
import counters as c;
module Blink() {
    input enable: Bool;
    output on: Bool;
    instance phase = c::Divider(STEPS);
    phase.enable := enable;
    on := high(phase.value);
}
```

`blink/phase.si`:

```si
// The root directory `blink`: the step count and the test of the phase.
const STEPS: Nat = 4;
fn high(value: UInt[4]) -> Bool {
    return value >= 2;
}
```

```sh
silicon elab blink/ --top 'Blink()' --deps blink.deps
```

The root aliases of the map apply to each root file. `phase.si` needs no import, because it names no dependency. The output equals the output of one file with the same items, and both front ends give that output today.

**Example 3: the errors.** A third file `timer/clock.si` of Example 1:

```si
// A second declaration of the bound of the tens.
const TENS: Nat = 6;
```

The file order is `clock.si`, `seconds.si`, `time.si`. The later `TENS` is in `time.si`:

```text
error[S002]: timer/time.si:7:7: `TENS` is declared here and in `timer/clock.si` at 2:7; rename one of the two items
```

In place of `clock.si`, `time.si` gets the line `const c: Nat = 0;` as line 8:

```text
error[S002]: timer/seconds.si:2:20: the import alias `c` is also an item of this package in `timer/time.si` at 8:7; rename the import alias or the item
```

A file `timer/Clock.si` is a usage error, because its name has a capital letter. An edit of `time.si` after the lock gives `S023` "Digest of a directory" at the digest of the map.

### 5. The slices

Each slice stays below 1,500 changed lines outside test data, or it names #840 in a `Size-Exempt:` trailer. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`). The implementation of [ADR 0047](0047-a-register-can-have-no-reset-value.md) gives the order: the spec (`869423b6`), a spec fix after the review (`2b41d982`), Lean with its pins (`bb453251`, `7f1e89c8`), then Rust with its pins (`9e5d5368`, `90cc8201`).

1. **The spec.** One pull request with prose only:

   - Front-end spec: a departure of section 1 from v0.1 section 6. The rules of section 3 go into sections 5.6, 9.7, and 11.6, and the file field into section 7.1.
   - The rows of section 3.12 in section 6.2. The old text of "Path without a file" stays until the Lean commit changes it, because `spec-texts` compares it with the code.
   - The history of the front end: one decision row.
   - A `test` commit: the `lean`, `rust`, and `pin` lines of #840 in `tests/inventory/spec-texts.txt` for each new row.
   - Done: `just ci` passes, with `doc-sentence-lines` and `spec-texts --strict`. No file below `lean/`, `crates/`, or `tests/` changes, except the inventory lines.

2. **Acceptance.** The owner sets this ADR to `accepted`. The status of ADR 0034 becomes "accepted, partly superseded by ADR 0037 and ADR 0051", for its rule of one file. Done: only the status lines change.

3. **The refactor of identity.** `refactor(lean)`, then `refactor(elab)` and `refactor(resolve)`: a table from file index to package, used at each caller of `Token.ofFile`, `Package.mark`, `PackageToken::of_file`, `InstantiationId::of_file`, and `item_text`. The table is the identity today, so no expectation changes. Done: `just ci` passes with no change below `tests/`.

4. **The implementation.** One pull request with these commits, in order:

   1. `feat(lean)`, with these parts. The text of "Path without a file" changes in the same commit as its row.

      - `Package`: the path form, the listing, the digest, and the workspace with members.
      - `Cli`: `readDir`, the sort, the rules of 3.2, and the root directory.
      - `Resolve`: one table for each package, one alias scope for each member, and the two `S002` texts.
      - `Elab`: the file field of the name map.

   2. `test(lean)`: the pins of `Source/Test/` for the path form, the listing, and the texts.

   3. `feat(package)`, `feat(driver)`, `feat(resolve)`, `feat(elab)`: the Rust front end, one commit for each crate, in pipeline order. `crates/package/api.txt` follows the new public items.

   4. `test(package)` and `test(resolve)`: the Rust expectations in commits of their own.

   5. `test`: new directories in `tests/source/packages/` with their maps. They pin each row of 3.12, a cycle across members, and the file order. Tests of `crates/driver` cover a root directory and each usage error of 3.2. The inventory loses the gap lines of #840.

   Done: `just ci` passes. Both front ends give equal output for each new file.

5. **The tools.** `feat(xtask)`: a `sec` and `cosim` side can name a directory (`xtask/src/sec.rs`). `feat(srcgen)`: the generator writes some packages as two members, so `diff-si` covers the file order and the resolution across members. The rule `srcgen-size` must pass. Done: `just ci` passes, and a new pair with a directory side passes.

6. **The book.** Chapter 10 gets a section "A package with more than one file" with Example 1 and one error, under `tests/source/book/ch10/`. The list of departures loses "A package with more than one file". Done: `just ci` passes, with `book-examples`.

7. **The library.** One pull request with these commits:

   1. `refactor(lib)`: each `.deps` of `lib/` names `base/`, `util/`, `tilelink/`, and `soc/` as directories, with their new digests. Each `lib.si` stays.
   2. `refactor(lib)`: `lib/rocket/lib.si` splits into the eleven files of the example, with `git mv lib.si core.si` for the largest part. Each file gets the SPDX line of its upstream files. The README loses "A package is one file". This commit names #840 in a `Size-Exempt:` trailer, because it moves about 2,200 lines.

   Done: each line of `tests/inventory/sec.txt` stays, and the lib suite and `cosim` pass. The core IR stays equal: for each `pub` module of `rocket`, `silicon elab lib/rocket/lib.si --top 'M()' --deps lib/rocket.deps` before the split and `silicon elab lib/rocket/ --top 'M()' --deps lib/rocket.deps` after it give equal bytes. As the root, `rocket` has bare names, and `base` and `util` keep their prefixes, so `cmp` compares the full text.

**The size.** The `lean` entries of slice 6a are the nearest earlier change: `2c27d2f5` changed 170 lines of Lean, and `e4aca3e5` changed 258 lines of Rust. [ADR 0046](0046-a-receiver-call-can-name-its-function-by-a-path.md) changed 423 lines in 14 Lean files. The estimate, outside test data:

| Slice                   | Lines                      |
| ----------------------- | -------------------------- |
| 1. Spec                 | 200 to 300                 |
| 3. Refactor of identity | 100 to 200                 |
| 4. Lean code            | 350 to 550                 |
| 4. Rust code            | 350 to 550                 |
| 5. `xtask` and `srcgen` | 100 to 200                 |
| 6. Book                 | 100 to 150                 |
| 7. Library              | about 4,400, moves of text |

Slice 4 can pass 1,500 lines. Then it splits after `test(lean)`: the first pull request holds the Lean commits, and the second holds the Rust commits and the shared files of `tests/source/`. No shared file uses the form before the second pull request, so `main` stays green. Nobody measured these numbers on a draft.

## Consequences

- `lib/rocket` and the next units of the port can have one file for each ported module, with the license of its own upstream file.
- A user of a package sees no change: `import rocket as r;` and `r::Rocket()` stay.
- Each package of the book and of the tests keeps its file, its map, and its digest. Only a map that names a directory changes.
- The digest of a directory needs a pipe of two commands, or a later Lattice. The book shows the pipe.
- A helper of one member is visible in each other member. A clash is `S002`, and the author renames one helper.
- The file index of a position no longer names the package. Each site that read it as a package reads the table.
- A package has one namespace until a later ADR adds nested namespaces through subdirectories.

## Alternatives considered

- **B, the Rust model.** It needs a namespace word, a third level, re-exports, and a new field in each emitted name. A file without `mod` is silent.
- **C, a file as a namespace, as in v0.1.** A helper for two files must be `pub` for each user. Else the package needs a third level.
- **D, a list of files in the map.** A file that the list does not name is silent. Each edit changes one line of the map by hand.
- **E, the Lean model.** Three new words, and a graph of files without cycles that the decode and the CSR break.
- **Only package directories.** Each map of the tests and the book changes its digest. Chapter 10 loses its start with one file.
- **Imports in the package scope.** A deleted `import` in one file then breaks another file, far from the cause.
- **A digest of the joined bytes.** Two splits of one text then give one digest. But the file names show in messages and in the name map.

## Open

The owner questions, each with the recommendation and two forms:

- **(a) The scope of an import.** Recommendation: the member, as in Go.

  ```text
  member scope:  each file that uses `b::` has `import base as b;`
  package scope: one `import base as b;` in any file serves each file
  ```

- **(b) The one-file form.** Recommendation: keep it, so the book and 176 maps stay.

  ```text
  both forms:       "counters/lib.si" and "rocket/"
  directories only: "counters/" and "rocket/", with a new digest for each map
  ```

- **(c) The top of a package.** Recommendation: a root directory.

  ```text
  root directory:  silicon build lib/rocket/ --top 'Rocket()' --deps lib/rocket.deps
  dependency top:  silicon build --deps lib/rocket.deps --top 'rocket::Rocket()'
  ```

  The second form needs no root file, but the top gets a prefixed name, and the command line gets a new form.

- **(d) Subdirectories.** Recommendation: not a part of the package now, and nested namespaces in a later ADR.

  ```text
  now:   lib/rocket/csr.si is in `rocket`; lib/rocket/tests/x.si is in no package
  later: lib/rocket/csr/file.si is in `rocket::csr`
  ```

- **(e) A file-private level.** Recommendation: none.

  ```text
  none:          fn gate in csr.si and fn gate in core.si are S002 "Item in two files"
  file-private:  a mark keeps each gate in its file, and both names are valid
  ```

- **(f) The form of a file name.** Recommendation: `[a-z][a-z0-9_]*\.si`.

  ```text
  lowercase: alu.si, csr_file.si
  any name:  Alu.si, csr-file.si, with a rule against two names that differ only in case
  ```

- **(g) The split of `rocket`.** Recommendation: one pull request with `Size-Exempt:`, because each step is a move of text.

  ```text
  one pull request:    eleven files at once, about 4,400 changed lines
  several pull requests: muldiv, alu, breakpoint, and rvc first, below 1,500 lines each
  ```

Claims that this ADR did not verify:

- **The survey.** Each row comes from the knowledge of the author. No source of a language was read for this ADR.
- **Lean and names that are not UTF-8.** This ADR expects `readDir` to give such a name in a form that fails rule 3. Nobody tested it.
- **The sizes.** The estimates come from the commits of slice 6a and ADR 0046.
- **The order of `readDir` and `read_dir`.** Both can give any order. The rules sort, so the order has no effect, but no test shows the raw order.
- **The lesson of ADR 0047.** The task names a lesson of ADR 0047 on the commit order. This ADR reads it as the order of its commits in `git log`, above.

## Decisions that the owner must confirm

- A package is a file or a directory, and a map path that ends with `/` names a directory.
- All `.si` files of a directory are its members, with a lowercase ASCII name, as regular files, sorted by bytes. A violation is a usage error.
- A package has one item namespace. Imports belong to a member.
- Two visibility levels: the package, and `pub`.
- References across members are free. `S019` and the map keep their cycle rules.
- The digest of a directory is the SHA-256 of the `sha256sum` listing of its members.
- The root argument can be a directory, and an error names the file.
- No new keyword, no new error code, and no change of the emitted-name grammar.
- No nested namespace, no re-export, no file-private level, and no conditional file now.
- The slices are the spec, the acceptance, the refactor, the implementation, the tools, the book, and the library.
