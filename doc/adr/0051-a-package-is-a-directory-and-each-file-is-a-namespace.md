# 51. A package is a directory of `.si` files, and each file is a namespace

- Status: proposed
- Date: 2026-12-26

## Context

A package is one file today. [Chapter 10 of the book](../book/10-packages.md) says so, and an `import` with a path of more than one part is `S004`. `lib/rocket/lib.si` has 3,007 lines and ten modules. The next unit of the port is several times larger.

The owner decided on 2026-12-26 in #840: "Start ADR, look at good languages how they handle this. This really needs to be more solid." The owner wants a module system that stays solid, not a patch that joins files. The standing direction of the owner applies to each choice below:

- orthogonal concepts, and one concept where two overlap;
- few keywords;
- a mistake must not be silent;
- a form that is useful beyond one design, with Rust and modern proof languages as the inspiration.

The first draft of this ADR recommended one flat namespace for each package. The review measured the items of `lib/rocket` and found that a flat namespace moves the problem of flat names from ports to items. The owner then decided on 2026-12-26:

- **H. A namespace for each file.** The owner rejects the flat namespace. This ADR decides design N of section "Candidates". Design A, the flat namespace, stays as the rejected alternative, with its evidence.
- **I and J.** The owner said "Yes on all three recommendations". I puts items local to a module body into the next ADR. J keeps module names unique in a package.
- **The other points.** The owner then decided each other point of this ADR as it recommends (section "Decided questions").

This ADR surveys how other languages structure source, states the requirements of Silicon, and measures the items of `lib/rocket`. It then compares the candidates on one split of `lib/rocket`, and it gives the rules, three examples, and the slices.

### What exists today

An LSF job ran small sources in both front ends on `main` at `9a13ec15`. Both front ends gave the same result in each case. The other rows come from the code and the specs.

| Fact                                                                           | Evidence                                                                                                                                                                                     |
| ------------------------------------------------------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| A package entry of the map names one file.                                     | The path `"counters/"` gives `S023` "the path `counters/` names no file" at the path, in both front ends.                                                                                    |
| A path of the map that names a directory fails as a read.                      | The path `"counters"` gives a usage error with exit code 2 in both front ends: "Is a directory" and "inappropriate type".                                                                    |
| The root is one file.                                                          | A directory as the root argument gives the same usage error with exit code 2.                                                                                                                |
| An import has one part.                                                        | `import counters::inner as c;` gives `S004` "Import path" at `1:16`, in both front ends.                                                                                                     |
| The order of items in a file has no effect.                                    | A module that uses a later `fn`, a later `const`, and a later `struct` elaborates.                                                                                                           |
| Functions can call each other in a cycle.                                      | Two `comptime fn` that call each other elaborate to a constant.                                                                                                                              |
| A module cycle and a type cycle are `S019`.                                    | `A` instantiates `B`, and `B` instantiates `A`: "the instantiation of `A` depends on itself". Two structs that hold each other: "the specialization P is in progress".                       |
| Two items with one name are `S002`.                                            | "`f` is already declared in this scope", at the second item.                                                                                                                                 |
| An error in a package file names the file.                                     | `error[S003]: counters/lib.si:3:63: ...`. An error of the root file has no path (`report_line` in `crates/driver/src/cli.rs`, `errorLine` in `Source/Cli.lean`).                             |
| A package file can be the root.                                                | `names lib/rocket/lib.si --top 'RocketALU()' --deps lib/rocket.deps` gives `(module RocketALU root RocketALU () root 208 5)`. Pull request #834 uses this form for `sec`.                    |
| The name map names the file of each module.                                    | Field 5 is `"rocket/lib.si"` for a module of `rocket`, and `root` for the root.                                                                                                              |
| The file index of a position is the package identity.                          | Lean: `Package.Token.ofFile`, and `Package.mark x.pos.file` in `Eval.lean` and `Eval/Spec.lean`. Rust: `PackageToken::of_file` and `InstantiationId::of_file` in `crates/elab/src/value.rs`. |
| Each file has one item table.                                                  | Rust: `walk::run` in `crates/resolve/src/walk.rs` pushes one table for each file. Lean: `Resolve.space` and `Resolve.scope`.                                                                 |
| A local hides an import alias at the head of a path.                           | Front-end spec, section 5.6: `let b = 1; rd := insn.b::bits(7, 5);` is "Path without an enum" at `b`.                                                                                        |
| A call frame in a core name has the bare function name.                        | `f$0c$t` for a `let t` in `f` at the first call node. The counter `k` tells two calls apart (front-end spec, section 7.3).                                                                   |
| The serialization names a struct, an enum, and a function by package and name. | `(struct root Packet ((int 8)))`, `(enum root Op ())`, and `(function root inc)` (front-end spec, section 7.1). A module name enters the emitted name with no path.                          |
| No test expectation pins a digest of `lib/`.                                   | `git grep` finds the five digests only in `lib/*.deps`.                                                                                                                                      |
| 29 lib tests pin an error in a package file.                                   | For example `// expected-error S014 @base/lib.si:122` in `tests/source/lib/base/priority_encode_empty.si`.                                                                                   |
| Lean can read a directory and a link.                                          | `Source/Certify/Paths.lean` uses `readDir` and `symlinkMetadata`.                                                                                                                            |

The v0.1 proposal is input, not the specification. Its section 6 makes each file a source namespace, with `import pkg::module as local;` and a manifest of the exported namespaces. [ADR 0034](0034-packages-reach-the-compiler-as-a-dependency-map.md) kept one namespace for each package, and it gave a later default namespace the empty path. The proposal also says: "Imports cannot escape package roots, including via symlinks."

### The items of `lib/rocket`

A script counted the top-level items of `lib/rocket/lib.si` at `9a13ec15`. It read the identifiers outside comments and strings, and it skipped fields, locals, and parameters.

| Measure                                                          | Count                                                                                                                    |
| ---------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------ |
| Top-level items                                                  | 192: 102 constants, 58 functions, 21 structs, 10 modules, 1 enum                                                         |
| Constants with a group prefix that two or more constants share   | 88: `FN_` 23, `M_` 20, `OP_` 12, `IMM_` 7, `CSR_` 7, `A2_` 5, `CMD_` 4, `A1_` 4, `MISA_` 2, `DEBUG_` 2, `DW_` 2          |
| Other items with a shared first word or a suffix `_in` or `_out` | 37, for example `pmp_entry`, `pmp_hit`, `front_in`, `back_out`, `counter_value`, `decode_table`, `Operand` and `operand` |
| Items with a prefix written by hand                              | 125 of 192 (65%)                                                                                                         |

Generic names already appear: `gate`, `near`, `modify`, `hits`, `pending`, `exact`, `prime`, `sigs`, `operation`, `Operand`, and `Phase`. Across packages, `decode` has two definitions (`rocket` and `tilelink`). `soc` copies the private `overlap` and `disjoint` of `tilelink`, because `tilelink` does not export them. Silicon has no items inside a body and no functions of a type: a receiver call names a free function ([ADR 0046](0046-a-receiver-call-can-name-its-function-by-a-path.md)). Thus one namespace for a package is flatter in Silicon than in Go or in Chisel.

### Where the code lives

| Part                       | Lean                                                                   | Rust                                                                        |
| -------------------------- | ---------------------------------------------------------------------- | --------------------------------------------------------------------------- |
| Map grammar and path rules | `Package.packageEntry`, `Package.check`                                | `crates/package/src/map.rs`, `check` in `check.rs`                          |
| Digests                    | `Package.checkDigests`                                                 | `Map::check_digests`                                                        |
| Workspace                  | `Package.Workspace`, `Package.workspace`                               | `package::Workspace`, `Map::workspace`                                      |
| File reads                 | `Cli.loadInputs`, `Cli.withFiles`                                      | `read_files`, `named_inputs`, `map_inputs` in `crates/driver/src/cli.rs`    |
| Item tables and paths      | `Resolve.space`, `Resolve.scope`, `Resolve.pkgItem`, `Resolve.pathRef` | `resolve_files` in `crates/resolve/src/lib.rs`, `walk::run`                 |
| Package of a file          | `Package.Token.ofFile`, the callers of `Package.mark`                  | `PackageToken::of_file`, `InstantiationId::of_file`, `Evaluator::item_text` |
| Serialization              | `Source.Value`                                                         | `crates/elab/src/value.rs`                                                  |
| Error line                 | `Cli.errorLine`                                                        | `error_line`, `report_line`                                                 |
| File field of the name map | `path? i.pos.file` in `Elab.lean`                                      | `i.pos.file` in `crates/elab/src/eval/inst/design.rs`                       |
| Generator of packages      | none                                                                   | `crates/srcgen/src/package.rs`, which writes `lib.si` packages              |
| `sec` side                 | none                                                                   | `xtask/src/sec.rs`: a side with `deps` must be a `.si` file                 |

## Survey

The survey covers the unit of compilation, the map from files to namespaces, names across files, cycles, and what the build tool must know. Each row comes from the knowledge of the author, not from a test in this repository.

### Software languages

| Language    | Unit                                                                             | Files and namespaces                                                                                                | Names across files                                                                                                                                        | Cycles                                                                    | What the build tool knows                                                                                                          |
| ----------- | -------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------- |
| Rust        | The crate: a root file and the module tree that `mod` declarations grow from it. | Each `mod m;` loads `m.rs` or `m/mod.rs`. A file is a module, but only a declaration adds it.                       | Private items are visible in their module and below. `pub(crate)`, `pub(super)`, and `pub` widen this. `pub use` re-exports.                              | Free between the modules of a crate. Crates form a graph without cycles.  | `Cargo.toml` names the dependencies. The compiler finds the files through `mod`. `Cargo.lock` pins the versions and the checksums. |
| Go          | The package: one directory.                                                      | Each `.go` file of the directory is in the package scope. Files whose names start with `.` or `_` do not count.     | An exported name starts with a capital letter. Methods of a type and local declarations keep many names out of the package scope. Imports are file scope. | Free inside a package. An import cycle between packages is an error.      | The directory and `go.mod`. No file list. `go.sum` pins a hash of each module. `_test.go` files see the private items.             |
| Zig         | The file: a file is a struct type.                                               | `@import("x.zig")` gives the struct of the file as a value. The root file decides what the package exports.         | `pub` makes a declaration visible to an importer. Other declarations are file-private.                                                                    | Files can import each other in a cycle, because analysis is lazy.         | `build.zig`, a Zig program, names the root files. `build.zig.zon` pins a hash of each package.                                     |
| OCaml       | The compilation unit: one file `m.ml` gives the module `M`.                      | Each file is a module. An interface file `m.mli` is its signature. Submodules and functors nest inside a file.      | The `.mli` alone fixes what leaves the file. No keyword marks it.                                                                                         | Units cannot form a cycle. The build must compile in a topological order. | `dune` takes all modules of a directory as a library. A wrapped library gives each file a namespace `Lib.File` under the library.  |
| Standard ML | No file unit in the language.                                                    | Structures, signatures, and functors. A file is only text.                                                          | The signature of a structure hides its parts.                                                                                                             | The top level is sequential, so a name must come before its use.          | CM or MLB files list the source files in order.                                                                                    |
| F#          | The assembly, from an ordered list of files.                                     | Each file holds a module or a namespace.                                                                            | A file sees only the files above it in the project list.                                                                                                  | Forbidden: the file order is the order of dependence.                     | The project file lists the files in order.                                                                                         |
| Haskell     | The module: one file.                                                            | The name `Data.Map` maps to the path `Data/Map.hs`.                                                                 | An export list selects the names. An import can name its module as a prefix, or select names.                                                             | Forbidden, except through `.hs-boot` files.                               | The `.cabal` file lists `exposed-modules` and `other-modules` by hand.                                                             |
| Ada         | The library unit: a package spec and its body, often one file each.              | A child package `Parent.Child` extends its parent, and the file name follows the unit name.                         | A child sees the private part of its parent. A `with` clause names each unit that a unit uses.                                                            | Specs cannot form a cycle. Bodies can.                                    | The tool finds a unit from its name, by the file naming rule.                                                                      |
| Dart        | The library: one file.                                                           | `part` files join a library and share its scope.                                                                    | A leading `_` makes a name private to the library. `export` re-exports.                                                                                   | Free.                                                                     | The package layout and `pubspec.yaml`.                                                                                             |
| Lean 4      | The module: one file, with its name from its path.                               | Namespaces are separate from files. `namespace N ... end N` opens a namespace in any file.                          | `open` brings names into scope. `private` hides a name outside its file. `protected` needs the full name even after `open`.                               | The imports of files form a graph without cycles.                         | Lake derives the module from the path and builds each file on its own.                                                             |
| Swift       | The module: one build target.                                                    | All files of a target share one namespace. A file imports no other file of its target.                              | Six access levels. Nested types and caseless enums give namespaces inside the module.                                                                     | Free inside a module.                                                     | SwiftPM takes the files of the target directory. Xcode lists each file in its project file.                                        |
| Kotlin      | The module: one Gradle or Maven unit.                                            | Each file declares its `package`, which need not match the directory.                                               | `public` is the default. `internal` is the module, and a top-level `private` is the file.                                                                 | Free inside a module.                                                     | The build file names the source directories.                                                                                       |
| Python      | The module: one file. A package is a directory.                                  | `__init__.py` makes a directory a package. Python 3.3 also permits packages without it.                             | A leading `_` is a convention, not a rule. `__all__` selects the names of a wildcard import.                                                              | An import runs the module. A cycle can see a module before its end.       | `sys.path` gives a search path, and the first match wins.                                                                          |
| Java        | The class, inside a package.                                                     | Each file declares its `package`, and the directory follows the package. One public class has the name of its file. | `public`, `protected`, package-private (the default), and `private`. Java 9 modules add `exports`.                                                        | Free between packages.                                                    | The class path, an ordered search path.                                                                                            |
| Scala       | The class and the package, as in Java.                                           | Scala 2 needed a package object for a definition outside a class. Scala 3 permits top-level definitions.            | As in Java, with `private[pkg]` for a named scope. Companion objects group names.                                                                         | Free.                                                                     | sbt or Mill name the source directories.                                                                                           |

### Hardware languages

| Language               | Unit                                                                                       | Files and namespaces                                                                                       | Names across files                                                                                                | Cycles                                                | What the build tool knows                                                                                                         |
| ---------------------- | ------------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------- |
| SystemVerilog          | The compilation unit: a set of files that one tool run reads.                              | All modules share one global namespace. A `package` holds types, functions, and parameters, but no module. | `import pkg::*` and `pkg::x`. Each module of each file is visible everywhere. Macros of `` `define `` are global. | A package must come before each file that imports it. | A file list in the right order. `` `include `` pastes text. The `$unit` scope depends on whether files compile together or apart. |
| VHDL                   | The design unit: `entity`, `architecture`, `package`, `package body`, and `configuration`. | Each unit goes into a library, by default `work`.                                                          | `library ieee; use ieee.std_logic_1164.all;`. A package body hides its parts.                                     | A unit must come after the units that it uses.        | An analysis order, or a tool that computes it.                                                                                    |
| Chisel                 | A Scala class, inside a Scala package.                                                     | The upstream package `rocket` is one flat Scala package over about 30 files.                               | Companion objects such as `ALU.FN_ADD` and `CSR.N` group the names, and state enums are local to a module.        | As in Scala.                                          | sbt or Mill.                                                                                                                      |
| Bluespec SystemVerilog | The package: one file, with the name of the file.                                          | One package for each file.                                                                                 | `import P::*;` and an `export` list. `export P::*` re-exports.                                                    | Packages cannot import each other in a cycle.         | A search path with the option `-p`.                                                                                               |
| SpinalHDL              | A Scala class, as in Chisel.                                                               | As in Scala.                                                                                               | As in Scala. The Verilog name is the class name, with a suffix for each copy.                                     | As in Scala.                                          | sbt or Mill.                                                                                                                      |
| Amaranth               | A Python class.                                                                            | As in Python. Hardware is a run of a Python program.                                                       | As in Python. The output names come from the Python names, with a suffix for each copy.                           | As in Python.                                         | As in Python.                                                                                                                     |
| FuseSoC and Bender     | A core or a package of SystemVerilog files.                                                | A manifest lists the files of each core in order.                                                          | As in SystemVerilog.                                                                                              | As in SystemVerilog.                                  | The manifest file list.                                                                                                           |

### Regrets

- **Rust.** The 2015 paths confused users. A `use` path started at the crate root, and each other path started at the current module. A dependency also needed `extern crate`. The 2018 edition made each path start in the current scope, added `crate::`, dropped `extern crate`, and permitted `m.rs` next to a directory `m/`. Users still confuse `mod`, which adds a file, with `use`, which adds a name. `macro_rules!` has a textual scope, the one place where the order of items counts.
- **Go.** A helper of one file is visible in the others. Go copes through methods, local declarations, and small packages. The order of `init` functions follows the order of the file names. Build tags and suffixes such as `_linux.go` make the set of files depend on the target. A capital letter marks an export, so a change of the export renames each use.
- **Zig.** Analysis is lazy, so an error in an unused function stays silent until a use. The build description is a program, which a reader must run to know the build.
- **OCaml.** A cycle between files is forbidden, so authors move shared types into a file of their own. Before `dune`, a library put its modules into one global namespace, and two libraries could clash. Each `.mli` repeats the types of its `.ml`.
- **Standard ML and F#.** The order of the file list fixes the meaning.
- **Haskell.** A cycle needs a `.hs-boot` file. The `.cabal` list of modules goes out of step with the directory, and a missing entry fails only at the link.
- **Lean 4.** The graph without cycles forces a definition into a low file. Each `private` name is lost to other files, also to their proofs. Recent Lean versions add an opt-in module system with explicit public parts, to cut the rebuilds of importers.
- **Swift.** Swift 3 added `fileprivate` and gave `private` the scope of a block (SE-0025). Swift 4 widened `private` again (SE-0169). Many users see two file levels as one level too many. The project file of Xcode lists each file, and two branches that add files clash in it.
- **Kotlin.** A package need not match its directory, so a reader cannot find a file from a name.
- **Python.** An import runs code, so a cycle can see a half-built module. A local file `random.py` hides the standard module of that name, because the search path wins.
- **Java and Scala.** The class path is an ordered search path, and two copies of a class give the first match. Java 9 modules added `exports`, because package-private was not enough. Scala 3 deprecates package objects.
- **SystemVerilog.** Modules have no namespace, so two libraries with a module `fifo` clash. Authors then write prefixes by hand, such as `axi_*`. A wrong file order gives an error, or another meaning through a macro.
- **VHDL.** The order of analysis needs a tool or a manual list. The default library `work` confuses new users.
- **Bluespec.** One package for each file forces a large file or many packages. The search path picks the first match.
- **Chisel, SpinalHDL, and Amaranth.** A counter or a suffix makes the Verilog names unique, so a name changes when another copy appears. A host program builds the hardware, so an import can run code.
- **FuseSoC and Bender.** The file list by hand fixes the order and goes out of step with the directory.

### Lessons

The survey gives these properties of a solid system:

01. **One source of the file set.** The directory gives it (Go, SwiftPM, `dune`), or declarations in the source give it (Rust). A list by hand goes out of step: `.cabal`, Xcode, F#, and the file lists of SystemVerilog.
02. **No order.** The meaning does not depend on the order of files, of compilation, or of items. Order causes regret in SystemVerilog, Standard ML, F#, VHDL, Go `init`, and `macro_rules!`.
03. **Free references inside the unit, no cycle between units.** Go, Rust, and Swift do this. A graph of files without cycles (OCaml, F#, Haskell, Lean) forces a file of shared types and extra boot files.
04. **Few visibility levels with a clear unit.** "This package" and "exported" cover most needs. Each extra level costs: `fileprivate` churned in Swift.
05. **One obvious place.** Each item has one file, and each name has one meaning.
06. **No search path.** A dependency comes from a pin with a content hash: `go.sum`, `Cargo.lock`, and the hash of `build.zig.zon`.
07. **A digest over a sorted list of files.** Go hashes a module as the SHA-256 of sorted lines. Each line holds the SHA-256 of a file and its name.
08. **No code at import, and a check of each item.** Silicon already checks each item of each file (section 4.2 of the front-end spec).
09. **Hardware names need the identity of the package.** [ADR 0007](0007-mandatory-uniquification.md) and [ADR 0035](0035-grammar-of-emitted-module-names.md) already solve this in Silicon.
10. **A flat namespace leads to prefixes by hand.** SystemVerilog has `axi_*`, and `lib/rocket` has 125 such names. Go and Chisel avoid it only through methods, local declarations, and companion objects. Silicon has none of these today.
11. **A name should lead to its file.** A qualified name such as `csr::gate` names its file. A flat name needs a search or a language server, and Silicon has no language server.

## Requirements

- **R1. Size.** A library of several thousand lines holds hardware modules, functions, types, and constants. `lib/rocket` wants one file for each ported module with its helpers.
- **R2. Generic modules.** A module with static parameters works across files, as in one file.
- **R3. Two visibility levels.** A public surface for the users, and helpers for each file of the package but for no user.
- **R4. A pin of the whole package.** The digest covers each file. It is a part of the emitted names and of the proof records. It does not depend on the order of a directory listing or on the host.
- **R5. Equal enumeration.** Both front ends find the same files in the same order. No order of the file system, no glob surprise, no link, and no clash on a file system that ignores case.
- **R6. A top in a package.** `silicon build` can build a module of a package with several files.
- **R7. Pairs.** A `sec` or `cosim` pair can name a module of a package as its top.
- **R8. The book.** Each example of the book is one file and stays as easy as now.
- **R9. Messages.** An error message names the file.
- **R10. No scripts.** No shell script and no build script (a repository rule).
- **R11. No silent mistake.** A file that is missing, extra, or changed stops the build with a message.
- **R12. Room.** Nested namespaces and re-exports can come later with no change of meaning for an existing package.
- **R13. Names that scale.** Two files can each have a helper `gate` with no clash and no prefix by hand.
- **R14. Find a definition.** A reader finds the file of a name with no tool.

## Candidates

### The split of `lib/rocket`

Each candidate splits `lib/rocket/lib.si` into the same ten files. The line ranges are those of `lib.si` at `9a13ec15`.

| File            | Contents                                                                                                    | Lines today    |
| --------------- | ----------------------------------------------------------------------------------------------------------- | -------------- |
| `muldiv.si`     | `Phase`, `Operation`, `operation`, and `MulDiv`                                                             | 17 to 197      |
| `alu.si`        | `word_of` and `RocketALU`                                                                                   | 198 to 280     |
| `breakpoint.si` | `address_match` and `BreakpointUnit`                                                                        | 281 to 333     |
| `rvc.si`        | `Expanded`, the encoders, the quadrants, and `RVCExpander`                                                  | 334 to 524     |
| `pmp.si`        | `PMP_ENTRIES`, `PmpEntry`, `Permissions`, `pmp_entry`, `pmp_hit`, and `PMPChecker`                          | 525 to 621     |
| `ibuf.si`       | `IBuf`, which instantiates `RVCExpander`                                                                    | 622 to 731     |
| `arbiter.si`    | The cache records, their port functions, and `HellaCacheArbiter`                                            | 732 to 1,089   |
| `csr.si`        | `CMD_*`, the CSR constants and helpers, and `CSRFile`                                                       | 1,090 to 1,893 |
| `decode.si`     | `IntCtrlSigs`, the constants of `Consts.scala`, the encodings, the tables, `decode`, and `decode_completed` | 1,894 to 2,245 |
| `core.si`       | The pipeline helpers, `LLWBArbiter`, and `Rocket`                                                           | 2,246 to 3,007 |

This is placement L1: the constants of `Consts.scala` stay in `decode.si`, as one upstream file holds them. Placement L2 moves `CSR_*` to `csr.si` and `FN_*` to `alu.si`, as the Chisel companion objects `CSR` and `ALU` hold them.

Each file uses `b::`, the package `base`. Only `core.si` uses `u::`, the package `util`. `Rocket` instantiates six modules of other files, and `IBuf` instantiates `RVCExpander`. `decode.si` reads `CMD_SYSTEM` to `CMD_CLEAR` of `csr.si` (`CSR_I = CMD_SYSTEM`, line 2,007). Thus the files use each other in both directions through constants. Only the modules form a graph without cycles.

### A. One namespace for each package (rejected)

All files of the directory share one item namespace, and `pub` exports from the package. A name of another file needs no path.

### N. A namespace for each file (decided)

Each file is a namespace with the name of its stem. A file names an item of another file of its package as `stem::x`, with no import. `pub` exports an item at the top of the package, as `r::Rocket`.

### The two designs on `csr.si` and `core.si`

The first lines of `csr.si`, the same in both designs:

```text
// SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
// Port of src/main/scala/rocket/CSR.scala and src/main/scala/util/Counters.scala of Rocket Chip.
import base as b;
const CMD_SYSTEM: UInt[3] = 4;
...
fn gate(c: Bool, x: UInt[32]) -> UInt[32] { ... }
...
pub module CSRFile() { ... }
```

The first lines of `core.si` in design A:

```text
// SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
// Port of src/main/scala/rocket/RocketCore.scala and the StoreGen of AMOALU.scala of Rocket Chip.
import base as b;
import util as u;
pub module Rocket() {
    instance csr = CSRFile();
    let id_ctrl = decode_completed(id_inst);
    let ex_cannot_bypass = ex_ctrl_csr != CSR_N || ex_ctrl_jalr || ...;
```

The same lines in design N:

```text
// SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
// Port of src/main/scala/rocket/RocketCore.scala and the StoreGen of AMOALU.scala of Rocket Chip.
import base as b;
import util as u;
pub module Rocket() {
    instance csr = csr::CSRFile();
    let id_ctrl = decode::decode_completed(id_inst);
    let ex_cannot_bypass = ex_ctrl_csr != decode::CSR_N || ex_ctrl_jalr || ...;
```

Three uses across files:

| Use in `core.si`             | A                           | N with L1                           | N with L2                           |
| ---------------------------- | --------------------------- | ----------------------------------- | ----------------------------------- |
| The CSR command "none"       | `CSR_N`                     | `decode::CSR_N`                     | `csr::N`                            |
| The decode of an instruction | `decode_completed(id_inst)` | `decode::decode_completed(id_inst)` | `decode::decode_completed(id_inst)` |
| The CSR file                 | `CSRFile()`                 | `csr::CSRFile()`                    | `csr::CSRFile()`                    |

`decode_completed` keeps its name, because it is `pub`. The package exports a `pub` item flat, as `r::decode_completed`, so it keeps a name that is clear alone. `tests/source/lib/rocket/decode_completed.si` calls it so on line 35.

The instance `csr` of `Rocket` has the name of the namespace `csr`. Chisel names the instance so, and the `sec` pairs read that name. Section 3.6 lets both stay: the head of a path never names a local.

### The cost of N, counted

The script of section "The items of `lib/rocket`" counted each name of another file in each design N. Each such name needs a path `stem::x`.

| Placement | Qualified uses | Lines | Distinct names | Largest pair                                    |
| --------- | -------------- | ----- | -------------- | ----------------------------------------------- |
| L1        | 57             | 39    | 42             | `core` uses `decode` 43 times                   |
| L2        | 210            | 121   | 60             | `decode` uses `csr` 87 times and `alu` 70 times |

These are the ten most frequent names with L1. `r_type` 4 (in `decode.si`, from `rvc.si`), `CSR_N` 4, `M_XSC` 3, `IMM_SB` 2, `IMM_UJ` 2, `CSR_S` 2, `CSR_C` 2, `A2_ZERO` 2, `M_SFENCE` 2, and `M_HFENCEV` 2. These are the ten with L2. `CSR_N` 65, `FN_ADD` 32, `CSR_I` 21, `FN_X` 8, `r_type` 4, `CSR_S` 4, `CSR_C` 4, `FN_SLT` 3, `FN_SLTU` 3, and `CSR_W` 3. The decode table makes L2 expensive: each of its 70 rows names a CSR command and an ALU function.

The review counted 71 uses on 53 lines for 45 names, with 43 uses of `decode` in `core`. The count of this ADR agrees on the 43 uses. The other numbers differ by the method, which skips fields, locals, and parameters.

**The prefixes that N can remove.** A prefix can go when it repeats the stem and the item is not `pub`. With L1, 6 of the 125 can go: `PMP_ENTRIES`, `pmp_entry`, `pmp_hit`, `csr_exists`, `DECODE_ROWS`, and `decode_table` can become `pmp::ENTRIES`, `pmp::entry`, `pmp::hit`, `csr::exists`, `decode::ROWS`, and `decode::table`. With L2, the 7 `CSR_*` constants can go too, 13 in all. Each such rename is a later commit, not a part of the split (slice 7).

**The group prefixes.** `FN_`, `M_`, `OP_`, `IMM_`, `A1_`, and `A2_` stay in both designs, as `ALU.FN_ADD` stays in Chisel. Items local to a body do not remove them, because several modules use each group. Two forms of today can remove them:

```text
a small member for each group:  memcmd.si: const XRD: UInt[5] = 0;  ...  core.si: memcmd::XSC
an enum with a tag type:        enum MemCmd: UInt[5] { XRD = 0, XWR = 1, ... }   core.si: MemCmd::XSC
```

The stems `mem` and `fn` are keywords, so the members need other names. An enum gives each variant its own tag (`S021`), but `M_X` and `M_XRD` are both 0, and `FN_X`, `FN_ADD`, and `FN_MUL` are all 0. An enum also gives a new type, so each field such as `mem_cmd: UInt[5]` changes. The decision is point (h) of section "Decided questions": the split keeps the group prefixes.

**What N gives that A does not.** The count of removed prefixes is small. The value of N is elsewhere:

- **Names that scale (R13).** The next unit is several times larger. In A, each new `gate` or `pending` clashes with `S002`, and the author writes a prefix by hand. In N, each file can have its own helper.
- **Find a definition (R14).** `csr::gate` names its file. A flat name needs a search.
- **The plan of the specs.** v0.1 section 6 makes each file a source namespace. [ADR 0034](0034-packages-reach-the-compiler-as-a-dependency-map.md) gave a later default namespace the empty path. N keeps both.

### The middle designs

- **M1. One namespace by default, and a namespace for each file by choice.** Two modes give one file two meanings. A reader must check the mode first. Rejected.

- **M2. A short name for a hot path.** `core` names `decode` 43 times with L1. Other languages select names: `use decode::{CSR_N, CSR_R}` in Rust, `open X (y)` in Lean, and a local open in OCaml. The later form for Silicon is a selective import of named items, with no glob form. Decision: not now, and no glob form. A later ADR can add the selective import when a measured hot path asks for it.

- **M3. The outside view.** No surveyed system mixes a namespace for each file inside with a flat `pub` surface outside. Rust, OCaml `dune`, Zig, and Python let one file own the public surface. Three forms:

  ```text
  flat pub surface (this ADR):   import rocket as r;  instance c = r::CSRFile();
  path through the member:       import rocket as r;  instance c = r::csr::CSRFile();
  a root file owns the surface:  rocket/lib.si: pub import csr::CSRFile;   user: r::CSRFile()
  ```

  The flat surface needs no new form, and a move of an item between members changes no user. The path through the member makes the files a part of the contract. A root file needs a re-export form, which `S001` rejects today. Decision: the flat surface now. Section 3.2 reserves the stem `lib`. A later ADR can thus give `lib.si` the role of the root file, and no package of today changes. This is point (i).

### Other candidates

- **B. The Rust model.** `lib.si` declares each file with a new word, such as `mod decode;`. A new level `pub(package)` and a re-export `pub use` come with it. The word `module` names hardware, so the namespace needs another word. A file without a declaration does not count, with no message. N is this model with the file set from the directory and no new word.
- **C. A file imports a file, as in Zig and the v0.1 proposal.** `import rocket::decode as d;` inside `rocket`. Each file repeats the imports of its neighbors. OCaml forbids a cycle between files, and `decode.si` and `csr.si` use each other.
- **D. A manifest: the map lists the files.** A new file that the list does not name does not count. No message tells the author (lesson 1).
- **E. The Lean model.** Files import files, and `namespace ... end` blocks give the namespaces. Three new words, and a graph of files without cycles.

### Comparison

| Requirement                            | A                | N                | B                    | C                        | D                      | E                        |
| -------------------------------------- | ---------------- | ---------------- | -------------------- | ------------------------ | ---------------------- | ------------------------ |
| R3. Two levels                         | Yes              | Yes              | A third level        | A third level            | Yes                    | `private`, `protected`   |
| R5. Equal enumeration                  | Sorted directory | Sorted directory | Follows `mod`        | Follows imports          | The list               | Follows imports          |
| R11. No silent mistake                 | Yes              | Yes              | A file without `mod` | A file without an import | A file not in the list | A file without an import |
| R13. Names that scale                  | No               | Yes              | Yes                  | Yes                      | No                     | Yes                      |
| R14. Find a definition                 | No               | Yes              | Yes                  | Yes                      | No                     | Partly                   |
| New keywords                           | 0                | 0                | 2 or more            | 0                        | 0                      | 3                        |
| Cycle limits                           | None             | None             | None                 | A graph of files         | None                   | A graph of files         |
| Emitted-name grammar                   | No change        | No change        | New field            | New field                | No change              | New field                |
| Changed lines of `rocket` beyond moves | 0                | 39 (L1)          | More than N          | More than N              | 0                      | More than N              |

## Decision

### 1. Design N, and the reasons

A package is a file or a directory. Each `.si` file of a package directory is a **member**, and each member is a namespace with the name of its stem. The owner decided this (H). This ADR agrees, and it rates the case as moderately strong. The reasons, against "solid" first:

- **No order.** The members sort by the bytes of their names, and the order of items has no effect, as today.
- **One obvious place.** Each item has one member, and its path `stem::x` names that member. Each `pub` name and each module name is unique in the package.
- **Clear visibility.** Two levels: the package and `pub`.
- **Reproducible digests.** The digest of a directory is the SHA-256 of a sorted list, as the `h1:` hash of Go. Standard tools compute it, and the host does not change it.
- **No silent mistake.** Each member counts, so a new file changes the digest and stops a stale build. A file name that breaks the rules stops the build too.

Then orthogonality and keywords:

- **A file is the unit of text and of names.** The package is the unit of identity, of the pin, and of export.
- **No keyword and no contextual word.** The 31 keywords stay, as section 12 of the front-end spec requires.
- **No new field in an emitted name.** Module names are unique in a package (J), so the readable name keeps its grammar.

The case is not stronger, because N costs qualified names. `core` names `decode` 43 times with L1, and the decode table names other files 157 times with L2. Placement L1 keeps that cost low, and M2 can lower it later.

### 2. What this ADR does not build

| Feature                                        | Why not now                                                               | The room that stays                                                                   |
| ---------------------------------------------- | ------------------------------------------------------------------------- | ------------------------------------------------------------------------------------- |
| Nested namespaces                              | `lib/rocket` needs none.                                                  | Section 3.12 rejects a subdirectory with `.si` files, and it outlines the later rule. |
| Items local to a module body (I)               | They change the scopes of a body, not the files.                          | The next ADR holds them (section 3.13).                                               |
| Selective imports (M2)                         | One hot path of 43 uses.                                                  | A later ADR can add them, with no glob form.                                          |
| Re-exports and a root file of the surface (M3) | Each `pub` item is already at the top of its package.                     | `pub import` stays `S001`, and section 3.2 reserves the stem `lib`.                   |
| A file-private level                           | Swift shows the cost of two file levels.                                  | A later mark can narrow an item.                                                      |
| Conditional files                              | Build tags of Go make the file set depend on the target.                  | Each member counts, with no exception.                                                |
| A registry and version ranges                  | Lattice owns them ([ADR 0006](0006-lattice-resolves-silicon-defines.md)). | Lattice computes the digest of a directory.                                           |
| Test members                                   | Point (e) gives them to a later ADR.                                      | A test sees `pub` items now.                                                          |

### 3. The rules

These rules complete sections 5.6, 7.1, 9.7, and 11.6 of the front-end spec.

**3.1 Package files and package directories.**

- A package entry has a path. A path that ends with `/` names a **package directory**. Each other path names a **package file**, as today.
- A path of a package directory has at least one part before the `/`, and that part is not `.`. The rules of today for `..` and absolute paths stay.
- The **root argument** of a command is a file or a directory. A directory is a **root directory**.
- The front end follows a link in the path of a package entry and in the root argument. A store of Nix or a cache can thus give a package as a link. Inside a package directory, section 3.2 forbids links.

**3.2 File discovery.** The front end reads the entries of a package directory and of a root directory. It sorts them in code, by the bytes of their names, and it uses no shell and no glob.

01. An entry whose name starts with `.` or `_` does not count, as in Go. Examples are `.#csr.si` of Emacs and `._csr.si` of macOS.
02. Each other entry whose name ends with `.si`, in any case, is a **member**. Thus `alu.SI` is a member.
03. The name of each member matches `[a-z][a-z0-9_]*\.si`. Its stem is not a keyword, not `std`, not `lib`, and at most 64 bytes. Thus no two names differ only in case. The stem `lib` stays free for a later root file of the surface (M3).
04. Each member is a regular file. The front end reads its type without following a link.
05. Each other entry does not count, for example `README.md`.
06. An entry that is a link is an error, except under rule 1. The front end never follows a link inside the directory.
07. The front end walks each subdirectory that rule 1 does not ignore, at each depth. At each level it applies rules 1 and 6. A subdirectory that holds a `.si` entry that rule 1 does not ignore, at any depth, is an error. This keeps room for nested namespaces (section 3.12). Examples: a link `rocket/x -> ..` is an error by rule 6, and `docs/_old/a.si` does not count by rule 1.
08. The directory has at least one member.
09. The members sort by the bytes of their names. This order is the **member order**. The term "file order" keeps its meaning of today: the order of the entries in the map.
10. Each member is valid UTF-8, as each source file is today.

A violation of rules 3, 4, 6, 7, 8, or 10 is a usage error with exit code 2, as a missing file is today. The message names the path and the rule. An example is "`alu.SI` is not a member name: use lowercase letters, digits, `_`, and `.si`". Both front ends must give exit code 2, and the texts can differ.

**3.3 Namespaces.**

- A package file and a one-file root have one namespace with the empty path, as today.
- Each member of a directory is a namespace. Its name is the stem of the member: `csr.si` gives `csr`.
- An item of the own member needs no path.
- An item of another member of the package needs the path `stem::x`, with no import. Its `pub` mark does not matter inside the package.
- A path `stem::x` with the stem of the own member is valid too.
- An enum of another member gives a path of three parts: `muldiv::Phase::Ready`.

**3.4 Visibility.** Two levels:

- An item without `pub` is visible in each member of its package, through its path.
- An item with `pub` is also visible to each importer of the package, as `a::x`. The importer does not name the member.
- Each `pub` name is unique in the package. Each module name is unique in the package, with or without `pub` (J).
- The package exports `pub` items flat, so a `pub` item keeps a name that is clear alone, such as `decode_completed`.
- `pub` in the root package still has no effect. Thus the rule of unique `pub` names does not apply in a root directory. The rule of unique module names applies there too. The top selection names a module by its name.

**3.5 Imports.**

- Each member has its own import aliases. `import x as y;` names a dependency of the alias table of the package, as today.
- Two members can use one alias name for two dependencies. A move of an item between members changes its path, and each member shows its imports at its top. Point (k) gives the rejected choice.
- An import with a path of more parts stays `S004` "Import path".
- A path `a::x` to a dependency names its `pub` items only, in any member.

**3.6 The head of a path.** The first part `h` of a path `h::x` resolves in this order:

1. an import alias of the member;
2. a stem of the package;
3. an enum of the member;
4. the built-in name `std`.

Further rules:

- The head never names a local, a parameter, a port, or an instance. These have no items, so a path cannot mean them.
- Thus `instance csr = csr::CSRFile();` and a later `csr::gate(c, x)` stay valid next to the instance `csr`.
- This rule changes three meanings of today. Each was an error, and each becomes valid. No valid source of today changes its meaning.
  - `let b = 1; rd := insn.b::bits(7, 5);` names the import alias `b`. Today it is "Path without an enum" at `b`, and that pin changes.
  - `let Phase = 1; s := Phase::Ready;` names the enum `Phase`. Today the local hides the enum.
  - `let std = 0; y := std::prelude::f(x);` names the built-in package. Today the local hides it.
- A receiver call `x.f()` with a bare name finds a function of the own member or of the prelude. A function of another member needs the path form of ADR 0046: `x.csr::gate(c)`. `lib/rocket` has no receiver call of its own functions today, so the split pays nothing here.
- An import alias or an enum with the name of a stem of the package is `S002` "Namespace name taken".

**3.7 Cycles.** Items can name each other across members in any order, also in a cycle of function calls. `S019` still rejects a module, a type, or a constant that depends on itself. A cycle between packages stays `S023` "Dependency cycle".

**3.8 Identity and serialization.**

- A module serializes by its name, as today, because module names are unique in a package. The readable emitted name keeps the grammar of [ADR 0035](0035-grammar-of-emitted-module-names.md), with no new field.
- A struct, an enum, and a function of a package directory serialize with the path of their member: `(struct <pkg> csr::Operand (...))`. An item of a package file or of a one-file root keeps the empty path, so each form of today stays.
- `::` cannot appear in an identifier, so the serialization stays injective.
- A call frame of a core name keeps the bare function name and its counter `k`, so no core name changes.
- A message prints the name that its reader writes. In a member, an item of another member prints as `csr::Operand`. A `pub` item of a dependency prints as `rocket::Operand`. A private item of a dependency prints as `rocket::Operand` too. When two items of one message then print one text, the message adds the member to each of them: `rocket::csr::Operand`.
- The table from file index to package replaces each use of the file index as a package.

**3.9 The digest.**

- The digest of a package file stays the SHA-256 of its bytes.
- The digest of a package directory is the SHA-256 of its **listing**. The listing has one line for each member, in member order. A line is the 64 lowercase hexadecimal digits of the SHA-256 of the member, two spaces, the name, and LF.
- The digest covers the names and the bytes of the members. It does not cover the path of the directory, the entries that do not count, times, modes, or the host.
- A rename of a member changes the digest. This is the intent, because a stem is a namespace and a name shows in messages and in the name map.
- A user computes it in a POSIX shell: `(cd lib/rocket && export LC_ALL=C && sha256sum -- [a-z]*.si) | sha256sum`. The `export` makes the glob sort by bytes too. `LC_ALL=C sha256sum *.si` alone sorts the glob in the locale of the shell.
- The digest is the digest field of the `PackageId`.

**3.10 The dependency map.** The grammar does not change. A path of a package entry can now end with `/`. The `lean` and `extern` entries keep their form. The text "Path without a file" stays for the empty path, `.`, and `a/.`.

Before, `lib/rocket.deps` at `9a13ec15`:

```text
(deps
  (root (aliases (base 0) (util 1) (rocket 2)))
  (package 0 "base" "0.1.0" "path+base" 87cbd731b8c504bd2c45f6f1aca80ee98e4259b51cf4f4b0f49ef9d60e28581b "base/lib.si" (aliases))
  (package 1 "util" "0.1.0" "path+util" d5947c5c9f11b7c697ec20742552643ebc15a933f11f97242ca90ee2bf2779dd "util/lib.si" (aliases (base 0)))
  (package 2 "rocket" "0.1.0" "path+rocket" fb8086145f930ddd63a8d5b94828ffdf99c6110992940fd6cc681d3f5f4f9e7a "rocket/lib.si" (aliases (base 0) (util 1))))
```

After the split of `rocket`, with `<r>` for the digest of its listing:

```text
(deps
  (root (aliases (base 0) (util 1) (rocket 2)))
  (package 0 "base" "0.1.0" "path+base" 87cbd731b8c504bd2c45f6f1aca80ee98e4259b51cf4f4b0f49ef9d60e28581b "base/lib.si" (aliases))
  (package 1 "util" "0.1.0" "path+util" d5947c5c9f11b7c697ec20742552643ebc15a933f11f97242ca90ee2bf2779dd "util/lib.si" (aliases (base 0)))
  (package 2 "rocket" "0.1.0" "path+rocket" <r> "rocket/" (aliases (base 0) (util 1))))
```

**3.11 Top selection, positions, and messages.**

- `--top` names a module of the root package by its name: `silicon build lib/rocket/ --top 'Rocket()' --deps lib/rocket.deps --out out/rocket`.
- A `sec` or `cosim` side can name a directory as its `file`, for example `file = "../../../lib/rocket/"` with `top = "CSRFile()"`.
- Each file of a workspace has a file index. The root files come first, in member order. The members of each package follow, in the order of the map, and then in member order.
- The first error is the error at the least position, by file index, line, and column, as today. Thus a rename of a member can change which error comes first. The order stays the same in both front ends.
- An error line names the file. A one-file root has no prefix, as today. A member of a root directory has its name, for example `csr.si:12:5`.
- A member of a package directory has the path of the entry, which ends with `/`, and then the name, with no second `/`. Thus `base/` and `lib.si` give `base/lib.si:122:5`, and the 29 lib tests keep their pins.
- Field 5 of the name map follows the same rule: `root`, `"csr.si"`, or `"rocket/csr.si"`.
- `certify` refuses an output path that names a member of a package directory, as it refuses a package file today.

**3.12 Nested namespaces: the outline of a later ADR.** This ADR defers them, and it keeps this room:

- A later subdirectory `csr/` of `rocket/` becomes the namespace `csr`, with members such as `csr/bank.si` as `csr::bank`.
- A member `csr.si` next to a directory `csr/` is an error.
- `pub` names and module names stay unique in the whole package, so emitted names still need no field.
- The serialization path grows to `csr::bank::Operand`.
- Rule 7 of section 3.2 rejects each such subdirectory today, so no package of today changes its meaning.
- A later root file `lib.si` can own the surface with re-exports (M3). Section 3.2 reserves the stem `lib` for it today.

**3.13 Items local to a module body (I).** The owner wants them, and the owner decided that the next ADR holds them, before the next unit of the port. That ADR decides an `enum`, a `const`, a `struct`, and a `fn` inside a module body. Two sources of `lib/rocket` show the need:

```text
// muldiv.si today: `Phase` serves only `MulDiv` (lines 17 and 75 to 184).
enum Phase: UInt[3] { Ready = 0, NegateInputs = 1, ... }
pub module MulDiv() { reg state: Phase = Phase::Ready; ... }

// csr.si today: `gate` serves only `CSRFile` (lines 1,111 and 1,673 to 1,693).
fn gate(c: Bool, x: UInt[32]) -> UInt[32] { ... }
pub module CSRFile() { ... gate(...) ... }
```

With local items, `Phase` and `gate` move into their modules, and no other item of the package sees them. The code after the change:

```text
pub module MulDiv() {
    enum Phase: UInt[3] { Ready = 0, NegateInputs = 1, ... }
    reg state: Phase = Phase::Ready;
    ...
}
```

Local items do not remove the group prefixes such as `FN_` and `M_`, because several modules use each group (section "The cost of N, counted"). The reasons for a next ADR: local items change the scopes of a body and the order of evaluation, not the files. The split of `rocket` does not need them, because N already gives each file its own names.

**3.14 Diagnostics.** No new code. These rows join section 6.2 of the front-end spec:

<!-- vale off -->

| Code   | Case                  | Message                                                                                                                                |
| ------ | --------------------- | -------------------------------------------------------------------------------------------------------------------------------------- |
| `S002` | Exported name twice   | `{x}` is `pub` here and in `{f}` at {b}; a package exports each name once, so rename one of the two items                              |
| `S002` | Module name twice     | the module `{x}` is declared here and in `{f}` at {b}; a package has one module of each name, so rename one module                     |
| `S002` | Namespace name taken  | `{x}` is the name of the file `{f}` of this package; rename the import alias or the enum                                               |
| `S003` | No item in the file   | the file `{f}` has no item `{x}`; use an item that `{f}` declares                                                                      |
| `S003` | Path without an enum  | `{x}` is not an enum, an import, or a file of this package, so `{x}::{y}` names nothing; use the name of an enum, an import, or a file |
| `S023` | Digest of a directory | the files of `{f}` have the digest {c}, but the map gives {l}; lock the packages again, or restore the files                           |

<!-- vale on -->

The row "Path without an enum" replaces the text of today, and each of its pins changes. In the `S002` and `S003` rows, `{f}` is the path of the other file, as an error line prints it. `{b}` is `line:column` in that file. In the `S023` row, `{f}` is the path of the map entry, as today. The usage errors of section 3.2 have no row.

### 4. Three examples

**Example 1: a package directory.** The package `timer` of chapter 10 in two members. `timer/time.si`:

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
    output now: time::Time;
    output minute: Bool;
    instance ones = c::Divider(time::ONES);
    instance tens = c::Divider(time::TENS);
    ones.enable := enable;
    tens.enable := ones.tick;
    now := time::Time(ones.value, tens.value);
    minute := tens.tick;
}
```

The listing and the digest:

```text
$ (cd timer && export LC_ALL=C && sha256sum -- [a-z]*.si)
909a943ea4ce971e83e77fd6d986f13d9e0a25a3dde94f412c6014fdeaeebb4b  seconds.si
376f7aa985ff9278566154d30fd73bfe9afa62b10f7850172f67a40380dce1bf  time.si
$ (cd timer && export LC_ALL=C && sha256sum -- [a-z]*.si) | sha256sum
12c6d730e70a267406f5b98a128fab22c3986d51a7d7acfe3efd2ee8a30d6442  -
```

The map, and the root file `watch.si` of chapter 10 with no change:

```text
(deps
  (root (aliases (counters 0) (timer 1)))
  (package 0 "counters" "1.0.0" "path+counters" 7dae6572817d538bc3fa35513090f55e1452e39b80616816add91963bb89d0ce "counters/lib.si" (aliases))
  (package 1 "timer" "0.3.0" "path+timer" 12c6d730e70a267406f5b98a128fab22c3986d51a7d7acfe3efd2ee8a30d6442 "timer/" (aliases (counters 0))))
```

`watch.si` names `t::Time` and `t::Seconds`, with no member. `ONES` and `TENS` have no `pub`, so `seconds.si` names them through `time::` and `watch.si` cannot name them. The one-file form of the same items elaborates in both front ends today.

**Example 2: a root directory.** `blink/blink.si`:

```si
// The root directory `blink`: the top module.
import counters as c;
module Blink() {
    input enable: Bool;
    output on: Bool;
    instance phase = c::Divider(phase::STEPS);
    phase.enable := enable;
    on := phase::high(phase.value);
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

The instance `phase` and the namespace `phase` share a name. `phase.value` reads the instance, and `phase::high` names the namespace (section 3.6). The output equals the output of one file with the same items, which both front ends give today.

**Example 3: the errors.** A third member `timer/clock.si` of Example 1:

```si
// A second time type and a second bound.
pub struct Time {
    hours: UInt[5],
}
const TENS: Nat = 6;
```

`TENS` is valid, because `clock::TENS` and `time::TENS` differ. `Time` is `pub` twice. The member order is `clock.si`, `seconds.si`, `time.si`, so the error stands at `time.si`:

```text
error[S002]: timer/time.si:2:12: `Time` is pub here and in `timer/clock.si` at 2:12; a package exports each name once, so rename one of the two items
```

In place of `clock.si`, `seconds.si` gets `import counters as time;` as its line 2:

```text
error[S002]: timer/seconds.si:2:20: `time` is the name of the file `timer/time.si` of this package; rename the import alias or the enum
```

A file `timer/Clock.si` is a usage error. A file `timer/.#clock.si` does not count. An edit of `time.si` after the lock gives `S023` "Digest of a directory" at the digest of the map.

### 5. The slices

Each slice stays below 1,500 changed lines outside test data, or it names #840 in a `Size-Exempt:` trailer. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`). The implementation of [ADR 0047](0047-a-register-can-have-no-reset-value.md) gives the order. The spec came first (`869423b6`), then a spec fix after the review (`2b41d982`). Lean followed with its pins (`bb453251`, `7f1e89c8`), and then Rust with its pins (`9e5d5368`, `90cc8201`).

Each pull request of slice 4 changes both front ends, because the shared tests must agree on `main` after each merge. Inside a pull request, the Lean commits and the Rust commits stay apart. Between the code commits and the last `test` commit, the shared tests fail. This is the rule of `doc/guide/commits.md` for a changed value, and the pull request merges only after its last commit.

1. **The spec.** One pull request with prose only:

   - Front-end spec: a departure of section 1 from v0.1 section 6. The rules of section 3 go into sections 5.6, 7.1, 9.7, and 11.6.
   - The rows of section 3.14 in section 6.2. The old text of "Path without an enum" stays until the Lean commit changes it, because `spec-texts` compares it with the code.
   - The history of the front end: one decision row.
   - A `test` commit: the `lean`, `rust`, and `pin` lines of #840 in `tests/inventory/spec-texts.txt` for each new row.
   - Done: `just ci` passes, with `doc-sentence-lines` and `spec-texts --strict`.

2. **Acceptance.** The owner sets this ADR to `accepted`. The status of ADR 0034 becomes "accepted, partly superseded by ADR 0037 and ADR 0051". Done: only the status lines change.

3. **The refactor of identity.** `refactor(lean)`, then `refactor(elab)`: a table from file index to package, used at each caller of `Token.ofFile`, `Package.mark`, `PackageToken::of_file`, `InstantiationId::of_file`, and `item_text`. The table is the identity today, so no expectation changes. This pull request can merge alone, because it changes no behavior.

4. **The implementation, in two pull requests by feature.**

   - **4a. Directories with one member.** This holds the path form with `/`, the discovery of section 3.2, and the digest of section 3.9. It also holds the root directory, the error paths, and the name map. A directory with a second member is a usage error, "a package directory has one member in this version". Commits: `feat(lean)` (`Package`, `Cli`, `Elab`), `test(lean)`, `feat(package)`, `feat(driver)`, `test(package)`, `test(driver)`, then `test`. The pin of `a/` in `lean/Silicon/Source/Test/Package.lean` changes, because `a/` is now a directory path. The three other path pins keep their text. The shared test `tests/source/check/s023_path_no_file_dir.si` and its map change in the last `test` commit.
   - **4b. Member namespaces.** This holds the second member, the namespaces of section 3.3, and the visibility of 3.4. It also holds the head rule of 3.6, the serialization of 3.8, and the texts of 3.14. Commits: `feat(lean)` (`Resolve`, `Source.Value`), `test(lean)`, `feat(resolve)`, `feat(elab)`, `test(resolve)`, `test(elab)`, then `test`. The last commit changes the pins of "Path without an enum" and of the hidden alias. New directories in `tests/source/packages/` pin each row of 3.14, a cycle across members, the head rule, and the member order.

   A split into a Lean pull request and a Rust pull request is not allowed: the shared tests would then fail on `main`.

5. **The tools.** `feat(xtask)`: a `sec` and `cosim` side can name a directory (`xtask/src/sec.rs`). `feat(srcgen)`: the generator writes some packages as two members, so `diff-si` covers the member order and the paths across members. The rule `srcgen-size` must pass.

6. **The book.** Chapter 10 gets a section "A package with more than one file" with Example 1 and one error. The list of departures loses "A package with more than one file".

7. **The library.** `commit-check` counts a move only when `git -M` finds 50% similarity (`xtask/src/commit.rs`). `core.si` keeps about 25% of `lib.si`, so one split would count about 6,000 changed lines. The split thus comes in small pull requests. Each moves text and qualifies the names that cross the new boundary. No pull request renames an item. A rename such as `pmp_entry` to `pmp::entry` is a later commit of its own.

   | Pull request | Contents                                                                                               | Changed lines         |
   | ------------ | ------------------------------------------------------------------------------------------------------ | --------------------- |
   | 7a           | `git mv lib/rocket/lib.si lib/rocket/core.si`, the map path `"rocket/"` and its digest, and the README | a pure rename, near 0 |
   | 7b           | `muldiv.si`, `alu.si`, `breakpoint.si`, and `rvc.si`                                                   | about 1,016           |
   | 7c           | `pmp.si`, `ibuf.si`, and `arbiter.si`                                                                  | about 1,130           |
   | 7d           | `decode.si`                                                                                            | about 704             |
   | 7e           | the CSR constants, records, and helpers (lines 1,090 to 1,481) into `csr.si`                           | about 784             |
   | 7f           | `CSRFile` (lines 1,482 to 1,893) into `csr.si`                                                         | about 824             |

   `csr` alone counts about 1,608 lines, so it moves in two pull requests. Slice 7a also changes `tests/sec/proven_pkg/pair.toml` and `tests/sec/proven_pkg_ibuf/pair.toml` in a `test` commit: they name `lib/rocket/lib.si`, and they then name `lib/rocket/`.

   Done for each pull request: each line of `tests/inventory/sec.txt` stays, and the lib suite and `cosim` pass. The core IR stays equal: for each `pub` module `M` of `rocket`, `silicon elab` with the package as the root gives equal bytes before and after. As the root, `rocket` has bare names, `base` and `util` keep their prefixes, and the modules of `rocket` take no struct argument. Each pull request is a `refactor`, because no test expectation changes, except the two pair files of 7a.

**The size.** The `lean` entries of slice 6a are the nearest earlier change. `2c27d2f5` changed 170 lines of Lean, and `e4aca3e5` changed 258 lines of Rust. [ADR 0046](0046-a-receiver-call-can-name-its-function-by-a-path.md) changed 423 lines in 14 Lean files. The estimate, outside test data:

| Slice                   | Lines                                                                                     |
| ----------------------- | ----------------------------------------------------------------------------------------- |
| 1. Spec                 | 250 to 350                                                                                |
| 3. Refactor of identity | 100 to 200                                                                                |
| 4a. Lean and Rust       | 400 to 650                                                                                |
| 4b. Lean and Rust       | 500 to 800                                                                                |
| 5. `xtask` and `srcgen` | 100 to 200                                                                                |
| 6. Book                 | 100 to 150                                                                                |
| 7. Library              | six pull requests of 0 to 1,130 lines; about 2,250 moved lines and 39 edited lines in all |

Nobody measured these numbers on a draft.

## Consequences

- `lib/rocket` and the next units of the port can have one member for each ported module, with the license of its own upstream file.
- Two members can each have a helper `gate`. A reader finds `csr::gate` in `csr.si`.
- A user of a package sees no change: `import rocket as r;` and `r::Rocket()` stay. A `pub` item keeps a name that is clear alone.
- Each package of the book and of the tests keeps its file, its map, and its digest. Only a map that names a directory changes.
- `core` writes `decode::` 43 times. A later selective import (M2) can shorten this.
- A local no longer hides an import alias, an enum, or `std` at the head of a path.
- A test outside a package sees only its `pub` items until test members come (point e).

## Alternatives considered

- **A, one namespace for each package.** The owner rejected it. Evidence: 125 of 192 items of `rocket` already carry a prefix by hand. Generic helper names such as `gate` and `pending` clash in the next, larger unit. Silicon lacks the methods, local declarations, and companion objects through which Go and Chisel cope with one namespace.
- **M1, M2, and M3.** Section "The middle designs" gives the case of each.
- **B, C, D, and E.** Section "Other candidates" gives the case of each.
- **Only package directories.** Each map of the tests and the book changes its digest. Chapter 10 loses its start with one file.
- **Imports in the package scope.** A deleted `import` in one member then breaks another member, far from the cause.
- **A digest of the joined bytes.** Two splits of one text then give one digest. But the names of members are namespaces, and they show in messages and in the name map.
- **Ignore a subdirectory.** A later nested namespace would then change the meaning of an existing package.
- **Reject each subdirectory.** A directory `docs/` with notes would then stop the build. Rule 7 rejects only a subdirectory with `.si` files.
- **One split of `rocket` with a `Size-Exempt:` trailer.** It counts about 6,000 lines in one review.

## Decided questions

The owner decided each question on 2026-12-26, as this ADR recommended. Each point shows two sources or forms:

- **(H) Flat or per file.** Decided: a namespace for each file. Section "The two designs on `csr.si` and `core.si`" shows both forms.

- **(I) Items local to a module body.** Decided: a next ADR, before the next unit of the port. Section 3.13 gives the two sources and the code after the change:

  ```text
  now:   enum Phase: UInt[3] { ... }   pub module MulDiv() { reg state: Phase = Phase::Ready; ... }
  later: pub module MulDiv() { enum Phase: UInt[3] { ... }  reg state: Phase = Phase::Ready; ... }
  ```

- **(J) Module names unique in a package.** Decided: yes, now. The cost: two private modules `Queue` in two members are `S002`, and one must take another name. The other form puts the member into each emitted name and into the name map:

  ```text
  unique (this ADR): fifo.si: module Queue   core.si: module Queue   -> S002 "Module name twice"
  not unique:        rocket$0_1_0r$0h...$fifo$Queue and rocket$0_1_0r$0h...$core$Queue, a new field of ADR 0035
  ```

- **(a) The placement of the constants.** Decided: L1, the constants of `Consts.scala` in `decode.si`.

  ```text
  L1: decode.si: const CSR_N: UInt[3] = 0;     core.si: decode::CSR_N   (57 qualified uses)
  L2: csr.si:    const N: UInt[3] = 0;         core.si: csr::N          (210 qualified uses)
  ```

- **(b) Selective imports for a hot path (M2).** Decided: not now, and no glob form later.

  ```text
  now:   let id_ctrl = decode::decode_completed(id_inst);
  later: a selective import of `decode_completed` from the member `decode`, in a form that a later ADR fixes
  ```

- **(c) The one-file form.** Decided: keep it, so the book and 176 maps stay.

  ```text
  both forms:       "counters/lib.si" and "rocket/"
  directories only: "counters/" and "rocket/", with a new digest for each map
  ```

- **(d) The top of a package.** Decided: a root directory.

  ```text
  root directory: silicon build lib/rocket/ --top 'Rocket()' --deps lib/rocket.deps
  dependency top: silicon build --deps lib/rocket.deps --top 'rocket::Rocket()'
  ```

- **(e) Tests that see the items of a package.** Decided: a later ADR adds test members. A command takes a root directory and extra root files, which join the root package for that run. A test then names `csr::gate`, and no digest changes, because the root has none.

  ```text
  now:   tests/source/lib/rocket/alu.si: import rocket as r; instance a = r::RocketALU();
  later: silicon run lib/rocket/ tests/source/lib/rocket/gate_test.si --top 'GateTest()'
  ```

- **(f) The form of a file name.** Decided: `[a-z][a-z0-9_]*\.si`, with `.` and `_` names that do not count, and the stem `lib` reserved.

  ```text
  members: alu.si, csr_file.si          errors: Alu.si, alu.SI, csr-file.si, lib.si          ignored: .#alu.si, _draft.si
  ```

- **(g) The split of `rocket`.** Decided: the six pull requests of slice 7, each a move with the qualified names.

  ```text
  six pull requests: 7a rename, then 7b to 7f below 1,500 lines each
  one pull request:  about 6,000 changed lines and a Size-Exempt: trailer
  ```

- **(h) The group prefixes.** Decided: keep them in the split. Later, a small member for a group of codes that share values (`FN_`, `M_`). Use an enum only for codes with distinct values that form a state, such as `Phase`.

  ```text
  member: memcmd.si: const XSC: UInt[5] = 7;               core.si: memcmd::XSC
  enum:   enum MemCmd: UInt[5] { XRD = 0, XWR = 1, ... }   core.si: MemCmd::XSC, and `mem_cmd: MemCmd`
  ```

- **(i) The outside view (M3).** Decided: the flat `pub` surface now, with the stem `lib` reserved for a later root file.

  ```text
  flat surface:   r::CSRFile()
  member path:    r::csr::CSRFile()
  root file:      rocket/lib.si: pub import csr::CSRFile;   user: r::CSRFile()
  ```

- **(k) One alias for one dependency in the whole package.** Decided: no. The rule puts an `S002` in another member, far from the cause:

  ```text
  aaa.si:  import util as b;     core.si: import base as b;   -> valid (this ADR)
  with the rule: S002 at the later alias in member order, in core.si, for a change in aaa.si
  ```

## Open

Claims that this ADR did not verify:

- **The survey.** Each row comes from the knowledge of the author. No source of a language was read for this ADR. The count of about 30 files of the Chisel package `rocket` comes from the review.
- **The counts of qualified uses.** A script found them. It skips fields, locals, and parameters by patterns, not by a parse.
- **Lean and names that are not UTF-8.** This ADR expects `readDir` to give such a name in a form that fails rule 3. Nobody tested it.
- **No struct, enum, or function name in the core IR of `rocket`.** The equality of slice 7 depends on it. The check of slice 7 shows it.
- **The sizes.** The estimates come from the commits of slice 6a and ADR 0046, and from the line ranges of `lib.si`.

## Decisions that the owner must confirm

- A package is a file or a directory, and a map path that ends with `/` names a directory.
- Each `.si` file of a directory is a member: a lowercase ASCII name, a regular file, sorted by bytes. Names that start with `.` or `_` do not count, and the rules reserve the stem `lib`. A violation is a usage error.
- A subdirectory with `.si` files and a link inside a package are errors.
- Each member is a namespace with the name of its stem. A sibling item needs `stem::x` and no import (H).
- Two visibility levels. `pub` exports flat at the top of the package, and `pub` names are unique in it. A user writes `r::CSRFile()`, and the stem `lib` stays reserved for a later root file (i).
- Items local to a module body come in the next ADR (I).
- Module names are unique in a package, with or without `pub` (J).
- The constants of `Consts.scala` stay in `decode.si`, and the split keeps the group prefixes (a, h).
- No selective import now, and no glob form later (b). The one-file form stays (c).
- A test that reaches a private item waits for a later ADR (e). The top of a package is a root directory (d).
- The head of a path never names a local. Two members can use one alias name for two dependencies, with no rule of one alias for the package (k).
- The digest of a directory is the SHA-256 of the `sha256sum` listing of its members, sorted by bytes.
- No new keyword, no new error code, and no new field in an emitted name.
- The slices are the spec, the acceptance, the refactor, the implementation, the tools, the book, and the library. The implementation takes two pull requests, and the library six, each a move with no rename (g).
