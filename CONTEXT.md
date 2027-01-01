# Context

This file is the project glossary. Each term has one definition. Use the term with this meaning only. An `_Avoid_` line lists synonyms that the project rejects. `xtask` makes the vale vocabulary from this file.

## Language and semantics

### core IR

The small intermediate representation that has a formal semantics in Lean 4. It contains registers, memories, combinational logic, and module instances. Elaboration produces it.

_Avoid_: intermediate language

### elaboration

The step that evaluates parameters, generics, and loops of the source. Its output is core IR without these constructs.

_Avoid_: unrolling

### register

A state element that updates once per clock edge. It is a first-class primitive of the language.

_Avoid_: flop, flip-flop

### memory

An addressable array of state elements in the core IR.

### module

A named hardware unit with ports. A module declaration defines it. A design uses it through instances.

_Avoid_: entity

### instance

One use of a module inside another module. Each instance has its own state.

### instantiation

A module together with its specific elaboration inputs, for example its parameters. `InstantiationId` identifies it.

### design

The full hierarchy of instances under one top module. Its semantics is a Mealy machine.

### port dependencies

The map from each output of a module to the inputs that the output reads in the same cycle. The checker infers them from the module body.

### step function

The Lean function that defines one step of a design. It maps a state, an input, and an event to the next state and an output.

_Avoid_: transition function

### black box

A primitive with an assumed contract and no Silicon body. Examples are SRAM macros, PLLs, vendor IP, and clock gates.

_Avoid_: blackbox

### clock domain

The set of registers and memories that one clock drives. The core IR has no domain check. In the source, a crossing between two clock domains goes through an extern.

### event

The set of clock inputs of the top module that have an edge in one step. The step function takes it. For a design without externs, the empty event is a hold step: each state stays. Externs are excluded, because the environment can change the state of an extern without an edge. The full event has an edge for each clock. In a core vector line, the field `ev=(...)` gives it.

### .sil file

A core IR file in the text format.

### .si file

A Silicon source file.

### edition

A version of the source language rules. Each package selects one edition. Packages with different editions work together.

_Avoid_: language version

## Correctness

### translation validation

A check for each compiler run. The compiler emits the core IR as a `.sil` file, and the Lean checker `silicon-check` confirms it. It replaces a verified compiler.

### LEC

Logical equivalence checking. A tool, for example `circt-lec`, proves that the core IR and the emitted Verilog have the same behavior.

_Avoid_: equivalence check

### reference lowering

The Lean function `lower` from the core IR to MLIR. LEC compares the output of the CIRCT pipeline against its output.

### memory model

The MLIR module for one memory configuration. Lean generates the reference memory model, and the theorem `mem_model_correct` proves it. The Rust backend generates its own memory model. LEC validates it against the Lean memory model.

### trust boundary

The line between the parts that are proven, the parts that are validated, and the parts that are trusted. `doc/trust.md` describes it.

### oracle

A tool or a model that can say "wrong" mechanically. Each agent works against an oracle.

### suite

A directory of test files under `tests/core/` or `tests/source/`. The directory selects the command and the oracle. The crate `testkit` runs each suite.

### directive

A comment line in a test file that gives its expectation, for example `expected-error` or `STEP`. Both languages use the same directive names.

### inventory

A reviewed file in `tests/inventory/` that lists the expected results of a tool or its known gaps. A difference between the tool and its inventory fails the check.

### spec coverage

The check that each error code, construct, command, and budget of the specs has a test in the suites. `cargo xtask coverage` runs it.

### mutant

A copy of the code with one small change from `cargo-mutants`. A test kills the mutant when it fails on it. A surviving mutant shows a missing test.

### source generator

The dev-only crate `srcgen`. It makes random source programs for `cargo xtask diff-si`: lifted core designs, typed programs, their twins, and their mutations. Its static evaluator models only the programs that its builder makes.

## Packages and names

### package

A unit of source that Lattice resolves and Silicon compiles. It has a name, a version, and an edition.

### PackageId

The exact identity of a source package. It contains the name, the version, the canonical source identity, and the source content digest.

### ModuleId

The identity of a module: its package and the qualified declaration path. The package is a `PackageId`, or the token `root` for the root package.

### InstantiationId

The identity of an instantiation: a `ModuleId` and the module arguments after their typed use at the parameter types.

### uniquification

The mandatory step that puts the package identity into each emitted module name of a dependency. Two versions of one package then do not collide.

_Avoid_: name mangling

### emitted name

The globally unique name of a module in the output HDL. Uniquification makes it from a readable package prefix and an identity digest. A module of the root package has no prefix.

_Avoid_: mangled name

### name map

A machine-readable map from source names to full identities, emitted names, and source locations. Tools use it to find a source name from an emitted name.

### dependency map

The resolved package graph that Silicon reads with the flag `--deps`: the packages, their alias tables, and the extern entries. A later tool, Lattice, will write it. Until then, a test writes it by hand. Pass 0 of the front end checks it.

_Avoid_: lock file

### root package

The package of the file or the root directory on the command line. It has no entry in the dependency map, and its modules have bare emitted names.

### package file

A package of one `.si` file. Its entry in the dependency map has a path without a last `/`, and its digest is the SHA-256 of the file. It has one namespace with the empty path.

### package directory

A package that is a directory of `.si` files. Its entry in the dependency map has a path with a last `/`. Its digest is the SHA-256 of the listing of its members. Each member is a namespace.

### root directory

A directory as the root argument of a command. Its members are the members of the root package.

### member

A `.si` file of a package directory or of a root directory, whose name does not start with `.` or `_`. Each member is a namespace with the name of its stem. An item of another member needs the path `stem::x`.

### stem

The name of a member without `.si`, for example `csr` for `csr.si`. It has lowercase letters, digits, and `_`, it starts with a letter, and it is not a keyword, `std`, or `lib`.

### member order

The order of the members of a directory by the bytes of their names. The listing of a digest and the file indices of the members follow it.

### package prefix

The three fields before the module name of an emitted name of a dependency: the package name, the version, and a digest of the `PackageId`.

### external name

The emitted name of an extern module. The dependency map gives it. Uniquification does not change it.

### import alias

The name that `import ... as` binds in a file. It names one dependency of the package of the file.

### semantic artifact

A deterministic compiler output that holds the meaning of a package, for example its elaborated core IR. Proofs and synthesis depend on it.

## Front end

### front end

The compiler stages from a `.si` file to core IR: `syntax`, `parse`, `resolve`, `typeck`, and `elab`.

### reference elaborator

The Lean function that elaborates a `.si` file and a top selection into core IR. Its output defines the meaning of a source design. `silicon-check validate` compares each Rust elaboration with it.

### top selection

The top module of a build and its static arguments, for example `Counter(8)`.

### static value

A value that elaboration knows completely, for example an integer, a Boolean, a string, or a type. A signal never becomes a static value.

### comptime

The keyword that marks a static parameter, a static function, a static branch, or a static loop. Elaboration executes these constructs.

### generic pre-check

The checks of `typeck` that need no static values. They run on each item, also on an item that no instantiation uses.

### receiver call

The call `x.m(args)`. It calls the function `m`, and its receiver `x` binds to the first parameter of `m` without a written `comptime` mark. The function can also be a path, as in `x.b::f(args)`. The receiver evaluates before the explicit arguments.

### pending root

The root of a place while a `mut` actual or an assignment with that root runs. In its window, a second `mut` actual or an assignment with this root is `S008`.

### window

The part of the source in which a root stays pending. For a `mut` actual, it is the indices of the actual and each later argument of the call. For an assignment, it is the indices of the place and the right side.

### budget

A limit of one elaboration: the fuel, which all parts of the elaboration share, or the nesting depth. An elaboration that goes above a budget fails with an error.

### cost unit

The unit of fuel. Elaboration charges cost units for each expression node and each statement. It also charges the size of each static value that it reads or makes, and each core node that it emits. This cost model is normative.

### structural context

A place in the source that elaborates a type, a constant, or a signature, where a graph effect is `S016`.

### structural path

The core IR name that elaboration gives to a declaration. It contains the enclosing loop values and call sites. It contains no byte offsets.

### slice

A set of language features that one milestone adds. A slice closes the full oracle loop before the next slice starts.

### source vector

An input line or an output line of a top module in source terms: source port names and source values.

### leaf

A part of a value or of a type, at any depth, that is not a container and not `()`. A leaf of a value is a static value or a hardware value. A leaf of a hardware data type has the type `Bool`, `UInt[W]`, or `SInt[W]`. A type without a leaf, for example `Unit` or `[T; 0]`, is empty.

### hardware leaf

A leaf of a value that is a hardware value. Elaboration lowers each hardware leaf of an aggregate to one core value.

### hardware aggregate

A container with at least one hardware leaf. A container without a hardware leaf is a static value. A list never holds a hardware leaf.

### reference aggregate

A hardware aggregate that refers to a whole port, register, wire, or child output, or to a static part of one. It holds its type. It does not expand into its leaves, so a read, a selection, and a typed use of it take constant work. It has the zero size of its type.

### leaf name

The core name of one leaf of an aggregate binding. It is the name of the binding and its version, then one field for each step to the leaf. A record field is a user field, and an array index or a tuple element is the made field `<k>e`. For example, the field `a` of the port `p` is `p$a`.

### shared condition

The condition of a hardware `if` whose walk makes two or more `mux` nodes. Elaboration marks it once, and the lowering binds it to one temporary that each leaf statement uses. A core name or a constant gets no mark.

### packing order

The order of the leaves of a hardware data type. Array index 0, tuple element 0, and the first record field come first, recursively. A memory word puts the first leaf in the least significant bits.

### port layout

The order of the core ports of a module: the domain ports, the inputs, then the outputs. The domain ports follow the clause order (`d$0clk`, then `d$0rst`). The inputs and the outputs each sort by source name. The leaves of one port follow in packing order. `Source.Layout` and `elab::layout` define it.

### domain formal

A name of the `domains` clause of a module or an extern module. It binds a domain value of the type `Domain`. A module without a clause has the one formal `clock`.

### declared domain

The domain of a port, a register, a wire, or a memory: its annotation `in d`, or else the default domain of its module.

### domain map

The clause `with { c = p, ... }` of an `instance`. It gives each domain formal `c` of the child the domain `p` of the parent. It is not part of the `InstantiationId`.

### domain tag

The set of domains that a hardware value reads through the combinational graph of its module. A constant has the empty set. It is not the tag of an enum.

### tag check

The check of slice 6b on each lowered module with two or more domains. It rejects a node that mixes two domains and a value of one domain at a target of another. A violation is `S024`.

### crossing input

An input of an extern that a `crossing` field of its map entry names. It takes a value of another domain. It is the only place where a value crosses from one domain to another.

### enum

A nominal hardware data type with a tag type and a set of variants. It lowers to two leaves: the tag, then the packed payload. Slice 3 of the front end adds it.

### variant

One case of an enum. It has a name, a fixed tag value, and zero or more payload types. A variant path such as `Op::Load` names it.

### tag

The leaf of an enum value that selects its variant. Its type is `UInt[W]`. A tag can have a value that no variant declares, for example from a port.

### payload

The leaf of an enum value that holds the data of its variant. It packs the payload values in packing order, with the high bits zero. Its width is the largest payload of the variants.

### pattern

A literal, a variant path with binders, or `_` before the `=>` of a `match` arm. An arm holds one pattern, or a list of patterns with a `|` between two patterns. A pattern matches a set of values of the scrutinee type.

### binder

A name in a variant pattern. It binds one payload value of the variant for the expression of its arm.

### scrutinee

The value that a `match` examines. A scrutinee without a hardware leaf selects one arm during elaboration.

### coverage

The rule that the arms of a `match` match each value of the scrutinee type exactly once. It counts each value of the type, not only the declared tags. A violation is `S021`.

### handle

A value that refers to a register, a wire, a memory, an instance, or a child input. Its identity is its structural path and its owner. A handle copies as an identity, and it is neither static nor hardware data.

### handle type

The type of a handle: `Reg[T]`, `Wire[T]`, `Mem[T, N]`, `Input[T]`, or `Instance[M, args]`. A typed use at a handle type keeps the handle, and a typed use at a data type reads it.

### resource-typed formal

A parameter of a function with a handle type. It keeps its argument as a handle and does not read it.

### builtin

An operation with a fixed name that the compiler gives, for example `resize` or `len`. Slice 4 of the front end adds the five `@` builtins: `@TypeOf`, `@typeInfo`, `@Struct`, `@field`, and `@ports`. A builtin is not a macro, and the source cannot add one.

### query

An `@` builtin. It reads static facts of a binding, a type, or a child, or it makes a type or a selection from them. A query makes no hardware and instantiates no module. A query-shaped stage of the Rust front end (decision F9) is a different idea: a pure function of its key.

### port family

A namespace of ports with one basename and static `Nat` keys, for example `req[0]` and `req[3]`. Each entry is one whole port. A port family is not a value, so it has no length and no hardware index.

### public key

The name of a port that the parent, the port schema, and the core name use. It is the binder of the port, its family entry, or its `as` key. A call frame of a helper does not change it.

### as key

The key after `as` in a port declaration, for example `input pin: T as key;`. It is a static `String` or a `PortKey`, and it gives the public key of the port. The binder stays the name of the port in the body.

### observation record

The record that one call of the source builtin `diagnostic` appends during elaboration. The command `observe` prints the records. An observation record is not a diagnostic.

### diagnostic

The report of one error of the front end. It has a code, spans, notes, help, and suggested edits. Only its code, its line, and its column are normative. The records of the source builtin `diagnostic` are observation records, not diagnostics.

_Avoid_: hint

### applicability

The confidence of a suggested edit in a diagnostic: machine-applicable or maybe-incorrect. A tool applies only a machine-applicable edit without a human.

## Contracts

### contract

An independent, executable Lean specification of a module: a `Spec` of the binding schema of the module. It has its own state, start, step, outputs, and `allowed` predicate. It does not import the actual machine.

### attachment

The clause `conforms a::C(args) using b::P(args)` of a module. It names a contract and a proof. It is a request to check conformance, not a claim.

### proof companion

The Lean constant that `using` names. Its type is the `Cycle` of the contract application and the actual machine.

### binding schema

The complete, exact list of the inputs, the resets, the events, and the outputs of a top, with their source types. The contract and the actual machine share it. The command `schema` prints it.

### actual machine

The core `step` of the validated design of a top, as a `Machine` of its binding schema. It is not a second model of the design.

### actual module

The Lean module that `silicon-check` writes for one run of `certify`. Both front ends print its text with `schema --lean`. It holds the binding schema, the canonical core design as a literal, the actual machine, and the state projections.

### cycle refinement

A relation between the actual state and the contract state with the obligations 2 to 5 of v0.1 section 7. It gives equal outputs at each step after a reset, on each input that the contract allows.

### certificate

The file `OUT.cert` of a successful `certify`. It records the claim, the axioms, and the SHA-256 of each input of the claim. A run never accepts an earlier certificate.

### evidence policy

The set of axioms that a certificate can use. The base policy allows `propext`, `Quot.sound`, and `Classical.choice` only.

### axiom audit

The check that the proof of a certificate uses only the axioms of the evidence policy. It rejects `sorry`, `native_decide`, and each axiom of a user.

### import rule

The rule that the import closure of a contract holds neither the actual module nor a proof companion.

## Process

### architecture review

A review of the whole system against `doc/architecture.md`, the ADRs, and `doc/trust.md`. A fresh Opus reviewer subagent does it. It is separate from the review of a diff.

### architecture path

A path whose change requires an architecture review of the pull request. `doc/architecture.md` lists these paths.

### drift review

A periodic architecture review. It runs after 15 merged pull requests or after one week, whichever comes first.

### milestone review

A full architecture review at each milestone, for example at the end of a build step. A fresh Opus reviewer subagent does it.

### human gate

An area where only the user accepts a decision. The areas are the core IR semantics, the language design, and the trust boundary.

### worktree

A git worktree under `.claude/worktrees/`. Each task has its own worktree and its own branch.

### orchestrator

The main Claude Code session. It splits work, dispatches subagents, reads their results, and merges. It does not write product code.

_Avoid_: coordinator
