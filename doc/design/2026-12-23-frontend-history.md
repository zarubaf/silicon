# Front-end history

- Status: accepted
- Date: 2026-12-23

## H1. Purpose and scope

This document holds the history of the front end: the decision records, the slices with their done criteria, the phases, and the follow-up issues.
It is a part of [the front-end spec](2026-10-09-frontend.md), which defines the language.
A reader who wants a rule of the language does not need this document.

One rule decides where a text belongs.
A section, a paragraph, a table, or a list item with its sub-items is a unit.
A unit belongs to this document when each of its sentences records one of these items:

- A decision with its question, or the source of its reasons.
- The features, the done criteria, or the status of a slice.
- A phase of a slice: its order, its writer, its size, and the changes that it makes.
- A follow-up issue.

A unit stays in the front-end spec in each of these cases:

- It is the only place that states a rule of the language, a format, or a message text.
- It defines a term or a list that a rule of the front-end spec uses.
- It states a rule and its history together.
  The unit stays whole, for example a cell of the code table of section 6.1.
  A decision row is the exception.
  It moves when its rule also stands in a section of the front-end spec or of a spec that it names.

Thus these units stay in the front-end spec:

- The paragraph of section 12 that defines a slice and gives the rule of the keywords.
- The decision row F55.
  Rules of section 5.6 name it as the list of the argument types of an attachment.

These rules apply to the text of sections H2 to H15:

- A section number with the prefix `H` names a section of this document.
  The number after the prefix is the number of the section in the front-end spec, so the numbers have gaps.
- A section number without a prefix names a section of the front-end spec.
  Its sections 2, 12, 14, and 15 point to this document.
- The words "this spec" name the front-end spec together with this document.
- A decision row records the decision at its time.
  Where a row differs from a rule of the front-end spec, the rule of the front-end spec holds.
- A decision row keeps its number.
  A reference to a row, for example F37, names the row of section H2 in each document.
  Row F55 is in section 2 of the front-end spec.

## H2. Decisions

| # | Question | Decision |
| -- | -- | -- |
| F1 | Where does the source meaning live? | In a Lean reference elaborator. The meaning of a design is the core IR `step` of its output. |
| F2 | How does Rust agree with Lean? | `silicon-check validate`: byte equality after `canonicalize`. A rejection gives the same first code, line, and column. |
| F3 | What does Lean read? | The `.si` text. Lean has its own parser, so the oracle also covers the parser. |
| F4 | Which features? | All v0.1 features, in slices. Multiple domains need the event semantics of the core IR (F51). Packages come in slice 5, contracts in slice 6a, and more domains in slice 6b (F50). |
| F5 | First slice | Comptime with instance arguments and a normative cost model. It closes the full oracle loop. |
| F6 | Budgets | A normative cost model. An exceeded budget is an elaboration error with a code. |
| F7 | Output names | Structural paths, collision-free by construction. The language reserves no name. A module name gets a digest only when it is too long. |
| F8 | Validation in a build | On by default. Interactive builds can opt out. |
| F9 | Incrementality | The Rust code is query-shaped now. `salsa` comes with the LSP. |
| F10 | Memory | The source memory has a synchronous read. Elaboration lowers it onto the current core memory. |
| F11 | Layer order | `core-ir` is the first layer. `elab` depends on it. |
| F12 | Type checks | A generic pre-check in `typeck` and a check for each instantiation in `elab`. |
| F13 | End goal for the Rust front end | A proof through Aeneas. Until then, validation on each run is the oracle. |
| F14 | How does an aggregate lower? | To its leaves: one core value for each leaf. Only a memory word packs its leaves (slice 2). From slice 3 on, an enum payload packs too (F24). |
| F15 | How do the records of `diagnostic` come out? | Once for each `InstantiationId`, through the command `observe`. A done instantiation does not replay them. This deviates from v0.1 section 9 (slice 2). |
| F16 | How deep can a value or a type nest? | The nesting depth budget bounds it, as it bounds the active calls (slice 2). |
| F17 | How does a later slice merge? | One pull request for each feature group, with a Lean commit, a corpus commit, and a Rust commit (section H14.2). |
| F18 | How does a call site get its number? | By its call node, in pre-order of the resolved AST with the children in source order (section 7.3). Slice 2 changes the core names of one slice-1 case. |
| F19 | What does a hardware `if` give for two static arms of a type that is not hardware data? | Equal arms give the static value, and different arms give `S011` (section 7.4). Slice 2 changes the result of slice 1, which gives `S010`. |
| F20 | How does a decoder choose between cases? | By an `enum` with payloads and a pure, exhaustive `match`, in slice 3 ([ADR 0021](../adr/0021-enums-and-a-pure-match.md)). This deviates from v0.1, which has neither. |
| F21 | What is the identity of the prelude type `ReadResponse`? | A struct item of the prelude, with the package token `prelude` in its serialization (sections 5.6 and 7.1). A user struct with the same name is a different type. |
| F22 | What identifies an instantiation? | Its module and its arguments after their typed use at the parameter types (sections 5.3 and 7.1, #188). |
| F23 | How does a source name a variant? | By a path of two parts, as in Rust: `Op::Add` is a value, and `Op::Load(x)` constructs one (slice 3, section 5.6). A path whose first part is not an enum is `S003`. |
| F24 | How does an enum lower? | To two leaves, `tag` and `payload`. The payload packs the leaves of its variant, first leaf in the low bits, as a memory word does (slice 3, [ADR 0025](../adr/0025-enum-payload-packs-its-leaves.md)). |
| F25 | Which patterns can a `match` arm have? | An integer literal, also with `-`, `true`, `false`, a variant path with one binder or `_` for each payload value, and `_` (slice 3, [ADR 0027](../adr/0027-match-patterns-are-literals-and-variants.md)). No constant and no range is a pattern. [ADR 0054](../adr/0054-a-match-arm-can-list-patterns.md) lets an arm list patterns (F89). |
| F26 | Can `reinterpret` convert an enum? | Yes, between an enum `E` and `UInt[data_bits(E)]`, in packing order (slice 3, section 7.4). This deviates from v0.1, where `reinterpret` takes no aggregate. |
| F27 | Which code does the coverage rule of a `match` give? | A new code `S021`, in pass 5 (slice 3). It also covers two variants with one tag value. It enters section 6.1, Lean, and Rust together, in phase 3 of section H14.3. |
| F28 | Can a handle have more than one name? | Yes. A handle copies as an identity, and `S018` counts the bindings of a resource through each alias (slice 3, [ADR 0026](../adr/0026-handles-copy-as-identities.md)). |
| F29 | Can a helper declare a port? | Not in slice 3. A port in a `fn` stays `S004` until the `as` keys of slice 4 give computed port names. A helper can declare `reg`, `wire`, `mem`, and `instance` (slice 3). Slice 4 closes this row (F37). |
| F30 | Which `@` builtins exist? | The five of v0.1, with their names: `@TypeOf`, `@typeInfo`, `@Struct`, `@field`, and `@ports`. Each other `@` name is `S001`. No builtin makes hardware (slice 4, [ADR 0028](../adr/0028-builtins-are-a-closed-set-of-static-queries.md)). |
| F31 | Which effects can the keys and the arguments of a query have? | They evaluate in a structural context. A pure call is valid there. A graph effect or a mutation of an earlier binding is `S016` (slice 4, [ADR 0028](../adr/0028-builtins-are-a-closed-set-of-static-queries.md)). A key of a query operand has the guard kind `query`, with texts of its own ([ADR 0030](../adr/0030-query-keys-have-their-own-effect-texts.md)). An argument of `@typeInfo` and `@Struct` has the guard kind `arg`, with texts of its own ([ADR 0031](../adr/0031-builtin-arguments-and-builtins-in-a-type.md)). |
| F32 | Which operand do `@TypeOf` and `@ports` take? | A place: a name, parentheses, fields, `.N` selectors, static indices, and an `@field` selection. The parser rejects each other form with `S001` (slice 4, section 9.3). |
| F33 | What does `@typeInfo` give for an enum? | The kind `enum`, the tag type as `element`, `data_bits` as `width`, and one `VariantInfo` for each variant in `variants` (slice 4). This deviates from v0.1, which has no enums. |
| F34 | Which code does the name rule of a computed name give? | A new code `S022`, in pass 5 (slice 4). It covers a public port name, a field name of `@Struct`, and the index of a scalar `PortKey`. It enters section 6.1, Lean, and Rust together, in phase 3 of section H14.4. |
| F35 | Where is the name of a port family visible? | In the whole module body. The resolver collects each indexed declaration at each block depth (slice 4, [ADR 0029](../adr/0029-port-families-and-public-keys.md)). A family that a helper declares has the scope of the helper body, and its entries are ports of the owner (#339). |
| F36 | Which core name does a family entry get? | The made field `<k>f` after its basename, for example `req$3f` (slice 4, section 7.2, [ADR 0029](../adr/0029-port-families-and-public-keys.md)). |
| F37 | Can a helper declare a port? | Yes, from slice 4 on. The port keeps its binder or its `as` key as its public name, and the call frame does not change it. A second port with one public name is `S019` ([ADR 0029](../adr/0029-port-families-and-public-keys.md)). |
| F38 | What is the identity of a record type of `@Struct`? | Its ordered list of names and normalized field types, as in v0.1. Two equal lists give one type. A declared struct stays nominal (slice 4, [ADR 0028](../adr/0028-builtins-are-a-closed-set-of-static-queries.md)). |
| F39 | Can a builtin stand in a type position? | Yes, each builtin. It evaluates as an expression in the structural context of the type. A value that is not a `Type` is `S010` (slice 4, [ADR 0031](../adr/0031-builtin-arguments-and-builtins-in-a-type.md)). |
| F40 | Which input gives the package graph? | A dependency map in an S-expression format of Silicon (section 11.6), with the flag `--deps`. Lattice writes it later, and a test writes it by hand now (slice 5, [ADR 0034](../adr/0034-packages-reach-the-compiler-as-a-dependency-map.md)). |
| F41 | How many source namespaces does a package have? | One, with one file, in slice 5. `import axi as a;` names one dependency. A longer import path is `S004` until source namespaces come ([ADR 0034](../adr/0034-packages-reach-the-compiler-as-a-dependency-map.md)). |
| F42 | Which emitted name does a module get? | A module of the root keeps its bare name. A module of a dependency gets the prefix `PKG$<M>_<m>_<p>r$0h<hex16>` before its name (slice 5, section 7.1, [ADR 0035](../adr/0035-grammar-of-emitted-module-names.md)). |
| F43 | Which package token does the serialization hold? | The full `PackageId` for a dependency, `(package "axi" "1.8.0" "<source>" <64 hex>)`. The root keeps `root` and has no `PackageId` (slice 5, [ADR 0035](../adr/0035-grammar-of-emitted-module-names.md)). |
| F44 | Which code do the rules of the dependency map give? | A new code `S023`, in a new pass 0 and in pass 5 for the extern entries (slice 5). It enters section 6.1, Lean, and Rust together, in phase 2 of section H14.5 ([ADR 0034](../adr/0034-packages-reach-the-compiler-as-a-dependency-map.md)). |
| F45 | Which code does a private item give? | `S003` in pass 3. A path `a::x` resolves only to a `pub` item of the package (slice 5, section 5.6). |
| F46 | Where are the prelude items? | In the built-in package `std`, in its namespace `prelude`. Each prelude name stays visible without a path, and `std` is a prelude name that a user can shadow. The token `prelude` becomes `std` (slice 5, #208). |
| F47 | What does the string of an `extern module` mean? | A locked artifact key. The dependency map gives the external name, the clock and reset port names, and the port dependencies. An extern has no parameters, one domain or none, and scalar ports (slice 5, [ADR 0036](../adr/0036-extern-module-binds-a-locked-artifact-key.md)). |
| F48 | How does a position in a dependency print? | With the path of its file from the map: `error[S003]: axi-1.8.0/lib.si:3:5: ...`. A position of the root and an `S023` of the map print as before, without a file (slice 5, section 6.2). |
| F49 | What does the name map hold? | One line for each emitted module and each extern. A line gives the emitted name, the package token, the item, the arguments, and the source position (slice 5, section 7.1, [ADR 0035](../adr/0035-grammar-of-emitted-module-names.md)). |
| F50 | What does slice 6 hold? | The contracts and the domains, in two milestones: 6a, contracts, and 6b, domains (section H12.7, [ADR 0038](../adr/0038-slice-6-splits-into-contracts-and-domains.md)). Slice 6a comes first. Its binding schema has the list of domains and the event subset already, so slice 6b keeps the format. |
| F51 | Which core IR work comes before slice 6b? | The multi-clock part of #11. Issue #538 did it: the event semantics, an extern with more clocks, and the vectors with events ([ADR 0039](../adr/0039-core-step-takes-an-event-of-clock-edges.md)). Asynchronous reset and #12 stay after v0.1, and the core IR gets no CDC primitive ([ADR 0038](../adr/0038-slice-6-splits-into-contracts-and-domains.md)). |
| F52 | Which document specifies the contracts? | [The contracts spec](2026-12-19-contracts.md): the binding schema, the actual machine, the obligations, the checker, and the certificate. This spec has the syntax, the resolution, the `S` codes, and the phases ([ADR 0037](../adr/0037-contracts-bind-a-generated-actual-module.md)). |
| F53 | Where do the Lean modules of a package come from? | From the `lean` entry of the package in the dependency map. It gives the Lean namespace of the package, and the name, the path, and the SHA-256 of each module (section 11.6). Pass 0 checks it with `S023` (slice 6a). |
| F54 | How does a contract path resolve? | `a::C` names the Lean constant `N.C`. `a` is an import alias, and `N` is the Lean namespace of the package of `a` (slice 6a, section 5.6). |
| F56 | What is the actual machine? | The core `step` of the validated design. The checker writes it as a generated Lean module with the design as a literal, and both front ends print its text with `schema --lean`. The kernel checks the design with `decide +kernel`. `just actual` builds the actual module of each corpus design without an extern, also `names_keywords`. The kernel checks `checkK`, and `checkK_sound` gives `accepts` (#585) (slice 6a, [ADR 0037](../adr/0037-contracts-bind-a-generated-actual-module.md)). |
| F57 | Which start does a certificate use? | None. A certificate gives the after-reset guarantee: the obligations 2 to 5 of v0.1 section 7. Obligation 1 leaves, because the initial state of a design is free (section 11.2). |
| F58 | Where does the checker live? | In `silicon-check certify`. The checker builds the Lean modules itself with the pinned Lean, and it loads them at run time. `silicon certify` only calls it (slice 6a, [ADR 0037](../adr/0037-contracts-bind-a-generated-actual-module.md)). |
| F59 | Does a certificate compose the certificates of the children? | No. A certificate covers one top with its children unfolded, as v0.1 section 7 allows. Seals and exported child guarantees are a follow-up (section H15). |
| F60 | Can a contract cover an extern? | No. `conforms` on an `extern module` is `S004`, and a design that reaches an extern gets no certificate (`C002`). No foreign digital model exists (slice 6a). |
| F61 | Does slice 6 have the event refinement of v0.1 section 8? | No. Its library document is not in the repository, so it stays out of the v0.1 front end (section 1, [ADR 0038](../adr/0038-slice-6-splits-into-contracts-and-domains.md)). |
| F62 | What does a certificate hold? | The SHA-256 of each input of the claim, in the S-expression file `OUT.cert`. No run accepts an earlier certificate. The base policy allows `propext`, `Quot.sound`, and `Classical.choice` only (slice 6a). |
| F63 | Which codes do the failures of a contract give? | A source error of an attachment keeps an `S` code: `S003`, `S004`, `S010`, or `S023`. The checker has its own code family, `C001` to `C008` of the contracts spec, with exit code 1 (slice 6a). |
| F64 | Can a call stand in a type position? | Yes, as a builtin can (F39). It evaluates as an expression in the structural context of the type. A value that is not a `Type` is `S010` (slice 6a, section 5.6). |
| F65 | What is a domain value? | A nonstatic builder value, as a handle is. It is never static and never data (section 9.6, v0.1 section 4). Section 9.6 said "a static value" before slice 6, which contradicted the text of `S011` for a domain. |
| F66 | Which code does a form of no slice give? | `extern fn` is `S001`, because the v0.1 grammar has no such form. An enum with parameters stays `S004`, with a text that names no slice ([ADR 0038](../adr/0038-slice-6-splits-into-contracts-and-domains.md)). |
| F67 | What does the generator make for slice 6? | In slice 6a, attachments in the typed mode with the predicted schema, and the mutation kinds of `S003` and `S010` of an attachment. It makes no proof. In slice 6b, domains, annotations, and domain maps in the typed and lift modes. Also `reset(d)` in the typed mode, and the mutation kinds of `S024` (section 11.4). |
| F68 | What is the type of a domain value? | The prelude type `Domain`. A domain is a nonstatic builder value, as a handle is (F65). `Domain` is only the complete type of a `let`, of a `fn` parameter, or of a `fn` result. No type holds it as a part (slice 6b, section 5.6). |
| F69 | Which code does a domain rule give? | A new code `S024`, in pass 5 (slice 6b). It covers a declaration without a domain, a value that is not a domain, and `reset()` without a default domain. It also covers a wrong domain map, a path of an extern across domains, a mix, and a crossing. It enters section 6.1, Lean, and Rust together, in phase 12 of section H14.6. |
| F70 | Where does the tag check run? | On the lowered core module of each instantiation with two or more domains, right after its lowering (section 7.5). With one domain, no value can mix two domains. A tag is the set of domains that a value reads through the combinational graph. Thus the order of the statements and of the bindings does not change it. |
| F71 | Does a domain map change the child? | No. The `InstantiationId` holds no map, so the child elaborates against its own formals. The `inst` statement of the parent connects the clock and the reset of each formal (section 7.5). |
| F72 | When does a child need a domain map? | A child with one domain inherits the domain of a parent with one domain. Each other child with a domain needs a complete map. A clocked child in a combinational module stays `S017`, before the map (section 6.2). |
| F73 | Which order do the domain ports have? | For each domain in the order of the `domains` clause, the clock and then the reset. A source vector line can have the event field of a core vector line (sections 7.5 and 11.2). |
| F74 | How does a value cross from one domain to another? | Only inside an extern, which the front end trusts. A `(crossing IN FROM TO)` field marks an input that the parent can drive from `FROM`. A crossing input stands in no `deps` entry, so it feeds only state inside the extern. Each other `deps` path of an extern stays in one domain (sections 5.6 and 11.6). |
| F75 | What does `reset(d)` give? | The reset input of the domain `d`, as a `Bool` of that domain. `reset()` takes the default domain of a module with one domain (slice 6b, section 5.6). |
| F76 | Which domains are events of the binding schema? | Each domain of a top with two or more domains. A top with one domain or none has no event, so each schema of slice 6a stays. `fits` asks for this number (contracts spec, section 11). |
| F77 | Which types does `reinterpret` convert? | A `UInt` and an `SInt` of one width, as in slice 1. Also each hardware data type `T` to and from exactly `UInt[data_bits(T)]`, by the bits of a value (section 5.1). No conversion between two data types that are not a `UInt` or an `SInt` exists. This widens F26 from an enum to each hardware data type (section 5.6), and it deviates further from v0.1, section 3. |
| F78 | Can a call leave out its static arguments? | Yes, for a function call. A `comptime` parameter is inferable when its bare name is a deducible position of the type of a parameter without `comptime`. The number of arguments selects the full form or the short form without each inferable parameter. A walk binds each such parameter from the first fixed part of an argument type, with no solver, and the binding then checks each type. A full call keeps its meaning and its charges (section 5.6, cost spec **Walk of a short call**). An instance, a struct use, and the top selection keep their forms. A form with static arguments in brackets at the call is open for a later decision. |
| F79 | Which leaves does a place update bind? | Only the hardware leaves of its new part, at the next version of the root. Each other leaf keeps its core name, so the leaves of one root can have names of different versions. A new part without a hardware leaf takes no version. In the normal case, the rebind charge is the size of the new part plus a path charge (section 7.3, cost spec **Rebind**). |
| F80 | Can a receiver call name a function of a package? | Yes, by a path after the dot: `x.b::f(args)` is the plain call `b::f(...)`, with the receiver bound by the rule of slice 2. The path resolves as the callee path of a plain call, and each path error keeps its text. The target must be a function, else `S003` with one text for each kind of target, also for a bare name of a local declaration. A constructor has no receiver form. An item import and a lookup by the type of the receiver stay open for later decisions (section 5.6, slice 5). |
| F81 | Can a register have no reset value? | Yes, with `= _`: `reg r: T = _;` lowers to a core `reg` without a `reset` form. Each core register leaf of each instance has one free start value, fixed for the run, and the reset has no effect on the register. The rule is all or none for each declaration. A `reg` without `=` stays `S001`, and no code is new. `run` keeps the all-zero start as a test convention. This departs from v0.1 section 4, which keeps a mandatory synchronous reset on each native register (sections 1, 5.6, and 11.2). |
| F82 | Can a source select the bits of a `UInt`? | Yes, with the bit range `x[hi:lo]` of type `UInt[hi - lo + 1]` and the bit index `x[i]` of type `Bool`. Only a `UInt` takes them, as a hardware or a static value; `SInt`, `Bool`, a struct, an enum, `Int`, and `Nat` are `S010`. On an array, a tuple, or a list, `x[i]` stays an element index, and a range is `S010`. The bounds are static positions, and a bound out of range, an empty range, and a reversed range are `S013`. A range lowers to one core `extract`. A range and a bit index are no place and no `:=` target. No code is new. This departs from the v0.1 grammar (sections 1, 5.1, 5.2, and 7.4). |
| F83 | Can a package have more than one file? | Yes. A package is a file or a directory, and a map path that ends with `/` names a directory. Each `.si` file of a directory is a member and a source namespace with the name of its stem. A sibling item needs `stem::x` and no import. `pub` exports flat, and `pub` names and module names are unique in a package. The head of a path is an import alias, a stem, an enum, or `std`, and never a local. The digest of a directory is the SHA-256 of the listing of its members. No keyword, no code, and no field of an emitted name is new. This departs from v0.1 section 6 and refines F41 (sections 1, 5.6, 7.1, 9.7, and 11.6). |
| F84 | Can a literal take the type of its use, and how does a value get a width? | A hardware `if` or `match` whose arms are static integers that differ is a select of integers. It waits for its type, as `[]` does, and each typed use and each position of the operand rule give it the type. A `let` without a type and each other position give none, so the select is `S011` there. An arm that does not fit is `S012` at the arm. The prelude builtins `u` and `s` give a static integer a width: `x.u(W)` is `UInt[W](x)`, and `x.s(W)` is `SInt[W](x)`, with the fit check `S012` at the call. A unary `-` directly before a number literal with a call of `u` or `s` is `S001`. No code and no token is new. This departs from the v0.1 grammar (sections 1, 5.1, 5.4, and 5.6). |
| F85 | Can a record value name its fields, and can a `:=` bind one part of a resource? | Yes to both. A record literal `P { f: e, g }` names each field once, and `g` is short for `g: g`. The update form `P { f: e, ..b }` takes each other field from `b`. A missing field is `S007`, and the positional constructor stays. A bound of a `comptime for` holds no record literal outside parentheses or brackets. A `:=` target is a resource, then static steps of a place. Each leaf has exactly one binding, so two overlapping parts are `S018`, and a register leaf without a binding does not hold. A bit range is no part. No code is new, and the core IR does not change. This departs from the v0.1 grammar (sections 1, 5.2, 5.6, 6.1, 7.5, and 11.1). |
| F86 | How does a source join the bits of values? | With the binary operator `a ## b`, whose first operand takes the high bits. Each operand is a `UInt[W]` or a `Bool`, as a hardware or a static value, and a `Bool` gives 1 bit. `UInt[A] ## UInt[B]` has the type `UInt[A + B]`, and a width above 65536 is `S012`. `##` gives no type to an operand, so `x ## 0` is `S010`. Each other operand is `S010` at that operand. The level of `##` stands between the comparisons and the shifts, and it is left-associative. A concatenation lowers to one core `concat`. No code is new. This departs from the v0.1 grammar (sections 1, 5.1, 5.2, 6.2, 7.4, 9.3, 10.3, and 11.1). |
| F87 | Can a number literal group its digits? | Yes. A number literal can have one `_` between two digits of its radix, as in `0xFFFF_F000` and `1_000`. A `_` that no digit of the radix follows ends the number. Thus `1__0`, `1_`, `0xFF_`, `0x_FF`, and `0b1_2` keep their tokens and their `S001` of today. A separator does not change the value or the bound below 2^65536. The AST, the dump, and `Print` hold no separator. No code, no text, and no token kind is new. This departs from the v0.1 grammar (sections 1 and 10.3). |
| F88 | Can the `else` arm of an `if` expression be the next `if`? | Yes. `if (a) { x } else if (b) { y } else { z }` gives the AST of `if (a) { x } else { if (b) { y } else { z } }`, so the dump, the fuel, and the core text are equal. The last `else` is not optional. A token after `else` that is not `{` and not `if` is `S001` `` expected `{` or `if` ``. The `else` of a `comptime if` stays a block, and its `S001` text names the block. Each parser reads a chain in a loop. No code is new. This departs from the v0.1 grammar (sections 1, 6.2, and 10.3). |
| F89 | Can a `match` arm list patterns? | Yes. `A \| B => x` lists the patterns `A` and `B` with a `\|` between two. A list is part of the arm, so the AST of a pattern does not change, and an arm with one pattern keeps its dump. In a list of two or more patterns, `_` and a binder are `S001`, at the end of the list. Each pattern runs the arm checks of today, in list order, so a value twice is `S021`. The select of the arm is the `or` chain of the compares of its patterns, and the arm evaluates once. No code is new. This departs from the v0.1 grammar (sections 1, 5.4, 5.6, 6.2, 7.4, 10.3, and 11.1). |
| F90 | Can an expression build an array from an expression for each index? | Yes. The array comprehension `[comptime for i in lo..hi { e }]` has the header of a `comptime for` statement and one expression as its body. It is the array literal of the values of its passes, in pass order, so the core IR of the values does not change. No pass gives `[]`, which waits for its type. A `for` after a `[` is `S001` with its own text. No code is new. This departs from the v0.1 grammar (sections 1, 5.1, 5.2, 5.4, 6.2, 10.3, and 11.1). |
| F91 | Is `_` a name? | No. `let _ = e;` evaluates `e`, discards its value, binds nothing, and gives no core `let`. A read of `_` outside a hole position is `S003` "`_` as a value", also after `let _ = e;`. A source that bound `_` and read it changes its meaning. No code is new. This departs from the v0.1 grammar (sections 1, 5.2, 5.6, and 6.2). |
| F92 | Can a register leave a part without a reset? | Yes. In the reset value of a `reg`, the name `_` at a hole position is a hole. The value itself is a hole position. So are an entry value, the base, and an element of a literal, and the body of a comprehension, each at a hole position. A hole is the zero of the type of its part, and it records the path of the part. Each leaf below such a path has no reset, and each other leaf keeps its reset constant. The grammar, the AST, and the core IR do not change. A hole whose part has no type is `S010` "Hole without a part". No code is new. It replaces the rule "all or none" of F81. This departs from the v0.1 grammar (sections 1, 5.2, 5.6, 6.2, 7.5, and C2). |
| F93 | Can a record state the bit range of each field of a word? | Yes. A struct item can state a word type `UInt[W]` after its name. Then each member states its bits from the high bit down: a field `f[hi:lo]: T` or `f[i]: T`, or reserved bits `_[hi:lo]`. The ranges cover each bit of the word once, in declaration order. A field out of order, an overlap, and a bit of no field are `S021`. Only the bits of a value take the layout: the fields are the leaves, and reserved bits are 0. No code is new. This departs from the v0.1 grammar (sections 1, 5.1, 5.6, 6.2, 7.6, 10.3, and 11.1). |

`doc/adr/0011-lean-reference-elaborator.md` gives the reasons for F1 to F3, F8, and F13.
`doc/adr/0012-front-end-layer-order.md` gives the reasons for F11 and F12.
[ADR 0019](../adr/0019-aggregates-lower-to-leaves.md) gives the reasons for F14, and [ADR 0020](../adr/0020-observation-records-once-per-instantiation.md) gives them for F15.
[ADR 0025](../adr/0025-enum-payload-packs-its-leaves.md) gives the reasons for F24, and [ADR 0026](../adr/0026-handles-copy-as-identities.md) gives them for F28.
[ADR 0027](../adr/0027-match-patterns-are-literals-and-variants.md) gives them for F25.
Issue #268 gives the reasons for F23, F26, F27, and F29.
[ADR 0028](../adr/0028-builtins-are-a-closed-set-of-static-queries.md) gives the reasons for F30 to F32 and F38.
[ADR 0029](../adr/0029-port-families-and-public-keys.md) gives them for F34 to F37.
Issue #333 gives the reasons for F33.
[ADR 0030](../adr/0030-query-keys-have-their-own-effect-texts.md) and [ADR 0031](../adr/0031-builtin-arguments-and-builtins-in-a-type.md) give the reasons for the guard kinds of F31.
ADR 0031 also gives them for F39.
[ADR 0034](../adr/0034-packages-reach-the-compiler-as-a-dependency-map.md) gives the reasons for F40, F41, and F44.
[ADR 0035](../adr/0035-grammar-of-emitted-module-names.md) gives them for F42, F43, and F49, and [ADR 0036](../adr/0036-extern-module-binds-a-locked-artifact-key.md) gives them for F47.
Issue #431 gives the reasons for F45, F46, and F48.
[ADR 0037](../adr/0037-contracts-bind-a-generated-actual-module.md) gives the reasons for F52 to F60, F62, and F63.
[ADR 0038](../adr/0038-slice-6-splits-into-contracts-and-domains.md) gives them for F50, F51, F61, F65, and F66.
Issue #520 gives the reasons for F64 and F67.
[ADR 0040](../adr/0040-domains-are-values-and-cross-only-at-an-extern.md) gives the reasons for F68 to F76.
[ADR 0042](../adr/0042-reinterpret-gives-the-bits-of-each-hardware-data-type.md) gives the reasons for F77.
[ADR 0043](../adr/0043-a-call-can-leave-out-the-static-arguments-that-argument-types-fix.md) gives the reasons for F78.
[ADR 0044](../adr/0044-place-update-binds-only-the-new-part.md) gives the reasons for F79.
[ADR 0046](../adr/0046-a-receiver-call-can-name-its-function-by-a-path.md) gives the reasons for F80.
[ADR 0047](../adr/0047-a-register-can-have-no-reset-value.md) gives the reasons for F81.
[ADR 0049](../adr/0049-a-uint-takes-a-bit-range-and-a-bit-index.md) gives the reasons for F82.
[ADR 0051](../adr/0051-a-package-is-a-directory-and-each-file-is-a-namespace.md) gives the reasons for F83.
[ADR 0050](../adr/0050-literals-take-the-type-of-their-use-and-a-call-gives-a-width.md) gives the reasons for F84.
[ADR 0052](../adr/0052-a-record-literal-names-its-fields-and-a-binding-can-name-a-part.md) gives the reasons for F85.
[ADR 0049](../adr/0049-a-uint-takes-a-bit-range-and-a-bit-index.md) gives the reasons for F86.
[ADR 0050](../adr/0050-literals-take-the-type-of-their-use-and-a-call-gives-a-width.md) gives the reasons for F87.
[ADR 0053](../adr/0053-an-else-arm-can-be-the-next-if.md) gives the reasons for F88.
[ADR 0054](../adr/0054-a-match-arm-can-list-patterns.md) gives the reasons for F89.
[ADR 0055](../adr/0055-an-array-comprehension-builds-an-array-from-an-expression-for-each-index.md) gives the reasons for F90.
[ADR 0056](../adr/0056-a-record-register-can-leave-a-part-without-a-reset.md) gives the reasons for F91 and F92.

## H12. Slices

Section 12 of the front-end spec defines a slice, and it gives the rule of the keywords.

### H12.1 Slice 1: comptime core

Features:

- One file, no imports.
  The top selection on the command line.
- Modules with `comptime` parameters of type `Nat`, `Int`, and `Bool`.
  One domain or none.
- Ports, `reg`, `wire`, `:=`, `let`, `let mut`, and assignment of a local.
- The types `Bool`, `UInt[e]`, and `SInt[e]` with static widths.
  Top-level `const`.
- The operators of v0.1 section 3, static and on hardware.
  `resize`, `reinterpret`, `T(n)`, and both kinds of `if`.
- `fn` helpers over data, `comptime fn` with recursion, `comptime if`, `comptime for`, and `return`.
- `static_assert` and `error` with string literals.
- `instance` with static arguments, `InstantiationId`, and emitted module names with digests.
- Implicit reads of registers and wires, and unannotated `let` aliases of handles.

Done criteria:

1. The Lean modules of section 4.3 exist for these features.
   `lake build` passes.
2. The Rust crates `syntax`, `parse`, `resolve`, `typeck`, and `elab` exist.
   The `driver` has the commands of section 8.
3. `tests/source/` has each directory of section 11.3, except `llm`, which #116 adds (section 11.3).
   Each code from `S001` to `S007` and from `S010` to `S015` and `S017` to `S020` has at least one file in `tests/source/check/`.
4. The source suites compare both front ends with Lean in `just test` (`crates/testkit/src/source.rs`).
   `just lean-check` runs the core suites (`xtask/src/lean_check.rs`).
   `just diff-si` passes on the fixed seeds with all four modes.
5. Each file of `tests/source/corpus/` passes `validate`, `just lec`, and `just diff`.
6. `silicon build` validates by default.
7. `doc/trust.md` shows the new rows of section 13 with their status.

### H12.2 Later slices

| Slice | Features | Done criteria in addition to the slice rule |
| -- | -- | -- |
| 2 | Section H12.3 | Section H12.3 |
| 3a | Enums with payloads and `match` (ADR 0021), section H12.4 | Section H12.4 |
| 3b | Handle types, `read(h)`, handles in containers, resource-typed formals, and helpers that declare resources, section H12.4 | Each row of the table of section 9.2 has a test file. Section H12.4. |
| 4a | Port families, `as` keys, and ports in helpers, section H12.5 | Section H12.5 |
| 4b | The `@` builtins, section H12.5 | Each builtin has a test file for each operand form. Section H12.5. |
| 5a | `import`, `pub`, packages, the dependency map, the package prefix of emitted names, the name map, `std::prelude`, section H12.6 | Two versions of one package elaborate into one design. Section H12.6. |
| 5b | `extern module` with a locked artifact key, section H12.6 | Section H12.6 |
| 6a | Contracts: `conforms`, `using`, the binding schema, the actual machine, certificates, and calls in a type position, section H12.7 | The contracts spec. Section H12.7. |
| 6b | More than one domain, `in d`, domain maps, the tag check, `reset(d)`, and the qualified crossing of an extern, section H12.7 | The event semantics of the core IR (#538, F51). Section H12.7. |

Asynchronous reset and the synchronous read ports of #12 are not part of v0.1 (section 1).

### H12.3 Slice 2: aggregates, types, and memory

Features:

- `()`, tuples, arrays, array literals, a static index, `len`, and places with static indices and fields (section 5.1).
- `struct` with and without parameters, record constructors, and field selection.
  `type` items and statements (section 5.6).
- `Type` values, `comptime T: Type` parameters, type equality, `T()`, and `data_bits`.
- `String` with `+`, an index, `str`, and `len`.
  `List` with `list`, `push`, `pop`, and `len`.
- Receiver calls, and `mut` formals with the window rule of section 9.1.
- Function types, function values, and calls through function values.
- Hardware aggregates: ports, registers, wires, and child ports by leaf, and `==`, `!=`, and `if` by leaf (sections 7.4 and 7.5).
- `mem`, `read_port`, and `write_port` (section 7.6).
- `diagnostic` and the command `observe` (section 8.2).

Port families stay in slice 4.
Handles in containers and helpers that declare resources stay in slice 3.

Done criteria:

01. The Lean modules of section 4.3 cover these features.
    `lake build` passes, with the updated proof of `parse_print` (section 10.3).
02. The Rust crates cover these features.
    The `driver` has the command `observe`.
    `LATER` in `xtask/src/arch.rs` is empty.
03. Each new case of section 6.1 has a file in `tests/source/check/`.
    `S008` and `S016` have files too.
04. The port layout owns the expansion of a port into its leaves (section 7.5).
    The port schema and the source vectors have leaves (section 11.2).
05. `tests/source/run/` has files with aggregate ports, and the memory files of section 7.6 (#160).
06. The diagnostic records are equal in both front ends.
    The source suites compare the record lines of `observe` byte for byte, and its error line by code, line, and column (section 8.2).
07. The budget files of section 11.3 for the containers pass, with the nested doubling (#161).
08. Each new design of `tests/source/corpus/` passes `validate`, `just lec`, and `just diff`.
09. `just diff-si` passes on the fixed seeds with programs of slice 2, in the scope of [ADR 0018](../adr/0018-source-generator-crate.md).
    The typed mode makes static containers, records, strings, lists, function values, `mut` formals, and `diagnostic`.
    The lift mode makes aggregate ports and memories.
10. When #117 has landed, the metamorphic pairs of slice 2 in section 11.3 pass.
11. `doc/trust.md` shows the rows of section 13 for slice 2.

### H12.4 Slice 3: enums, `match`, and handles

Slice 3 has two milestones with one slice number, so the messages and the rule "slice 3" stay the same.
Slice 3a comes first, because ADR 0021 orders the two parts.
The two parts share no feature.
Issue #268 holds the plan, and section H14.3 gives the phases.

Features of slice 3a, enums and `match`:

- `enum` items with a tag type, explicit tag values, and variants with zero or more payload types (section 5.6).
- Variant paths, constructors, static enum values, `T()`, `data_bits`, and `reinterpret` between an enum and its bits.
- The leaves `tag` and `payload`, the packed payload, enum ports, the port layout, and the schema (sections 7.4 and 7.5).
- `match` with patterns and the coverage rule `S021`, a static selection, binders, and the AND-OR lowering (sections 5.6 and 7.4).

Features of slice 3b, handles:

- The prelude handle types `Reg`, `Wire`, `Mem`, `Input`, and `Instance`, their serialization, and `read(h)` (section 5.6).
- Handles in arrays, tuples, records, and lists.
  The `coerce` recursion through containers of handles (section 9.2).
- Resource-typed formals and results, and `:=` targets through containers of handles (section 9.4).
- Helpers that declare `reg`, `wire`, `mem`, and `instance`, and `S018` through each alias (ADR 0026).

Done criteria.
A criterion without a mark applies to both milestones, each for its own features:

01. The Lean modules of section 4.3 cover these features.
    `lake build` passes with the updated proof of `parse_print` (section 10.3).
02. The Rust crates cover these features.
    The code `S021` is in section 6.1, in Lean, and in Rust (slice 3a, rule `arch-codes`).
03. Each new case of section 6.1 has a file in `tests/source/check/`.
    Each normative text of slice 3 in section 6.2 has an `expected-message` file ([ADR 0022](../adr/0022-normative-message-texts.md)).
04. Each row of the table of section 9.2 has a test file (slice 3b).
    The operand of `@TypeOf` waits for slice 4, and the `typeof_*` files of #344 close it (section H12.5).
05. `tests/source/run/` has a `match` on each unused tag of an input port, for example the tags 2 and 3 of `Op` (slice 3a, ADR 0021).
06. The enum ports are in the port layout, the schema, and the source vectors (slice 3a).
07. The budget files of section 11.3 for the coverage check and for the lowering of a `match` pass (slice 3a).
08. Each new design of `tests/source/corpus/` passes `validate`, `just lec`, and `just diff`.
09. `just diff-si` passes on the fixed seeds with programs of slice 3, in the scope of ADR 0018 and ADR 0024 (section 11.4).
10. `doc/trust.md` shows the rows of section 13 for slice 3.

### H12.5 Slice 4: port families, keys, and the `@` builtins

Slice 4 has two milestones with one slice number, so the messages and the rule "slice 4" stay the same.
Slice 4a comes first and closes F29.
Slice 4b depends on slice 4a only through `PortKey` and family entries.
Issue #333 holds the plan, and section H14.4 gives the phases.

Features of slice 4a, port families and keys:

- Port families with module scope, keys, selections, `u.req[k]`, and the made field `<k>f` (sections 5.6 and 7.3).
- `as` keys with a `String` or a `PortKey`, the name rule `S022`, and the collisions of public names (section 5.6).
- Ports in helpers, with their public names (F37).
- Family entries and keyed ports in the port layout, the schema, and the source vectors (sections 7.5 and 11.2).
- The prelude structs of section 5.6, in phase 1.

Features of slice 4b, the builtins:

- `@TypeOf` and `@field`, with their operand forms, places, `mut` actuals, `:=` targets, and `Instance` keys (section 9.3).
- `@typeInfo` with the kind tags and `VariantInfo`, and `@Struct` with generated record types, their serialization, and their joins.
- `@ports` with `PortInfo` in port-layout order, also for an empty port.
- A builtin in a type position (F39, [ADR 0031](../adr/0031-builtin-arguments-and-builtins-in-a-type.md)).
- The fifth metadata number (section 5.4).
  Both front ends compute it already, so phase 1 only names it in the docs.

Done criteria.
A criterion without a mark applies to both milestones, each for its own features:

01. The Lean modules of section 4.3 cover these features.
    `lake build` passes with the updated proof of `parse_print` (section 10.3).
02. The Rust crates cover these features.
    The code `S022` is in section 6.1, in Lean, and in Rust (slice 4a, rule `arch-codes`).
03. Each new case of section 6.1 has a file in `tests/source/check/`.
    Each normative text of slice 4 in section 6.2 has an `expected-message` file.
    The rows of slice 4 are the 53 rows from "Query operand" to "`data_bits` of a non-data type" in the table of section 6.2.
    The inventory `tests/inventory/spec-texts.txt` has no `fix`, `lean`, `rust`, or `pin` line for a row of slice 4 (#325).
    `just spec-texts-strict` passes, so it finds the fix clause, the Lean literal, the Rust literal, and the pins of each such row.
    Both front ends must print the pinned text of each `expected-message` file.
    `just diff-si` passes.
    In its mutation mode and its budget mode, it compares the code, the line, and the column of each rejection that its programs reach.
    For a code with a row in section 6.2, it also compares the text.
    A text that no `expected-message` file pins and no generated program reaches has no comparison of the two front ends.
04. Each builtin has a test file for each operand form of the table below (slice 4b).
05. The row of the operand of `@TypeOf` in section 9.2 has a test file, so each row of section 9.2 has one (slice 4b).
06. The port layout, the schema, and the source vectors have family entries and keyed ports.
    A `run` file has hand-written vectors for each (slice 4a).
07. Each new walk has a scaling template, also a nested-depth template (#317).
    The budget files of section 11.3 for the query results pass (slice 4b).
08. Each new design of `tests/source/corpus/` passes `validate`, `just lec`, and `just diff`.
09. `just diff-si` passes on the fixed seeds with programs of slice 4, in the scope of ADR 0018, ADR 0023, and ADR 0024 (section 11.4).
10. `doc/trust.md` shows the rows of section 13 for slice 4.

| Builtin or form | Operand forms with a test file each |
| -- | -- |
| `@TypeOf` | A name, parentheses, a field, a `.N` selector, a static index, and an `@field` selection. The roots: a static local, a hardware local, an own input, an own output, and a family entry. Also a register, a wire, a memory, an instance, a child input, a child output, and a handle in a container. The rejected forms (`S001`). |
| `@typeInfo` | One file for each kind tag, with hand-written expected output of `eval`. A type alias. A generated record. |
| `@Struct` | A `List[FieldInfo]`, a `[FieldInfo; N]`, and `[]`. A field of a handle type, of an enum type, and of a generated record type. A generated record type as a struct argument and as an enum payload type. Each case of `S022`. |
| Type position | `@TypeOf`, `@Struct`, `@field`, and `@ports` in a type position, also in a `type` alias. The `S010` "Builtin as a type", the `S007` "Index of a builtin type", and the `S007` "Index of `@ports` in a type". |
| `@field` | A record with a `String`. An array, a list, and a tuple with a `Nat`. An `Instance` with a `String`, a scalar `PortKey`, and an indexed `PortKey`. As the base of a place, as a `mut` actual, and as a `:=` target. On a register of a record type in a `data` context. |
| `@ports` | An instance by name, from a container, from a parameter, and from `@field`. A child with empty ports, a child with families, a child with `as` keys and helper ports, and a combinational child. Each part that is `S010` "`@ports` of a non-instance". |
| Family | `input` and `output` entries, from a loop, from a `comptime if`, and from a helper. `u.req[k]`. Each rejection. |
| `as` key | A `String`, a scalar `PortKey`, and an indexed `PortKey`, also in a helper. Each rejection. |

### H12.6 Slice 5: packages and extern modules

Slice 5 has two milestones with one slice number, so the messages and the rule "slice 5" stay the same.
Slice 5a comes first.
Slice 5b depends on slice 5a only through the dependency map and the emitted names.
Issue #431 holds the plan, and section H14.5 gives the phases.

Features of slice 5a, packages:

- The dependency map, pass 0, the flag `--deps`, and the code `S023` (F40, F44, sections 6.1 and 11.6).
- `import`, `pub`, and paths of two and three parts, with the alias tables and the look-up across packages (F41, F45, section 5.6).
- The package token, the package prefix of emitted names, and the name map with the command `names` (F42, F43, F49, section 7.1).
- `std::prelude` and the token `std` (F46, #208).
- Positions in a dependency file (F48, section 6.2).

Features of slice 5b, extern modules:

- `extern module` with a locked artifact key and the extern entries of the map (F47, sections 5.6 and 7.5).
  The body runs in the mode `static`, and it lowers to a core extern with `deps`.

Done criteria.
A criterion without a mark applies to both milestones, each for its own features.
The milestone review of each part has one fresh Opus reviewer, and the user signs off ([ADR 0033](../adr/0033-one-vendor-review-before-merge.md)):

01. The Lean modules of section 4.3 cover these features, with the new `Source.Package`.
    `lake build` passes with the updated proof of `parse_print` (section 10.3).
02. The Rust crates cover these features, with the new crate `package` in the layers and in `doc/trust.md`.
    The code `S023` is in section 6.1, in Lean, and in Rust (rule `arch-codes`).
03. Each new case of section 6.1 has a file in `tests/source/check/`.
    Each new text of section 6.2 has an `expected-message` file.
    `just spec-texts-strict` and `just diff-si` find no text drift.
04. Two versions of one package elaborate into one design (slice 5a).
    A corpus design has a DMA on `axi@1.8.0` and a GPU on `axi@2.3.1`.
    It gives two emitted modules `Fifo`, and each passes `validate` and `just lec`.
05. One version of one package from two sources gives two emitted modules (slice 5a).
    A diamond gives one.
    A unit test in each front end makes two identities share a digest through a test digest function, and expects `S019`.
06. `names` prints the same name map in both front ends for each file with a `DEPS` line.
    `validate --names` compares it, and `silicon build` writes it (slice 5a).
07. The expectations of slices 1 to 4 do not change (slice 5a).
    The exceptions are the files of the token `std` and the `S003` and `S004` files that section H14.5 lists.
08. An error in a dependency file has the same code, file, line, and column in both front ends.
    A `check` file pins each position form (slice 5a).
09. Each new walk has a scaling template: a chain of packages, a file with many imports, and many instances of dependency modules.
    The budget files for the charges of the prefix pass.
10. Each extern form has an `elab` file (slice 5b).
    The forms are no domain, one domain with and without reset, declared and missing `deps`, a shared key, and each rejection.
11. Each new design of `tests/source/corpus/` passes `validate`, `just lec`, and `just diff`.
    `just diff` skips a design with an extern (`E014`).
12. `just diff-si` passes on the fixed seeds with programs of slice 5 (section 11.4).
    The scope is ADR 0018, ADR 0023, ADR 0024, and ADR 0035.
13. `doc/trust.md` shows the rows of section 13 for slice 5. #53 and #208 are closed.

### H12.7 Slice 6: contracts and domains

Slice 6 has two milestones with one slice number, so the messages and the rule "slice 6" stay the same (F50, [ADR 0038](../adr/0038-slice-6-splits-into-contracts-and-domains.md)).
Slice 6a comes first.
Slice 6b depends on slice 6a only through the binding schema, and on the event semantics of the core IR (F51).
Issue #520 holds the plan, and section H14.6 gives the phases.
[The contracts spec](2026-12-19-contracts.md) holds the contracts.

Features of slice 6a, contracts:

- `conforms a::C(x) using b::P(y)` on a module, the resolution to a Lean name, and the static arguments (F54, F55, section 5.6).
  `conforms` on an extern stays `S004` (F60).
- The `lean` entries of the dependency map, with their checks in pass 0 (F53, section 11.6).
- Calls in a type position (F64, section 5.6).
- The commands `contract`, `schema`, and `certify` (section 8).
  The binding schema and the generated actual module (F56, contracts spec, sections 4 and 5).
- The checker `silicon-check certify` with the obligations 2 to 5, the import rule, and the axiom audit.
  Also the codes `C001` to `C008` and the certificate (F57, F58, F62, F63, contracts spec, sections 7 to 10).
- `extern fn` as `S001`, and the text of an enum with parameters that names no slice (F66).

Features of slice 6b, domains ([ADR 0040](../adr/0040-domains-are-values-and-cross-only-at-an-extern.md)):

- `domains(a, b)`, `in d` on each declaration, the default rules, and the type `Domain` (F68, section 5.6).
- `reset(d)` and `reset()` (F75, section 5.6).
- The code `S024` of the domain rule (F69, section 6.1).
- Domain maps with `with { ... }` (F71, F72, section 5.6).
- The domain ports of the port layout, the source vectors with events, and the schema with more domains (F73, sections 7.5 and 11.2).
- The tag check on the lowered module, also through children without a domain (F70, section 7.5).
- Externs with more domains and crossing inputs (F74, sections 5.6 and 11.6).
- Contracts on a top with more domains: the events of the schema and the complete reset event (F76, contracts spec, section 11).

**Status of slice 6b.**
Section H14.6 gives the phase that brings each rule of slice 6b.
Phases 11 to 16 brought each rule of the front end and of the contracts.
Phase 7b (#603) brought the corpus, and phase 9b (#605) brought the proofs.
Phase 8b (#604) brought the typed mode, the mutation mode, and the lift mode with more clocks of the generator.
Before its phase merged, the front end kept the behavior of slice 6a for the syntax of each rule:

- A second name in a `domains` clause is `S004` "Second clock domain" until phase 12.
  `Domain` is `S003` "`Domain`" until phase 12.
  Both texts stay in Lean and Rust until then, and section 6.2 no longer lists them.
- `in d` is `S004` until phase 12.
  `reset` is no prelude name until phase 12, so `reset(d)` is `S003`.
  `with` is `S004` until phase 14.
- Phase 12 accepts more domains, and phase 13 adds the tag check.
  Between these phases, the front end accepts a crossing.
- Until phase 14, a module with two or more domains has no child with a domain, because such a child needs a map.
  Thus phase 13 has no source for the targets of a connection to a child with a domain and to a crossing input.
  Their `check` files come in phases 14 and 16.
  A child with a domain in the tag check of phase 13 is a defect.
- An extern entry with a `domain` field or a `crossing` field was `S023` "Map syntax" until phase 16.
  From phase 12 to phase 15, an `extern module` with two or more domains was `S023` "Extern domains" in pass 5.
  From phase 16 on, the entry has the fields of section 11.6, and the actual machine reads the events (contracts spec, section 11).
- Until phase 14, an `instance` statement has no domain map.
  A child with two or more formals thus gets "Missing domain map entry" before its body runs.
  No source reaches "Extern domains" before phase 14, so its file comes in phase 14.
- `tests/inventory/spec-texts.txt` lists each text of section 6.2 that Lean or Rust does not have yet, with the issue of its phase.

Done criteria.
A criterion without a mark applies to both milestones, each for its own features.
The milestone review of each part has one fresh Opus reviewer, and the user signs off ([ADR 0033](../adr/0033-one-vendor-review-before-merge.md)):

01. `lake -d lean build --wfail` passes.
    The modules `Silicon.Contract`, `Silicon.Contract.Actual`, `Source.Schema`, `Source.Actual`, and `Source.Certify` exist (slice 6a).
    `parse_print` covers the attachment and `TypeExpr.call` (section 10.3).
02. The Rust crates cover these features.
    The codes `C001` to `C008` are in the contracts spec, in Lean, and in Rust, and the rule `arch-codes` compares them (slice 6a).
    The Rust code type holds all eight codes, also those that only the checker reports, because `silicon certify` prints the errors of the checker.
    The code `S024` is in section 6.1, in Lean, and in Rust (slice 6b).
03. Each new case of section 6.1 has a file in `tests/source/check/`.
    Each new text of section 6.2 has an `expected-message` file.
    `just spec-texts-strict` and `just diff-si` find no text drift.
04. Both front ends print equal `contract` and `schema` output on each file of the suites with an attachment (slice 6a).
    Each actual module of the corpus builds with the pinned Lean in `just ci` (`just actual`).
    It has no `native_decide` and no `sorry`.
05. The counter of `doc/reference/README.md` has two implementations with one contract: the counter and its complement.
    Both get a certificate in `just ci` (slice 6a).
06. Each failure of phase 7a gives its code (slice 6a).
    These are a wrong argument, an omitted output, `sorry`, `native_decide`, and a user axiom.
    They also include a contract that imports the actual module, and a design with an extern.
    No certificate names an axiom outside the base policy.
    Each code `C001` to `C008` has a corpus file that expects it, and `just ci` runs each one.
    `C003` has a file with `debug.skipKernelTC`, a file with an unsafe `addDecl`, and a file with a reserved name.
    `C003` also has a file that uses a constant of a module that it does not import.
    `C007` has a file with a forbidden import and a file with an intermediate import, `Spec -> Library -> Actual`.
    `C004` has a file whose metaprogram rewrites the source file of the actual module.
07. A design with two domains and a qualified crossing elaborates, and `validate` and `just lec` pass on it (slice 6b).
    A `run` file has hand-written vectors with two domains and an empty, a single, and a full event.
08. The expectations of slices 1 to 5 do not change.
    The exceptions are the `S004`, `S003`, `S001`, and `S010` files that section H14.6 lists.
    No `S017` file changes, because a clocked child in a combinational module keeps its `S017` (F72).
09. Each new walk has a scaling template.
    The budget files of the arguments of an attachment and of the tag check of slice 6b pass.
10. `just diff-si` passes on the fixed seeds with programs of slice 6 (section 11.4).
    The scope is ADR 0018, ADR 0023, ADR 0024, and ADR 0035.
    The generator makes no proof (F67).
11. `lake build` proves `Cycle.trace` of the library `Silicon.Contract`, with no `sorry` and no new axiom (slice 6a).
12. `doc/trust.md` shows the rows of section 13 for slice 6.
    In slice 6b, the row "Asynchronous reset and CDC primitives" becomes "Asynchronous reset", with the status Not supported.
13. The contract of a top with two domains gets a certificate, with the events of the contracts spec, section 11 (slice 6b).

## H14. Phases

Each phase has one issue, one branch, and one worktree.
A phase merges only after `just ci` and the review before merge of [ADR 0033](../adr/0033-one-vendor-review-before-merge.md) pass.
A phase table that names Codex records the plan before ADR 0033.
For an open phase, ADR 0033 replaces Codex.
A phase that touches an architecture path also needs an architecture review (`doc/adr/0013-continuous-architecture-review.md`).

### H14.1 Slice 1

| # | Phase | Writer | Reviewer | Depends on |
| -- | -- | -- | -- | -- |
| 0 | Docs: this spec, ADR 0011 to ADR 0014, the glossary, the architecture, the trust document. | Opus | Codex | None |
| 1 | `xtask`: `review-scope`, `review-due`, and `arch-summary` | Sonnet | Codex, Opus | 0 |
| 2 | Lean `Syntax`, `Lex`, `Parse`, and `Print` | Opus | Codex | 0 |
| 3 | Lean `Resolve` and `Check` | Opus | Codex | 2 |
| 4 | Lean `Value`, `Sha256`, and `Eval` with the cost model | Opus | Codex | 3 |
| 5 | Lean `Elab`, `Flatten`, `Names`, `Vectors`, `Cli`, and `Main` | Opus | Codex | 4 |
| 6 | Rust `syntax` and `parse` | Sonnet | Codex, Opus | 0 |
| 7 | Rust `resolve` and `typeck` | Sonnet | Codex, Opus | 6 |
| 8 | Rust `elab` and the `driver` commands | Sonnet | Codex, Opus | 7 |
| 9 | Corpus: `tests/source/`, the source runners of `testkit` | Sonnet | Codex, Opus | 2 |
| 10 | Generator, `xtask diff-si`, and validation in `silicon build` | Sonnet | Codex, Opus | 5, 8 |
| 11 | Proofs of section 10.3 | Opus | Codex | 5 |
| 12 | Milestone review of slice 1 | Codex and Opus | User | 10 |

- The Lean phases 2 to 5 and the Rust phases 6 to 8 run in parallel.
  The codes and the formats of this spec are their contract.
  Phase 9 grows with each Lean phase and finds each disagreement.
- A fresh Opus agent gets each Lean module as its own task.
- Phase 11 does not block phase 12.
  The rest of the plan does not wait for the proofs.
- Each later slice has one spec update before its phases.
  Section H14.2 gives the phases of slice 2.

### H14.2 Slice 2

Issue #149 holds the plan.
Each feature phase is one pull request with three kinds of commits: Lean (Opus), corpus (Sonnet), and Rust (Sonnet).
They follow the block order below.
A Lean commit and a Rust commit never share a commit.
The pull request passes `just ci` only with all three.
The reason: the source suites now compare both front ends on each pull request, so a Lean pull request alone breaks `just ci`.
A switch that keeps new syntax at `S004` until the Rust phase lands would add a fallback layer, which `CLAUDE.md` forbids (decision F17).

The order is a block order for each pull request:

1. The design-spec commit (`doc/design/`), if the phase changes the design spec, comes first.
2. The block of `lean/` commits comes next.
3. The block of `crates/` commits comes last.
   No `lean/` commit comes after the first `crates/` commit.

A corpus commit or a test commit can come between the blocks or in a block.
`commit-check` checks each commit alone, so the review checks the block order.

| # | Phase | Writer | Reviewer | Depends on | Size |
| -- | -- | -- | -- | -- | -- |
| 0 | Docs: this spec update, ADR 0019 and ADR 0020, the glossary, and the trust rows (#149) | Opus | Codex | None | S |
| 1 | Prep work, done. Node ids (#139, #152), one port layout (#140), and the shared vector line format (#113). The crate `srcgen` (#137) and the byte comparison of `elab` (#138). The Aeneas subset (#110), the linear AST dump (#94), and the retargeted later-slice tests. | Sonnet, Opus | Codex, Opus | 0 | M |
| 2 | Containers: `()`, tuples, arrays, literals, a static index, places with an index, `len`, the value depth, the serialization, the cost rules, and the nested doubling file (#161) | Opus, then Sonnet | Codex, Opus | 1 | L |
| 3 | Types as values: `Type`, `type` items and statements, `struct` with parameters, constructors, fields, `T()`, `data_bits`, the specialization table, and `S019` for cycles | Opus, then Sonnet | Codex, Opus | 2 | L |
| 4 | Strings and lists: `String`, `+`, an index, `str`, `List`, `list`, `push`, `pop`, receiver calls with the call-site order of section 7.3, `mut` formals, `S008`, and `S016` for a mutation in a hardware arm | Opus, then Sonnet | Codex, Opus | 2 | L |
| 5 | Function values: function types, values, calls through values, and `S008` in pass 5 | Opus, then Sonnet | Codex, Opus | 4 | M |
| 6 | Hardware aggregates: leaves in hardware values, `mux` and `==` by leaf, and aggregate ports, registers, wires, and child ports. Leaf names, the leaf expansion in the port layout, and the schema and source vectors with leaves. | Opus, then Sonnet | Codex, Opus | 3 | L |
| 7 | Memory: `mem`, `read_port`, `write_port`, the packing, the lowering of section 7.6, `S018` for memory ports, and the hand-written memory vectors (#160) | Opus, then Sonnet | Codex, Opus | 6 | M |
| 8 | `diagnostic`: the records, `observe` in both front ends, `S016` for structural contexts and the other effects in hardware arms, and the comparison of the records in `testkit` | Opus, then Sonnet | Codex, Opus | 3, 4 | M |
| 9 | Corpus: the designs of slice 2 in `tests/source/corpus/`, the `check` files for each case of section 6.1, and the budget files | Sonnet | Codex, Opus | 7, 8 | M |
| 10 | Generator: programs of slice 2 in the typed and lift modes, the mutation kinds for `S008` and `S016` (#130), and the budget mode on containers | Sonnet | Codex, Opus | 9 | L |
| 11 | Proofs: `names_injective` with `<k>e`, `elab_wellFormed` for leaves and memories, and `eval_cost` for the container rules | Opus | Codex | 7, 8 | L |
| 12 | Milestone review of slice 2 | Codex and Opus | User | 10 | S |

- The size counts the new and the changed lines without the test files.
  S is below 800 lines, M is 800 to 2000 lines, and L is above 2000 lines.
- Phases 2 to 8 all change `Eval`, so they run one after another.
  Phases 3 and 4 can run in parallel only on separate worktrees with a rebase.
- A feature phase that adds syntax also updates the proof of `parse_print` (section 10.3).
- Phase 9 grows with each feature phase.
  Each feature phase adds its own `check`, `run`, and `elab` files.
  Phase 9 adds the corpus designs and closes the coverage gaps.
- Phase 2 has two restrictions that keep it apart from later phases.
  A container holds only static values: a hardware element is `S010` at the element.
  A type `[T; N]` in an expression is `S004` at its `[`.
  Phase 6 removes the first restriction, and phase 3 removes the second.
  The final language of slice 2 has neither restriction.
- Phase 3 keeps the first restriction, also for a record: a field holds only a static value.
  Until phase 6, a port, a `reg`, and a `wire` have a scalar type.
  A struct type, an array type, or a tuple type there is `S010`.
  The test of section 11.3 that makes the first use of a struct through a port type thus comes with phase 6.
- Phase 3 adds the join charge of section 5.4.
  The cost of a phase-2 literal with nested containers thus changes.
  The phase that removes a restriction changes the expected results of its tests in a commit that changes only tests.
- Phase 7 does not change the generator.
  The lift mode reports a memory as unsupported until phase 10.
- Phase 11 does not block phase 12, as in slice 1.
- Slice 2 is done when each item of section H12.3 holds, `just ci` passes, and the milestone review has no open blocker.

### H14.3 Slice 3

Issue #268 holds the plan, and the user accepted its recommended options on 2026-10-17.
Slice 3 has two milestones: 3a, enums and `match`, and 3b, handles (section H12.4).
Each feature phase is one pull request with a Lean commit, a corpus commit, and a Rust commit, as in section H14.2 (F17).
Each Rust task follows [the budget checklist](../guide/testing.md#budget-checklist), with its tests of the work counters.

| # | Phase | Issue | Writer | Reviewer | Depends on | Size |
| -- | -- | -- | -- | -- | -- | -- |
| 0 | Docs: this spec update without the `S021` row of section 6.1. Decision rows F23 to F29, ADR 0025, ADR 0026, the glossary, and trust rows. | #269 | Opus | Codex | None | S |
| 1 | Prep: the token sets of `parse_print`, the lexer tokens, the retargeted names `match` and `enum` in the tests, and the scope of the generator | #270 | Opus, Sonnet | Codex, Opus | 0 | S |
| 2 | Enums: items, tags, variant paths, constructors, static values, `T()`, `data_bits`, `reinterpret`, `S010` for `==`, leaves, ports, the layout, and the schema | #271 | Opus, then Sonnet | Codex, Opus | 1 | L |
| 3 | `match`: patterns and coverage. `S021` in section 6.1, Lean, and Rust, also for a second tag value of an enum. The static selection, binders, the AND-OR lowering, its cost, and the `run` files of unused tags | #272 | Opus, then Sonnet | Codex, Opus | 2 | L |
| 7a | Corpus of slice 3a: a decoder with enum ports, an enum state machine, and the open `check` cases | #273 | Sonnet | Codex, Opus | 3 | M |
| 8a | Generator of slice 3a: enums and `match` in the typed mode, the mutation kinds of `S021`, and the budget mode on `match` | #274 | Sonnet | Codex, Opus | 7a | L |
| 9a | Proofs: `elab_wellFormed` for the new lowering, `static_op_agrees` for the rows of `match`, and `eval_cost` for the new rules | #275 | Opus | Codex | 3, #223 | M |
| 10a | Milestone review of slice 3a | #276 | Codex and Opus | User | 8a | S |
| 4 | Handle types: the prelude names, type values and their serialization, a typed `let` with a handle type, `read(h)`, and their rows of section 9.2 | #277 | Opus, then Sonnet | Codex, Opus | 3 | M |
| 5 | Handles in containers and resource-typed formals: literals, lists, records, the `coerce` recursion, formals and results, arms, and the cases of `S011` and `S017` | #278 | Opus, then Sonnet | Codex, Opus | 4 | L |
| 6 | Helpers that declare resources: `reg`, `wire`, `mem`, and `instance` in a `fn`, paths with call frames, `S016` and `S018` through helpers, and memory ports on a `Mem` formal | #279 | Opus, then Sonnet | Codex, Opus | 5 | M |
| 9b | Proofs of slice 3b: `elab_wellFormed` and `eval_cost` for handles, `read`, and helpers that declare resources | #285 | Opus | Codex | 6 | M |
| 7b | Corpus of slice 3b: a bus helper as `bind_all`, a file for each row of section 9.2, and the open `check` cases | #280 | Sonnet | Codex, Opus | 6 | M |
| 8b | Generator of slice 3b: handles in helpers in the typed mode | #281 | Sonnet | Codex, Opus | 7b | M |
| 10b | Milestone review of slice 3b, against all done criteria of section H12.4 | #282 | Codex and Opus | User | 8b | S |

- Phases 2 to 6 all change `Eval`, so they run one after another.
- Phase 3 makes two variants with one tag value `S021`.
  No test of phase 2 uses them.
- Phases 0 to 3 and 7a to 10a close slice 3a.
  Phases 4 to 6, 7b, 8b, 9b, and 10b close slice 3b.
- `arch-codes` has no `LATER` list for Lean, so `S021` enters the spec, Lean, and Rust in phase 3, not in phase 0.
- A feature phase that adds syntax also updates the proof of `parse_print` (section 10.3).
  Phases 2 and 3 add their forms, and phase 6 changes a clause of the precondition.
- Phase 9a does not block phase 10a, and phase 9b does not block phase 10b, as in slices 1 and 2.
- Phase 6 makes the `S018` text of section 6.2 normative for each second binding.
  Its corpus commit adds an `expected-message` line to the existing files `s018_duplicate_wire_driver.si`, `s018_duplicate_register_driver.si`, and `s018_duplicate_port_binding.si` of `tests/source/check/`.
- The size counts the new and the changed lines without the test files, as in section H14.2.

### H14.4 Slice 4

Issue #333 holds the plan, and the user accepted its recommended options on 2026-10-19.
Slice 4 has two milestones: 4a, port families and keys, and 4b, the builtins (section H12.5).
Each feature phase is one pull request with a Lean commit, a corpus commit, and a Rust commit (F17).
The commits follow the block order of section H14.2.
No `lean/` commit comes after the first `crates/` commit.
Each Rust task follows [the budget checklist](../guide/testing.md#budget-checklist), with its tests of the work counters and a scaling template for each new walk.

| # | Phase | Issue | Writer | Reviewer | Depends on | Size |
| -- | -- | -- | -- | -- | -- | -- |
| 0 | Docs: this spec update without the `S022` row of section 6.1. Decision rows F30 to F38, ADR 0028, ADR 0029, the glossary, and trust rows. | #336 | Opus | Codex | None | S |
| 1 | Prep: the token sets of `parse_print`, the prelude structs, the fifth metadata number, and the scope of the generator | #337 | Opus, Sonnet | Codex, Opus | 0 | S |
| 2 | Port families: indexed ports, module scope, keys, selection, `u.req[k]`, `<k>f`, the layout, the schema, the vectors, and `S019` for a second key | #338 | Opus, then Sonnet | Codex, Opus | 1, #317, #325 | L |
| 3 | `as` keys and ports in helpers: `String` and `PortKey` keys, `S022` in section 6.1, Lean, and Rust, collisions, and helper ports. F29 closes. | #339 | Opus, then Sonnet | Codex, Opus | 2 | M |
| 7a | Corpus of slice 4a: an arbiter with families, a lane helper with keyed ports, and the open `check` cases | #340 | Sonnet | Codex, Opus | 3 | M |
| 8a | Generator of slice 4a: families and keys in the typed mode, and the mutation kinds of `S022` and of a second key | #341 | Sonnet | Codex, Opus | 7a | M |
| 9a | Proofs of slice 4a: `elab_wellFormed` for keyed ports and `parse_print`. Phase 2 adds the case `<k>f` of `names_injective`. | #342 | Opus | Codex | 3 | M |
| 10a | Milestone review of slice 4a | #343 | Codex and Opus | User | 8a | S |
| 4 | `@TypeOf` and `@field`: operand forms, the `raw` row, places, `mut` actuals, `:=` targets, `Instance` keys, and the rows of section 9.2 | #344 | Opus, then Sonnet | Codex, Opus | 3, #331 | L |
| 5 | `@typeInfo` and `@Struct`: the kind tags, `VariantInfo`, generated records, their serialization, joins, names, and costs | #345 | Opus, then Sonnet | Codex, Opus | 4 | L |
| 6 | `@ports`: `PortInfo` in schema order, families, empty ports, and the cost of the result | #346 | Opus, then Sonnet | Codex, Opus | 5 | M |
| 7b | Corpus of slice 4b: a bus wrapper, a register file of a `@Struct` type, and a file for each operand form | #347 | Sonnet | Codex, Opus | 6 | M |
| 8b | Generator of slice 4b: the builtins in the typed mode, and the budget mode on queries | #348 | Sonnet | Codex, Opus | 7b | L |
| 9b | Proofs of slice 4b: `eval_cost` for the query rules, and `elab_wellFormed` for generated records | #349 | Opus | Codex | 6 | M |
| 10b | Milestone review of slice 4b, against all done criteria of section H12.5 | #350 | Codex and Opus | User | 8b | S |

- Phases 2 to 6 all change `Eval`, so they run one after another.
- `arch-codes` has no `LATER` list for Lean, so `S022` enters the spec, Lean, and Rust in phase 3, not in phase 0.
- Phase 4 leaves `@typeInfo`, `@Struct`, and `@ports` at `S004` until phases 5 and 6.
  Phase 6 removes the last `S004` of a builtin.
  A builtin in a type position stays `S004` after phase 4, and phase 5 allows it (F39).
- Phase 5 has two pull requests.
  The first adds `@typeInfo` and the guard kind `arg`.
  The second adds `@Struct`, the generated record types, and a builtin in a type position ([ADR 0031](../adr/0031-builtin-arguments-and-builtins-in-a-type.md)).
- A feature phase that adds syntax also updates the proof of `parse_print` (section 10.3).
  These are phases 2, 3, and 4.
- Each feature phase has linear walks: a walk goes once from the root, and no step walks again from the root.
  A review checks this, and a nested-depth template (#317) tests it.
- Each check stores an index and copies a name or a text only at the error.
  Each rejecting text names its fix and has a row in section 6.2.
- The `S004` tests of the `@` builtins, of indexed ports, of `as` keys, and of ports in a `fn` change their expectations in the phase of their feature.
  Examples are `s004_builtin.si`, `s004_input_as.si`, and `s004_port_plain_fn.si`.
  These changes land in commits that change only tests.
- The `S004` text "Port in a `fn`" leaves section 6.2 in phase 0.
  Lean, Rust, and the pins `s004_port_plain_fn.si` and `s004_output_plain_fn.si` keep it until phase 3.
- The lowering makes no new core expression, so LEC sees only new port names.
  Phases 7a and 7b run `just lec` on each new design.
  A design with port families and no register hits #296, so phase 7a fixes #296 or gives each corpus design a register.
  A key that is a SystemVerilog keyword needs no rule: the Verilog keeps it as an escaped identifier ([the core IR spec](2026-10-08-core-ir.md), section 7.3).
- Phase 9a does not block phase 10a, and phase 9b does not block phase 10b, as in slices 1 to 3.
- The size counts the new and the changed lines without the test files, as in section H14.2.

### H14.5 Slice 5

Issue #431 holds the plan.
The user delegated its decisions on 2026-12-17, and each question took its recommended option. #431 lists the departures that the repository rules required (#430).
Slice 5 has two milestones: 5a, packages, and 5b, extern modules (section H12.6).
Each feature phase is one pull request with a Lean commit, a corpus commit, and a Rust commit, as in section H14.2 (F17).
Each Rust task gets the budget checklist (#423), the tests of the work counters, and a scaling template for each new walk.
One fresh Opus reviewer reviews each phase ([ADR 0033](../adr/0033-one-vendor-review-before-merge.md)).

| # | Phase | Issue | Writer | Reviewer | Depends on | Size |
| -- | -- | -- | -- | -- | -- | -- |
| 0 | Docs: this spec update without the `S023` row of 6.1, and the decision rows F40 to F49. The new ADRs, the glossary, the architecture, and trust rows | #432 | Opus | Opus | None | S |
| 1 | Prep: one package token type and a package field in the identity type, also in `srcgen`. `Pos` with a file index in `syntax`. The crate `package` after `srcgen`, with SHA-256. A workspace in both resolvers, and the `testkit` directive `DEPS` | #433 | Opus, Sonnet | Opus | 0, #423 | M |
| 2 | The dependency map without the extern entries. Pass 0, `--deps`, and `S023` in section 6.1, Lean, and Rust. The digests, the walk of the cycle check, and the order of files | #434 | Opus, then Sonnet | Opus | 1, #424 | M |
| 3 | `import`, `pub`, and paths: the alias tables, the look-up across packages, the package field of each identity, and `S002` to `S004`. The message form of a dependency type. The token sets of `parse_print` for `import`, `pub`, paths of three parts, `::` in a type, and `::` after the module of an `instance`. No expectation of this phase serializes a dependency item | #435 | Opus, then Sonnet | Opus | 2 | L |
| 4 | The package token and the package prefix: the serialization of a `PackageId`, the version field, `names_injective` with the prefix, and `S019` with a test digest. The name map: `names`, `validate --names`, and `OUT.names`. #53 closes. | #436 | Opus, then Sonnet | Opus | 3 | M |
| 5 | `std::prelude` (#208): the built-in package, the paths, the token `std`, and the new fix of "User `FieldInfo` in `@Struct`" | #437 | Opus, then Sonnet | Opus | 4 | S |
| 7a | Corpus of slice 5a: two versions of `axi` under a DMA and a GPU, one version from two sources, and a diamond. The open `check` cases | #438 | Sonnet | Opus | 4, 5 | M |
| 8a | Generator of slice 5a: the typed mode moves items into a dependency, and the mutation kinds of a private item and of an unknown alias | #439 | Sonnet | Opus | 7a, #413, #425 | M |
| 9a | Proofs of slice 5a: `parse_print` for `import`, `pub`, and the paths, and `elab_wellFormed` for a workspace. Phase 4 adds the case of the prefix to `names_injective`. | #440 | Opus | Opus | 4 | M |
| 10a | Milestone review of slice 5a | #441 | Opus (one fresh reviewer) | User | 8a | S |
| 6 | `extern module`: the syntax, and the extern entries of the map with their `S023` checks. The extern table, the body rules, the ports, the external names, `S010`, `S019`, `S022`, and the lowering with `deps`. The token sets of `parse_print` for `extern` | #442 | Opus, then Sonnet | Opus | 4, #425 | L |
| 7b | Corpus of slice 5b: a clocked SRAM macro behind a wrapper, and a key that two packages share | #443 | Sonnet | Opus | 6 | M |
| 8b | Generator of slice 5b: extern modules in the typed mode, with `validate` as the oracle | #444 | Sonnet | Opus | 7b | S |
| 9b | Proofs of slice 5b: `parse_print` for `extern module`, and `elab_wellFormed` for extern items | #445 | Opus | Opus | 6 | M |
| 10b | Milestone review of slice 5b, against all done criteria of section H12.6 | #446 | Opus (one fresh reviewer) | User | 8b | S |

- Phases 3, 4, and 5 change `Resolve`, `Eval`, or the serialization, so they run one after another.
  Phase 6 depends on phase 4 only.
  It can run in parallel with phase 5 on a separate worktree with a rebase.
- Each commit of phase 1 is a `refactor`, except the `testkit` prep.
  Phase 1 changes no test expectation.
  It changes `lean/` and `crates/`, so its commits follow the block order (section H14.2).
  The crate `package` comes after `srcgen` in the layer order ([ADR 0034](../adr/0034-packages-reach-the-compiler-as-a-dependency-map.md)).
  `Pos` moves from `parse` to `syntax`.
  The row of `elab` in `doc/trust.md`, which names SHA-256, and `crates/elab/api.txt` change with the move of SHA-256.
  The token sets of `parse_print` need syntax forms of later phases.
  Phase 3 adds `import`, `pub`, paths of three parts, `::` in a type, and `::` after the module of an `instance`.
  Phase 6 adds `extern`.
  Thus the token sets are not a refactor, and they go in phases 3 and 6.
- Phase 3 adds the package field of each identity, so two items of one name in two packages differ.
  The package token and the prefix come together in phase 4.
  Without the prefix, a module of a dependency can share its bare name with a module of the root.
  Thus no expectation of phase 3 serializes a dependency item.
  No test instantiates a module of a dependency or passes a struct or enum value of a dependency as a module argument.
  No `eval`, `observe`, or `cost` expectation prints a type of a dependency.
  No expectation of phase 3 thus changes again in phase 4.
- `arch-codes` has no `LATER` list for Lean, so `S023` enters the spec, Lean, and Rust in phase 2, not in phase 0.
- A feature phase that adds syntax updates the proof of `parse_print` (phases 3 and 6).
  Phase 4 adds the case of the prefix to `names_injective`.
  `lake build` needs each kind of field in the phase that adds it (section 10.3).
- Phase 5 changes the token `prelude` to `std`.
  The two files that pin `(struct prelude` change in a commit that changes only tests.
- The `S004` tests of `import`, `pub`, `extern`, and the package paths change their expectations in the phase of their feature.
  Commits that change only tests make these changes.
  These are `parse/s004_import.si`, `check/s004_import.si`, `parse/s004_pub*.si`, `parse/s004_extern.si`, `parse/s004_path_*.si`, `check/s004_path_type_in_port.si`, `parse/s004_instance_path.si`, `parse/s004_pattern_package_path.si`, and `check/s003_path_package.si`.
  The file `parse/s004_extern_fn.si` keeps `S004`, because `extern fn` is not in slice 5.
- Slice 5a changed more expectations than the bullets above list.
  These are departures from done criterion 7 of section H12.6.
  The spec reworded each row on purpose.
  The list follows.
  - Phase 3 reworded the `S003` row "Path without an enum", because an import can now start a path.
    Five files pin the new text, and a commit that changes only tests changed them.
    These are `check/s003_path_alias.si`, `check/s003_path_parameter.si`, `check/s003_path_shadowed.si`, `check/s003_path_without_enum.si`, and `check/s003_pattern_path_without_enum.si`.
  - Phase 3 gave `import` its slice 5 syntax, so `import x;` no longer gives `S004`.
    The file `parse/s004_before_s001.si` now has the input `import a::b as c;`, a path of more than one part (F41).
    The expected code and the rule "S004 first by position" stay.
  - Phase 5 reworded the `S010` text "User `FieldInfo` in `@Struct`".
    The files `check/s010_struct_user_fieldinfo.si` and `check/s010_struct_user_fieldinfo_record.si` pin the new text.
    The phase list names only the fix.
  - Phase 5 also changed `budget/cost_prelude_type_info.si` from `FUEL 490` to `FUEL 478`.
    The charge of the prelude types changed with the token `std`.
    The file has no `std` token, so criterion 7 does not name it.
  - Commit `c4a9cca1` (#354) is not slice 5a work, but it lies in the range of the review.
    It gave the `S012` fit texts a fix and changed `check/s012_enum_tag_negative.si` and `check/s012_field_key_negative.si`.
  - The wording of criterion 7 covers none of the four `S010` and `S012` files, so each is a departure.
  - A check of `git diff --stat` on the modified files of `tests/source` found no other changed expectation.
    The files of the token `std`, the `S004` files of 14.5, and `check/s003_path_package.si` are the rest.
- Phase 6 changes two expectations that the bullets above do not list.
  Slice 5b gives an extern entry its syntax, so an extern entry is no longer "Map syntax".
  The files `check/s023_map_syntax.si` and `check/s023_order_syntax_before_entries.si` keep `S023` "Map syntax" with a new map.
  The first map has a package entry after an extern entry.
  The second map has an extern entry without its reset field.
  A commit that changes only tests changes them and their `.deps` files.
  The file `parse/s004_extern.si` gets the form "Extern with parameters", so it keeps `S004`.
- Three feature commits of phase 6 (#442) also changed unit-test expectations.
  Commit `8c78620d` changed the expectation of the map `map3` in the test module of `crates/package/src/check.rs` from `S023` "Map syntax" to `ok`.
  Commit `6d61fdbf` made the same change in `lean/Silicon/Source/Test/Package.lean`.
  Commit `d3ef5fe0` changed the two `S004` cases of `extern module` in `lean/Silicon/Source/Test/Parse.lean`.
  One case became `extern fn f() -> T;` with `S004`, and the case `pub extern module` now expects a parse.
  It also changed the input of four `S004` cases from `extern x` to `extern fn`.
  `commit-check` did not find these changes, because it sees no test module in a Rust source file and no Lean test module.
  Issue #316 tracks the rule.
- The generator (8a, 8b) stays in the scope of ADR 0018, ADR 0023, ADR 0024, and ADR 0035, and in the size limit of #413. #425 gives the port layout one rule before extern ports join it.
- A combinational extern hits #37 in LEC, and a design without a register hits #296.
  Phase 7b uses a clocked extern only.
  A combinational extern in the corpus waits for #37, after slice 5.
  A package name or a port name that is a SystemVerilog keyword needs no rule, for the same reason as a key of phase 7a.
- Phase 9a does not block phase 10a, and phase 9b does not block phase 10b, as in slices 1 to 4.
- The size counts the new and the changed lines without the test files, as in section H14.2.

### H14.6 Slice 6

Issue #520 holds the plan.
The owner delegated its decisions on 2026-12-19, and each question took its recommended option.
Slice 6 has two milestones: 6a, contracts, and 6b, domains (section H12.7).
Each feature phase is one pull request with a Lean commit, a corpus commit, and a Rust commit, as in section H14.2 (F17).
Each Rust task gets the budget checklist, the tests of the work counters, and a scaling template for each new walk.
One fresh Opus reviewer reviews each phase ([ADR 0033](../adr/0033-one-vendor-review-before-merge.md)).

| # | Phase | Issue | Writer | Reviewer | Depends on | Size |
| -- | -- | -- | -- | -- | -- | -- |
| 0 | Docs: the contracts spec, and this spec update without new codes in section 6.1. The decision rows F50 to F67, ADR 0037 and ADR 0038, the glossary, the architecture, and the planned trust rows | #521 | Opus | Opus | Slice 5 | M |
| 1 | Prep: the token sets of `parse_print` for `conforms`, `using`, and `(` after a type. One attachment field in the module AST of both front ends. The port layout exports the leaf types for a schema. The `testkit` directive `LEAN <path>` for a Lean package | #522 | Opus, Sonnet | Opus | 0 | S |
| 2 | Calls in a type position: the parse, the print, the structural context, and the cost. `S010` "Call as a type" and `S007` "Index of a call type". `extern fn` as `S001`, and the new text of an enum with parameters | #523 | Opus, then Sonnet | Opus | 1 | M |
| 3 | Attachments: the `lean` entries of the map with their `S023` checks, the parse of `conforms ... using ...`, the Lean name, and the arguments. `S004` "Contract on an extern". The command `contract` | #524 | Opus, then Sonnet | Opus | 2 | L |
| 4 | The binding schema and the actual module: `schema` in both front ends, and the byte rule and the text of the actual module. The library core of `Silicon.Contract`: `Schema`, `Spec`, `Machine`, `Cycle`, and `Actual.machine`. The code family `C` with `C002`, and the pinned Lean in `just ci`: each corpus module builds, also `names_keywords`, with `checkK_sound` (#585) | #525 | Opus, then Sonnet | Opus | 3 | L |
| 5 | The checker: `silicon-check certify` builds the Lean modules itself, replays each one in the kernel, and checks the `Expr` applications. `silicon certify` only calls it. `C001` and `C003` to `C008`, the import rule, the axiom audit, `Cycle.trace`, and `OUT.cert` | #526 | Opus, then Sonnet | Opus | 4 | L |
| 7a | Corpus of slice 6a: the counter of `doc/reference/README.md` with two implementations and one contract, and the rejections of section H12.7 | #527 | Sonnet | Opus | 5 | M |
| 8a | Generator of slice 6a: attachments in the typed mode, the predicted schema, and the mutation kinds of an attachment | #528 | Sonnet | Opus | 7a, #413 | M |
| 9a | Proofs of slice 6a: `parse_print` for attachments and calls in a type, and `schema_leaves` | #529 | Opus | Opus | 3, 4 | M |
| 10a | Milestone review of slice 6a | #530 | Opus (one fresh reviewer) | User | 8a | S |

- Phases 2 to 5 change `Eval` or the commands, so they run one after another.
- `arch-codes` has no `LATER` list for Lean, so the codes `C001` to `C008` enter the contracts spec, Lean, and Rust in phase 4.
  Phase 4 extends the rule `arch-codes` to the code family `C`, and only `C002` can occur before phase 5.
  Phase 0 adds no code to section 6.1.
- A feature phase that adds syntax updates the proof of `parse_print` (phases 2 and 3).
- The `S004` files of a feature change their expectations in the phase of the feature, in commits that change only tests.
  These are `parse/s004_struct_field_call.si` (phase 2) and `parse/s004_conforms.si` (phase 3).
  Phase 2 also changes `parse/s004_extern_fn.si` to `S001` and the text of `parse/s004_enum_parameters.si`.
- The new texts of section 6.2 have lines in `tests/inventory/spec-texts.txt` with the issue of their phase, until the phase brings them.
- The pinned Lean must build a user Lean package in `just ci`.
  Phase 4 pins it in `flake.nix`, and phase 7a uses one small contract package in `tests/`.
- The kernel time of `decide` on a large design can be high (F56).
  Phase 4 measures it on the corpus designs.
  A reflective checker with a proof of `check_sound` is the fallback.
  Phase 4 found that the kernel could not evaluate `Core.check` on a literal.
  `FastRanks.certificate` used `Std.HashMap`, and the elaboration sorted with `mergeSort`, which the kernel does not reduce.
  Issue #581 gives these parts definitions that the kernel reduces, with `@[csimp]` to the fast forms.
  Each corpus module up to about 10 KB then builds in at most 4 s.
  The 133 KB module of `names_keywords` does not finish: it takes more than 172 s and 43 GB.
  Issue #585 adds `checkK`, a check that the kernel reduces, and proves it sound for `accepts`.
  The module of `names_keywords` then builds in about 29 s and 7 GB.
- The build of the checker runs the user metaprograms of the map without a sandbox (contracts spec, section 2).
  Phase 0 states this limit in `doc/trust.md`.
  Issue #543 adds a sandbox of the build, and #544 checks the files of the toolchain and the library.
- Phase 5 measured one run of `silicon certify` on the counter of its tests: about 7 s to 9 s on a CI host.
  The run builds two user modules and the actual module, and it replays them in the kernel.
  The loader of the pinned Lean reads an `.olean` file only from its path.
  Thus the checker compares the SHA-256 of the file before and after its load (contracts spec, section 8.1).
  The checker takes the toolchain from a location that the build of `silicon-check` fixes, never from `LEAN_SYSROOT` or the search path.
- Phase 9a does not block phase 10a, as in slices 1 to 5.
- The size counts the new and the changed lines without the test files, as in section H14.2.

Slice 6b has these phases.
Its phase 0b came after the core spec of the event semantics (#546) and the core work (#538).

| # | Phase | Issue | Writer | Reviewer | Depends on | Size |
| -- | -- | -- | -- | -- | -- | -- |
| 0b | Docs: this spec update with the decision rows F68 to F76, and ADR 0040. Section 11 of the contracts spec, the glossary, and the gaps of the new texts | #596 | Opus | Opus | #538, 10a | M |
| 11 | Prep: a domain table for each module with one entry in both front ends. The token sets of `parse_print` for `in`, `with`, and more domain names. `testkit` reads the event field of a source vector | #597 | Opus, Sonnet | Opus | 0b | S |
| 12 | Domain formals and annotations: `domains(a, b)`, `in d`, the default rules, `Domain`, `reset(d)`, the domain ports, the vectors with events, and the schema with more domains. `S024` in section 6.1, Lean, and Rust, with the texts of a declaration, of `reset`, and of a missing map entry. "Extern domains" for an extern with two or more domains | #598 | Opus, then Sonnet | Opus | 11 | L |
| 13 | The tag check: the tags of a lowered module, its charge, "Mixed domains", "Crossing", and the scaling template | #599 | Opus, then Sonnet | Opus | 12 | L |
| 14 | Domain maps: `with { ... }`, the inherited default, the checks of a map, and the clock connections of the lowering | #600 | Opus, then Sonnet | Opus | 13 | M |
| 15 | Children without a domain: their port dependencies in the tag check, and their charge | #601 | Opus, then Sonnet | Opus | 14 | M |
| 16 | Externs with more domains and crossing inputs, with their `S023` checks, "Extern path across domains", and "Crossing input in a path". Contracts on a top with more domains: the events of the actual machine and the reset predicate | #602 | Opus, then Sonnet | Opus | 15, 5 | M |
| 7b | Corpus of slice 6b: a design with two domains and a CDC extern, a combinational child under two domains, and the open `check` cases | #603 | Sonnet | Opus | 16 | M |
| 8b | Generator of slice 6b: domains in the typed and lift modes, and the mutation kinds of `S024` (section 11.4) | #604 | Sonnet | Opus | 7b, #413 | L |
| 9b | Proofs of slice 6b: `parse_print` for `in d`, which the precondition excludes until this phase, and `with`. `elab_wellFormed` with more clocks. `eval_cost` for the tag check | #605 | Opus | Opus | 15 | M |
| 10b | Milestone review of slice 6b, against all done criteria of section H12.7 | #606 | Opus (one fresh reviewer) | User | 8b | S |

- Phases 12 to 16 change `Eval` or the lowering, so they run one after another.
- `S024` enters section 6.1, Lean, and Rust in phase 12 (F69).
  The plan of #520 put it in phase 13.
  Phase 12 is the first phase that accepts a second domain, and a declaration without a domain needs the code at once.
  A fallback would break the rules of `CLAUDE.md`.
- A feature phase that adds syntax updates the proof of `parse_print` (phases 12 and 14).
- The files of a feature change their expectations in the phase of the feature, in commits that change only tests.
  Phase 12 changes `parse/s004_input_in_domain.si`, `parse/s004_reg_in_domain.si`, `parse/s004_wire_in_domain.si`, `check/s004_mem_in_domain.si`, and `parse/s004_two_domains.si`.
  It also changes `check/s003_domain_later.si`, `check/s003_std_prelude_domain.si`, and `check/s010_typeof_domain.si`.
  It changes the pinned texts of `check/s010_typeinfo_domain.si` and `check/s010_domain_element.si`.
  It also changes the pinned text of `parse/s001_domains_after_comma.si`: a `,` of a `domains` clause now takes a name, so the error after `(a,` expects a name, not `)`.
  Phase 14 changes `parse/s004_instance_with.si`.
- Phase 13 adds the Lean module `Source.Tags` and the Rust module `elab::tags`.
  It also adds their architecture path to `doc/architecture.md` (rule `arch-paths`).
- The tag check of phase 13 and phase 15 has a scaling template with a long chain of `let` values and a wide combinational child.
  Its work must stay in the bound of section 11.4.
- A design with an extern has no `run` file and no `diff` design (`E014`).
  Thus the CDC design of phase 7b has `validate` and LEC only.
- Phase 9b does not block phase 10b, as in slices 1 to 5.
- The size counts the new and the changed lines without the test files, as in section H14.2.

## H15. Follow-up issues

01. Slice 1 of the front end, one issue for each phase of section H14.
02. `xtask review-scope`: classify the diff of a branch against the architecture paths.
03. `xtask review-due`: report a due drift review.
04. `xtask arch-summary`: write the facts for a reviewer.
05. `xtask` rule `arch-codes`: the error codes of the specs equal the codes in Lean and in Rust.
    The Rust front end can lack the codes of later slices that `LATER` in `xtask/src/arch.rs` lists.
    A code leaves the list when its slice lands.
06. `xtask` rule `arch-trust`: each crate and each `silicon-check` command has a row in `doc/trust.md`.
07. `xtask` rule `lean-exe-imports`: `silicon-check` imports no `Proof` module.
08. `commit-check` rule: a commit that changes a snapshot under `tests/source/` changes no file under `crates/`.
09. The clippy `disallowed-types` rule for the front-end crates.
10. Slices 2 to 6, one spec update each.
11. Prove the elaborator core of the Rust front end against the Lean reference elaborator through Aeneas, as #10 does for the core IR.
12. The crate `diagnostics`, the renderers, and `silicon explain` (section 6.3).
13. The corpus of LLM mistakes and the one-turn-fix gate (section 6.3).
14. `silicon fmt` on the lossless syntax tree: it keeps comments, it is idempotent, and it keeps the AST dump (#64).
15. Slice 5 follow-ups: Lattice writes the dependency map, source namespaces in a package, extern parameters, and editions (section 1).
16. Asynchronous reset in the core IR and in the source (#11).
    The multi-clock part of #11 is done (#538, F51), so it no longer blocks slice 6b.
17. Slice 6 follow-ups: the composition of certificates with seals, and contracts on externs with foreign models.
    Also the event refinement profile, evidence modes, and the cache acceptance of certificates (section 1).
