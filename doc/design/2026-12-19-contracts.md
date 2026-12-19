# Contracts

- Status: accepted
- Date: 2026-12-19

## 1. Purpose and scope

This spec defines the contracts of slice 6a of the front end. It gives the binding schema, the actual machine, the obligations, the checker, the certificate, and the evidence policy. [The front-end spec](2026-10-09-frontend.md) gives the syntax, the resolution, the arguments, the `S` codes, and the phases (sections 5.6, 12.7, and 14.6). Its decision rows F50 to F67 hold the decisions. Issue #520 holds the plan, and [ADR 0037](../adr/0037-contracts-bind-a-generated-actual-module.md) and [ADR 0038](../adr/0038-slice-6-splits-into-contracts-and-domains.md) give the reasons.

Slice 6 has two milestones (F50). Slice 6a has the contracts, and slice 6b has more than one domain. This spec covers slice 6a in full. Slice 6b needs the multi-clock semantics of the core IR first, so section 11 gives it in outline only. That outline fixes only the parts of slice 6b that change a format of slice 6a. Each other part of slice 6b is "6b, after the core IR work". A second spec update, phase 0b of #520, writes it.

A contract is a request to check conformance, as in v0.1 section 7. The parser does not grant it. A design without an attachment elaborates and runs as before, and it gets no certificate.

The v0.1 example is the guide of this spec:

```silicon
import demo as demo;

pub module Counter(comptime W: Nat)
    conforms demo::CounterStatus(W) using demo::CounterStatusProof(W) {
    input enable: Bool;
    output value: UInt[W];
    output full: Bool;
    reg count: UInt[W] = 0;
    count := if (enable) { count +% 1 } else { count };
    value := count;
    full := count == UInt[W]((1 << W) - 1);
}
```

`silicon certify counter.si --top Counter(4) --deps deps.map OUT` elaborates `Counter(4)`, makes its actual machine, builds the Lean modules, and checks the proof. On success, it writes the certificate `OUT.cert`.

## 2. The claim of a certificate

A certificate states this claim. The actual machine of the top instantiation refines the contract application after reset, on each input that the contract allows (section 7). The Lean kernel checks the proof of the claim, under the evidence policy of section 10.

The actual machine is the core `step` of the elaborated design (front-end spec, section 9.6). Thus the claim is about the meaning of the source design, as section 3 of the front-end spec defines it. The claim covers the whole design of the top, with each child unfolded (F59).

A certificate does not prove these properties, as v0.1 section 7 says:

- That the Rust front end agrees with the reference elaborator. `silicon-check validate` checks this on each run. No proof covers it.
- That the Verilog of `backend-circt` has the meaning of the core IR. LEC checks this outside the certificate.
- Synthesis, the physical reset, CDC safety, timing, and liveness.

The certificate trusts the Lean kernel, the reference elaborator, and the compiled `silicon-check` with the library `Silicon` of its own install. It also trusts the generator of the actual module (section 5) and the library `Silicon.Contract` (section 6). It does not trust the Rust front end or the files that the build makes. The checker makes the actual module again, and it replays each user declaration in the kernel (section 8). One link stays trusted: the Lean frontend that turns a Lean source file of the map into its declarations (section 8.2). [The trust document](../trust.md) gives the status of each part.

## 3. The steps of `certify`

`silicon certify F.si --top T --deps MAP OUT` runs these steps. The first failure stops the run:

1. It elaborates the design and validates it, as `silicon build` does. It writes `OUT.sil` and `OUT.names`. A source error gives its `S` code.
2. It finds the attachment of the top module. A top without an attachment is `C001`.
3. It makes the binding schema (section 4) and the actual module (section 5). A design that reaches an extern is `C002`.
4. It builds the Lean modules of the map and the actual module, with the pinned Lean of `silicon-check`, in the directory `OUT.lean/` (section 8.1). A module that does not build is `C003`.
5. It runs `silicon-check certify` with the same arguments and the directory `OUT.lean/`.

`silicon-check certify` treats each file of `OUT.lean/` as untrusted input. It runs these steps:

1. It elaborates the design with the reference elaborator. A source error gives its `S` code.
2. It finds the attachment of the top (`C001`). It makes the schema and the text of the actual module itself (`C002`).
3. It compares the SHA-256 of its text with the SHA-256 of the actual module file of `OUT.lean/` (`C004`).
4. It loads the environment of the built modules (section 8.2). It replays each declaration of a module of `OUT.lean/` in the kernel (`C003`). It compares the values of the actual module with its own values (`C004`).
5. It checks the contract application (`C005`) and the proof application (`C006`), both in the kernel (sections 6.3 and 6.4).
6. It checks the import rule (`C007`) and the axiom audit (`C008`).
7. It writes the certificate `OUT.cert` (section 9) and prints `ok`.

The commands `contract` and `schema` of the front-end spec (section 8) print the attachment and the schema alone. `contract` prints no line for a top without an attachment. `schema --lean` gives `C002` for a design with an extern. Both front ends print them, and the source suites compare them byte for byte.

## 4. The binding schema

The binding schema names each value that the top exchanges with its environment, as v0.1 section 7 requires. It is the port layout of the front-end spec (section 7.5) with the source types. The schema is complete and exact: no port leaves it because a proof does not use it.

### 4.1 Format

The schema is one S-expression. The example has this schema:

```text
(schema 1
  (top "Counter$4")
  (domains "clock")
  (events)
  (timing before-edge)
  (input
    (reset "clock")
    (port "enable" bool (in "clock")))
  (output
    (port "full" bool (in "clock"))
    (port "value" (uint 4) (in "clock"))))
```

The schema has this grammar. The tokens are those of the dependency map (front-end spec, section 11.6). `INT` is a decimal number without a leading zero, as an index of the map is:

```text
schema   ::= "(" "schema" "1" top domains events timing input output ")"
top      ::= "(" "top" STRING ")"
domains  ::= "(" "domains" STRING* ")"
events   ::= "(" "events" STRING* ")"
timing   ::= "(" "timing" "before-edge" ")"
input    ::= "(" "input" reset* port* ")"
output   ::= "(" "output" port* ")"
reset    ::= "(" "reset" STRING ")"
port     ::= "(" "port" STRING type place ")"
place    ::= "(" "in" STRING ")" | "(" "comb" ")"
type     ::= "bool" | "(" "uint" INT ")" | "(" "sint" INT ")"
           | "(" "array" type INT ")" | "(" "tuple" type* ")"
           | "(" "record" field* ")" | "(" "enum" INT INT ")"
field    ::= "(" STRING type ")"
```

These rules give the content:

- `1` is the version of the schema format. A change of the format gives a new version.
- `top` is the emitted name of the top instantiation (front-end spec, section 7.1).
- `domains` lists the domains of the top in the order of its `domains` clause. In slice 6a, it has one name, or none for a combinational top.
- `events` lists the domains whose edge the input selects. A domain that the list does not name has an edge at each step. In slice 6a, the list is always empty, because the core IR has one clock. Slice 6b gives it entries (section 11).
- `timing` records that each output is the value before the edge (v0.1 section 7).
- `input` lists one `reset` for each domain, in the order of `domains`. Then it lists the input ports. `output` lists the output ports. The ports come in the order of the port layout.
- A port has its public name in the form of a source vector, for example `enable` or `req[3]` (front-end spec, section 11.2).
- `place` is the domain of the port, or `(comb)` for a port of a combinational top.
- An empty port stays in the binding schema with its type, for example `(tuple)` for `()` or `(array bool 0)`. The port schema of the source vectors skips an empty port (front-end spec, sections 7.5 and 11.2). The binding schema keeps it, as v0.1 section 7 requires.

The text has one layout, so that its SHA-256 is stable. The first line is `(schema 1`. Each of the fields `top`, `domains`, `events`, `timing`, `input`, and `output` starts a new line with an indent of 2 spaces. Each `reset` and each `port` starts a new line with an indent of 4 spaces. A field without a `reset` or a `port` stays on its line, for example `(input)`. Inside a line, one space separates two tokens, and no space follows `(` or comes before `)`. The closing parentheses stand at the end of the last line of their form. The text ends with one LF.

The types of the schema follow the source types:

| Source type                         | Schema type                              |
| ----------------------------------- | ---------------------------------------- |
| `Bool`                              | `bool`                                   |
| `UInt[W]`, `SInt[W]`                | `(uint W)`, `(sint W)`                   |
| `[T; N]`                            | `(array T N)`                            |
| `()` and a tuple                    | `(tuple T ...)`, with each element type  |
| A struct or a generated record type | `(record ("a" T) ...)`, in field order   |
| An enum with the tag type `UInt[W]` | `(enum W P)`, with the payload width `P` |
| `UInt[1]`                           | `(uint 1)`, never `bool`                 |

A schema type records the widths, the signedness, the field names, and the field order. An enum keeps the two leaves `tag` and `payload` of the front-end spec (F24). A struct name is not part of the schema, because the binding is structural.

### 4.2 Lean values of the schema

The library `Silicon.Contract` has the type `Schema`. A Lean schema keeps only the shape of the text schema. It holds the number of domains, the number of events, and the list of the input types and the output types. Each port type has its place: the index of its domain, or `comb`. A Lean schema holds no name: no emitted name, no domain name, no port name, and no field name. A record type is the tuple of its field types. Thus two tops with the same ports in the same order have equal Lean schemas, and one contract serves both. The text schema and the certificate keep the names.

The actual module holds the Lean schema of its top as a literal (section 5). The library maps a schema to Lean types:

| Schema type         | Lean type                                                 |
| ------------------- | --------------------------------------------------------- |
| `bool`              | `Bool`                                                    |
| `(uint W)`          | `BitVec W`                                                |
| `(sint W)`          | `BitVec W`. The schema records the signed reading.        |
| `(array T N)`       | `Vector T' N`, with `T'` the Lean type of `T`             |
| `(tuple T1 ... Tn)` | `T1' × (T2' × ... × Unit)`, a product that ends in `Unit` |
| `(record ...)`      | The product of the field types, as for a tuple            |
| `(enum W P)`        | `BitVec W × BitVec P`: the tag, then the payload          |

`Schema.Input σ` is a product in schema order. It has one `Bool` for each reset, one `Bool` for each event, and the Lean type of each input port. `Schema.Output σ` is the product of the Lean types of the output ports. A contract names these types without an import of the actual module, so the import rule of section 8.4 holds.

`Schema.Reset σ i` is the reset predicate: each reset of the input `i` is `true`. A schema without a domain has no reset, so its reset predicate is `True`. The contract cannot choose another reset predicate. Thus no contract can claim reset conformance with a false or partial reset predicate (v0.1 section 7).

## 5. The actual module

For each run of `certify`, both front ends write one Lean module: the actual module. It holds the actual machine of the top. Its module name and its namespace are `SiliconActual.«T»`, where `T` is the emitted name of the top, for example `SiliconActual.«Counter$4»`. Its file is `OUT.lean/SiliconActual/T.lean`.

The actual module imports only `Silicon.Contract.Actual`. It defines these constants:

| Constant  | Value                                                                                      |
| --------- | ------------------------------------------------------------------------------------------ |
| `schema`  | The Lean schema of section 4.2, as a literal of type `Silicon.Contract.Schema`             |
| `design`  | The canonical core design of the top, as a literal of type `Silicon.Core.Design`           |
| `checked` | A proof that `Silicon.Core.check` accepts `design`, by `decide`                            |
| `machine` | The actual machine: `Silicon.Contract.Actual.machine` of `design`, `checked`, and `schema` |
| `reg.«p»` | The projection of the register with the path `p` from the state of `machine`               |
| `mem.«p»` | The projection of the memory with the path `p`, a function from `Fin D` to `BitVec w`      |

These rules apply:

- `design` is the design that `validate` compares: the output of `canonicalize`. Thus the actual machine is the validated design, and no second model of the design exists (front-end spec, section 9.6).
- `checked` uses `decide`, never `native_decide`. The kernel thus evaluates the core checker on the literal. The axiom audit of section 8.5 rejects `native_decide` in each case.
- `machine` has the type `Silicon.Contract.Machine schema`. Its state is the core state of the top module, with the state of each child (core IR spec, section 5.1). Its step is the core `step` of the top, with the empty environment of externs. Its input maps each reset to `d$0rst`, and each leaf of an input port to its core port, in the port layout. A `Bool` leaf maps to `1#1` for `true`. Its output maps back in the same way.
- A path `p` of a projection starts with the names of the instances from the top down. The core name of the register or the memory ends it. A `.` separates the parts, for example `reg.«count»` or `reg.«u.count»`. A memory response register is a register, so it gets a `reg` projection. The paths are the state ownership of v0.1 section 7.
- An extern has no model in the core semantics (core IR spec, section 5.4). Thus a design that reaches an extern has no actual machine, and it is `C002` (F60).

The Lean module `Source.Actual` defines the bytes of the text, as `Print.lean` defines the bytes of the AST dump. The checker compares the SHA-256 of the two texts (`C004`). Phase 4 of the front-end spec (section 14.6) first writes the byte rule of the text into this section. A spec commit brings it before any code. The rule gives the order of the constants, the form of each literal, the line breaks, and the indent.

## 6. The contract and the proof

### 6.1 The library `Silicon.Contract`

The repository has a Lean library `Silicon.Contract`. A contract package imports it, and the actual module imports it. It depends on no module of `Silicon.Source`, and `Silicon.Contract.Actual` alone imports `Silicon.Core`. Thus a contract can import the library and stay independent of the actual machine. The library defines these structures:

```lean
structure Spec (σ : Schema) where
  State   : Type
  start   : State
  next    : State → σ.Input → State
  output  : State → σ.Input → σ.Output
  allowed : State → σ.Input → Bool

structure Machine (σ : Schema) where
  State  : Type
  next   : State → σ.Input → State
  output : State → σ.Input → σ.Output
```

`Spec` is the independent specification of v0.1 section 7: its own state, start, step, observation, and `allowed`. `allowed` is executable, so a simulation can run it. The reset of the specification is the reset predicate of the schema (section 4.2), not a field of `Spec`.

### 6.2 The attachment and its arguments

The attachment `conforms a::C(x...) using b::P(y...)` names a contract and a proof (front-end spec, section 5.6). The front end resolves `a::C` to the Lean name `N.C`. Here `N` is the Lean namespace of the package of `a` (front-end spec, section 11.6). In the same way, `b::P` gives `M.P`. The front end evaluates the arguments as static values, and the command `contract` prints the result.

The checker never elaborates Lean text in the environment of the user. A user module can define notations, macros, and elaborators. Such code could change the meaning of a text, or run in the process of the checker. The checker thus builds each term as a Lean `Expr` from constants and literals.

The checker builds each argument from its static value and from the binder type of the Lean constant at that argument. It reads the binder type after the earlier arguments are in place. The binder type must have one of these forms, up to the reduction of a constant to its definition:

| Binder type  | Static value                           | `Expr`                                                                    |
| ------------ | -------------------------------------- | ------------------------------------------------------------------------- |
| `Bool`       | `true`, `false`                        | `Bool.true`, `Bool.false`                                                 |
| `Nat`        | An integer of 0 or more                | A natural number literal                                                  |
| `Int`        | An integer                             | `Int.ofNat n` or `Int.negSucc n`                                          |
| `BitVec w`   | A `UInt[w]` or an `SInt[w]` value      | `BitVec.ofNat w n` with the bits of the value, also for a negative `SInt` |
| `String`     | A `String`                             | A string literal with the same bytes                                      |
| `Vector T n` | An array of `n` elements               | `Vector.ofFn` of the elements, each by this table at `T`                  |
| `A × B`      | A tuple of two or more elements        | `Prod.mk` of the first element and the rest, at `A` and at `B`            |
| A structure  | A record with one value for each field | The constructor of the structure, with each field by this table           |
| `Unit`       | `()`                                   | `Unit.unit`                                                               |

A binder type of another form, or a value that does not fit its binder type, fails the application. Thus a negative integer at a `Nat` binder fails. The failure is `C005` for the contract and `C006` for the proof.

### 6.3 The contract application

The checker builds the term `N.C x'...` from the arguments. It then adds the definition `SiliconCertificate.spec : Silicon.Contract.Spec SiliconActual.«T».schema := N.C x'...` to the environment with the kernel. The kernel accepts it only when the type of the value and the given type are definitionally equal in the kernel. This is the definitional equality of the Lean kernel, with the unfold of each definition, and not the check of an elaborator. Else the run is `C005`.

This check binds the exact contract application and the shape of the schema, as v0.1 section 7 requires. A contract with another output, another width, or another port order thus fails here. A contract with other names passes, because the Lean schema holds no name (section 4.2).

### 6.4 The proof application

The checker builds the term `M.P y'...` of the proof in the same way. It then adds this definition with the kernel. Else the run is `C006`:

```lean
def SiliconCertificate.cert :
    Silicon.Contract.Cycle SiliconCertificate.spec SiliconActual.«T».machine :=
  M.P y'...
```

The checker makes this expected type itself. A proof about another contract, other arguments, or another machine thus fails. A proof module imports the actual module of its top, so a proof is about one instantiation. A proof can use general lemmas of its package for each width.

## 7. The obligations

A cycle refinement has a relation `R` between the actual state and the specification state. The library defines it:

```lean
structure Cycle {σ : Schema} (S : Spec σ) (A : Machine σ) where
  R            : A.State → S.State → Prop
  preserve     : ∀ a s i, R a s → S.allowed s i = true →
                   R (A.next a i) (S.next s i)
  output       : ∀ a s i, R a s → S.allowed s i = true →
                   A.output a i = S.output s i
  reset_actual : ∀ a i, σ.Reset i → R (A.next a i) S.start
  reset_spec   : ∀ s i, σ.Reset i → S.next s i = S.start
```

The fields are the obligations 2 to 5 of v0.1 section 7:

- `preserve` is obligation 2: from `R` and `allowed`, one actual step and one specification step keep `R`.
- `output` is obligation 3: from `R` and `allowed`, all actual outputs equal the specification outputs before the edge. The output is the whole `Schema.Output`, so no output can stay out of the proof.
- `reset_actual` is obligation 4: from each actual state, a reset step gives `R` to the start of the specification, without `allowed`.
- `reset_spec` is obligation 5: from each specification state, the reset step gives the start, without `allowed`.

Obligation 1 of v0.1, `R` between the designated starts, is not an obligation (F57). The initial state of a source design is free (front-end spec, section 11.2). Thus a certificate gives the after-reset guarantee only. Each native register has a synchronous reset, so a clocked top always has a reset step. A combinational top has the reset predicate `True` (section 4.2), so a state relation such as `fun _ _ => True` meets the obligations 4 and 5.

The library proves the theorem `Cycle.trace`. It states the meaning of a certificate: take a reset input, then a list of inputs, and an actual state. Let each specification state on the run allow its input. Then the actual outputs and the specification outputs are equal at each step after the reset step. Equality starts at the next observation after the reset, as v0.1 section 7 requires. Phase 5 of the front-end spec, section 14.6, proves it.

## 8. The checker

### 8.1 The build of the Lean modules

`silicon certify` builds the Lean modules of the `lean` entries of the map and the actual module. It uses the `lean` executable of the pinned toolchain of `silicon-check`. The search path is the same as for the checker (section 8.2). The build order is the import order, from the import headers of the files. Two modules without an order between them come in the byte order of their names.

A module that imports a module of `SiliconActual` other than the actual module of this run is not built. A module that imports such a module, directly or through another module, is not built either. A package can thus hold the proofs of more than one top. A module that does not build is `C003`, at the first such module in the build order. The message gives the first error of `lean`.

Lake is not part of the build. A module can import the Lean core, `Std`, the library `Silicon`, the modules of the map, and the actual module. Another import does not build.

The checker trusts no part of the build. Only the checks of `silicon-check certify` decide a certificate.

### 8.2 The environment of the checker

`silicon-check certify` loads the modules in this order of the search path. First come the Lean core and `Std` of the pinned toolchain, and the library `Silicon` of the install of `silicon-check`. Then comes the directory `OUT.lean/`. A file of `OUT.lean/` that has a module name of the first part is `C003`. These names are `Init`, `Lean`, `Std`, `Lake`, `Silicon`, `SiliconCertificate`, and each name under them. Thus no file of the build can replace a module of the toolchain or of the library.

The checker runs no `initialize` code and no other code of a user module. It loads the environment of the import closure of the actual module, the contract module, and the proof module.

The checker then replays each declaration of each module of `OUT.lean/` in the kernel, in import order, as `lean4checker` does. A replay adds the declaration to a new environment of the toolchain and the library, so the kernel checks its type and its value again. A declaration that the kernel rejects is `C003`. A user module can thus not skip the kernel, for example with `debug.skipKernelTC` or with an unsafe `addDecl`. The replay also gives the axioms of section 8.5.

After the replay, the checker compares three values of the actual module with the `Expr` values that it makes itself. These are `schema`, `design`, and `machine`. A difference is `C004`.

The `.lean` files of the map have the digests of the map, and pass 0 checks them (`S023`). The link from such a file to its declarations in the `.olean` file is the trusted Lean frontend that the build runs. The replay checks each declaration, but not that a declaration comes from its source file.

### 8.3 The checks of the applications

The checker then checks the contract application (section 6.3) and the proof application (section 6.4), in this order, in the replayed environment.

### 8.4 The import rule

The module that declares the contract constant `N.C` is the contract module. The import closure of the contract module includes the contract module. The closure must not hold the actual module or the module that declares the proof constant. It must not hold a module of `Silicon.Core`, `Silicon.Source`, or `Silicon.Contract.Actual` either. Else the run is `C007`.

A module that imports the actual module or the proof module is in the closure of that module. Thus the rule also rejects an intermediate module, as v0.1 section 7 requires: `Spec -> Library -> Actual` fails. A proof module can import the contract module and the actual module: `Proof -> Spec/Actual/Contract/Std` is valid.

The rule checks imports only. A contract author can still copy the behavior of the design into the contract by hand. The independence of a contract from the design is thus also a matter of the review of the contract package.

### 8.5 The axiom audit

The checker collects the axioms of the closure of the definitions `SiliconCertificate.spec` and `SiliconCertificate.cert` in the replayed environment, as `#print axioms` does. The closure holds the contract, the proof, the actual machine, and `checked`. Each axiom must be in the evidence policy of section 10. Else the run is `C008`. The message names the first such axiom in the byte order of the full names.

The audit rejects `sorryAx`, so a proof with `sorry` fails. It rejects `Lean.ofReduceBool` and `Lean.trustCompiler`, so a proof with `native_decide` fails. It rejects each axiom of a user module. `implemented_by` and `extern` attributes change only the compiled code, not the kernel terms. They are outside the audit, because the claim is a kernel claim.

### 8.6 Codes

The codes of the checker form the family `C`. Each one has the exit code 1, as a source error has. A usage error has the exit code 2, and a defect of the checker has the exit code 3.

| Code   | Step | Rule                                                                                                                        |
| ------ | ---- | --------------------------------------------------------------------------------------------------------------------------- |
| `C001` | 2    | The top module has an attachment.                                                                                           |
| `C002` | 2    | The design of the top reaches no extern.                                                                                    |
| `C003` | 4    | Each Lean module of the build builds, has no reserved name, and passes the replay in the kernel.                            |
| `C004` | 3, 4 | The actual module of the build is the actual module of the reference elaborator, by its SHA-256 and by its values.          |
| `C005` | 5    | The kernel accepts the contract application at the type `Spec` of the schema of the run.                                    |
| `C006` | 5    | The kernel accepts the proof application at the type `Cycle` of the contract application and the actual machine.            |
| `C007` | 6    | The import closure of the contract module holds no actual module, no proof module, and no module of the core or the source. |
| `C008` | 6    | The closure of the two applications uses only the axioms of the evidence policy.                                            |

The steps are those of `silicon-check certify` in section 3. `silicon certify` reports the build failures of `C003` in its own step 4, before the checker runs. The first failure wins, in the order of the steps. Phase 4 of the front-end spec, section 14.6, brings the family into Lean and Rust, and the rule `arch-codes` then compares it.

The first line of an error has the form `error[C005]: 3:5: <message>`. The position is in the root file, so it has no file, as an error of the root has (front-end spec, section 6.2). These are the positions:

- `C001`: the `module` keyword of the top module.
- `C005` and `C007`: the first token of the contract path.
- `C006` and `C008`: the first token of the proof path.
- `C002`, `C003`, and `C004`: the `conforms` keyword of the top module. A top without an attachment, at `schema --lean`, has `C002` at its `module` keyword.

The message ends with its fix. The lines after the first line give the detail, for example the first error of `lean` for `C003`. The tests compare the code, the line, the column, and the message of the first line. They do not compare the detail lines.

<!-- vale off -->

| Code   | Case                 | Message                                                                                                                        |
| ------ | -------------------- | ------------------------------------------------------------------------------------------------------------------------------ |
| `C001` | No attachment        | the module `{m}` has no contract; add a `conforms` attachment to `{m}`, or certify another module                              |
| `C002` | Extern in the design | the design of `{m}` reaches the extern `{x}`, which has no model; certify a module without an extern                           |
| `C003` | Lean build           | the Lean module `{u}` does not build, has a reserved name, or fails the kernel replay; fix the first Lean error below          |
| `C004` | Actual module        | the actual module `{u}` is not the module of the validated design; run `silicon certify` again                                 |
| `C005` | Contract application | the contract `{c}` is not a `Spec` of the schema of `{m}`; fix the contract or its arguments, see the Lean error below         |
| `C006` | Proof application    | the proof `{c}` does not have the type `Cycle` of the contract and the actual machine; fix the proof, see the Lean error below |
| `C007` | Import rule          | the contract module `{u}` imports `{v}`, which is the actual module, a proof, or the core; remove this import                  |
| `C008` | Axiom audit          | the proof `{c}` uses the axiom `{x}`, which the base policy does not allow; remove the axiom, `sorry`, or `native_decide`      |

<!-- vale on -->

In these texts, `{m}` is the top module, and `{x}` is the name of an extern or of an axiom. `{u}` and `{v}` are Lean module names, and `{c}` is a Lean constant name.

## 9. The certificate

The certificate `OUT.cert` is one S-expression. It records the identity of each input of the claim, as v0.1 section 7 and section 8 of [the ecosystem design](2026-10-05-ecosystem.md) require:

```text
(certificate 1
  (top "Counter$4")
  (profile cycle)
  (policy base)
  (contract (package "demo" "1.0.0" "path+demo" <64 hex>) "Demo.CounterStatus" ((int 4)))
  (proof (package "demo" "1.0.0" "path+demo" <64 hex>) "Demo.CounterStatusProof" ((int 4)))
  (machine "SiliconActual.«Counter$4».machine")
  (axioms "Quot.sound" "propext")
  (toolchain "<the version text of the pinned Lean>")
  (digest checker <64 hex>)
  (digest map <64 hex>)
  (digest sil <64 hex>)
  (digest schema <64 hex>)
  (digest actual <64 hex>)
  (digest file root <64 hex>)
  (digest file "demo/lib.si" <64 hex>)
  (digest lean "Demo.Counter" <64 hex>))
```

These rules apply:

- `1` is the version of the format. `profile` is `cycle`, the only profile of slice 6a (F61). `policy` is `base`, the only policy (section 10).
- `contract` and `proof` are the two parts of the line of the command `contract` (front-end spec, section 8). With `machine`, they name the claim: the definition `SiliconCertificate.cert` of section 6.4. `axioms` lists the axioms of the audit, in the byte order of their names.
- `checker` is the SHA-256 of the executable `silicon-check`. `toolchain` is the version text of the pinned Lean.
- `sil`, `schema`, and `actual` are the SHA-256 of the canonical `.sil` text, the schema text, and the text of the actual module. The checker makes each of these texts itself. `map` is the SHA-256 of the bytes of the dependency map.
- A `file` line gives the SHA-256 of a source file. The root file has the token `root`, and a dependency has its path from the map. A `lean` line gives the SHA-256 of a Lean source file of the map. Pass 0 compares each of these digests with the map.
- The lines of each kind sort by their name. The layout is that of the example: one field on each line, with an indent of 2 spaces, and one LF at the end. The certificate has no time and no host path, so two runs on equal inputs give equal bytes.

The certificate records no digest of an `.olean` file, because the replay checks each declaration of such a file (section 8.2). A certificate is the result of one run. No run accepts an earlier certificate in the place of a check (F62). A failed run writes no certificate, and it deletes an earlier `OUT.cert`.

The Rust `silicon` has no digest in the certificate. The checker makes each artifact again that the claim depends on, and it replays each user declaration.

## 10. The evidence policy

Slice 6a has one evidence policy, the base policy of v0.1 section 7. It allows the axioms `propext`, `Quot.sound`, and `Classical.choice` of Lean. Each other axiom is `C008`. A certificate thus never hides an axiom of a user or a native decision.

v0.1 allows another policy as a separately named evidence mode, with its extra trust listed. Slice 6a has no such mode. A later issue can add one with a new name in the field `policy`.

## 11. Domains (outline, see phase 0b)

This section is an outline. Phase 0b of #520 writes slice 6b, after the core spec of the multi-clock semantics. Slice 6a fixes only these parts, so that the formats of this spec do not change in slice 6b:

- `domains` of the schema lists each domain of the top, in the order of its clause.
- `events` lists the domains whose edge the input selects. The input gets one `Bool` for each such domain, after the resets. A step without an edge of a domain holds the state of that domain. Slice 6b decides which domains go in the list.
- Each port has its own `place`: `(in "d")` for its domain, or `(comb)` for a combinational root input.
- `input` has one `reset` for each domain, in the order of `domains`.
- `Schema.Reset` becomes the complete reset event of v0.1 section 7: each state-owning domain has an edge, with its reset asserted.

Each other rule of slice 6b is "6b, after the core IR work". These are the domain values (F65), the code `S024`, the domain maps, and the tag inference. They also include `reset(d)` and the qualified crossing of an extern.

## 12. Departures from v0.1

Section 1 of the front-end spec lists each feature of v0.1 that stays out of the v0.1 front end. These departures change the contracts of v0.1 section 7 and section 8:

- **Designated start.** A certificate gives the after-reset guarantee only, and obligation 1 leaves (F57). v0.1 starts the native registers at their reset values. The front end keeps a free initial state instead.
- **Reset predicate.** In v0.1, the specification has its own `reset(input)`. Here the schema fixes the reset predicate (section 4.2), so a contract cannot choose a false or partial one. A contract with another reset idea cannot attach.
- **Composition.** A certificate covers one top with its children unfolded (F59). No child exports its guarantees, and no seal exists. v0.1 section 7 allows the unfolded proof. The exported guarantees are a follow-up.
- **Externs.** An `extern module` takes no attachment (`S004`), and a design with an extern gets no certificate (`C002`). No foreign digital model exists (F60). Q13 of #520 planned a new `S` text in phase 3 for a design with an extern. Such a design is valid source, so the rejection is the checker code `C002` instead.
- **Event refinement.** The event profile of v0.1 section 8 is not part of the v0.1 front end (F61). Its library document is not in the repository.
- **Cache acceptance.** No run accepts an earlier certificate (F62).
- **Evidence modes.** The base policy is the only policy (section 10).
- **Lean module map.** The dependency map gives the Lean modules of a package and their digests (F53). Lattice and Lake metadata do not, because no Lattice exists yet.
- **One Lean namespace for each package.** Two `lean` entries cannot share a namespace (`S023`). Thus at most one version of a package can have Lean modules in one map.
- **No Lean modules in the root.** The root has no entry in the map, so it has no `lean` entry. A contract and a proof of a design of the root live in a dependency package.
