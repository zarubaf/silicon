# Contracts

- Status: accepted
- Date: 2026-12-19

## 1. Purpose and scope

This spec defines the contracts of slice 6a of the front end. It gives the binding schema, the actual machine, the obligations, the checker, the certificate, and the evidence policy. [The front-end spec](2026-10-09-frontend.md) gives the syntax, the resolution, the arguments, the `S` codes, and the phases (section 5.6). [Its history](2026-12-23-frontend-history.md) gives the slice and the phases (sections H12.7 and H14.6). Its decision rows F50 to F67 hold the decisions. Issue #520 holds the plan, and [ADR 0037](../adr/0037-contracts-bind-a-generated-actual-module.md) and [ADR 0038](../adr/0038-slice-6-splits-into-contracts-and-domains.md) give the reasons.

Slice 6 has two milestones (F50). Slice 6a has the contracts, and slice 6b has more than one domain. This spec covers slice 6a. Section 11 gives the parts of slice 6b that this spec owns. These are the events of the schema and the actual machine of a top with more domains. The front-end spec gives the other rules of slice 6b, and [ADR 0040](../adr/0040-domains-are-values-and-cross-only-at-an-extern.md) gives the reasons.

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

`silicon certify counter.si --top Counter(4) --deps deps.map OUT` elaborates and validates `Counter(4)`. Then `silicon-check certify` makes its actual machine, builds the Lean modules, and checks the proof. On success, it writes the certificate `OUT.cert`.

## 2. The claim of a certificate

A certificate states this claim. The actual machine of the top instantiation refines the contract application after reset, on each input that the contract allows (section 7). The Lean kernel checks the proof of the claim, under the evidence policy of section 10.

The actual machine is the core `step` of the elaborated design (front-end spec, section 9.6). Thus the claim is about the meaning of the source design, as section 3 of the front-end spec defines it. The claim covers the whole design of the top, with each child unfolded (F59).

The claim is only as strong as the contract. A contract whose `allowed` is `false` on each input gives an empty claim: `Cycle.trace` then says nothing about the outputs. The review of the contract package must catch such a contract. Issue #545 adds a review aid against a vacuous contract.

A certificate does not prove these properties, as v0.1 section 7 says:

- That the Rust front end agrees with the reference elaborator. `silicon-check validate` checks this on each run. No proof covers it.
- That the Verilog of `backend-circt` has the meaning of the core IR. LEC checks this outside the certificate.
- Synthesis, the physical reset, CDC safety, timing, and liveness.

The certificate trusts these parts:

- The Lean kernel, and the compiled `silicon-check` with the toolchain files and the library `Silicon` of its own install. The toolchain files are the `.olean` files of the modules `Init`, `Std`, `Lean`, and `Lake` and of their imports, which the checker loads.
- The reference elaborator, the generator of the actual module (section 5), and the library `Silicon.Contract` (section 6).
- The loader of `.olean` files of the pinned Lean, on the files that the checker builds itself.
- The Lean frontend of the pinned Lean. It turns each Lean source file of the map into its declarations, in the build of the checker (section 8.1).

The user metaprograms of the map run in that build: macros, elaborators, tactics, and `initialize` code at build time. The build runs without a sandbox. A user metaprogram runs with the rights of the user who runs `certify`. It can read and write each file that this user can write.

Thus a certificate is sound only if no metaprogram of the Lean modules of the map is hostile. This is a stated limit of slice 6a. These are the known ways in which a hostile metaprogram can make a false certificate:

- It rewrites an `.olean` file of the toolchain or of the library `Silicon` during the build. The checker loads these files without a replay, and it records only the version of the toolchain. Issue #544 adds a digest check or a replay of these files.
- It writes the memory of the parent process `silicon-check`, for example through `ptrace` or `/proc/<pid>/mem`. Issue #543 adds a sandbox of the build.
- It rewrites a Lean source file of the map after its check in pass 0 and before its build. Issue #543 covers this case too.

A user thus certifies only Lean packages that the user trusts to run. A metaprogram that is not hostile can still make other declarations than the source text shows. The kernel replay checks each such declaration, and the audit checks each axiom (section 8).

The certificate does not trust the Rust front end. `silicon certify` only elaborates, validates, and then calls `silicon-check certify`. [The trust document](../trust.md) gives the status of each part.

## 3. The steps of `certify`

`silicon certify F.si --top T --deps MAP OUT` runs these steps. The first failure stops the run:

1. It elaborates the design and validates it, as `silicon build` does. It writes `OUT.sil` and `OUT.names`. A source error gives its `S` code.
2. It runs `silicon-check certify` with the same arguments, and it prints its output.

`silicon-check certify F.si --top T --deps MAP OUT` runs these steps:

1. It elaborates the design with the reference elaborator. Pass 0 checks the digest of each Lean source file of the map (`S023`). A source error gives its `S` code.
2. It finds the attachment of the top (`C001`). It makes the schema and the text of the actual module (`C002`).
3. It builds the Lean modules in its private directory `OUT.lean/` (section 8.1, `C003`).
4. It replays each built module in the kernel, in the environment of its own imports (section 8.2, `C003`). It compares the values of the actual module with its own values (`C004`).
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

The schema has this grammar. The tokens are those of the dependency map (front-end spec, section 11.6). `INT` is `0` or a decimal number without a leading zero, as an index of the map is:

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
- `domains` lists the domains of the top in the order of its `domains` clause. In slice 6a, it has one name, or none for a combinational top. From slice 6b on, it can have more names (section 11).
- `events` lists the domains whose edge the input selects. A domain that the list does not name has an edge at each step. In slice 6a, the list is always empty, because a top has at most one domain. Slice 6b gives it entries (section 11).
- The field `ev=(...)` of a core vector line has the opposite default. When the field is present, a clock that it does not name has no edge. Section 6.4.3 of the core IR spec gives this rule. Slice 6b maps the `events` list onto this field.
- `timing` records that each output is the value before the edge (v0.1 section 7).
- `input` lists one `reset` for each domain, in the order of `domains`. Then it lists the input ports. `output` lists the output ports. The ports come in the order of the port layout.
- A port has its public name in the form of a source vector, for example `enable` or `req[3]` (front-end spec, section 11.2).
- `place` is the domain of the port, or `(comb)` for a port of a combinational top.
- An empty port stays in the binding schema with its type, for example `(tuple)` for `()` or `(array bool 0)`. The port schema of the source vectors skips an empty port (front-end spec, sections 7.5 and 11.2). The binding schema keeps it, as v0.1 section 7 requires.
- A record lists each field of its type in field order, also a field without a leaf. An enum gives `P` as 0 for an empty payload.
- A `STRING` is the text in double quotes. The names of the schema hold no `"`, no `\`, and no control character, so a string needs no escape.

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

The library defines the Lean schema with these types. Each product has the form of a tuple in the table above: one flat product that ends in `Unit`. For example, `Schema.Input` of the counter is `Bool × (Bool × Unit)`, the reset and then `enable`:

```lean
inductive Ty where
  | bool
  | uint (width : Nat)
  | sint (width : Nat)
  | array (elem : Ty) (length : Nat)
  | tuple (elems : List Ty)
  | enum (tag payload : Nat)

inductive Place where
  | domain (index : Nat)
  | comb

structure Port where
  ty    : Ty
  place : Place

structure Schema where
  domains : Nat
  events  : Nat
  inputs  : List Port
  outputs : List Port
```

`Schema.Reset σ i` is the reset predicate: each reset and each event of the input `i` is `true`. A schema without a domain has no reset, so its reset predicate is `True`. The contract cannot choose another reset predicate. Thus no contract can claim reset conformance with a false or partial reset predicate (v0.1 section 7).

## 5. The actual module

For each run of `certify`, the checker writes one Lean module: the actual module. Both front ends print its text with `schema --lean`. It holds the actual machine of the top. Its module name and its namespace are `SiliconActual.«T»`, where `T` is the emitted name of the top, for example `SiliconActual.«Counter$4»`. Its file is `OUT.lean/SiliconActual/T.lean`.

The actual module imports only `Silicon.Contract.Actual.Proof.Kernel`, which imports `Silicon.Contract.Actual`. It defines these constants:

| Constant    | Value                                                                                                                  |
| ----------- | ---------------------------------------------------------------------------------------------------------------------- |
| `schema`    | The Lean schema of section 4.2, as a literal of type `Silicon.Contract.Schema`                                         |
| `design`    | The canonical core design of the top, as a literal of type `Silicon.Core.Design`                                       |
| `checked`   | A proof of `accepts`: `design` has no extern, `schema` fits it, and `Silicon.Core.check` accepts it, by `checkK_sound` |
| `machine`   | The actual machine: `Silicon.Contract.Actual.machine` of `design`, `schema`, and `checked`                             |
| `reg.«x»`   | The projection of the register `x` of the top from the state of `machine`                                              |
| `mem.«x»`   | The projection of the memory `x` of the top, a function from `Fin D` to `BitVec w`                                     |
| `reg.«M.x»` | The projection of the register `x` of the module `M`, with the path of an instance of `M` as its argument              |
| `mem.«M.x»` | The projection of the memory `x` of the module `M`, with the path of an instance of `M` as its argument                |

These rules apply:

- `design` is the design that `validate` compares: the output of `canonicalize`, with each position erased (`Design.erasePos`). The text of the core IR holds no position, so the two front ends agree on it. Thus the actual machine is the validated design, and no second model of the design exists (front-end spec, section 9.6).
- `checked` is a proof of `Silicon.Contract.Actual.accepts design schema = true`. `accepts` is `true` when three conditions hold. The design has no extern, the schema fits the design, and `Silicon.Core.check` gives `.ok`. The extern check repeats `C002` in the kernel, because the library gives an extern the output 0. The schema fits when it has the events of section 11. Also, its leaves and the data ports of the top module must agree in count and in width, in order. The top module must also have exactly one clock input for each domain of the schema. `Silicon.Contract.Actual.fits` checks this. A schema with two or more domains fits with one event for each domain, and another schema with no event (section 11). `fits` compares the count and the widths only. Thus it does not see two leaves of equal width in swapped order, for example a reset and a `Bool` input. The theorem `schema_leaves` relates the Lean schema to the port layout of the source vectors, port by port. No theorem relates the order of that layout to the order of the data ports of the core top module. Both orders come from one function, `Layout.arrange`, which the lowering and the source vectors call. The proof of this link is open (#618). The leaves of the inputs are one `Bool` for each reset, then the leaves of the input ports. A clock and an event have no data port. The proof is `Silicon.Contract.Actual.checkK_sound (by decide +kernel)`. `checkK` is a `Bool` check that the kernel reduces. It runs `noExtern`, `fits`, and one check for each rule of `WellFormed` of the core IR. The checks of the slow passes look up names with `Nat` keys in search trees (#585). `checkK_sound` proves that `checkK design schema = true` gives `accepts design schema = true`. Thus the kernel reduces `checkK` on the literal, and it never reduces `Silicon.Core.check` or the elaboration. The proof is never `native_decide`. The axiom audit of section 8.5 rejects `native_decide` in each case.
- An earlier form of `checked` was `by decide +kernel` on `accepts`. The kernel then reduced `Silicon.Core.check`. On the 133 KB module of `names_keywords`, it did not finish in 172 s and 43 GB. `checkK` is sound for `accepts`, but no theorem states that it is complete. Thus `just actual` builds the actual module of each corpus design, and a design that `checkK` rejects fails there. On the module of `names_keywords`, the kernel check of `checkK` takes about 29 s and 7 GB. The time on a module of 1 MB is not measured (section 12).
- `machine` has the type `Silicon.Contract.Machine schema`. Its state is the core state of the top module, with the state of each child (core IR spec, section 5.1). Its step is the core `step` of the top with the event of section 11. A schema without an event gives the full event: each clock has an edge, as `run` does. Its input maps each reset to `d$0rst`, and each leaf of an input port to its core port, in the port layout. A `Bool` leaf maps to `1#1` for `true`. Its output maps back in the same way. An enum with an empty payload has no payload leaf (front-end spec, section 7.5), so its `BitVec 0` maps to no port. The machine passes a `Bool` of the input for each event to the core `step` (section 11).
- The machine is total on each design and each schema. A core port without a schema leaf gets the value 0, and so does a schema leaf without a core port. A design that `check` rejects, or that has no top module, gives a machine with one state and the output 0. `checked` excludes these cases for a certificate. Under `fits`, each leaf has exactly one core port of its width. Thus no value falls back to 0, and no value loses bits. The total machine is only the definition under this fact.
- A projection reads one register or one memory of one instance. The library function `Silicon.Contract.Actual.reg` takes four arguments: the core name `M` of a module, an instance path `p`, a register name `x`, and a width `w`. The path `p` holds the names of the instances from the top down, and the empty path is the top. The function walks the state of `machine` along `p`. Then it checks that the instance at the end of the path is an instance of `M`. Last, it reads the register `x` of the width `w` there. `Silicon.Contract.Actual.mem` does the same for a memory of the width `w` and the depth `d`. A path that finds no instance gives 0. So does an instance of another module, and a module without a register or memory of that name and width.
- The text has one projection for each `reg` and `mem` statement of each module of `design` (section 5.1). The projection of a module other than the top takes the path as its argument, so one projection serves each instance of its module. A proof gives the path, for example `reg.«Counter$4.count» ["u"]`. Thus the size of the text follows the size of `design`, not the number of instance paths (#624). A memory response register is a register, so it gets a `reg` projection. The paths are the state ownership of v0.1 section 7.
- A projection has the type `machine.State → BitVec w`, also for a register of a child. The state of a child has a type that comes from `top design`, and thus from `Silicon.Core.check`. A typed projection from the state of a parent to the state of a child would make Lean reduce `Silicon.Core.check` on the literal. This is the cost that `checkK` avoids. Thus a path is a list of strings, and the module check of the library replaces the type check.
- No check of `certify` reads a projection (section 8.2). A projection that gives 0 cannot make a false certificate: `Cycle` binds only the outputs of the machine, and the relation `R` is free.
- An extern has no model in the core semantics (core IR spec, section 5.4). Thus a design that reaches an extern has no actual machine, and it is `C002` (F60). The library still gives each extern a model with one state and the output 0, so that `machine` is total. That model never runs in a certificate.

### 5.1 The text

The Lean module `Source.Actual` defines the bytes of the text, as `Print.lean` defines the bytes of the AST dump. The source suites compare the text of both front ends byte for byte. Each byte of the text follows from these rules. The text of the counter is this:

```lean
import Silicon.Contract.Actual.Proof.Kernel

namespace SiliconActual.«Counter$4»

def schema : Silicon.Contract.Schema :=
  ⟨1, 0, [
    ⟨.bool, (.domain 0)⟩], [
    ⟨.bool, (.domain 0)⟩,
    ⟨(.uint 4), (.domain 0)⟩]⟩

def design : Silicon.Core.Design :=
  ⟨"Counter$4", [
    .module ⟨default, "Counter$4", [
      ⟨default, .input, "clock$0clk", .clock⟩,
      ⟨default, .input, "clock$0rst", (.bits 1)⟩,
      ⟨default, .input, "enable", (.bits 1)⟩,
      ⟨default, .output, "full", (.bits 1)⟩,
      ⟨default, .output, "value", (.bits 4)⟩], [
      .reg default "count" 4 "clock$0clk" (some ⟨.sync, (.ref default "clock$0rst"), (.const default 4 0)⟩),
      .next default "count" (.mux default (.ref default "enable") (.bin default .add (.ref default "count") (.const default 4 1)) (.ref default "count")),
      .assign default "full" (.icmp default .eq (.ref default "count") (.const default 4 15)),
      .assign default "value" (.ref default "count")]⟩], default⟩

theorem checked : Silicon.Contract.Actual.accepts design schema = true :=
  Silicon.Contract.Actual.checkK_sound (by decide +kernel)

noncomputable def machine : Silicon.Contract.Machine schema :=
  Silicon.Contract.Actual.machine design schema checked

noncomputable def reg.«count» : machine.State → BitVec 4 :=
  Silicon.Contract.Actual.reg design schema checked "Counter$4" [] "count" 4

end SiliconActual.«Counter$4»
```

The text has these parts, in this order. One empty line separates two parts, and the text ends with one LF:

1. The line `import Silicon.Contract.Actual.Proof.Kernel`.
2. The line `namespace SiliconActual.«T»`.
3. `schema`: the line `def schema : Silicon.Contract.Schema :=`, then the line of 2 spaces and `⟨D, E, I, O⟩`. `D` is the number of domains, and `E` is the number of events. `I` and `O` are the lists of the input ports and the output ports at the indent 4.
4. `design`: the line `def design : Silicon.Core.Design :=`, then the line of 2 spaces and `⟨"T", M, default⟩`. `M` is the list of the modules at the indent 4. Each module has the form `.module ⟨default, "N", P, S⟩`, with the list `P` of its ports and the list `S` of its statements at the indent 6.
5. `checked`: the line `theorem checked : Silicon.Contract.Actual.accepts design schema = true :=`, then the line `  Silicon.Contract.Actual.checkK_sound (by decide +kernel)`.
6. `machine`: the line `noncomputable def machine : Silicon.Contract.Machine schema :=`, then the line `  Silicon.Contract.Actual.machine design schema checked`.
7. One part for each projection, in the order below.
8. The line `end SiliconActual.«T»`.

A list at the indent `k` is `[]` when it is empty. Else it is `[`, then each element on its own line with `k` spaces before it, and a `,` after each element but the last. The `]` follows the last element directly, on its line. The text after the list continues on that line. A list of the connections of an instance and a list of a path stay on one line: `[a, b]`, with `, ` between two elements.

The modules come in the order of the canonical design: by the bytes of their names. The canonical design has no extern, because a design with an extern is `C002`. The ports and the statements of a module come in canonical order. Each position is `default`, the erased position. A string is the core name in double quotes, and a core name needs no escape. A number is decimal. These are the forms of the elements:

| Core form                           | Lean form                                                          |
| ----------------------------------- | ------------------------------------------------------------------ |
| A port of the direction `dir`       | `⟨default, .dir, "n", T⟩`, with `.input` or `.output`              |
| The port type `clock`, `(bits w)`   | `.clock`, `(.bits w)`                                              |
| `(let n w e)`                       | `.let_ default "n" w E`                                            |
| `(reg n w c)`, without a reset      | `.reg default "n" w "c" none`                                      |
| `(reg n w c (reset sync s v))`      | `.reg default "n" w "c" (some ⟨.sync, S, V⟩)`                      |
| `(next n e)`                        | `.next default "n" E`                                              |
| `(mem n w d c)`                     | `.mem default "n" w d "c"`                                         |
| `(write m k a d e)`                 | `.write default "m" k A D E`                                       |
| `(inst u M (a e) ...)`              | `.inst default "u" "M" [("a", E), ...]`, or `[]` with no input     |
| `(assign n e)`                      | `.assign default "n" E`                                            |
| The expression `n`                  | `(.ref default "n")`                                               |
| The expression `u.q`                | `(.port default "u" "q")`                                          |
| `(const w v)`                       | `(.const default w v)`                                             |
| `(not a)`                           | `(.un default .not A)`                                             |
| A binary operation `(op a b)`       | `(.bin default .op A B)`, with the operation name of the core text |
| A comparison `(icmp p a b)`         | `(.icmp default .p A B)`, with the predicate name of the core text |
| `(mux c a b)`                       | `(.mux default C A B)`                                             |
| `(extract a lo w)`                  | `(.extract default A lo w)`                                        |
| `(replicate a k)`                   | `(.replicate default A k)`                                         |
| `(read m a)`                        | `(.read default "m" A)`                                            |
| A schema port                       | `⟨T, P⟩`                                                           |
| The schema types `bool`, `(uint w)` | `.bool`, `(.uint w)`                                               |
| `(sint w)`, `(array t n)`           | `(.sint w)`, `(.array T n)`                                        |
| `(tuple t ...)`, `(record ...)`     | `(.tuple [T, ...])`, with the field types for a record             |
| `(enum w p)`                        | `(.enum w p)`                                                      |
| The place `(in "d")`, `(comb)`      | `(.domain i)`, with the index `i` of `d` in `domains`, and `.comb` |

In this table, a capital letter stands for the Lean form of the part with the lowercase letter. A list of a `tuple` stays on one line, as the connections do. The name of an operation or a predicate is its name in the core text, for example `.add`, `.shru`, `.concat`, or `.ult`.

The projections of the top module come first. Then come the projections of each other module of `design`, in the order of the modules in `design`. The projections of one module come in the canonical order of its statements. A `reg` statement gives a `reg` part, and a `mem` statement gives a `mem` part. No other statement gives a part. Thus an `inst` statement gives no part, and the text has one part for each `reg` and `mem` statement of `design`. The work and the size of the text follow the size of `design`.

A part has two lines. In these forms, `T` is the core name of the top module, and `M` is the core name of another module. `x` is the core name of the register or the memory, `w` is the width, and `d` is the depth of the memory:

| Part                    | First line                                                                            | Second line                                                          |
| ----------------------- | ------------------------------------------------------------------------------------- | -------------------------------------------------------------------- |
| A `reg` of the top      | `noncomputable def reg.«x» : machine.State → BitVec w :=`                             | `  Silicon.Contract.Actual.reg design schema checked "T" [] "x" w`   |
| A `mem` of the top      | `noncomputable def mem.«x» : machine.State → Fin d → BitVec w :=`                     | `  Silicon.Contract.Actual.mem design schema checked "T" [] "x" w d` |
| A `reg` of the module M | `noncomputable def reg.«M.x» (p : List String) : machine.State → BitVec w :=`         | `  Silicon.Contract.Actual.reg design schema checked "M" p "x" w`    |
| A `mem` of the module M | `noncomputable def mem.«M.x» (p : List String) : machine.State → Fin d → BitVec w :=` | `  Silicon.Contract.Actual.mem design schema checked "M" p "x" w d`  |

A core name holds no `.`, and no module has an instance of the top. Thus each name with a `.` names a module other than the top, and no two parts have the same name. The name of a part changes only when the emitted name of its module or the core name of its statement changes. Two modules with a register of one name get two parts, for example `reg.«A.count»` and `reg.«B.count»`. Two instances of one module share the part of the module. Each instantiation of a generic module is its own module of `design` with its own emitted name, for example `Counter$4` and `Counter$2`. So each gets its own parts.

For example, `tests/source/elab/schema_projection_paths.si` has the top `Top` with the register `t`. The instance `a` of `Top` is a `Mid`, and the instance `b` of `Mid` is a `Leaf` with the register `r`. The instance `s` of `Top` is a `Pure` without state, and no instance reaches the module `Lonely`, so `Lonely` is not in `design`. `Mid` and `Pure` have no `reg` and no `mem`, so they give no part. The projections are these:

```lean
noncomputable def reg.«t» : machine.State → BitVec 4 :=
  Silicon.Contract.Actual.reg design schema checked "Top" [] "t" 4

noncomputable def reg.«Leaf.r» (p : List String) : machine.State → BitVec 4 :=
  Silicon.Contract.Actual.reg design schema checked "Leaf" p "r" 4
```

A proof names the register `t` with `reg.«t» a` and the register `r` of the instance `a.b` with `reg.«Leaf.r» ["a", "b"] a`, for a state `a` of `machine`. A shared child gets one part too. Take a module `Node(d)` with two instances `x` and `y` of `Node(d - 1)`, and with one register `r` in `Node(0)`. The top `Node(3)` has 8 instances of `Node$0`, for example at the path `["x", "y", "x"]`. Its text has the one part `reg.«Node$0.r»` for all 8.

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

`Spec` is the independent specification of v0.1 section 7: its own state, start, step, observation, and `allowed`. `allowed` is executable, so a simulation can run it. A simulation runs the compiled code, and an `implemented_by` attribute can change that code. The audit of section 8.5 checks only kernel terms, so a simulation of a contract stays outside the certificate. The reset of the specification is the reset predicate of the schema (section 4.2), not a field of `Spec`.

### 6.2 The attachment and its arguments

The attachment `conforms a::C(x...) using b::P(y...)` names a contract and a proof (front-end spec, section 5.6). The front end resolves `a::C` to the Lean name `N.C`. Here `N` is the Lean namespace of the package of `a` (front-end spec, section 11.6). In the same way, `b::P` gives `M.P`. The front end evaluates the arguments as static values, and the command `contract` prints the result.

The checker never elaborates Lean text in the environment of the user. A user module can define notations, macros, and elaborators. Such code could change the meaning of a text, or run in the process of the checker. The checker thus builds each term as a Lean `Expr` from constants and literals, with no elaboration and no unification.

The constant `N.C` must exist in the replayed environment. A module of the `lean` entry of the package of `a` must declare it (section 8.2). Else the run is `C005`. The same rule for `M.P` and the package of `b` gives `C006`. `N.C` has no universe parameter. Each of its first binders, one for each argument, is explicit. An implicit, a strict implicit, or an instance-implicit binder fails. A binder type whose head is `optParam` or `autoParam` fails too, because the checker gives each binder its argument.

The checker takes the binders in order. It reduces the type of `N.C` with the `whnf` of the kernel to show the first binder. For each later binder, it puts the earlier arguments into the rest of the type, and it reduces that rest with `whnf` again. It reduces each binder type with `whnf` too. The head constant of the result selects the first row of this table that matches. The static value must have the kind of that row. Another kind, or a type that no row matches, fails the application:

| Binder type after `whnf`                               | Static value                                     | `Expr`                                                                                                                                                             |
| ------------------------------------------------------ | ------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `Bool`                                                 | `true` or `false`                                | `Bool.true` or `Bool.false`                                                                                                                                        |
| `Nat`                                                  | An `Int` of 0 or more                            | The literal `Expr.lit (.natVal n)`                                                                                                                                 |
| `Int`                                                  | An `Int`                                         | `Int.ofNat (lit n)`, or `Int.negSucc (lit n)` for the value `-(n + 1)`                                                                                             |
| `BitVec e`, where the `whnf` of `e` is a literal `w`   | A `UInt[w]` or an `SInt[w]` value, with this `w` | `BitVec.ofNat (lit w) (lit n)`, with `n` the bits of the value as an unsigned number                                                                               |
| `String`                                               | A `String`                                       | The literal `Expr.lit (.strVal s)`, with the same bytes                                                                                                            |
| `Unit` or `PUnit`                                      | `()`                                             | `PUnit.unit`                                                                                                                                                       |
| `Vector T e`, where the `whnf` of `e` is a literal `n` | An array of `n` elements                         | `Vector.mk (Array.mk l) (Eq.refl n)`. `l` is the `List.cons` chain of the elements at `T`, and the kernel checks the size.                                         |
| `Prod A B`                                             | A tuple of `k ≥ 2` elements                      | `Prod.mk a b`. `a` is the first element at `A`. For `k = 2`, `b` is the second element at `B`. For `k > 2`, `b` is the tuple of the other `k - 1` elements at `B`. |
| Another structure                                      | A record                                         | The constructor of the structure, with the parameters of the type. Its fields take the values of the record in order (below).                                      |

These rules complete the table:

- A value of one kind never fits a row of another kind. Thus a `UInt[w]` value at a `Nat` binder fails, and an `Int` value at a `BitVec` binder fails. A `BitVec` binder needs a value of exactly its width.
- A tuple of one element matches no row.
- A structure is an inductive type with one constructor, no index, and no recursion. The rows above take precedence, so `Prod`, `Vector`, `PUnit`, and `BitVec` never use the structure row. A structure whose type is a `Prop` fails, and so does a structure with a field that is not explicit.
- The fields of a structure take the values of the record by their order, not by their names. The record has one value for each explicit field of the constructor. A field whose type is a `Prop` fails, because the checker gives no proof. A structure with `extends P` has the field `toP`, so that field takes one nested record of the fields of `P`.
- Each element and each field gets its `Expr` by the same table, at its own type.
- The implicit arguments and the universe levels of `Prod.mk`, `Vector.mk`, `Array.mk`, `List.cons`, `List.nil`, and `Eq.refl` come from the binder type, never from unification.
- A width or a length must reduce to a natural number literal. A term that reduces to `Nat.zero` or to `Nat.succ` of a term, and not to a literal, fails.
- The type of a field can depend on earlier fields. The checker puts the earlier field values into it before it reduces it.

A failed application is `C005` for the contract and `C006` for the proof.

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

A proof names the state of the actual machine through the projections of section 5.1. For a state `a`, `reg.«x» a` is the register `x` of the top. `reg.«M.x» p a` is the register `x` of the instance of `M` at the path `p`. Thus a proof about a flat top writes `reg.«count» a`, and a proof about a child gives the path of the child.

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

The library defines the runs of a machine and of a specification, and the condition that a run of the specification allows its inputs:

```lean
def Machine.run (A : Machine σ) : A.State → List σ.Input → List σ.Output
  | _, [] => []
  | a, i :: is => A.output a i :: A.run (A.next a i) is

def Spec.run (S : Spec σ) : S.State → List σ.Input → List σ.Output
  | _, [] => []
  | s, i :: is => S.output s i :: S.run (S.next s i) is

def Spec.allows (S : Spec σ) : S.State → List σ.Input → Prop
  | _, [] => True
  | s, i :: is => S.allowed s i = true ∧ S.allows (S.next s i) is
```

The module `Silicon.Contract.Proof.Trace` proves the theorem `Cycle.trace`. It states the meaning of a certificate:

```lean
theorem Cycle.trace {S : Spec σ} {A : Machine σ} (c : Cycle S A)
    (a : A.State) (r : σ.Input) (hr : σ.Reset r)
    (is : List σ.Input) (h : S.allows S.start is) :
    A.run (A.next a r) is = S.run S.start is
```

Take any actual state `a` and a reset input `r`. After the reset step, the actual outputs equal the specification outputs on each list of inputs that the specification allows. Equality starts at the next observation after the reset, as v0.1 section 7 requires. `silicon-check` does not import the module, so the rule `lean-exe-imports` holds. Phase 5 of the history of the front end, section H14.6, proves it.

## 8. The checker

### 8.1 The build of the Lean modules

`silicon-check certify` builds the Lean modules itself. It removes the content of the directory `OUT.lean/`, or it makes the directory, so the directory is private to the run. It removes the content only of a directory that an earlier run made (section 9). The first write of a run into `OUT.lean/` is the marker file `OUT.lean/silicon-certify.marker`, and the marker shows a later run that the directory is of the checker. Another `OUT.lean` with content is a usage error. So is an `OUT.lean` that is a symbolic link or that is no directory. The command then changes no file. An `OUT.lean` that is an input file or that holds an input file is a usage error too (section 9). The delete of the content removes a symbolic link in the tree as a link, and it never removes the file of the link. An `OUT` that holds `:` is a usage error, because a Lean search path cannot hold it. It writes the text of the actual module to `OUT.lean/SiliconActual/T.lean`. It copies each Lean source file of the map into `OUT.lean/`, at the path of its module name, for example `OUT.lean/Demo/Counter.lean`. The copy holds the bytes that pass 0 read and checked. It builds these copies, so the module name of each built file is the name in the map. `silicon certify` builds nothing.

The source set of the build is exact. It holds each Lean module of the `lean` entries of the map, from its path in the map, and the actual module. Pass 0 has checked the digest of each source file of the map. The build reads no other Lean source file. A file in a directory of the map that the map does not list is not part of the build.

The checker runs the `lean` executable of the pinned toolchain once for each module, with the `.olean` output in `OUT.lean/`. The checker takes the toolchain from its own install, from a location that is fixed when `silicon-check` is built. That location is the sysroot of the `lean` that compiles the checker, and the build writes it into the checker as a constant. No environment variable, no search path, and no file of a package changes it at run time. The checker runs the `lean` of that sysroot by its full path, with `LEAN_SYSROOT` set to the sysroot. If the location has no `lean`, or if its `lean --version` does not name the version of the checker, the run is a usage error. The checker never looks for another `lean`. The library `Silicon` is the `.olean` directory of the build of `silicon-check`. The search path first holds the `.olean` directory of the toolchain and the library `Silicon`. Then it holds `OUT.lean/`. The build order is the import order, from the import headers of the source files. Two modules without an order between them come in the byte order of their names.

A module can import the toolchain, the library `Silicon`, the modules of the source set, and the actual module. These rules apply to the other imports:

- The checker skips a module that imports a module of `SiliconActual` other than the actual module of this run. It also skips a module that imports a skipped module. It neither builds nor loads a skipped module. A package can thus hold the proofs of more than one top.
- Each other import fails the build of the module, for example a module that the map does not list.
- A module that imports a module of the toolchain outside the import closure of `Init`, `Std`, `Lean`, and `Lake` is `C003` "Lean build", after the load. The pinned toolchain has such modules, for example `LakeMain`. Thus each module of the toolchain in a replayed environment has its names in the name checks of section 8.2.
- A source file with the header `module` fails the build of its module. Such a file of the module system of Lean gives more than one `.olean` file, and the checker loads one file for each module.

A module that does not build is `C003` "Lean build", at the first such module in the build order. The message gives the first error of `lean`. Right after each build, the checker records the SHA-256 of the new `.olean` file. To load a file, the checker computes the SHA-256 of the file and compares it with its record. Then it loads the file from its path, because the loader of the pinned Lean reads only a path. Then it computes the SHA-256 again and compares it again. A difference is `C003` "Built file changed". A process that a hostile metaprogram leaves behind can still change the file between the two digests, or after the replay. This case is inside the stated limit of section 2 (#543). The kernel replay stays the main guard of each declaration. An import cycle fails the build. Its `C003` is at the module of the cycle that comes first in the byte order of the names.

### 8.2 The loaded modules and the kernel replay

The loaded set is the built modules: the modules of the source set that are not skipped, and the actual module. The modules of the toolchain and of the library that they import come from the install of `silicon-check`. The checker loads no other file, and it runs no `initialize` code and no other code of a module.

The checker checks the names first, in build order. For each built module, it first checks these rules, in this order:

- A built module whose module name is a module of the toolchain or of the library `Silicon` is `C003` "Reserved Lean name", with the module name as `{c}`. A module of the toolchain is each module with an `.olean` file in the `.olean` directory of the toolchain. This includes the modules outside the import closure of section 8.1, for example `LakeMain`. A module of the library is each module with an `.olean` file in the library.
- The names of the declarations of an `.olean` file must equal the names of its list of declarations, in the same order. Else the run is `C003` "Kernel replay" at the first name that differs.
- The import rule of the toolchain of section 8.1.

Then it checks the name of each declaration, and each extra name of the file, against these rules, in this order:

- A declaration of a built module whose name starts with `Silicon.`, `SiliconCertificate.`, or `SiliconActual.` is `C003` "Reserved Lean name". The declarations of the actual module of the run are the only exception.
- Two built modules that declare one name are `C003` "Name in two modules", at the later module in build order.
- A built module that declares a name of the toolchain or of the library `Silicon` is `C003` "Reserved Lean name". Thus a module with `prelude` cannot declare its own `False` or `Classical.choice`. The audit of section 8.5 can then match axioms by their names. The names of the toolchain are the names of the modules `Init`, `Std`, `Lean`, and `Lake` and of their imports. The names of the library are the names of the module `Silicon` and of its imports.

The checker then replays each built module in build order, as `lean4checker` does. For a module `m`, it makes an environment of exactly the modules that the source header of `m` imports. This includes the modules that they import, with their replayed declarations. An `.olean` header that differs from the source header is `C003` "Kernel replay". It adds each declaration of `m` with the kernel, in the order of their dependencies. Thus a declaration comes after each built declaration that it names. Two declarations without an order between them come in the order of the `.olean` file. That file holds its declarations in the order of a hash map, not in the order of their dependencies. The kernel makes the constructors and the recursors of an inductive type, and the checker compares them with those of the file. Each imported built module passed its own replay before. Thus its declarations enter the environment of `m` without a second check. A declaration that the kernel rejects is `C003` "Kernel replay". So is a declaration whose name the environment holds already, also when the replay adds it without a check. Thus no built declaration can shadow another constant. A declaration that names a constant outside the imports of `m` thus fails too. Thus the import headers of the build are exact, and the import rule of section 8.4 can rely on them. A user module cannot skip the kernel, for example with `debug.skipKernelTC` or with an unsafe `addDecl`.

After the replay, the checker checks the values of the actual module. It adds three theorems with the kernel, each with the proof `Eq.refl`:

- `SiliconCertificate.schema_eq : SiliconActual.«T».schema = s`, where `s` is the `Expr` of the schema that the checker makes.
- `SiliconCertificate.design_eq : SiliconActual.«T».design = d`, where `d` is the `Expr` of the canonical design with each position erased that the checker makes.
- `SiliconCertificate.machine_eq : SiliconActual.«T».machine = Silicon.Contract.Actual.machine SiliconActual.«T».design SiliconActual.«T».schema SiliconActual.«T».checked`.

The kernel accepts each theorem only when the two sides are definitionally equal in the kernel. A rejection is `C004`. No check reads a projection (section 5.1). A projection is a name for a proof, and the claim of section 2 does not depend on it. `schema_eq` and `design_eq` compare each literal with a value of the same trusted generator. Thus `accepts` in `checked` is the check that the design has no extern and that the schema agrees with the design in count and width (section 5). Thus the text of the actual module needs no fixed `Expr` form. Each literal can elaborate to any term that the kernel reduces to the value of the checker. The certificate records the SHA-256 of the text (section 9).

### 8.3 The checks of the applications

The replayed environment is the import closure of the actual module, the contract module, and the proof module. It holds the replayed declarations of each built module. The checker then checks the contract application (section 6.3) and the proof application (section 6.4), in this order, in the replayed environment.

### 8.4 The import rule

The module that declares the contract constant `N.C` is the contract module. The module that declares the proof constant `M.P` is the proof module. The import closure of the contract module includes the contract module. The closure comes from the import headers of the build of the checker, and the replay makes them exact (section 8.2). The closure must not hold the actual module or the module that declares the proof constant. It must not hold a module of `Silicon.Core`, `Silicon.Source`, or `Silicon.Contract.Actual` either. Else the run is `C007`. Its `{v}` is the first such module in the byte order of the names.

A module that imports the actual module or the proof module is in the closure of that module. Thus the rule also rejects an intermediate module, as v0.1 section 7 requires: `Spec -> Library -> Actual` fails. A proof module can import the contract module and the actual module: `Proof -> Spec/Actual/Contract/Std` is valid.

The rule checks imports only. A contract author can still copy the behavior of the design into the contract by hand. The independence of a contract from the design is thus also a matter of the review of the contract package.

### 8.5 The axiom audit

The checker collects the axioms of the closure of the definitions `SiliconCertificate.spec` and `SiliconCertificate.cert` in the replayed environment, as `#print axioms` does. The closure holds the contract, the proof, the actual machine, and `checked`. Each axiom must be in the evidence policy of section 10. Else the run is `C008`. The message names the first such axiom in the byte order of the full names.

The audit rejects `sorryAx`, so a proof with `sorry` fails. It rejects `Lean.ofReduceBool` and `Lean.trustCompiler`, so a proof with `native_decide` fails. The pinned Lean 4.34 gives each use of `native_decide` its own axiom in the module of the use, for example `Demo.four._native.native_decide.ax_1_1`. The audit rejects that axiom as each axiom of a user module. It rejects each axiom of a user module. `implemented_by` and `extern` attributes change only the compiled code, not the kernel terms. They are outside the audit, because the claim is a kernel claim.

### 8.6 Codes

The codes of the checker form the family `C`. Each one has the exit code 1, as a source error has. A usage error has the exit code 2, and a defect of the checker has the exit code 3.

| Code   | Step | Rule                                                                                                                                                         |
| ------ | ---- | ------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `C001` | 2    | The top module has an attachment.                                                                                                                            |
| `C002` | 2    | The design of the top reaches no extern. From phase 12 to phase 15, the top has at most one domain.                                                          |
| `C003` | 3, 4 | Each Lean module of the build builds and keeps its `.olean` file. It declares no reserved name and no name of another module. It passes the kernel replay.   |
| `C004` | 4    | The kernel finds the values of the actual module equal to the values of the checker.                                                                         |
| `C005` | 5    | The contract constant is in the package of its path. The kernel accepts its application at the type `Spec` of the schema of the run.                         |
| `C006` | 5    | The proof constant is in the package of its path. The kernel accepts its application at the type `Cycle` of the contract application and the actual machine. |
| `C007` | 6    | The import closure of the contract module holds no actual module, no proof module, and no module of the core or the source.                                  |
| `C008` | 6    | The closure of the two applications uses only the axioms of the evidence policy.                                                                             |

The steps are those of `silicon-check certify` in section 3. The first failure wins, in the order of the steps, and in a step in the order of this section. Phase 4 of the history of the front end, section H14.6, brings the family into Lean and Rust, and the rule `arch-codes` then compares it.

The first line of an error has the form `error[C005]: 3:5: <message>`. The position is in the root file, so it has no file, as an error of the root has (front-end spec, section 6.2). These are the positions:

- `C001`: the `module` keyword of the top module.
- `C005` and `C007`: the first token of the contract path.
- `C006` and `C008`: the first token of the proof path.
- `C002`, `C003`, and `C004`: the `conforms` keyword of the top module. A top without an attachment has `C002` at its `module` keyword, at `schema --lean`.

`{m}` is the source name of the top module, for example `Counter`. In `C002`, `{x}` is the external name of the extern that comes first in the byte order of the external names of the design. The name map gives the same order (front-end spec, section 7.1).

The message ends with its fix. The lines after the first line give the detail, for example the first error of `lean` for `C003`. The output has no empty last line: the checker prints each detail text up to its last line that is not empty. The `check` files of `C002` compare the code, the line, and the column of both front ends. The tests of `tests/source/certify/` compare the code, the line, and the message of the first line. They pin no column. No test compares the detail lines. A `DETAIL` line of a test names a text that the output must hold.

<!-- vale off -->

| Code   | Case                         | Message                                                                                                                                                                                                                                                    |
| ------ | ---------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `C001` | No attachment                | the module `{m}` has no contract; add a `conforms` attachment to `{m}`, or certify another module                                                                                                                                                          |
| `C002` | Extern in the design         | the design of `{m}` reaches the extern `{x}`, which has no model; certify a module without an extern                                                                                                                                                       |
| `C003` | Lean build                   | the Lean module `{u}` does not build; fix the first Lean error below                                                                                                                                                                                       |
| `C003` | Built file changed           | the built file of the Lean module `{u}` changed after its build; remove the code that writes it                                                                                                                                                            |
| `C003` | Reserved Lean name           | the Lean module `{u}` declares `{c}`, a name of the compiler or of the toolchain; rename the declaration                                                                                                                                                   |
| `C003` | Name in two modules          | the Lean modules `{u}` and `{v}` both declare `{c}`; rename one of the two declarations                                                                                                                                                                    |
| `C003` | Kernel replay                | the kernel replay of the Lean module `{u}` with its own imports fails at `{c}`; fix the declaration, the import, or the header                                                                                                                             |
| `C004` | Actual module                | the actual module `{u}` does not have the values of the validated design; check that no metaprogram writes its file, else report a defect of the compiler                                                                                                  |
| `C005` | Contract outside its package | `{c}` is not a declaration of the Lean modules of the package `{p}`; declare the contract there, or fix the path                                                                                                                                           |
| `C005` | Contract application         | the contract `{c}` is not a `Spec` of the schema of `{m}`; fix the contract or its arguments, see the Lean error below                                                                                                                                     |
| `C006` | Proof outside its package    | `{c}` is not a declaration of the Lean modules of the package `{p}`; declare the proof there, or fix the path                                                                                                                                              |
| `C006` | Proof in a skipped module    | `{c}` is not a declaration of a built Lean module of the package `{p}`; the run skips `{u}`, which holds the name `{n}` and depends on the actual module of another top; write a proof about `{v}`, certify the top of the skipped module, or fix the path |
| `C006` | Proof application            | the proof `{c}` does not have the type `Cycle` of the contract and the actual machine; fix the proof, see the Lean error below                                                                                                                             |
| `C007` | Import rule                  | the contract module `{u}` imports `{v}`, which is the actual module, a proof, or the core; remove this import                                                                                                                                              |
| `C008` | Axiom audit                  | the proof `{c}` uses the axiom `{x}`, which the base policy does not allow; remove the axiom, `sorry`, or `native_decide`                                                                                                                                  |

<!-- vale on -->

In these texts, `{x}` is the name of an extern or of an axiom. `{u}` and `{v}` are Lean module names, `{c}` is a Lean constant name, and `{p}` is a package name of the map. The checker does not build a skipped module (section 8.1), so it does not know the declarations of that module. "Proof in a skipped module" thus states only what the checker reads in the source text. `{n}` is the last part of `{c}`. `{u}` is the first module of the package `{p}` in map order that the run skips and whose text holds `{n}` as a whole word. A word is a longest run of ASCII letters, digits, `_`, and `'`. `{v}` is the actual module of the run. When no skipped module of the package holds `{n}`, the text is "Proof outside its package". In "Kernel replay", `{c}` is the declaration that the kernel rejects. For an `.olean` header that differs from the source header, `{c}` is the first import that differs.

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
  (axioms "Classical.choice" "Quot.sound" "propext")
  (toolchain "4.x.y")
  (digest checker <64 hex>)
  (digest library <64 hex>)
  (digest map <64 hex>)
  (digest sil <64 hex>)
  (digest schema <64 hex>)
  (digest actual <64 hex>)
  (digest file root <64 hex>)
  (digest file "demo/lib.si" <64 hex>)
  (digest lean "Demo.Counter" <64 hex>))
```

These rules apply:

- The fields come in this order: `top`, `profile`, `policy`, `contract`, `proof`, `machine`, `axioms`, `toolchain`. Then the digests come in this order: `checker`, `library`, `map`, `sil`, `schema`, `actual`, each `file`, and each `lean`.
- `1` is the version of the format. `profile` is `cycle`, the only profile of slice 6a (F61). `policy` is `base`, the only policy (section 10).
- `contract` and `proof` are the two parts of the line of the command `contract` (front-end spec, section 8). With `machine`, they name the claim: the definition `SiliconCertificate.cert` of section 6.4. `axioms` lists the axioms of the audit, in the byte order of their names. The proof `checked` uses `Classical.choice`, `Quot.sound`, and `propext`, so each certificate lists these three.
- A Lean name prints in the form of `Name.toString` of the pinned Lean. That form puts `«` and `»` around each part that is not an identifier, for example `«Counter$4»`.
- `toolchain` is the text `Lean.versionString` of the pinned Lean. The certificate records only this version, and no digest of a file of the toolchain (#544). `checker` is the SHA-256 of the executable `silicon-check`.
- `library` is the SHA-256 of a text. The text has one line for each `.olean` file of the library `Silicon` in the module import closure of the replayed environment. A line is the module name, a space, the SHA-256 of the file, and an LF, in the byte order of the module names.
- `sil`, `schema`, and `actual` are the SHA-256 of the canonical `.sil` text, the schema text, and the text of the actual module. The checker makes each of these texts itself. `map` is the SHA-256 of the bytes of the dependency map.
- A `file` line gives the SHA-256 of a source file. The root file has the token `root`, and a dependency has its path from the map. A `lean` line gives the SHA-256 of a Lean source file of the map. The `file` lines cover each file of the workspace, and the `lean` lines cover each Lean module of the map, also a skipped module. Pass 0 compares each of these digests with the map.
- The `file` lines sort by the bytes of the path, with `root` first, and the `lean` lines sort by the bytes of the module name. One field stands on each line, with an indent of 2 spaces. The file ends with one LF. The certificate has no time and no host path, so two runs on equal inputs give equal bytes.

The certificate records no digest of an `.olean` file of a user module. The checker builds each such file itself from a source file with a `lean` line, and it replays each declaration (section 8). A certificate is the result of one run. No run accepts an earlier certificate in the place of a check (F62). A failed run writes no certificate, and it deletes an earlier `OUT.cert`. Both `silicon certify` and `silicon-check certify` delete it first, once their arguments parse, so a source error and a later usage error leave none either. A usage error of the argument parse leaves an earlier `OUT.cert`, because the command does not know `OUT` then. The checker also deletes an earlier `OUT.cert.tmp`, and a `OUT.cert.tmp` that is a symbolic link is a usage error. The checker writes the certificate to `OUT.cert.tmp`, and then it renames that file to `OUT.cert`. `silicon certify` gives a usage error for a source path or an `OUT` that is not UTF-8, so both commands act on the same paths.

A command removes only a file that it can show to be its own. An earlier `OUT.cert` is such a file only if it starts with the header of a certificate. The header is the bytes `(certificate `, then the digits of a format version, and then an LF. Each version counts, so the commands also delete a certificate of another format version. Another file at `OUT.cert` is a usage error with exit code 2. The message names the file, and it says that the command removes no file that it did not write. The user must remove that file or give another `OUT`. `OUT.cert.tmp` has the same rule, and an empty `OUT.cert.tmp` is the rest of a stopped write, so the commands delete it too. Both commands decide this before the first delete and the first write, so such a run changes no file.

The directory `OUT.lean` has the same principle. The checker removes its content only if it can show that the directory is its own. The marker file `OUT.lean/silicon-certify.marker` shows this. The checker writes the bytes `silicon-certify 1` and an LF into it, where `1` is the format version of the directory. A marker is the bytes `silicon-certify `, then the digits of a format version, and then one LF, with no other byte and at most 64 bytes. Each version counts, as for the certificate. Thus a checker of another version does not lock the user out of a directory of the checker. A run clears and uses an `OUT.lean` in these cases only:

- The directory holds no entry. A run that stopped before it wrote the marker leaves such a directory.
- The marker file is a regular file with the bytes of a marker.
- The marker is an empty regular file, and the directory holds no other entry. A run that stopped during the write of the marker leaves such a directory.

Each other `OUT.lean` that exists is a usage error with exit code 2. This holds for a directory with another content and for a file that is no directory. It holds for each symbolic link, also for a link to a directory with a marker. A marker that is a symbolic link or a directory is no marker. The message names the path, and it says that the user must remove it or give another `OUT`. Both commands decide this after the rule of the input files, and before the first delete and the first write. Thus such a run changes no file. `silicon certify` thus decides before it writes `OUT.sil` and `OUT.names`. The checker decides again directly before it clears the directory. If the checker cannot clear the directory, for example for a permission, the run is a usage error. The message names the path that stays. It writes the marker before each other file of the directory, and it removes the other entries without a change of the marker. Thus a run that stops at any point leaves a directory that the next run clears. No file name of a module can be the name of the marker, because a module file ends with an extension of Lean. A directory `OUT.lean` of a checker before the marker has no marker. The next run refuses it, and the user removes that directory one time.

Both commands protect the input files. The input files are the root file, the dependency map, and each source file and Lean file that the map lists. The paths of a run are `OUT.sil`, `OUT.names`, and `OUT.cert`, each with its `.tmp` path, and the directory `OUT.lean`. `silicon-check certify` has no `OUT.sil` and no `OUT.names`. A path of the run must not meet an input file. A path meets a file if it is the file, if it is a directory above the file, or if it lies under the file. A run that breaks this rule is a usage error with exit code 2. The message names the path and the input file. The command decides this before its first write and before its first delete, also before the delete of an earlier `OUT.cert`. Thus the refused run changes no file and makes no directory. The command decides from the resolved paths, as `silicon build` does ([the front-end spec](2026-10-09-frontend.md), section 8.1). It takes the files of the map from the syntax of the map alone, before pass 0 checks the map. Thus a map with a wrong digest, a wrong version, or a wrong alias table still protects its files. A map that does not read or does not parse protects only itself. A part of a path that exists and that the command cannot resolve is a usage error. `silicon certify` also refuses a path that is a hard link to an input file. `silicon-check certify` cannot see a hard link, and its deletes and its renames keep the other name of such a file.

The Rust `silicon` has no digest in the certificate. It only calls the checker, and the checker makes each artifact again that the claim depends on.

## 10. The evidence policy

Slice 6a has one evidence policy, the base policy of v0.1 section 7. It allows the axioms `propext`, `Quot.sound`, and `Classical.choice` of Lean. The proof `checked` of each actual module uses all three (section 5). Each other axiom is `C008`. A certificate thus never hides an axiom of a user or a native decision.

v0.1 allows another policy as a separately named evidence mode, with its extra trust listed. Slice 6a has no such mode. A later issue can add one with a new name in the field `policy`.

## 11. Domains (slice 6b)

Slice 6b brings more than one domain (front-end spec, decision rows F68 to F76). It keeps the formats of this spec. Phase 16 of the history of the front end, section H14.6 (#602), brought the events into Lean and Rust. These rules give the schema and the actual machine of a top with more domains:

- `domains` lists each domain of the top, in the order of its clause.
- `events` is empty for a top with one domain or none. For a top with two or more domains, it lists each domain, in the order of `domains` (F76). Thus each schema of slice 6a stays.
- `input` has one `reset` for each domain, in the order of `domains`, and then the ports.
- Each port has its own `place`: `(in "d")` for its declared domain, or `(comb)` for a port of a combinational top.
- `Schema.Input σ` has one `Bool` for each reset, then one `Bool` for each event, then the input ports (section 4.2).
- A Lean schema has as many events as domains when it has two or more domains, and no event else. `fits` rejects each other number, as F76 gives. Thus the event `j` is the event of the domain `j`.
- The step of the actual machine takes the event of the core IR (core IR spec, section 5.2). The clock `d$0clk` of the domain `j` has an edge when the event `j` of the input is `true`. A schema without an event gives an edge to each clock.
- A Lean schema holds no name, so the machine finds the clock of the domain `j` by its place. It is the clock input at the place `j` among the clock inputs of the top module, in port order. The lowering gives the top one clock for each domain, in clause order (front-end spec, section 7.5). A clock without an event `Bool` has an edge. Thus a schema without an event gives the full event, and the machine has one rule for both cases.
- One step of a `Cycle` is one global step with any subset of the clock edges, the empty event included. A contract models each such step, or it excludes the step with `allowed`.
- Without an edge of its domain, the core step keeps each register and each memory of a clock (core IR spec, section 5.2). The machine adds no rule of its own for such a step.
- The outputs do not read the event, as in the core IR (core IR spec, D14).
- `Schema.Reset σ i` is the complete reset event of v0.1 section 7: each reset and each event of `i` is `true`. It asks for an edge in each domain, also in a domain without state. An input with each bit `true` meets it, so it is never false.
- A design with a crossing input reaches an extern, so it gets no certificate (`C002`, F60).

The example `Two` of the front-end spec, section 5.6, has this schema:

```text
(schema 1
  (top "Two")
  (domains "a" "b")
  (events "a" "b")
  (timing before-edge)
  (input
    (reset "a")
    (reset "b")
    (port "x" (uint 8) (in "a"))
    (port "z" (uint 8) (in "b")))
  (output
    (port "busy" bool (in "b"))
    (port "p" (uint 8) (in "a"))
    (port "q" (uint 8) (in "b"))))
```

The part `schema` of its actual module is this:

```lean
def schema : Silicon.Contract.Schema :=
  ⟨2, 2, [
    ⟨(.uint 8), (.domain 0)⟩,
    ⟨(.uint 8), (.domain 1)⟩], [
    ⟨.bool, (.domain 1)⟩,
    ⟨(.uint 8), (.domain 0)⟩,
    ⟨(.uint 8), (.domain 1)⟩]⟩
```

Its `Schema.Input` is `Bool × (Bool × (Bool × (Bool × (BitVec 8 × (BitVec 8 × Unit)))))`. These are the resets of `a` and `b`, the events of `a` and `b`, and then `x` and `z`. A step with the event of `a` only maps to the core event with an edge of `a$0clk` only. Its reset predicate asks for all four `Bool` values of the resets and the events.

## 12. Departures from v0.1

Section 1 of the front-end spec lists each feature of v0.1 that stays out of the v0.1 front end. These departures change the contracts of v0.1 section 7 and section 8:

- **Designated start.** A certificate gives the after-reset guarantee only, and obligation 1 leaves (F57). v0.1 starts the native registers at their reset values. The front end keeps a free initial state instead.
- **Reset predicate.** In v0.1, the specification has its own `reset(input)`. Here the schema fixes the reset predicate (section 4.2), so a contract cannot choose a false or partial one. A contract with another reset idea cannot attach.
- **Composition.** A certificate covers one top with its children unfolded (F59). No child exports its guarantees, and no seal exists. v0.1 section 7 allows the unfolded proof. The exported guarantees are a follow-up.
- **Externs.** An `extern module` takes no attachment (`S004`), and a design with an extern gets no certificate (`C002`). No foreign digital model exists (F60). Q13 of #520 planned a new `S` text in phase 3 for a design with an extern. Such a design is valid source, so the rejection is the checker code `C002` instead.
- **Event refinement.** The event profile of v0.1 section 8 is not part of the v0.1 front end (F61). Its library document is not in the repository.
- **Size of the kernel check.** The time and the memory of the kernel check of `checked` grow with the size of the design. On the 133 KB module of `names_keywords`, the check takes about 29 s and 7 GB. A module of 1 MB is not measured. The text has one projection for each `reg` and `mem` statement, also in a shared child with state (#624). Thus its size follows the size of the design. `just actual` stops the build of one actual module after 120 s, about 4 times this time. Thus a slow corpus design shows. The pass `e006` is the next pass to convert to a kernel form. It scans the body for each register, and it takes 3.3 s at 133 KB.
- **Complete reset event.** v0.1 section 7 asks for an edge with an asserted reset in each state-owning domain. The schema asks for it in each domain (section 11).
- **Cache acceptance.** No run accepts an earlier certificate (F62).
- **Evidence modes.** The base policy is the only policy (section 10).
- **Lean module map.** The dependency map gives the Lean modules of a package and their digests (F53). Lattice and Lake metadata do not, because no Lattice exists yet.
- **One Lean namespace for each package.** Two `lean` entries cannot share a namespace (`S023`). Thus at most one version of a package can have Lean modules in one map.
- **Nameless Lean schema.** v0.1 asks for a schema with names and domain identities. The Lean schema holds only the shape (section 4.2), and the text schema and the certificate keep the names. Ports sort by their source names, so a rename can change the order of two ports of one type. A contract then binds them in the new order.
- **Digests of compiled dependencies.** v0.1 records the digests of all compiled proof dependencies. The certificate records the digest of the library `Silicon` and of each Lean source file. It records no digest of a user `.olean` file, because the checker builds each one itself (section 9).
- **No Lean modules in the root.** The root has no entry in the map, so it has no `lean` entry. A contract and a proof of a design of the root live in a dependency package.
