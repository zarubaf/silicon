# 37. Contracts bind a generated actual module, and `silicon-check` certifies them

- Status: accepted
- Date: 2026-12-19

## Context

v0.1 section 7 attaches an independent Lean contract and a proof companion to a module with `conforms A(args) using B(args)`. The checker then binds the contract to the actual machine of the module, checks the obligations of a cycle refinement, and writes a certificate. The front-end spec reserved this syntax with `S004`, and its section 12.2 asked for a new spec. [ADR 0006](0006-lattice-resolves-silicon-defines.md) requires that a proof result names its model, its assumptions, its inputs, and its trusted bridges.

Issue #520 asked these questions about the contracts:

- **Q5.** Which document holds the contracts?
- **Q6.** Where do the Lean modules of a package come from?
- **Q7.** How does `conforms demo::CounterStatus(W)` resolve?
- **Q8.** Which static arguments can an attachment have?
- **Q9.** What is the actual machine?
- **Q10.** What is the start state, and does obligation 1 apply?
- **Q11.** Where does the checker live?
- **Q12.** Does a certificate compose the certificates of the children?
- **Q13.** Can a contract cover an extern?
- **Q15.** What does a certificate hold, and can a run accept an earlier one?
- **Q16.** Which codes do the failures give?

The owner delegated the decisions on 2026-12-19, and each question took its recommended option.

## Decision

- A new spec, [the contracts spec](../design/2026-12-19-contracts.md), holds the binding schema, the actual machine, the obligations, the checker, and the certificate. The front-end spec holds the syntax, the resolution, the `S` codes, and the phases.
- The dependency map gets one `lean` entry for each package with Lean modules. The entry gives the Lean namespace of the package, and the name, the path, and the SHA-256 of each module. Pass 0 checks the entries with `S023`.
- The first part of a contract path is an import alias. The second part names a Lean constant in the Lean namespace of that package.
- An argument is a static `Bool`, integer, `String`, `UInt[W]`, or `SInt[W]`, or an array, a tuple, or a record of them. Another value is `S010`.
- For each run of `certify`, the checker writes a generated Lean module, the actual module. Both front ends print its text with `schema --lean`. It holds the canonical core design as a literal, the Lean schema, and the state projections. Its machine is the core `step` of the design. The kernel checks the design with `decide`, never with `native_decide`.
- The Lean schema holds only the shape of the ports: their types, their places, and the numbers of domains and events. It holds no name, so one contract serves two tops with equal ports.
- A certificate gives the after-reset guarantee: the obligations 2 to 5 of v0.1 section 7. Obligation 1 leaves, because the initial state of a design is free. The schema fixes the reset predicate, so a contract cannot choose a false one.
- `silicon certify` only elaborates, validates, and calls `silicon-check certify`. The checker builds the Lean modules of the map and the actual module itself, with the pinned Lean, in a private directory. It loads the toolchain and the library `Silicon` from its own install, and it loads only the files that it built. It runs no code of a user module in its own process.
- The checker replays each built module in the kernel, in an environment of only its own imports, as `lean4checker` does. The kernel compares the values of the actual module with the values of the checker.
- The checker builds the contract application, the proof application, and the expected type as `Expr` values. It never elaborates text in the environment of the user. The kernel adds both applications as definitions. Then the checker checks the import rule and the axioms.
- A certificate covers one top with its children unfolded. Seals and exported child guarantees are a follow-up.
- An `extern module` takes no attachment (`S004`), and a design with an extern gets no certificate.
- A certificate is an S-expression file with the SHA-256 of each input of the claim. No run accepts an earlier certificate. The base policy allows `propext`, `Quot.sound`, and `Classical.choice` only.
- The checker has its own code family, `C001` to `C008`, with exit code 1. An error of the attachment in the source keeps an `S` code: `S003`, `S004`, `S010`, or `S023`.

## Consequences

- No second model of a design exists: the actual machine is the validated design. A proof about it is a proof about the meaning of the source.
- The Rust front end stays outside the trust of a certificate. The link from a Lean source file to its declarations stays with the trusted Lean frontend. User metaprograms run in that build without a sandbox, with the rights of the user. Thus a certificate is sound only if no metaprogram of the Lean modules of the map is hostile. A hostile one can rewrite a toolchain or library file (#544). It can also write the memory of the checker, or change a source file after pass 0 (#543). Issue #545 adds a review aid against a vacuous contract.
- A proof is about one instantiation, because it imports the actual module of its top. A package can still prove general lemmas for each width.
- The kernel time of `decide` on a large design can be high. The corpus uses small designs. A reflective checker with a proof is the fallback.
- `silicon-check` loads the user modules at run time. It imports no proof module, so the rule `lean-exe-imports` holds.
- The dependency map gets a new kind of entry. This ADR thus partly supersedes [ADR 0034](0034-packages-reach-the-compiler-as-a-dependency-map.md), which listed the entries of the map.
- The front-end spec records these points in decision rows F52 to F60, F62, and F63.
