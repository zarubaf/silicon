# 35. The grammar of emitted module names

- Status: accepted
- Date: 2026-12-17

## Context

[ADR 0007](0007-mandatory-uniquification.md) requires the package identity in each emitted module name and a name map. It leaves the grammar of the name and the length of the digest open. Issue #53 tracks this gap. Slice 5 of the front end adds packages, so two versions of one package can now give two modules with one name.

Issue #431 asked these questions:

- **Q3.** Does a module of the root package get a prefix?
- **Q4.** Which grammar does the prefix have?
- **Q5.** Which package token does the serialization hold?
- **Q12.** Which scope does the name map have?

The user delegated the decisions on 2026-12-17, and each question took its recommended option.

[ADR 0018](0018-source-generator-crate.md) and [ADR 0023](0023-generator-predicts-observe-records.md) give the generator no identity except the argument tuples of its builder. [ADR 0024](0024-generator-converts-finite-module-arguments.md) covers only converted finite arguments. The generator writes the token `root` in `crates/srcgen/src/emitted.rs`. The architecture review of #350 found that a package prefix in the generator needs a new ADR (#430).

## Decision

- A module of the root package keeps the bare emitted name of slices 1 to 4, for example `Counter$8`. A design has one root, so a root name never collides with another root name.
- A module of a dependency gets a prefix of three fields before its module name: `PKG$<M>_<m>_<p>r$0h<hex16>$MODULE...`. `PKG` is the package name, a user field. `<M>_<m>_<p>r` is a new made field with the three version integers. `0h<hex16>` is the first 16 hexadecimal digits of the SHA-256 of the serialization of the `PackageId`.
- The limit of 64 bytes of the readable form applies to the module name and its arguments, as before. The prefix has its own bound: a package name of at most 64 bytes and three integers below `2^64`.
- The serialization holds the full `PackageId` as the package token: `(package "axi" "1.8.0" "registry+main" <64 hex>)`. The root keeps `root`.
- Elaboration writes a name map: one line for each emitted module and each extern, sorted by emitted name. The command `names` prints it, `silicon build` writes it, and `validate --names` compares it.
- The generator can predict the package prefix and the package token of the dependencies of its builder. This is a second reading of section 7.1 of the front-end spec. It uses no code of `package` or `elab` for it. The size limit of #413 applies.
- This ADR replaces the open grammar of ADR 0007 and its rule "each emitted module name" for the root. The other parts of ADR 0007 stay. It also widens the identities of the generator in ADR 0018 and ADR 0023 by the prefix and the token.

## Consequences

- All expectations of slices 1 to 4 stay, because the root names do not change. A testbench keeps the name of its top.
- The digest separates two sources of one name and version. Only a truncated digest can make two identities share an emitted name. Elaboration then fails with `S019`, and it never merges two modules.
- A version field is the only made field that ends in `r` and holds `_`, so `decode` stays injective. `names_injective` gets one case.
- The serialization stays injective without an assumption about SHA-256. A dependency type costs more bytes, and the existing rules of section 5.4 charge them.
- The name map holds modules and externs only. The port schema maps the ports. A map of each core name is the waveform map, which `doc/architecture.md` keeps open.
- The generator gets one more rule to keep in step with section 7.1. A wrong prefix in the generator shows as a difference of `just diff-si`.
- The front-end spec records these points in decision rows F42, F43, and F49, and in section 7.1.
