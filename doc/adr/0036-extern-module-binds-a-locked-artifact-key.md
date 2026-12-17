# 36. An extern module binds a locked artifact key

- Status: accepted
- Date: 2026-12-17

## Context

v0.1 declares a black box with `extern module M() domains(clk) = "key" { ports }`. Section 8 of v0.1 makes the string a locked artifact key, and its section 9 requires the error "unknown foreign implementation". The core IR has an `extern` item with the port dependencies of each output (core IR spec, section 3.2). The core interpreters reject a design with an extern (`E014`).

Issue #431 asked these questions:

- **Q9.** What does the string of an `extern module` mean?
- **Q10.** Which scope does `extern module` have in slice 5?

The user delegated the decisions on 2026-12-17, and each question took its recommended option.

## Decision

- The string is an artifact key. The dependency map resolves it to an extern entry. The entry gives the external name, the clock port name, the reset port name, and the inputs of each output. A key without an entry is `S003` at the string.
- The external name is the emitted name of the extern. It gets no package prefix, because foreign IP cannot take a new name.
- An extern module has no static parameters, one domain or none, and scalar ports without an index. Each other form is `S004`. A port name that is a core keyword is `S022`.
- The body declares ports and static values. It runs in the mode `static`. A `reg`, a `wire`, a `mem`, an `instance`, a `:=`, and a `return` there are `S006`. A helper that reaches a declaration or a `:=` is `S011`.
- A `diagnostic` in the body makes a record, as in a `comptime fn`. This deviates from v0.1 section 8, which forbids it. The rule of the mode `static` thus stays one rule.
- An output without an entry in the map depends on each input, as v0.1 section 8 gives. The lowering emits one `deps` entry for each output.
- Two extern modules with one key and equal ports give one core extern. Other ports for one key are `S019`. An external name equal to another emitted name is `S019`.

## Consequences

- An SRAM macro has no false combinational cycle through its address, because the map gives its port dependencies.
- The core IR gets no parameter on an `inst`. A later slice can add extern parameters with one map entry for each argument tuple.
- No `run` file and no `diff` design has an extern, because the interpreters reject it. `validate` and the `elab` files cover the lowering. The contract of a black box stays Trusted.
- A combinational extern meets #37 in LEC, so the corpus uses a clocked extern until #37 closes.
- The front-end spec records these points in decision row F47, and in sections 5.6, 7.5, and 9.4.
