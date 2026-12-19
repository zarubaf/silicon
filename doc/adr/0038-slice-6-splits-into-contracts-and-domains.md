# 38. Slice 6 splits into contracts and domains

- Status: accepted
- Date: 2026-12-19

## Context

Slice 6 is the last slice of the v0.1 front end. The docs did not agree on its content. Section 12.2 of the front-end spec gave slice 6 the contracts only. A separate row "After #11" held more domains, domain maps, `in d`, and asynchronous reset. The `S004` row of its section 6.1 named `in d` and `with` as syntax of slice 6. Section 1 put more domains and contracts out of scope.

More than one domain needs the multi-clock semantics of the core IR first. Issue #11 holds that work, together with asynchronous reset and the CDC primitives. v0.1 defers asynchronous reset beyond v0.1, and it has no general crossing primitive.

Issue #520 asked these questions about the content of slice 6:

- **Q1.** What does slice 6 hold?
- **Q2.** Which part comes first?
- **Q3.** Which core IR work comes before slice 6?
- **Q4.** Do synchronous read ports of the core IR (#12) come in slice 6?
- **Q14.** Does the event refinement of v0.1 section 8 come in slice 6?

The owner delegated the decisions on 2026-12-19, and each question took its recommended option.

## Decision

- Slice 6 holds the contracts and the domains, in two milestones with one slice number. Slice 6a has the contracts, and slice 6b has the domains.
- Slice 6a comes first. It needs no change of the core IR, so it starts now. The binding schema of slice 6a has the list of domains and the event subset from the start. Thus slice 6b adds entries and keeps the format.
- Issue #11 splits. The first part holds the multi-clock event semantics with synchronous reset, an extern with more than one clock, and the vector format with events. It blocks slice 6b. Asynchronous reset stays in #11, after v0.1. The core IR gets no CDC primitive.
- #12 stays after v0.1, because the source memory already lowers onto the current core memory.
- The event refinement of v0.1 section 8 stays out of the v0.1 front end. Its library document is not in the repository.
- Phase 0 writes slice 6a in full and slice 6b in outline. A second spec update, phase 0b, writes slice 6b after the core spec of the multi-clock semantics.

## Consequences

- The row "After #11" of the front-end spec leaves. Section 12.2 lists 6a and 6b, and asynchronous reset is not part of v0.1.
- The `S004` row names only the syntax of slice 6b: `in d`, `with`, and a second domain name.
- A domain is a nonstatic builder value, as a handle is. Section 9.6 of the front-end spec said "a static value", which contradicted v0.1 section 4 and the `S011` text of a domain.
- Slice 6 is the last slice of the v0.1 front end, so no later slice of the language exists after it. Thus `extern fn` is `S001`, as the grammar gives. An enum with parameters gets a text that names no slice. The texts "Second clock domain" and "`Domain`" of section 6.2 keep their words until slice 6b removes them. The text "Extern with parameters" keeps its words too, because a follow-up brings extern parameters.
- Each feature of v0.1 that stays out of the v0.1 front end has a line in section 1 of the front-end spec.
- The front-end spec records these points in decision rows F50, F51, F61, F65, and F66.
