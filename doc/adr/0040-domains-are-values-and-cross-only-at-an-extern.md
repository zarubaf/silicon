# 40. Domains are values, and a value crosses a domain only at an extern

- Status: accepted
- Date: 2026-12-20

## Context

Slice 6b of the front end brings more than one clock domain ([ADR 0038](0038-slice-6-splits-into-contracts-and-domains.md)). The core IR has the event semantics now: its step takes an event of clock edges, and it has no domain check ([ADR 0039](0039-core-step-takes-an-event-of-clock-edges.md)). Thus the source type system alone rejects a crossing between two domains.

v0.1 section 4 gives the domain formals of a module, the annotation `in d`, the domain maps `with { ... }`, `reset(d)`, and a tag for each signal. v0.1 section 8 lets a value cross a domain only through a qualified foreign implementation. The front-end spec reserved this syntax with `S004` and `S003`.

Issue #520 asked these questions about the domains:

- **Q18.** Do `reset(d)` and `reset()` come in slice 6b?
- **Q19.** What is a domain value?
- **Q20.** Which code does a domain error give?
- **Q21.** Can a value cross a domain in the v0.1 front end?

The owner delegated the decisions on 2026-12-19, and each question took its recommended option. The plan left the form of the tag check, the domain map, and the binding schema with events to phase 0b (#596).

## Decision

- A domain is a nonstatic builder value, as a handle is. It is never static and never data. Its type is the prelude type `Domain`. `Domain` is only the whole type of a `let`, of a `fn` parameter, or of a `fn` result. Thus no type holds it as a part, except a function type.
- The identity of a domain value is a domain formal of its owner. A helper gets its domain values from its caller, so they stay in that owner.
- `reset(d)` gives the reset of the domain `d` as a `Bool` of that domain. `reset()` gives the reset of the one domain of a module with one domain.
- A new code `S024` in pass 5 reports each domain rule. Its cases are a declaration without a domain, a value that is not a domain, and `reset()` without a default domain. The other cases are a wrong domain map, a path of an extern across domains, a mix, and a crossing.
- A domain map does not change the child. The `InstantiationId` holds no map, so a child elaborates once for each argument list, also under two maps.
- The tag check runs on the lowered core module of each instantiation with two or more domains. With one domain, no value can mix two domains, so the check and its charge stay away from each design of slices 1 to 5. A tag is the set of domains that a value reads through the combinational graph of the core IR. A node that joins two domains is `S024`, and so is a target whose domain differs from its value. The result does not depend on the order of the statements or the bindings.
- A module without a domain has no tag check. Its parent reads the tags of its outputs through its port dependencies (core IR spec, section 5.3).
- An extern entry of the dependency map can give more than one domain, each with its clock and its reset. A value crosses a domain only inside an extern, and the front end trusts what the extern does inside. A `(crossing IN FROM TO)` field marks an input `IN` that the parent can drive from `FROM`. A crossing input stands in no `deps` entry, so it feeds only state inside the extern. In an extern with a domain, each other input in the `deps` of an output has the domain of that output.
- The domain ports of a module come first in the port layout. Each domain gives its clock, then its reset, in the order of the `domains` clause. A source vector line can have the event field of a core vector line.
- The binding schema of a top with two or more domains lists each domain as an event. A top with one domain keeps no event, so each schema of slice 6a stays. The reset predicate asks for an edge and an asserted reset in each domain.

This ADR partly supersedes [ADR 0036](0036-extern-module-binds-a-locked-artifact-key.md), which gave an extern one domain or none.

## Consequences

- A design with two domains passes data between them only through an extern. The parent connects a value of another domain only to a crossing input. The extern stays a black box, so the core semantics and LEC see no new primitive.
- The tag check reads the lowered core module, so it needs no second walk of the source. Its errors report at the source position that each core node carries.
- A combination that reaches no output of a combinational module is not checked. It is dead logic, and no crossing reaches a register through it.
- The domain map is not part of the emitted name. Two maps of one child give one emitted module, and the `inst` statement holds the clock connections.
- `S024` enters section 6.1 of the front-end spec, Lean, and Rust together in phase 12. That phase is the first that accepts a second domain, so it needs the code for a declaration without a domain.
- The front-end spec records these points in decision rows F68 to F76. The contracts spec records the events of the schema in its section 11.
