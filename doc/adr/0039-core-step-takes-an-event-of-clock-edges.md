# 39. The core step takes an event of clock edges

- Status: accepted
- Date: 2026-12-19

## Context

Decision D2 of [the core IR spec](../design/2026-10-08-core-ir.md) gave the semantics a single clock. The checker rejected a module with two clock inputs (`E009`). Slice 6b of the front end needs more clock domains, and [ADR 0038](0038-slice-6-splits-into-contracts-and-domains.md) split this part from issue #11 into issue #538.

[ADR 0005](0005-synchronous-two-state-semantics.md) says that a crossing between clock domains goes through an explicit CDC primitive, and that the type system rejects a crossing without synchronization. ADR 0038 gives the core IR no CDC primitive. The core IR also has no domain types. Thus the core cannot reject a crossing.

The v0.1 spec gives the step as `step(S, I, E)`, with an event `E` of clock edges. The plan of #538 asked 19 questions. The owner delegated the decisions on 2026-12-19, and each question took its recommended option. The spike of #546 then showed that `--externalize-registers` of CIRCT 1.160 rejects a module with two clock ports. Thus the recommended LEC method of Q12 cannot run.

## Decision

- The step of a core design has the form `step : State → Input → Event → State × Output`. An event gives each clock input of the top module an edge bit. A child clock takes the edge bit of the parent clock that it connects to.
- The outputs come from the state and the input only. A register or a memory updates only at an edge of its clock. A synchronous reset acts only at such an edge. Without an edge, a register or a memory keeps its value.
- Simultaneous edges read the same old state, with no order between them. For a design without externs, the empty event is a hold step.
- `E009` sets no limit on the number of clock inputs. Its other cases stay.
- The core IR has no domain check. It accepts each read across clocks. The source type system of slice 6b checks the domains, and a source crossing goes through an extern.
- An input line of `run` can have an optional field `ev=(NAME ...)` after `in=(...)`. It lists the clocks with an edge, in port order. Without the field, each clock has an edge.
- LEC keeps register correspondence. Before `--externalize-registers`, `cargo xtask lec` applies an edge gate to the top of each side. Each clock port becomes an `i1` edge bit. One new port `clk$$lec` clocks each register. Each register takes the next value `mux(edge, next, self)`, with its reset inside the `mux`.

This ADR supersedes two sentences of ADR 0005 for the core IR:

- "A crossing between clock domains goes through an explicit CDC primitive." A source crossing goes through an extern, and the core IR has no CDC primitive.
- "The type system rejects a crossing without synchronization." This sentence applies to the source type system only.

The LEC method departs from the recommended option (a) of Q12, a check of the clock of each register after `--externalize-registers`. The spike of #546 showed that this pass rejects a module with two clock ports, so the check could never run. The edge gate puts the clock of each register into its next function before the pass, which is option (b) of Q12. The core IR spec records this as decision D22.

## Consequences

- The text format does not change. Each core text and each vector file from before #538 stays valid and keeps its meaning: the full event gives the old step.
- The theorems of the core spec, section 6.3, take an event where the step does. A new theorem `step_hold` states the hold step. `check_sound` and `check_complete` keep their statements.
- The gated next function of a register is its update with the edge bit of its clock. Equal gated next functions thus give equal steps for each event, and a register on the wrong clock fails LEC.
- The edge gate gives each clock port of the top the type `i1` on both sides of LEC. A clock port without a register then has the same type on both sides (#296).
- Asynchronous reset stays in #11, after v0.1. The core IR gets no CDC primitive.
- Section 12 of the core spec gives the phases, from #546 to #556.
