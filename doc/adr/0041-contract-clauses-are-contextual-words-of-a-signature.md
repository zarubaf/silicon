# 41. Contract clauses are contextual words of a signature, and Lean gives their meaning

- Status: proposed
- Date: 2026-12-22

## Context

Slice 6a brought contracts in one form: `conforms a::C(args) using b::P(args)` on a module ([ADR 0037](0037-contracts-bind-a-generated-actual-module.md)). The contract is an independent Lean `Spec`, and the proof is a cycle refinement of the actual machine. This form is strong, but a short property needs a full Lean specification and a manual proof.

The goal of the owner is a contract layer that is usable beyond hardware design, in the manner of Rattle and other modern proof languages. The owner also wants orthogonal concepts, and one concept where two concepts overlap.

Pull request 643 is a prototype of such a layer. Its review found five blockers and a form that cannot reach the goal:

- `requires`, `ensures`, and `invariant` are body statements and three new reserved words. Section 12 of [the front-end spec](../design/2026-10-09-frontend.md) says that no slice adds a reserved identifier.
- A clause is not valid in a `comptime fn`, and no clause can name a manual proof.
- The Rust emitter of Lean text is the source of the semantics. No theorem connects it to `Compositional.lean`.
- A `bv_decide` proof covers one width, and its axioms got the label of a kernel proof.
- The invariant had no base case without a reset, and a false contract passed.

Issue #677 asks for one ADR that decides the form before a new implementation starts. This ADR is a proposal. The owner accepts or rejects it.

## Decision

### Position and words

- A contract clause is `requires E` or `ensures E` in the signature of a `module`, a `comptime fn`, or a `fn`. A clause set is the list of the clauses of one signature.
- The clauses come after the signature and before the body. In a module, they come after the `domains` clause and after an attachment. In a function, they come after the result type.
- An optional `using path::Lemma(args)` follows the last clause. It names one proof for the whole clause set.
- `requires` and `ensures` are contextual words. The lexer gives them as identifiers, and the parser reads them as words only in the clause position. Thus the 31 keywords stay, and the sentence of section 12 stays true.
- `wire requires: Bool;` stays valid. No name of slice 1 to 6 changes its meaning.
- A function with an `ensures` clause names its result in the signature: `-> r: T`. The parser tells this form from a type by the `:`.
- The first form has no `invariant` clause. An inductive invariant is part of the proof, not of the contract (see below).

The invariant is the field `Inv` of `SatisfiesContract`, a witness of the proof. It names registers, so a clause of it in the signature would show the internals of a module. A parent never uses it. Thus it belongs to the proof that `using` names. A later ADR can add an invariant argument to a library automation if users need it.

### Expression language

- A clause is a `Bool` expression of the comptime language. A `comptime fn` is a spec function: a clause can call it.
- A clause of a `comptime fn` names the parameters and, in `ensures`, the result.
- A clause of a module names the static parameters, the input ports, and `reset(d)`. An `ensures` clause also names the output ports.
- Each port in a clause is a static value of its type: its value in one cycle. Thus a module clause is a comptime predicate on the inputs and the outputs of one step.
- A module clause never names a register, a wire, a memory, an instance, or a child output. A parent sees only the clause set of a child, never its body. This is the opacity rule of the prototype.
- The first form has no quantifier syntax. A `comptime fn` with a `comptime for` over a static range already states a bounded quantifier. An unbounded quantifier lives in a Lean proof that `using` names.

### Meaning in Lean

- The Lean front end gives each clause set its meaning. No Rust code is a source of the semantics. The Rust front end parses and prints the clauses, and `silicon-check validate` compares the two front ends.
- A module clause set is a `ModuleContract σ` over the binding schema `σ` of the actual machine. `requires` is a predicate on `σ.Input`, and `ensures` on `σ.Input` and `σ.Output`. The reference evaluator evaluates the clause on the port values, and only the result `true` satisfies it.
- The obligation is `SatisfiesContract (actual W) (C W)` for each value `W` of the static parameters. The section "Open questions for the owner" gives the limit of the first slices.
- A `comptime fn` clause set is a pre and post condition over the Lean model of the evaluator. If the arguments meet `requires` and the evaluation returns `v`, then `ensures` holds of the arguments and `v`. The fuel of the evaluator is a global budget, so the condition is partial: it does not claim termination.
- A flattening of the clauses to bit vectors is a proof step inside Lean. It is never a trusted translation.
- Clauses never change the core design, the names, or the emitted Verilog. `elab` keeps them in a side table next to the design.
- A `fn` without `comptime` keeps the clause position in the grammar, but a clause there is `S004` until an ADR gives it a meaning. v0.1 section 7 gives an ordinary `fn` no attachment.

### One concept with `conforms`

`conforms S using P` stays the general form: a refinement of the actual machine to a whole specification machine. A module clause set is the short form for a property of the same actual machine. Both use the same binding schema, reset predicate, checker, certificate format, and evidence policy. A certificate of a clause set gets its own `profile` value. The formal relation is a lemma of `Silicon.Contract`:

Take `c : Cycle S A` and a `ModuleContract C`. Assume that for each state `s` and input `i`, `C.requires i` implies `S.allowed s i = true` and `C.ensures i (S.output s i)`. Then `SatisfiesContract A C` holds with `Inv a := ∃ s, c.R a s`. `reset_actual` gives the base case, `preserve` the step, and `output` the outputs. Thus each refinement gives each property that its specification has, and a clause never needs a second semantics.

A module can have an attachment and a clause set together. The run checks both claims.

### Proofs

- `using path::Lemma(args)` names a Lean proof of `SatisfiesContract`, as `conforms` names a `Cycle` proof. It has the resolution, the argument rules, and the import rule of the attachment (contracts spec, section 6).
- Without `using`, the checker runs a fixed default automation of the library `Silicon`. The library digest of the certificate covers its version.
- The default automation proves the obligations with `Inv := True`. Thus it proves a property that holds in each state for each input that `requires` allows. A property that needs an inductive invariant needs `using`.
- When the automation fails, the run fails with a new code of the family `C`, and it writes no certificate. It never reports a weaker pass, and it never changes to another evidence mode.
- A clause set without `using` needs no Lean module of a user. Its check thus does not depend on the limit of user metaprograms (contracts spec, section 2).

### Evidence

- The base policy stays the default. It is the only evidence mode that the word "proven" covers.
- An automation with native evaluation, for example `bv_decide`, is a separate named evidence mode. The `policy` field of the certificate names it, and `doc/trust.md` lists its extra trust: the compiler of the pinned Lean and the compiled LRAT checker.
- The named mode accepts an axiom only in the form `t = true`, with a closed `Bool` term `t`. The checker evaluates `t` itself with the compiled code, and `t` reaches no constant of a user module. Thus a hand-written axiom with free arguments fails, and so does an `implemented_by` of a user.
- A random sample is a test, never an evidence mode. A Rust checker gives no evidence either.
- A cached verdict is never trusted without a check. The check is this: the checker makes each identity of the certificate again (contracts spec, section 9). Each one must equal the cached one.

### Time

A clause states a property of one cycle in the first form. A later ADR can add properties over many cycles without a change of this form:

- A spec machine through `conforms` already states a property over each trace. The lemma above carries it to the clauses.
- A later scope can let a clause name the state of a monitor or of a ghost register. The `ModuleContract` then takes a product of the actual machine and the monitor. The words, the position, and `using` stay.

### Out of scope

Refinement types in the surface language, ghost state, liveness, and a daemon are out of scope.

Pull request 643 stays a prototype, and nobody merges it. A later slice takes over these parts:

- `Compositional.lean` as the core: `ModuleContract`, `SatisfiesContract`, `OpaqueParent`, and `compose_sound`.
- The side table of the clauses in `elab`.
- The opacity rules, stated in Lean.
- The cache with two keys, under the check above.
- The counterexamples, as a help of a diagnostic.
- `ContractSim` as a test tool, after a test compares it with `core_ir::interp::Sim`.

These parts go:

- The clauses as body statements, and the three reserved words.
- The Rust emitter of Lean text as the source of the semantics.
- The daemon and its axiom rule.
- `Transport.lean`, until a user needs it.

## Proposed syntax

The examples show the proposed syntax. No tool accepts it yet. The blocks are `text` blocks, so no check reads them as tested code.

A module with a `requires` and an `ensures` clause. The default automation proves it, because the property holds in each state:

```text
module Clamp(comptime W: Nat) domains()
    requires lo <= hi
    ensures lo <= y && y <= hi
{
    input x: UInt[W];
    input lo: UInt[W];
    input hi: UInt[W];
    output y: UInt[W];
    y := if (x < lo) { lo } else { if (x > hi) { hi } else { x } };
}
```

A `comptime fn` with a post condition on its named result:

```text
comptime fn bits_for(n: Nat) -> r: Nat
    ensures n < (1 << r)
{
    return if (n < 2) { 1 } else { 1 + bits_for(n / 2) };
}
```

A clause with `using`. The property needs the invariant `count <= MAX`, so the proof `SatBound` gives it:

```text
import proofs as proofs;

module Sat(comptime W: Nat, comptime MAX: UInt[W])
    ensures value <= MAX
    using proofs::SatBound(W, MAX)
{
    input inc: Bool;
    output value: UInt[W];
    reg count: UInt[W] = 0;
    count := if (inc && count < MAX) { count +% 1 } else { count };
    value := count;
}
```

## Consequences

- One expression language serves the body, the comptime functions, and the contracts. A user learns no second language for a property.
- A short property needs no Lean. A hard property uses the full power of Lean through `using`, with the same certificate path.
- The trust of a clause equals the trust of an attachment. The Lean front end and the kernel give the meaning and the check. The Rust front end stays outside the trust.
- A `requires` clause that is false on each input gives an empty claim, as an `allowed` of `false` does. Issue #545 covers this case for both forms.
- The glossary gets the terms "contract clause" and "clause set" in slice 1. "Contract" keeps its meaning: a Lean `Spec`.

The first three slices come in this order. Each one is below 1,500 changed lines. In each slice, the spec commit and the Lean commit come first, and the Rust commit comes last. No commit touches `lean/` and `crates/` together:

1. **Clauses on a module.** The grammar, the contextual words, the scope rules, and the `S` codes in the front-end spec. The meaning in the contracts spec. In Lean: the parser, `ModuleContract` and `SatisfiesContract` from the prototype, the clause set in the actual module, and the check of a `using` proof. In Rust: the parser, the printer, and the side table in `elab`. Each other position of a clause is `S004`.
2. **The default automation.** The fixed automation of the library, its failure code in the family `C`, and a counterexample in the help of the diagnostic.
3. **Clauses on a `comptime fn`.** The pre and post condition over the Lean evaluator and the named result. A module clause of slice 1 can already call a `comptime fn`.

Composition through the clause set of a child, the named native evidence mode, the cache, and properties over many cycles each need a later issue.

## Alternatives considered

- **(A) The form of pull request 643.** Clauses as body statements, three reserved words, and the Rust emitter as the semantics. It breaks the keyword rule of section 12. It mixes the contract with the body, so a parent cannot read the contract alone. It has no position in a `comptime fn` and no manual proof.
- **(C) Attributes or prelude functions.** For example `@requires(E)` or a call `requires(E)` in the body. The builtins are a closed set of static queries, and the source cannot add one ([ADR 0028](0028-builtins-are-a-closed-set-of-static-queries.md)). A prelude function is a value with effects in the body, not a part of the signature. Both forms hide a contract in a place that a reader of the signature does not see.
- **(D) Contracts only in Lean.** Each property is a Lean `Spec` with `conforms`. This form exists, and it stays. But a one-line property then needs a Lean package, a state machine, and a manual proof. Users outside hardware design do not reach it.

## Open questions for the owner

1. **One instance or each parameter value.** Point 3 asks for the obligation for each value of `W`. [ADR 0037](0037-contracts-bind-a-generated-actual-module.md) binds a proof to one instantiation, because the actual module holds one design literal. A proof for each `W` needs an actual machine as a function of `W`. That needs proofs about the reference elaborator itself. Recommendation: the meaning stays "for each `W`". The first slices check one instantiation, and the certificate names it. A `using` proof can already be a general lemma for each `W`, applied to the instance. A later ADR brings the symbolic actual machine.
2. **The cache against F62.** The front-end spec (F62) and ADR 0037 say that no run accepts an earlier certificate. v0.1 section 7 allows cache acceptance under the equality of each identity. Recommendation: the cache stays out of the first three slices. A later ADR supersedes F62 with the check of this ADR.
3. **A clause on an ordinary `fn`.** v0.1 section 7 gives an ordinary `fn` no attachment. Recommendation: keep the position in the grammar for one rule of all signatures, and keep `S004` until a user needs it.
4. **The children of a top.** Slice 1 checks the clause set of the top only, with each child unfolded, as F59 does for `conforms`. A child clause set then has no check. Recommendation: accept this limit until the slice of composition. The certificate and `doc/trust.md` state it.
