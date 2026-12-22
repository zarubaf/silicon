# 41. Contract clauses are contextual words of a signature, and Lean gives their meaning

- Status: proposed
- Date: 2026-12-22

## Context

Slice 6a brought contracts in one form: `conforms a::C(args) using b::P(args)` on a module ([ADR 0037](0037-contracts-bind-a-generated-actual-module.md)). The contract is an independent Lean `Spec`, and the proof is a cycle refinement of the actual machine. This form is strong, but a short property needs a full Lean specification and a manual proof.

The goal of the owner is a contract layer that is usable beyond hardware design, in the manner of Rattle and other modern proof languages. The owner also wants orthogonal concepts, and one concept where two concepts overlap.

Pull request 643 is a prototype of such a layer. Its review found five blockers:

- The two front ends differ. Rust has three new keywords, and Lean has none.
- A false contract passes, because the preserve check keeps the old inputs and outputs after a step.
- An invariant has no base case without a reset.
- The reset theorem assumes the `ensures` of the child.
- The long-running checker process of the prototype (its daemon) accepts an axiom with free arguments.

The review also found that the form cannot reach the goal. The clauses are body statements and three reserved words, against section 12 of [the front-end spec](../design/2026-10-09-frontend.md). A `comptime fn` cannot have a clause, and no clause can name a manual proof. The Rust emitter of Lean text is the source of the semantics.

Issue #677 asks for one ADR that decides the form before a new implementation starts.

## Decision

### Position and grammar

- A contract clause is `requires E` or `ensures E` in the signature of a `module`, a `comptime fn`, or a `fn`. A clause set is the list of the clauses of one signature.
- An optional `using path::Lemma(args)` follows the last clause. It names one proof for the whole clause set.
- `requires` and `ensures` are contextual words. The lexer gives them as identifiers, and the parser reads them as words only in the clause position. Thus the 31 keywords stay, and the sentence of section 12 stays true.
- A function can name its result: `-> r: T`. The name is visible only in the clauses. The form is valid without `ensures`, and it never appears in a function type.

The order is fixed:

```text
module   ::= "module" NAME params domains? attachment? clauses body
function ::= "comptime"? "fn" NAME params ("->" (NAME ":")? type)? clauses body
clauses  ::= ("requires" expr)* ("ensures" expr)* ("using" path args)?
```

Inside a clause, an identifier at the start of an operand is always a name. An identifier after a complete expression cannot continue it, so the parser reads it as the next clause word. Thus a result type named `requires`, an input named `ensures`, and `domains(requires)` still parse with their old meaning.

### Expression language: the stage of the item

A clause uses the expression language of the stage of the item that it stands on.

On a `module`, a clause is a hardware expression of the type `Bool` over the ports of one cycle:

- The arithmetic of v0.1 section 3 applies unchanged. `+%` wraps, `+` takes no finite integer, and `<` is unsigned on `UInt`. A combinational expression is a total function, so the evaluation of a module clause at proof time cannot fail.
- A clause can call a `fn` without `comptime` that declares no resource. Such a pure hardware function is the spec function of a module clause.
- Static parameters are static values, as in each hardware expression. A `comptime for` over a static range inside such a function stays valid. A range over a port value is not static, so it stays an error.
- A clause is a structural context (front-end spec, section 9.4). A graph effect or a mutation is `S016`. Scope and type errors get their ordinary `S` codes at elaboration, independent of the port values.
- A clause never names a register, a wire, a memory, an instance, or a child output. A parent sees only the clause set of a child, never its body. The prototype calls this rule opacity.

On a `comptime fn`, a clause is a comptime expression over the parameters and the result:

- A clause is a structural context too. `diagnostic` and each mutation are `S016`. A `comptime fn` with a `mut` parameter and a clause is `S004` in the first slices.
- `requires` holds when it evaluates to `true` without an error. `ensures` must evaluate to `true` without an error. A `static_assert` or an `error` that fails inside a clause is thus an error of the clause.
- The obligation: for each argument list that meets `requires`, the evaluation of the body and of `ensures` gives no error. If the body returns `v` for some budget, `ensures` holds of the arguments and `v`.

`static_assert` checks one evaluation, with the arguments of one call. `ensures` is a claim for each argument list that meets `requires`. Thus `static_assert` stays a test of a value, and `ensures` is a theorem about a function.

### Scope of a module clause

The ports are declared in the body, so a clause resolves its names after the body elaborates:

| Name in a clause                               | Resolves to                                | When                 |
| ---------------------------------------------- | ------------------------------------------ | -------------------- |
| A static parameter of the module               | Its static value                           | Lexically, at parse  |
| An item: a `fn`, a `const`, a type             | The item                                   | Lexically, at parse  |
| The public name of a port of this module       | The value of the port in this cycle        | After the body       |
| A port of a `comptime if` arm that did not run | No port: `S003` with a new text            | After the body       |
| A port family entry, or a non-identifier name  | No port in the first slices: `S003`        | After the body       |
| `reset(d)`                                     | The reset of the domain `d` in this cycle  | As in the body       |

A port from a helper or with an `as` key has its public name, as the schema text does. An `ensures` clause reads inputs and outputs. A `requires` clause reads only inputs and resets: an output there is `S010`.

### Meaning in Lean

- The Lean front end gives each clause set its meaning. No Rust code is a source of the semantics.
- The Lean front end lowers a module clause to a total core term over the leaves of the ports. A generator binds each leaf to its place in the binding schema. The Lean schema holds no names, so this generator is a trusted part, and `doc/trust.md` gets a row for it.
- A module clause set is a `ModuleContract σ` over the binding schema `σ` of the actual machine. `requires` is a predicate on `σ.Input`, and `ensures` on `σ.Input` and `σ.Output`.
- The obligation is `SatisfiesContract A C` for the actual machine `A` of the certified instantiation. The certificate names the instantiation. A proof module imports the actual module of one top (contracts spec, section 6.4). A proof for each parameter value needs a later ADR (see "The next decision").
- A flattening of the clauses to bit vectors is a proof step inside Lean. It is never a trusted translation.
- In a module with two or more domains, one cycle is one global step of the actual machine. It can have any subset of the clock edges, the empty event included (contracts spec, section 11). A clause cannot read an event.

### Parity of the two front ends

`silicon-check validate` compares only `.sil` and `.names`, and clauses change neither. Decision row F2 asks for the same first code, line, and column for a rejected source. Thus:

- The Rust front end implements the scope and type rules of the clauses, with the same `S` codes.
- The command `contract` prints the clause set in a canonical text.
- The source suites compare that text and the error positions of both front ends.

### One concept with `conforms`

`conforms S using P` stays the general form: a refinement of the actual machine to a whole specification machine. A clause set is the short form for a property of the same actual machine. Both use the same binding schema, reset predicate, checker, and certificate path. The formal relation is a lemma of `Silicon.Contract`:

Take `c : Cycle S A` and a `ModuleContract C`. Assume that for each state `s` and input `i`, `C.requires i` implies `S.allowed s i = true` and `C.ensures i (S.output s i)`. Then `SatisfiesContract A C` holds with `Inv a := ∃ s, c.R a s`. `reset_actual` gives the base case, `preserve` the step, and `output` the outputs.

The hypotheses hold for each state of the specification. Thus only a one-step property that holds in each specification state carries over. A property of the reachable states of `S` needs its own proof.

### Proofs

- `using path::Lemma(args)` names a Lean proof of `SatisfiesContract`, as `conforms` names a `Cycle` proof. It has the resolution and the argument rules of contracts spec, section 6.2. The import rule of section 8.4 has no contract module to check, because the front end makes the contract from the source.
- The inductive invariant is the field `Inv` of `SatisfiesContract`: a part of the proof, not of the contract. It names registers, so a parent never uses it.
- A later body-level `invariant`, as in Dafny and Verus, k-induction, or an invariant generator can supply `Inv` without a change of this form.
- Without `using`, the checker runs a fixed default automation of the library `Silicon`. The library digest of the certificate covers its version.
- When the automation fails, the run fails with a new code `C009`, and it writes no certificate. It never reports a weaker pass.
- A clause set without `using` needs no Lean module of a user. Its check thus does not depend on the limit of user metaprograms (contracts spec, section 2).

### Evidence modes

- The base policy stays the default. Only a result under the base policy is "proven".
- This ADR defines a second evidence mode, `native`. A command option selects it, and without the option it never runs. The `policy` field of the certificate, the output of the command, and `doc/trust.md` name the mode.
- The mode `native` trusts these extra parts:
  - the Lean compiler and the compiled LRAT checker;
  - the C code of the Lean runtime;
  - the evaluation inside the checker process.
- In the mode `native`, the checker itself runs `bv_decide` on an obligation that it generates. It accepts an axiom of the form `@Eq Bool t Bool.true` only from that run. It accepts no axiom from the text of a user.
- Slice 2 confirms by experiment that a real `bv_decide` proof passes this rule and a hand-written axiom fails it.
- The default automation first tries kernel tactics: `decide` up to a fixed count of free bits, `simp` with the lemmas of the library, and `bv_omega`. Only then, and only in the mode `native`, it runs `bv_decide`. The output names the mode that gave the result.
- A random sample is a test, never an evidence mode. A Rust checker gives no evidence either.

### Certificate and codes

- A run writes one `.cert`. The field `profile` holds `cycle`, `clauses`, or both, and the format version becomes 2.
- The certificate records the canonical text of the clause set. The `requires` of the top stays an explicit assumption that the certificate shows, as v0.1 section 7 requires.
- `C001` gets a new text: the top has neither an attachment nor a clause set. A failed `using` proof is a new case of `C006`.
- `C009` enters the contracts spec, Lean, and Rust together in slice 2, under the rule `arch-codes`.

### Cost

`build` parses a clause and checks its scope and its types. Each check charges fuel by the rules of the expressions that it checks. Thus the fuel total of a source with clauses is higher, and `silicon cost` shows it. A clause never changes `.sil`, `.names`, or the emitted Verilog. `elab` keeps the clauses in a side table next to the design. A `requires` check at a call of a `comptime fn` charges as a `static_assert` does.

### Contracts on a `comptime fn`

- The command `certify` gets a form for an item: it checks the clause set of one `comptime fn`, with no top.
- Each call of the function checks its `requires` during elaboration, as a `static_assert` at the call. The arguments are static values there. A false `requires` is `S014` at the call.
- A proof of a caller can then assume the `ensures` of the callee, after `certify` has checked it.
- The obligation is partial correctness. A function that never returns meets `ensures false`. This is a known weakness. Termination needs a later ADR.

### Scope of the first slices

- **Instances.** The obligation holds for the certified instantiation only, and the certificate names it. Reason: a proof module imports the actual module of one top.
- **Cache.** No cache comes in the first slices, and F62 stays. Reason: a cache needs a check of each identity of the certificate, and the prototype key had gaps.
- **Ordinary `fn`.** It gets the clause position in the grammar, and a clause there is `S004` until a later slice. Reason: one grammar rule for all signatures, and v0.1 section 7 gives it no attachment.
- **Children.** Slice 1 checks only the clause set of the top, with its children unfolded, as F59 does. Nobody checks the `requires` of a child until the slice of composition. The certificate and `doc/trust.md` say so.
- **Extern.** A clause on an `extern module` is `S004`. Reason: it would be an assumption without a proof, and thus a new trusted part.

### Relation to earlier decisions

This ADR partly supersedes [ADR 0037](0037-contracts-bind-a-generated-actual-module.md): a certificate can hold a second claim, and the base policy is no longer the only policy. It extends F61 and contracts spec, section 9, with the profile `clauses` and the format version 2. The v0.1 grammar changes, so section 1 of the front-end spec gets a row.

### Time and out of scope

A clause states a property of one cycle. A later ADR can add properties over many cycles without a change of this form. `conforms` already states them with a specification machine. A later scope can let a clause read a monitor: a small state machine of the library that observes the ports. The words, the position, and `using` stay.

Out of scope: refinement types in the surface language, a type invariant, ghost state, liveness, and a daemon.

Pull request 643 stays a prototype. A later slice takes over these parts:

- `Compositional.lean` as the core, and the opacity rules in Lean.
- The side table in `elab`.
- The counterexamples, as a help of a diagnostic.
- `ContractSim` as a test tool.

The two-key cache waits for a cache ADR. These parts go: the body statements, the three reserved words, the Rust emitter as the semantics, and the daemon. `Transport.lean` goes until a user needs it.

## Proposed syntax

The examples show the proposed syntax. No tool accepts it yet. They are `text` blocks, so no check reads them as tested code.

A module clause set that holds in each state, so the default automation can prove it:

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

A clause with `using`. The property needs the invariant `count <= 200`, and the proof `SatBound` gives it for this one instantiation:

```text
import proofs as proofs;

module Sat()
    ensures value <= 200
    using proofs::SatBound()
{
    input inc: Bool;
    output value: UInt[8];
    reg count: UInt[8] = 0;
    count := if (inc && count < 200) { count +% 1 } else { count };
    value := count;
}
```

## Consequences

- One stage rule gives each clause its language. A user learns no second language for a property.
- A short property needs no Lean. A hard property uses Lean through `using`, with the same certificate path.
- The trust of a clause set is the trust of an attachment plus one item: the generator that binds clause names to schema places.
- A `requires` that is false on each input gives an empty claim, as an `allowed` of `false` does. Issue #545 covers this case for both forms.
- The glossary gets the terms "contract clause" and "clause set" in slice 1a. "Contract" keeps its meaning: a Lean `Spec`.

The slices come in this order. Each one is below 1,500 changed lines. No commit touches `lean/` and `crates/` together:

1. **1a, spec.** The grammar, the scope table, the codes, and the error semantics in the front-end spec and the contracts spec.
2. **1b, parse and print.** The parser and the printer of both front ends. Each clause is `S004`.
3. **1c, Lean meaning.** `ModuleContract` and `SatisfiesContract`, the lowering of module clauses, the clause set in the actual module, and the check of a `using` proof.
4. **1d, Rust parity.** The scope and type rules in Rust, the command `contract`, and the clauses in `srcgen`.
5. **2, automation.** The default automation, the mode `native`, `C009`, and counterexamples.
6. **3, `comptime fn`.** The clause set of a `comptime fn`, its `certify` form, and the `requires` check at each call.

## The next decision

The most important later ADR for the goal of the owner is a proof for each parameter value. Users outside hardware design expect a theorem about a function, not about one width. It needs a symbolic actual machine: a Lean function from the parameter values to the machine. It also needs lemmas about the reference elaborator on a symbolic value.

## Alternatives considered

- **(A) The form of pull request 643.** Body statements, three reserved words, and the Rust emitter as the semantics. It breaks the keyword rule of section 12. A parent cannot read the contract apart from the body. It has no position in a `comptime fn` and no manual proof.
- **(C) Attributes or prelude functions.** For example `@requires(E)` or a call `requires(E)` in the body. The builtins are a closed set of static queries, and the source cannot add one ([ADR 0028](0028-builtins-are-a-closed-set-of-static-queries.md)). A prelude function is a value in the body, not a part of the signature.
- **(D) Contracts only in Lean.** Each property is a Lean `Spec` with `conforms`. This form stays. But a one-line property then needs a Lean package, a state machine, and a manual proof.

## Decisions that the owner must confirm

- One instantiation for each certificate: "Scope of the first slices", item "Instances".
- No cache, and F62 stays: item "Cache".
- `S004` for a clause on an ordinary `fn`: item "Ordinary `fn`".
- The top only, with its children unfolded: item "Children".
- The mode `native` and its rule: "Evidence modes".
