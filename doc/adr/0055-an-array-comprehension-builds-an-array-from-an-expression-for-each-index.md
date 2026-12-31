# 55. An array comprehension `[comptime for i in lo..hi { e }]` builds an array from an expression for each index

- Status: proposed
- Date: 2026-12-31

## Context

Issue #924 found a gap in the house-style rewrite of `HellaCacheArbiter` (#922). A source cannot take one field of each element of an array of records in one expression. The issue asks for a decision: a projection form, a `map` with a field selector, or a rule of the style guide.

The gap is one case of a wider gap. The language has no expression that builds an array from an expression for each index. Each such array is a `let mut` local that starts at the zero of its type, and a `comptime for` that writes each element. The projection of a field is the simplest case. The other cases compute a value for each index, for example a match flag.

### The places in `lib/`

`lib/` has 33 locals of the form `let mut x = [T; N]();` at `main` (`d1629031`). Most of them have a loop that writes each element. Three places carry `TODO(#924)`. Three excerpts show the kinds.

A projection of two fields, in `lib/rocket/arbiter.si`, lines 44 to 50:

```text
let mut requests = [b::Valid[hellacache::HellaCacheReq]; N]();
let mut keep_clock_enabled = [Bool; N]();
comptime for i in 0..N {
    // TODO(#924): the requests and the flags are a field of each requestor.
    requests[i] = requestor[i].req;
    keep_clock_enabled[i] = requestor[i].keep_clock_enabled;
}
```

A computed flag for each element, in `lib/rocket/core.si`, lines 246 to 252:

```text
// TODO(#924): the flags as a projection of the sources.
fn bypass_hit(sources: [BypassSource; BYPASS_SOURCES], raddr: isa::RegisterIndex)
    -> b::Valid[BypassIndex] {
    let mut matches = [Bool; BYPASS_SOURCES]();
    comptime for i in 0..BYPASS_SOURCES {
        matches[i] = sources[i].valid && sources[i].waddr == raddr;
    }
```

Two helpers of `lib/util/lib.si`, lines 69 to 82, exist only to give a projection a name:

```text
fn data_of(comptime T: Type, comptime N: Nat, inputs: [b::Valid[T]; N]) -> [T; N] {
    let mut items = [T; N]();
    comptime for i in 0..N {
        items[i] = inputs[i].data;
    }
    return items;
}
```

The third `TODO(#924)`, in `lib/rocket/core.si` at line 752, builds three arrays of two elements from the fields of two operands: `rs_bypass: [op0.bypass, op1.bypass]`. The same loop occurs in `b::first_valid` (`lib/base/lib.si`, lines 219 to 224) and in `decode` (`lib/rocket/decode.si`, lines 383 to 388). Most of the other locals have it too.

### The cost of the workaround

- **Four lines for one value.** Each array needs a `let mut`, a zero, a loop header, and a store. Two arrays from one loop share the header, but the reader must find which local each line writes.
- **A silent zero.** The local starts at `T()`. A loop with a wrong bound, for example `0..N - 1`, leaves the last element at zero with no message. ADR 0052 named the same fault for a record that a `let mut` local builds field by field. The style guide rejects that record form, and it has no other form for an array.
- **Helpers with no meaning.** `data_of` and `valid_of` of `lib/util` exist only because the language has no expression for the array.

### What exists today

Each fact comes from `main` at `d1629031`. LSF job 29904145 ran each probe with `silicon elab` and `silicon-check elab`, and both front ends gave the same bytes.

| Fact                           | Source                                                                                                                                                                                                      |
| ------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| The array literal              | `Expr.array` in `lean/Silicon/Source/Syntax.lean`. Its elements join to one type, and `[]` waits for a type from its context (front-end spec, section 5.1).                                                 |
| The loop                       | `Stmt.ctFor` with a binder and two bounds. Its bounds are static. A range with `hi <= lo` has no pass: the probe `comptime for i in 2..0` elaborates with no pass.                                          |
| An array type in an expression | `[T; N]` parses as `Expr.arrayType`. The parser reads `[` as an array type when a `;` comes before the matching `]` (`arrayTypeAhead` in `Source/Parse.lean`).                                              |
| A projection form              | None. The probe `ls := xs[..].l;` gives `S001` "expected an expression" at `..` in both front ends.                                                                                                         |
| A comprehension                | None. The probe `[comptime for i in 0..3 { xs[i].l }]` gives `S001` "expected an expression" at `comptime`.                                                                                                 |
| A function value               | The name of a `fn` item without static parameters. The language has no anonymous function (book, chapter 5). A field is no function.                                                                        |
| A library projection           | Possible today. A function with a `String` key, `@field`, and `@TypeOf` elaborates in both front ends. It also works as `project("l", xs)`, with the static arguments left out (ADR 0043), and for `N = 0`. |
| The core IR of an array        | An array is a set of leaves. A value of an array type lowers leaf by leaf ([ADR 0019](0019-aggregates-lower-to-leaves.md)). The core IR has no array node.                                                  |

The library probe is the function below. Section "Alternatives considered" says why this ADR does not take it.

```text
fn field_type(comptime T: Type, comptime k: String) -> Type {
    let z = T();
    return @TypeOf(@field(z, k));
}
fn project(comptime T: Type, comptime N: Nat, comptime k: String, xs: [T; N]) -> [field_type(T, k); N] {
    let mut r = [field_type(T, k); N]();
    comptime for i in 0..N {
        r[i] = @field(xs[i], k);
    }
    return r;
}
```

### How other languages do it

| Language               | Form                                                     | Note                                                                    |
| ---------------------- | -------------------------------------------------------- | ----------------------------------------------------------------------- |
| Chisel                 | `requestor.map(_.req)`, `VecInit.tabulate(n)(i => ...)`  | A Scala closure. The elaboration runs Scala, so each closure is static. |
| SystemVerilog          | A `for` loop in an `always_comb` or a `generate` block   | No projection. Array methods such as `sum() with (item.x)` only reduce. |
| Bluespec SystemVerilog | `map(f, xs)` and `genWith(f)`                            | A function for each field, or a lambda.                                 |
| Clash                  | `map f xs`, `imap`                                       | Haskell functions. A record field is a function.                        |
| Rust                   | `xs.map(\|r\| r.req)`, `core::array::from_fn(\|i\| ...)` | A closure. `from_fn` builds an array from an index.                     |
| Python, Haskell        | `[r.req for r in xs]`, `[f i \| i <- [0..n-1]]`          | A comprehension: one expression with a binder.                          |
| Zig                    | An `inline for` loop over a local array                  | The form of Silicon today.                                              |

Each language with a short form has an expression with a binder: a closure or a comprehension. Silicon has no closure and no anonymous function. Its one binder over indices is the `comptime for` header.

## Decision

### 1. The form: `[comptime for i in lo..hi { e }]`

An array comprehension is a primary expression. It has the header of a `comptime for` statement and one expression as its body, inside the brackets of an array literal:

```text
primary       = ... | comprehension ;
comprehension = "[", "comptime", "for", IDENT, "in", bound, "..", bound, "{", expr, "}", "]" ;
```

`bound` is the bound of the header of a `comptime for` statement: an expression that is no record literal outside parentheses (ADR 0052, section 2.1).

The arbiter becomes:

```text
let requests = [comptime for i in 0..N { requestor[i].req }];
let keep_clock_enabled = [comptime for i in 0..N { requestor[i].keep_clock_enabled }];
```

The bypass check becomes:

```text
let matches = [comptime for i in 0..BYPASS_SOURCES { sources[i].valid && sources[i].waddr == raddr }];
```

The rules of the parser:

- **The start.** A `[` followed by the keyword `comptime` starts a comprehension. The parser tests this before `arrayTypeAhead`. Today, `comptime` cannot start an expression, so no source of today changes its meaning.
- **The header.** The binder, the `in`, and the two bounds have the grammar of the statement. A `bound` reads no record literal without parentheses, as in the statement.
- **The body.** One expression in braces, as an arm of a hardware `if`. The body has no statement and no `;`. Thus `arrayTypeAhead` never sees a `;` of a comprehension.
- **The printer.** It writes `[comptime for i in lo..hi { e }]` on one line, with one space inside each brace. `parse_print` keeps its statement.
- **The dump.** `(compr "i" LO HI BODY)`, in the form of section 11.1 of the front-end spec.

### 2. Static semantics

- **The bounds.** They follow the rules of the bounds of a `comptime for` header. Each bound is a static integer (`S005` in pass 4, `S011` in pass 5). A range with `hi <= lo` has no pass, as in the statement.
- **The binder.** It has the type and the scope rules of the loop variable of the statement. Its scope is the body.
- **The body.** It evaluates once for each index from `lo` to `hi - 1`, in this order. It can read each name that the comprehension can read, and the binder.
- **The element type.** The values of the passes join to one element type by the rule of an array literal (section 5.1). Two values without a common type are `S010`, with the text of an array literal.
- **The typed use.** The comprehension has the typed use of the array literal of its values. At a context type `[E; N]`, each value takes its typed use at `E`. A pass count other than `N` is `S010`, as for a literal of another length.
- **No pass.** A comprehension with no pass is the literal `[]`. It waits for a type from its context, as `[]` does today. At a context type `[E; N]`, it gives `N = 0` (section 5.1). A `let` with no context type and no later use that fixes the type is the `S010` of `[]`. Generic code that can have `N = 0` thus writes the type: `let m: [Bool; N] = [comptime for i in 0..N { ... }];`.
- **Effects.** The body has the effects of the same expression in the body of a `comptime for` statement. A call of a helper that declares a register declares one register for each pass. In a structural context or in an arm of a hardware conditional, a comprehension follows the rules of that context (`S016`).

### 3. Dynamic semantics and lowering

A comprehension is pure syntax over two constructs that exist: the loop of `Stmt.ctFor` and the array literal `Expr.array`. The meaning:

```text
[comptime for i in lo..hi { e }]   ==   [e{i := lo}, e{i := lo + 1}, ..., e{i := hi - 1}]
[comptime for i in lo..hi { e }]   ==   []            when hi <= lo
```

`e{i := k}` is the body with the binder bound to the static value `k`. The evaluator runs the passes in order, as the loop does, and it collects the values. It then joins them as the elements of an array literal.

The core IR equals the core IR of the array literal with the same values in the same order. The core IR, its checker, its semantics, and the backend do not change. The loop form of today has one more `let` for each element. The store `x[i] = e` into the `let mut` local gives a `let` of its own (front-end spec, section 7.3). The literal form, and thus the comprehension, has no such `let`. A migrated loop thus loses the `let` of each store. The logic and the names of the ports and the registers stay. A `sec` map pairs ports and registers, not temporaries, so no map line changes.

**The charge.** A comprehension charges as the statement with the same header, plus one element store for each pass. The join charges as the join of an array literal. Section 5.4 of the front-end spec gets the row.

**The evaluation order.** The bounds evaluate first, `lo` then `hi`. Then the passes run in order. Then the join runs. Section 5.2 gets the order.

### 4. The cases of issue #924

- **A field of each element.** `[comptime for i in 0..N { xs[i].f }]`. The form needs no new rule for a field, a selector `.N`, a static index, or `@field`.
- **Nested arrays.** A nested comprehension: `[comptime for i in 0..N { [comptime for j in 0..M { xss[i][j].f }] }]` gives `[[F; M]; N]`.
- **A method or a function of each element.** `[comptime for i in 0..N { xs[i].m() }]` and `[comptime for i in 0..N { f(xs[i]) }]`. A projection form would need a separate rule for each of them.
- **`b::any` and `b::first_valid`.** `b::any([comptime for i in 0..N { requestor[i].keep_clock_enabled }])`. The body of `b::first_valid` takes the data and the flags of its items with two comprehensions. These functions keep their contracts.
- **A computed flag.** `bypass_hit`, `decode`, and the PMP checker build flags from two fields and a value. A projection cannot write them, and a comprehension can.

### 5. Zero width and `N = 0`

- A comprehension over `0..N` with `N = 0` has no pass. It is `[]` at its context type `[E; 0]`. It has no leaf, so it makes no core node.
- `b::any` of `[]` at `[Bool; 0]` gives `false`, as for each value of `[Bool; 0]` today.
- **An argument with an inferred element type.** A comprehension with no pass is `[]`, and `[]` gives `N = 0` but no element type. At N = 0, an argument whose parameter leaves out the element type is `S007`, as `count([])` is today with `T` left out. LSF job 29927899 gives the text "`count` leaves out `T`, but `xs` holds `[]` with no element type" in both front ends. Give the static arguments or a typed `let`: `count(Bool, 0, [])`, or `let m: [Bool; N] = [comptime for i in 0..N { ... }]; count(m)`. The library slice checks each caller of a function with an inferred element type, for example the callers of `data_of`, at N = 0.
- A body that is invalid for each index gives no error when no pass runs. An example is `xs[i]` with a static index out of range. This is the rule of the statement today: `comptime for i in 0..0 { ... }` checks nothing in its body. The style guide adds a sentence on it, because generic code at `N = 0` hides such a body from the check.

### 6. Error codes

No code is new. The rule `arch-codes` sees no change. One case of `S001` is new in section 6.2:

| Code   | Case                             | Message                                                                                   |
| ------ | -------------------------------- | ----------------------------------------------------------------------------------------- |
| `S001` | Comprehension without `comptime` | an array comprehension starts with `comptime for`; write `[comptime for i in 0..N { e }]` |

The case applies at a `for` after a `[`. Each other fault of a comprehension uses the text of the same fault in a `comptime for` statement or in an array literal.

### 7. The style guide and the book

- **The book.** Chapter 5, section "Arrays", gets the comprehension after "An array in a register". Its example `Window` builds `shifted` with one comprehension in place of the `let mut` local. A second example takes the flags of an array of `b::Valid` values.
- **The style guide.** The row of #924 in "Known gaps of the language" goes. The section on records gets the rule: "Build an array with a comprehension, not with a `let mut` local and a loop. Keep a loop only for a pass that writes more than one array." "What a reviewer rejects" gets the line "An array that a `let mut` local builds element by element", next to the line for a record.

### 8. The library

The library slice changes these places in one `refactor(lib)` commit:

| Place                                    | Before                                  | After                                                                              |
| ---------------------------------------- | --------------------------------------- | ---------------------------------------------------------------------------------- |
| `lib/rocket/arbiter.si`, lines 44-50     | Two `let mut` arrays and one loop       | Two comprehensions; the `TODO(#924)` goes                                          |
| `lib/rocket/core.si`, `bypass_hit`       | `let mut matches` and a loop            | One comprehension; the `TODO(#924)` goes                                           |
| `lib/rocket/core.si`, line 752           | `[op0.bypass, op1.bypass]` and two more | `let ops = [op0, op1];` and `[comptime for i in 0..2 { ops[i].bypass }]`; see Open |
| `lib/util/lib.si`, `data_of`, `valid_of` | Two private helpers                     | Removed; the callers use a comprehension                                           |
| `lib/base/lib.si`, `first_valid`         | Two `let mut` arrays and a loop         | Two comprehensions                                                                 |
| `lib/rocket/decode.si`, `decode`         | Two `let mut` arrays and a loop         | Two comprehensions                                                                 |

The other build-ups of `lib/` change too, with one rule. A `comptime for` statement that builds an array stays only when one pass writes two or more arrays from one local value. Two comprehensions would compute that value two times. Each other build-up becomes a comprehension. Thus the comprehension is the one form of an array from an index, and the statement loop is not a second form of it.

## Alternatives considered

- **A projection step `xs[..].f`.** The issue names this form. It is short, and its type is known also at `N = 0`. It covers only a field, a selector, and an index. It does not cover a method, a function, or a computed flag. Thus the language would need a comprehension later for `bypass_hit` and `decode`, and then it has two forms for one concept. Groovy (`xs*.f`), jq (`.[].f`), and PowerShell have such a step. Section "Open" keeps it as a later short form.
- **An implicit broadcast `xs.f`.** An array has no field today, so `xs.f` is free. The form hides the array: a forgotten index gives an array, not an error, where the context accepts one. MATLAB and numpy readers expect it, and hardware readers do not.
- **A library function `b::project("req", xs)`.** It works today in both front ends, with no change of the language (section "What exists today"). The key is a string, so a misspelled field is an `S010` inside the body of `b::project`, not at the call. Each call also copies the whole array into the frame of the call. Thus the core IR gets one `let` for each leaf of each element (probe `p7`). It covers only a field.
- **`map(f, xs)` with a function value.** A function value is the name of a `fn` item, and a field is no function. Each projection then needs a named `fn` for its field and its type. The language has no anonymous function, and this ADR does not add one.
- **A closure or a lambda.** Chisel, Bluespec, Clash, and Rust use one. A closure needs a function type with captures, a rule for the capture of hardware values, and a new form of a function value. The comprehension is the subset that an array needs: a binder over static indices.
- **The SystemVerilog form.** SystemVerilog has no comprehension. Its `for` loop is the form of Silicon today, and its array methods with `with` only reduce.
- **`[for i in lo..hi { e }]` without `comptime`.** It is shorter. Silicon marks each static loop with `comptime`, and a hardware reader can read a bare `for` as a loop of the circuit. One header for the statement and the expression is one rule to learn.
- **A style rule only.** The issue allows it: one helper for each field. It keeps the silent zero of the `let mut` local, and the helpers of `lib/util` show its cost.

## Consequences

- An array that comes from an expression for each index is one expression. A wrong bound is no longer a silent zero: the pass count meets the length of the context type.
- The core IR, the backend, the name maps, and `cargo xtask sec` do not change. A migrated loop loses the `let` of each store. The logic and the names of the ports and the registers stay.
- ADR 0056 uses the comprehension for the reset value of an array of records with a partial reset. Without this ADR, ADR 0056 can write such an array only as a literal with one element for each index.
- The spec changes in sections 5.1, 5.2, 5.4, 5.6, 6.2, and 11.1 of the front-end spec. Section 1 gets a departure line, and the history gets a decision row.
- The Lean front end: `Expr.compr` in `Source/Syntax.lean`, then `Parse`, `Print`, `Resolve`, `Check`, `Eval/Scan`, and `Eval`. `Resolve` gives the binder a scope, as for `ctFor`. `Eval` runs the loop of `ctFor` with a list of values, then the join of `Expr.array`. The proofs of `Source/Proof/ParsePrint/` and `Source/Proof/Fuel/` get the new case. The Lean core does not change.
- The Rust front end: `crates/parse` (`ast.rs`, `expr.rs`, `lower.rs`, `dump.rs`, and `api.txt`), `crates/resolve/src/walk.rs`, `crates/typeck/src/walk.rs`, and `crates/elab`. In `elab`, the evaluator of the loop and of the array literal changes. The code of `elab` stays in the subset of section 4.5.
- `srcgen`: the generator writes some array values as comprehensions over a static range, so `diff-si` meets the form. At `d1629031`, the rule `srcgen-size` counts 24,912 non-test lines in `srcgen` and 34,817 in `elab`: 71.6%, below its ceiling of 83%. The form adds a small part of that margin.
- The book and the style guide change as section 7 says.

**Risks.**

- The proofs of `parse_print` need a new case with a binder in an expression. The match arms have binders today, so the proof has a model.
- A body that no pass runs is not checked. This is the rule of the statement today, and section 5 states it.

**Left out on purpose.**

- A projection short form `xs[..].f` (section "Open").
- A filter, for example `if c` inside the comprehension. The length of an array is static, and a filter with a hardware condition has no static length.
- A comprehension over a list or over the elements of an array, for example `for x in xs`. The index form covers both, and a list is not hardware data.
- A comprehension that builds a list, a tuple, or a record.

## The slices

Each slice stays at or below 1,500 changed lines outside test data. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`).

| Slice | Content                                                                                                                                              | Done criteria and tests                                                                                                                                                                              | Estimate         |
| ----- | ---------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------- |
| 1     | The spec: the sections of "Consequences", prose only. The row of section 6.2 comes with the code.                                                    | `just ci` passes with `doc-sentence-lines`. No file below `lean/`, `crates/`, or `tests/` changes.                                                                                                   | 100 to 200 lines |
| 2     | Acceptance by the owner, done on 2026-12-31 in pull request #995                                                                                     | Only the status line of this ADR changes.                                                                                                                                                            | 1 line           |
| 3     | `feat(lean)`: syntax, parser, printer, resolver, evaluator, proofs, and the row of section 6.2. Then `test(lean)`: the dump pins and `#guard` cases. | `lake build` passes with no `sorry`. The dump of each form matches the spec.                                                                                                                         | 400 to 800 lines |
| 4     | `feat(parse)` and `feat(elab)`: the Rust front end. `test(parse)`: the dump pins. `feat(srcgen)`: the generator form. `test`: the source suites.     | `just ci` passes. Both front ends give equal core text for each new file of `tests/source/run/` and `tests/source/elab/`, also for `N = 0` and for a nested comprehension. `diff-si` meets the form. | 500 to 900 lines |
| 5     | The book and the style guide (section 7), with the rule of the loop of section 8                                                                     | `just ci` passes with `book-examples`.                                                                                                                                                               | 100 to 200 lines |
| 6     | `refactor(lib)`: the places of section 8                                                                                                             | `just ci` passes. The pairs `arbiter_records`, `decode_records`, `rocket_records`, `pmp_records`, and `util_priority_arbiter`, with their mutants, keep their results in `tests/inventory/sec.txt`.  | 100 to 250 lines |

## Open

- **The short form `xs[..].f`.** The owner decided to take it later. It can come as pure syntax over the comprehension: `xs[..].f` is `[comptime for i in 0..N { xs[i].f }]`, with the type `[F; N]` also at `N = 0`. A count after slice 6 decides it: the number of comprehensions in `lib/` whose body is only a field of `xs[i]`.
- **`[op0.bypass, op1.bypass]` in `core.si`.** A literal of two elements is already short. The library slice keeps it when the comprehension over `ops` reads worse, and then the `TODO(#924)` goes with a sentence in the comment.
- **The size of slice 3.** No draft exists. The proof of `parse_print` for a binder in an expression is the largest unknown.

## Decided questions

The owner decided each question on 2026-12-31, and each decision takes the recommendation of the draft.

- **The header of the comprehension.**

  ```text
  (a) statement header: [comptime for i in 0..N { xs[i].f }]
  (b) shorter:          [for i in 0..N { xs[i].f }]
  (c) Python order:     [xs[i].f for i in 0..N]
  ```

  Decided by the owner on 2026-12-31: (a). One header for the statement and the expression is one rule, and `comptime` marks each static loop.

- **The projection `xs[..].f`.** The options were (a) a short form later, after the count of slice 6; (b) a second form now; (c) a library `b::project` instead.

  Decided by the owner on 2026-12-31: (a). The comprehension covers each case of #924, and a short form can come later with no change of semantics.

### The order of ADRs 0055, 0056, and 0057

The three ADRs come in one pull request, and they are independent decisions. The owner decided this order of the implementation on 2026-12-31:

1. **ADR 0055 first.** It is the smallest, and it changes no semantics of a value. ADR 0056 needs it for an array of records of a static length, for example `reg_pmp` of `CSRFile`.
2. **ADR 0056 second.** It gives `lib/rocket` the most. `CSRFile` loses one register and four types. One of them is the pair type `CSRs`, which 59 lines of `csr.si` name today.
3. **ADR 0057 last, or next to ADR 0056.** It touches no other ADR. Its proofs of the pack are the largest risk of the three.

## Decisions that the owner confirmed

- The language gets the array comprehension `[comptime for i in lo..hi { e }]`, with the header of the statement and one expression as its body. Reason: one binder form for each array from an index, with no closure and no new keyword.
- The comprehension is syntax over the loop and the array literal. The core IR does not change. Reason: the core IR has no array node, and the array literal already lowers leaf by leaf.
- A comprehension with no pass is `[]` and takes its type from its context. Reason: the rule of `[]` today, so `N = 0` needs no `comptime if`.
- No projection step `xs[..].f` and no library `b::project` now. Reason: the comprehension covers each case of #924 and the computed flags. The projection step can come later as a short form.
- No error code is new. One case of `S001` is new.
- The slices are the spec, the acceptance, Lean, Rust with `srcgen`, the book and the style guide, and the library.
