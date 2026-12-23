# 43. A call can leave out the static arguments that the types of its other arguments fix

- Status: proposed
- Date: 2026-12-23

## Context

A generic function of the package `base` takes its static arguments at each call: `b::select_or(UInt[8], 3, 2, taps, index, 0)`. The types of `taps` and `index` already fix `T`, `N`, and `W`. A call with only the hardware arguments is `S007` (#719, row 3). [ADR 0042](0042-reinterpret-gives-the-bits-of-each-hardware-data-type.md) moves the bit operations to `base`, and its call form depends on this decision: `b::bits(32, 7, 5, insn)` against `b::bits(7, 5, insn)`. SystemVerilog writes `insn[11:7]`, and Chisel writes `insn(11, 7)`.

Issue #724 asks one question: can a call leave out the static arguments that the types of its other arguments determine, and by which rule?

### The rules of today

| Rule                                                                                                                                                                       | Where                                                       |
| -------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------- |
| A call has one argument for each parameter, else `S007` (pass 4, and pass 5 for a function value).                                                                         | Front-end spec, section 6.1, row `S007`                     |
| The arguments evaluate from left to right, the receiver first. Then each parameter type evaluates, with each earlier parameter bound, and its argument gets its typed use. | Section 5.6; Lean `Eval.call`, `Eval.invoke`, `Call.copyIn` |
| A receiver binds to the first parameter without a written `comptime` mark. The static arguments stay in the parentheses.                                                   | Section 5.6, **Receiver binding**; book chapter 5           |
| A parameter type is a type expression. A later type can read an earlier parameter. Thus `[T; 1 << W]` evaluates after `T` and `W` bind.                                    | Sections 5.3 and 5.6                                        |
| A function is generic when a parameter type or its result type names a parameter. Pass 4 knows this without an evaluation.                                                 | Section 5.1, **Function value**                             |
| A call charges its node and its callee name. Then each argument evaluates, and the copy of each argument charges in the order of the parameters.                           | Cost spec, section C2                                       |

Thus the language has no deduction step. A type is a value of type `Type`, and a call binds it as each other static value.

### What works today

LSF job 26236710 ran these forms in both front ends on `main` at `915cb9e1`. Both front ends gave the same result for each form:

| Form                                                                                               | Result                                                    |
| -------------------------------------------------------------------------------------------------- | --------------------------------------------------------- |
| (a) A wrapper with a fixed width: `fn bits32(comptime LO: Nat, comptime N: Nat, x: UInt[32])`      | Valid                                                     |
| (b) A parameter type from an earlier static parameter: `index: UInt[b::index_width(N)]`            | Valid. The call `sel(UInt[8], 3, taps, index)` has no `W` |
| (c) A parameter type from an earlier hardware parameter: `index: UInt[b::index_width(len(items))]` | Valid                                                     |
| (c) `fn same(x: UInt[8], y: @TypeOf(x)) -> @TypeOf(x)`                                             | Valid                                                     |
| (c) `len(items)` and `@TypeOf(items[0])` in a body                                                 | Valid                                                     |
| (d) The receiver call `taps.sel(UInt[8], 3, index)`                                                | Valid: `sel(UInt[8], 3, taps, index)`                     |
| (d) `taps.b::select_or(UInt[8], 3, 2, index, 0)`                                                   | `S001` "expected `;`" (#719, row 4)                       |
| A parameter without a type, as `anytype` of Zig: `fn g(x) -> Bool`                                 | `S001` "expected `:`"                                     |
| `b::select_or(taps, index, 0)`                                                                     | `S007` "`b::select_or` takes 6 argument(s), but it has 3" |
| `b::select_or(UInt[8], 3, 3, taps, index, 0)` with a 2-bit `index`                                 | `S010` "expected UInt[3], but the value is UInt[2]"       |

The forms (b) and (c) remove a static parameter that an earlier parameter fixes. They never remove the first one: the type of the first hardware parameter must name `T`, `N`, or `W`, and the call must give it. The wrapper (a) removes the width only for one width. Thus no form of today gives `b::bits(7, 5, insn)` for each width.

### Prior art

- **Zig.** A `comptime` parameter is explicit. Only an `anytype` parameter takes the type of its argument, and the body reads it with `@TypeOf`. The signature then does not check the argument.
- **C++.** Template argument deduction matches each parameter type with its argument type. A parameter under an expression, for example `std::array<T, (1 << W)>`, is a non-deduced context. The compiler never inverts a function.
- **Rust.** Full unification over the function body, and the turbofish `f::<T>()` gives the arguments.
- **SystemVerilog.** A module parameter is explicit or has a default. A port connection does not fix it.
- **Chisel.** A width is a value of the Scala program, so a function reads `x.getWidth` and has no static parameter.

## Decision

### Whether: deduction by matching, with no solver

A call can leave out its inferable static parameters (option U). The front end gets their values by a match of each parameter type with the type of its argument. It never solves an equation. Reasons:

- The decoder, the bus, and the library need it at each call. The forms of today cannot remove the first width.
- The signature stays the contract. `[T; N]` and `UInt[W]` stay types that the call checks, so the errors stay at the call with their texts of today.
- Each declaration and each call of today stays valid, with the same meaning and the same charges.
- The match is one pass in a fixed order. Both front ends charge the same fuel, and Lean defines it as a structural function.
- A type stays a static value. The rule only gives a value to a static parameter. It adds no new kind of parameter.

### Which parameters are inferable

- A **deducible position** of a type expression is the expression itself, and recursively each part of these forms:
  - the element type and the length of `[T; N]`;
  - the width of `UInt[W]` and `SInt[W]`;
  - each element of a tuple type;
  - each argument of a struct specialization, such as `T` of `Valid[T]`.
- A **source** is a parameter without a written `comptime` mark. Only a source gives values.
- A parameter `P` with a written `comptime` mark is **inferable** when the bare name `P` is a deducible position of the type of a source. The resolver knows this, as it knows that a function is generic.
- A name under an operator, a call, a builtin, or another type form is not in a deducible position. Thus `W` of `[T; 1 << W]` and `N` of `UInt[index_width(N)]` are not deduced there.
- A parameter that only the result type or a computed position names stays explicit. Examples are `LO` and `N` of `bits`, and `N` of `index_to_onehot`.

### The algorithm

A call is in the **short form** when it gives one argument for each parameter that is not inferable. The steps 1, 2, and 7 are the steps of today:

1. The call charges its node and its callee name.
2. The arguments evaluate in their order, the receiver first.
3. The number of arguments selects the form: one for each parameter (the full form), or the short form. Another number is `S007`.
4. In the short form, the walk takes each source in the order of the parameters. It matches the type expression of the source with the type of its argument.
5. The walk charges 1 for each node of a type expression before it visits the node. It visits the parts of a node only when the argument part has the same form. At a bare name of an inferable parameter that has no value yet, it binds the part of the argument type. Another form ends the walk of that node with no error.
6. An inferable parameter that has no value after the last source is `S007` at the call.
7. The parameters bind in their order, as today. Each parameter type evaluates, and each argument gets its typed use. An inferred parameter gets its typed use at its declared type, as a written argument does, and its copy charges then.

These rules fix the details of step 5:

- **A value with no fixed type.** A static integer has no finite type before its typed use. Thus the literal `0` at `default: T` fixes no `T`, and step 7 converts it after `items` fixed `T`.
- **First source wins.** Each inferable parameter takes its value from its first deducible occurrence in a source whose argument part has a fixed type. Step 7 then checks each other occurrence by the typed use of today. Thus a second source of another type gives the `S010` of today, for example "expected UInt[8], but the value is UInt[16]".
- **Two phases.** A computed position is only checked, never solved. `select` gets `W` from `index: UInt[W]`, and step 7 then checks `items` at `[T; 1 << W]`.
- **Implicit read.** A register or a wire argument gives the data type that its typed use reads (section 9.2). Thus `b::update(words, index, value, enable)` deduces from a register array.
- **The bound value.** A width or a length binds as the static integer that a literal gives. A type binds as a value of type `Type`. A struct argument binds as the converted argument of the specialization.

The text of `S007` in step 6 names the parameter, its first source, and the fix, by [ADR 0022](0022-normative-message-texts.md). For example: "`b::select` leaves out `W`, but `index` is a static integer with no width: give each static argument, as in `b::select(T, W, items, index)`". The text of step 3 names both numbers: "`b::select_or` takes 6 argument(s), or 3 without `T`, `N`, and `W`, but it has 4".

Examples of the rule on the functions of `base` and of ADR 0042. The table leaves out the types of the static parameters:

| Signature                                                                                  | Inferable     | Short call                     |
| ------------------------------------------------------------------------------------------ | ------------- | ------------------------------ |
| `select(comptime T, comptime W, items: [T; 1 << W], index: UInt[W])`                       | `T`, `W`      | `b::select(items, index)`      |
| `select_or(comptime T, comptime N, comptime W, items: [T; N], index: UInt[W], default: T)` | `T`, `N`, `W` | `b::select_or(taps, index, 0)` |
| `index_to_onehot(comptime N, comptime W, index: UInt[W]) -> [Bool; N]`                     | `W`           | `b::index_to_onehot(8, index)` |
| `bits(comptime W, comptime LO, comptime N, x: UInt[W]) -> UInt[N]`                         | `W`           | `b::bits(7, 5, insn)`          |
| `cat(comptime A, comptime B, a: UInt[A], b: UInt[B]) -> UInt[A + B]`                       | `A`, `B`      | `b::cat(a, c)`                 |
| `f(comptime W: Nat, x: UInt[W + 1])`                                                       | None          | `f(7, x)` only                 |
| `resize(T, x)` and each other prelude function                                             | None          | Unchanged                      |

### The call syntax: all or none, by the number of arguments

A call gives each inferable parameter or none of them. The number of arguments tells which, so the rule adds no syntax:

- The full form stays valid. A call can thus give `T` to convert a literal, for example `b::select_or(UInt[8], 3, 2, [1, 2, 3], index, 0)`.
- The short form gives the other parameters in their order. `b::bits(7, 5, insn)` binds `LO` and `N`, then `x`.
- A receiver call counts its receiver. A receiver binds to a parameter without `comptime`, and an inferable parameter has the mark. Thus `taps.f(index, 0)` and `taps.f(UInt[8], 3, 2, index, 0)` are both valid for a local generic `f`.
- Pass 4 knows the inferable set, so it maps each argument to its parameter. It keeps its checks of the number of arguments and of static positions (`S005`).
- A function without an inferable parameter has one form, so its calls do not change.

Migration: no source changes its meaning. The book, the tests, and `lib/base` stay valid. The library tests and the book examples change to the short form in their own commits. The statement "the language does not infer the width" of chapter 3 and of `lib/base/README.md` changes.

### Scope

- **Functions.** Each `fn` and each `comptime fn`, by a name or by a package path. A generic function is not a value, so a call through a function value has no short form.
- **Instances.** No. `instance u = M(args)` binds its static arguments before the body declares the ports, so no type of a hardware argument exists there. The top selection takes literals and stays unchanged.
- **Struct constructors.** No. `Valid(x, f)` stays `S007`, and `Valid[UInt[8]](x, f)` stays the form. A struct use names its specialization before its fields evaluate. A later ADR can add it with evidence.
- **The receiver call with a package path.** Unchanged: `taps.b::select(...)` stays `S001`. #719 row 4 decides it.

### Cost by layer

| Layer          | Change                                                                                                                        | Risk                                                                                              |
| -------------- | ----------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------- |
| Front-end spec | The terms and the steps above in section 5.6, the row `S007`, two texts in section 6.2, and the decision row F78              | None                                                                                              |
| Cost spec      | The charge of step 5 in section C2                                                                                            | None                                                                                              |
| Lean           | The inferable set in `Resolve`, the two forms in `Check`, the walk before `invoke` in `Eval`, and unit tests                  | The `Follows` lemmas `call_f` and `invoke_f` of `Proof/Fuel.lean`, and one new lemma for the walk |
| Rust           | The same in `resolve`, `typeck`, and `elab`, inside the subset of the rule `elab-subset`                                      | The arity checks of `typeck/src/walk.rs`                                                          |
| `srcgen`       | A helper with a source type `UInt[W]` or `[T; N]`, called in both forms                                                       | The size rule `srcgen-size`                                                                       |
| Tests          | New files for the short form, each `S007` text, a literal source, a computed position, a register source, and a receiver call | None: no file of today changes its result                                                         |
| Book, library  | Chapters 3, 5, and 10, `lib/base/README.md`, and the calls of the suite `lib`                                                 | The rule `book-examples` couples a chapter to its files                                           |

The grammar does not change, so `Parse`, `Print`, and the proof `parse_print` do not change. A short call and its full form give the same `.sil` and `.names`. Only the fuel differs. This equality is the oracle of `srcgen` for the new form.

The slices come in this order. Each is below 1,500 changed lines, and no commit touches `lean/` and `crates/` together:

1. **Spec.** The front-end spec, the cost spec, and the decision row F78.
2. **Lean.** The inferable set, the two forms, the walk, the fuel lemma, and the unit tests.
3. **Rust.** `resolve`, `typeck`, and `elab`, then the new source tests in a test-only commit.
4. **`srcgen`.** Both forms of a call, with the oracle "same `.sil`".
5. **Library and book.** The suite `lib` and the book examples in test-only commits, then the chapters and the README.

## Proposed source

The examples show the proposed form. No tool accepts it yet, so they are `text` blocks.

`select_or` of `tests/source/lib/base/select_or.si`. The literal `7` takes the type of `four`:

```text
y := b::select_or(UInt[8], 5, 3, five, index, default);
exact := b::select_or(SInt[4], 4, 2, four, resize(UInt[2], index), 7);
// becomes
y := b::select_or(five, index, default);
exact := b::select_or(four, resize(UInt[2], index), 7);
```

`select` of `tests/source/lib/base/select.si`. `W` comes from `index`, and step 7 checks the length `16`:

```text
entry := b::select(UInt[8], 4, table, deep);
// becomes
entry := b::select(table, deep);
```

`index_to_onehot` of `tests/source/lib/base/generic_1.si`. `N` is only in the result type, so it stays:

```text
onehot := b::index_to_onehot(N, W, index);
// becomes
onehot := b::index_to_onehot(N, index);
```

The decoder of ADR 0042:

```text
let rd = b::bits(32, 7, 5, insn);
let imm_i = reinterpret(SInt[12], b::bits(32, 20, 12, insn));
let negative = b::bit(32, 31, insn);
let word = b::cat(12, 1, b::cat(8, 4, b::cat(2, 6, b::cat(1, 1, p, q), r), s), z);
// becomes
let rd = b::bits(7, 5, insn);
let imm_i = reinterpret(SInt[12], b::bits(20, 12, insn));
let negative = b::bit(31, insn);
let word = b::cat(b::cat(b::cat(b::cat(p, q), r), s), z);
```

`update` on a register array of `tests/source/lib/base/update.si`. The register gives its data type:

```text
words := b::update(UInt[8], 3, 2, words, index, value, enable);
deltas := b::update(SInt[8], 3, 8, deltas, far, offset, enable);
// becomes
words := b::update(words, index, value, enable);
deltas := b::update(deltas, far, offset, enable);
```

## Consequences

- The suite `lib` has 66 calls of `base` with 136 static arguments. The short form removes 128 of them. Only the `N` of `index_to_onehot` stays.
- A call of a bit operation of ADR 0042 has the length of the SystemVerilog and Chisel forms. No prelude builtin is necessary for `bits` and `cat`.
- A reader of a short call sees fewer numbers. The signature in the library shows the deduced parameters, and an error names them.
- The order "static parameters first" of `lib/base/README.md` stays a convention. A parameter type reads only earlier parameters, so a static parameter comes before its sources.
- The rule adds one term to `CONTEXT.md`: "inferable parameter".

## Alternatives considered

- **(N) No inference.** The library keeps each static argument. The cost is 136 numbers and types in the 66 calls of the suite. Each `bits` call also gives the width, and each `cat` call a sum of widths. The forms (a) to (c) cannot remove the first width. ADR 0042 then keeps the width at each call, or a later ADR adds `bits` and `cat` as builtins.
- **(Z1) A parameter with the type of its argument, as `anytype` of Zig.** `fn bits(comptime LO: Nat, comptime N: Nat, x: anytype)` with `@TypeOf(x)` in the body. The form (c) shows that a later type can already read `@TypeOf(x)`. But the signature no longer checks `x`, so a wrong argument fails in a `static_assert` of the library. That error is at the line of the package, not of the call (#719, row 10). Each call of today breaks, because `T`, `N`, and `W` stop being parameters.
- **(Z2) A binder in a type: `items: [?T; ?N]`.** A new token and a second way to declare a static parameter. A call can no longer give `T` to convert a literal. The grammar, `Print`, and `parse_print` change.
- **(U2) Full unification.** It solves `1 << W = 8` and a result type from its use. It needs a solver with an order that both front ends charge alike, and Lean must prove it. The match above gives the same call sites in the library with no solver.
- **Named static arguments: `b::bits(LO = 7, N = 5, insn)`.** A new syntax for one use, and the language has no named arguments elsewhere.
- **Static parameters in brackets: `fn select[T, W](items: [T; 1 << W], index: UInt[W])`, called as `b::select[UInt[8], 2](items, index)`.** It matches `Valid[T]` and `UInt[W]`, so a specialization takes brackets and a call takes values. But each generic function, each call, the receiver rule, and the module parameters of `Counter(8)` change. `f[8]` is an index of a function today (`S007`). A bracket list still needs the rule "all or none" for `bits[7, 5](insn)`. Thus the brackets add syntax and do not remove the omission rule.

## Out of scope

These items are out of scope:

- The inference of a result type from its use.
- Default values of parameters.
- Overloads.
- Implicit conversions. A deduced type gets no conversion beyond the typed use of today.
- The receiver call with a package path (#719, row 4).
- A deducible position in a handle type, a list type, or a function type. A later ADR can add one when a library needs it.

## Decisions that the owner must confirm

- Option U: deduction by matching in deducible positions, with no solver. Reason: the library needs it at each call, and the signature stays the contract.
- All or none, by the number of arguments, with no new syntax. Reason: each call of today keeps its meaning, and the grammar and its proof do not change. The bracket form is the real alternative.
- The first source wins, and step 7 checks the other occurrences with the `S010` of today. Reason: one pass, and no new error text for a conflict.
- A deduction that finds no value is `S007` at the call, with no new code. Reason: the fix is the full form, as for each other `S007` of a call.
- Functions only. Instances, struct constructors, and the top selection keep their forms. Reason: no type of a hardware argument exists at an instance, and a struct use names its specialization first.
