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
| A function is generic when it has a `comptime` parameter, or when a parameter type or its result type names a parameter. Pass 4 knows this without an evaluation.          | Section 5.1, **Function value**                             |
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
- **Rust.** Unification over the body of the caller, with the expected result type. The turbofish `f::<T>()` gives the arguments.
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
- A parameter that no source names in a deducible position stays explicit. Examples are `LO` and `N` of `bits`, and `N` of `index_to_onehot`.

### The algorithm

A call is in the **short form** when it gives one argument for each parameter that is not inferable. The **first source** of an inferable parameter `P` is the first source whose type has `P` in a deducible position. The steps 1, 3, and 7 are the steps of today:

1. The call charges its node and its callee name.
2. The number of arguments selects the form before the arguments evaluate, because the `mut` actuals of step 3 need the parameter of each argument. The form is the full form or the short form. Pass 4 rejects another number with `S007`. The evaluator checks the number again only as a defense: the arguments evaluate, and then the call is `S007`.
3. The arguments evaluate in their order, the receiver first.
4. In the short form, the walk takes each source in the order of the parameters. It matches the type expression of the source with the type of its argument.
5. The walk charges 1 for each deducible position that it visits, before the visit. It reads only the type metadata and charges nothing else. It visits the parts of a position only when the argument part has the same form. At a bare name of an inferable parameter that has no value yet, it binds the argument part if that part is fixed. Another form ends the walk of that position with no error. An `S015` of the walk is at the call. The walk visits each source, also a source whose type names no inferable parameter, and it does not stop when each parameter has a value. This fixes the fuel: each source charges at least 1.
6. An inferable parameter that has no value after the last source is `S007` at the call.
7. The parameters bind in their order, as today. Each parameter type evaluates, and each argument gets its typed use. An inferred parameter gets its typed use at its declared type, as a written argument does, and its copy charges then.

A part of an argument type is **fixed** when no typed use can change it. The **integer flag** marks `Int` and `Nat`, also as an element type of an array, a tuple, or a list. A part with the integer flag, a part of a type with the handle flag, and a `[]` that waits for its type are not fixed. A struct, an enum, and a function type do not pass the integer flag on, so they are fixed. The integer flag is a new flag of the type metadata. A type constructor computes it with no charge, as it computes the function flag and the enum flag, so it changes no charge. A static integer has the type `Int` (section 5.6), also as the value of a `Nat` local:

| Argument at `x: T`                 | `T`                                  |
| ---------------------------------- | ------------------------------------ |
| A hardware `UInt[8]`, `UInt[8](3)` | `UInt[8]`                            |
| `true`, `"text"`                   | `Bool`, `String`                     |
| `0`, a `Nat` local, `[1, 2]`       | No value                             |
| `(1, true)`                        | No value. At `x: (A, B)`: `B = Bool` |
| `[UInt[8](1), 2, 3]`               | `[UInt[8]; 3]`. At `x: [E; N]`: both |
| `[]`                               | No value. At `x: [E; N]`: `N = 0`    |
| A register, a wire, an own output  | Its data type (section 9.2)          |
| An array `[r, s]` of registers     | No value. At `x: [E; N]`: `N = 2`    |
| A memory, an instance, a domain    | No value                             |

These rules fix the other details of step 5:

- **The first fixed part wins.** Each inferable parameter takes its value from its first deducible occurrence in a source whose argument part is fixed. Step 7 then checks each other occurrence by the typed use of today.
- **Two phases.** A computed position is only checked, never solved. `select` gets `W` from `index: UInt[W]`, and step 7 then checks `items` at `[T; 1 << W]`.
- **A `mut` actual.** It gets no typed use, so its place type is fixed, also `Nat` and `Int` (section 5.6).
- **The bound value.** A width, a length, and an integer argument of a struct specialization bind as a static integer, as a literal does. A type binds as a value of type `Type`. Another struct argument binds as the converted argument of the specialization. Thus `fn f(comptime W: Nat, x: P[W])` with `struct P(comptime W: UInt[4])` gets `W = 3` from `P[3]`, as the full call `f(3, x)` does.
- **Same form.** A tuple matches only a tuple with the same number of elements. A struct form matches only a record of the same struct.
- **Handles.** Only a whole register, wire, or own output gives its data type. A part with the handle flag is not fixed, so an array of registers gives only its length.

### The texts

By [ADR 0022](0022-normative-message-texts.md), each text names a fix that works for its case. `{f}` is the callee as the source writes it, `{P}` a parameter, `{q}` its first source, and `{t}` a type. `{a}` is the argument of `{q}` in the form of the texts of slice 3b, and `{pt}` is the parameter type of `{q}` in its source form. `{decl}` is always the plain call with the parameter names of the declaration, also for a receiver call, for example `b::select(T, W, items, index)`:

| Error                                                | Text                                                                                                                                |
| ---------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------- |
| `S007`, step 2, another number                       | "`{f}` takes {n} argument(s), or {m} without {Ps}, but it has {k}; pass one argument for each parameter, or leave out exactly {Ps}" |
| `S007`, step 6, a static integer at `P`              | "`{f}` leaves out `{P}`, but `{q}` has a static integer there, with no type; give each static argument, as in `{decl}`"             |
| `S007`, step 6, a handle at `P`                      | "`{f}` leaves out `{P}`, but `{q}` has the type {t}, which fixes no `{P}`; give each static argument, as in `{decl}`"               |
| `S007`, step 6, `[]` at `P`                          | "`{f}` leaves out `{P}`, but `{q}` holds `[]` with no element type; give each static argument, as in `{decl}`"                      |
| `S007`, step 6, another form above `P`               | "`{f}` leaves out `{P}`, but `{q}` gets {a}, which does not have the form `{pt}`; pass a value of the form `{pt}` as `{q}`"         |
| `S010`, step 7, at a type with an inferred parameter | "expected {e} (`{P}` = {v} from `{q}`), but the value is {t}; give a value of {e}, or give each static argument, as in `{decl}`"    |

`{n}` and `{m}` are the counts of the full and the short form, and `{k}` is the count of the call. `{Ps}` lists the inferable parameters, for example "`T`, `N`, and `W`". A function without an inferable parameter keeps the text of today. A text of step 6 depends on the part at `P`. When a form above `P` does not match, the walk does not reach `P`. The full form fails there too, so the text names the form of the parameter. When the walk reaches `P` with a part that is not fixed, the full form takes the argument. So the text names the full form. The `S010` variant names an inferred parameter of the failing parameter type, with its value `{v}` and its source `{q}`. It is the first one in parameter order whose source is another parameter. When none exists, it is the first one. For example, `b::select(items, index)` with 16 hardware elements and `index: UInt[3]` gives `` expected [UInt[8]; 8] (`W` = 3 from `index`), but the value is hardware [UInt[8]; 16]; give a value of [UInt[8]; 8], or give each static argument, as in `b::select(T, W, items, index)` ``.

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

- The full form stays valid. The counts of the two forms differ by the number of inferable parameters, at least 1. The language has no default values and no variadic parameters. Thus no count is ambiguous. A call can give `T` to convert a literal, for example `b::select_or(UInt[8], 3, 2, [1, 2, 3], index, 0)`.
- The short form gives the other parameters in their order. `b::bits(7, 5, insn)` binds `LO` and `N`, then `x`.
- A receiver call counts its receiver. A receiver binds to a parameter without `comptime`, and an inferable parameter has the mark. Thus `taps.f(index, 0)` and `taps.f(UInt[8], 3, 2, index, 0)` are both valid for a local generic `f`, and `insn.bits(7, 5)` is valid for a local `bits`.
- To give one type by hand without the full form, annotate the argument, for example `[UInt[8](1), 2, 3]`.
- Pass 4 knows the inferable set, so it maps each argument to its parameter. It keeps its checks of the number of arguments and of static positions (`S005`).
- A function without an inferable parameter has one form, so its calls do not change.

Migration: no source changes its meaning. The book, the tests, and `lib/base` stay valid. The library tests and the book examples change to the short form in their own commits. The statement "the language does not infer the width" of chapter 3 and of `lib/base/README.md` changes.

### Scope

- **Functions.** Each `fn` and each `comptime fn`, by a name or by a package path. A generic function is not a value, so a call through a function value has no short form.
- **Instances.** No, by YAGNI. `instance u = M(args)` takes only static arguments, and the ports come later in the body, so a port type cannot fix a parameter. A typed static argument could, but no library needs it. The top selection takes literals and stays unchanged.
- **Struct constructors.** No. `Valid(x, f)` stays `S007`, and `Valid[UInt[8]](x, f)` stays the form. A struct use names its specialization before its fields evaluate. A later ADR can add it with evidence.
- **The receiver call with a package path.** Unchanged: `taps.b::select(...)` stays `S001`. #719 row 4 decides it.

### Cost by layer

| Layer          | Change                                                                                                                        | Risk                                                                                              |
| -------------- | ----------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------- |
| Front-end spec | The steps above in section 5.6, the row `S007`, the texts in section 6.2, and row F78 of the history (H2)                     | None                                                                                              |
| Cost spec      | The charge of step 5 in section C2                                                                                            | None                                                                                              |
| Lean           | The inferable set in `Resolve`, the two forms in `Check`, the walk before `invoke` in `Eval`, and unit tests                  | The `Follows` lemmas `call_f` and `invoke_f` of `Proof/Fuel.lean`, and one new lemma for the walk |
| Rust           | The same in `resolve`, `typeck`, and `elab`, inside the subset of the rule `elab-subset`                                      | The arity checks of `typeck/src/walk.rs`                                                          |
| `srcgen`       | A helper with a source type `UInt[W]` or `[T; N]`, called in both forms                                                       | The size rule `srcgen-size`                                                                       |
| Tests          | New files for the short form, each `S007` text, a literal source, a computed position, a register source, and a receiver call | None: no file of today changes its result                                                         |
| Book, library  | Chapters 3, 5, and 10, `lib/base/README.md`, and the calls of the suite `lib`                                                 | The rule `book-examples` couples a chapter to its files                                           |

The grammar does not change, so `Parse`, `Print`, and the proof `parse_print` do not change. No theorem statement of section 10.3 changes. A call frame is `<fn>$<k>c`, and `k` counts the call nodes of the body in pre-order (section 7.3). Thus a static argument with a call node, as `b::index_width(4)`, moves the frame names of later calls. A short call gives the same `.sil` and `.names` as its full form when the static arguments of the full form hold no call node. Only the fuel differs. This equality, for exactly such full forms, is the oracle of `srcgen`.

The slices come in this order. Each is below 1,500 changed lines, and no commit touches `lean/` and `crates/` together:

1. **Spec.** The front-end spec, the cost spec, and the decision row F78 of `doc/design/2026-12-23-frontend-history.md`.
2. **Lean.** The inferable set, the two forms, the walk, the fuel lemma, and the unit tests.
3. **Rust.** `resolve`, `typeck`, and `elab`, then the new source tests in a test-only commit.
4. **`srcgen`.** Both forms of a call, with the oracle "same `.sil`" for a full form with no call node in its static arguments.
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
- **Static parameters in brackets at the call: `b::select[UInt[8], 2](items, index)`.** This stays open for a later ADR. `f[8](x)` already parses as an index and a call, as `P[8](x, y)` does, so it needs no grammar change and no change of a declaration. Only `x.f[T](a)` needs grammar. Today `f[...]` on a function is `S007`, so the arity form of this ADR does not close the door. The form matches the struct form `P[8](x, y)`, but not the module form `Counter(8)`. It still needs "all or none" for `bits[7, 5](insn)`, and it gives a second spelling of each full call.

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
- All or none, by the number of arguments, with no new syntax. Reason: each call of today keeps its meaning, and the grammar and its proof do not change. Brackets at the call stay open for a later ADR.
- The first fixed part wins, and step 7 checks the other occurrences. A conflict is `S010` with a variant text that names the inferred parameter and its source. Reason: one pass, and the user sees where a value that they did not write comes from.
- A deduction that finds no value is `S007` at the call, with three texts and no new code. Reason: the fix is the full form, as for each other `S007` of a call.
- Functions only. Instances, struct constructors, and the top selection keep their forms. Reason: YAGNI. The library needs only function calls now, and a struct use names its specialization first.
