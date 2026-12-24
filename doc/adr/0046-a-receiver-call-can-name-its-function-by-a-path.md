# 46. A receiver call can name its function by a path

- Status: proposed
- Date: 2026-12-24

## Context

The receiver call `x.f(a)` names its function only by a bare name. The name resolves in the item scope of the file, then in the prelude (front-end spec, section 5.6). Thus a function of a package has no receiver form. `insn.b::bits(7, 5)` and `taps.b::select(index)` are `S001` (#719, row 4). A user of the library `base` must write `b::bits(7, 5, insn)`.

A review of `base` (#749) found that the receiver form is the better form for a chain of calls. It also counts this limit among the three limits that matter most for a port of real designs, for example Rocket of Chipyard. A chain of package calls today reads from the inside out:

```text
let funct3 = b::bits(0, 3, b::bits(12, 3, insn));
```

### What works today

The Rust front end ran these sources on `main` at `84bb729b`. Each file has `import base as b;`. The Lean resolver (`Resolve.method`) and the Lean parser (`Parse.suffixes`) have the same rules:

| Form                                                                                                                    | Result                                                                                                                           |
| ----------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------- |
| `rd := b::bits(7, 5, insn);`                                                                                            | Valid                                                                                                                            |
| `rd := insn.b::bits(7, 5);`                                                                                             | `S001` "expected `;`" at the `::`                                                                                                |
| `y := insn.std::prelude::resize(UInt[64]);`                                                                             | `S001` "expected `;`" at the first `::`                                                                                          |
| `import base::bits as bits;`                                                                                            | `S004` "an import names one dependency in this slice, not a path"                                                                |
| `const f = b::bits;`                                                                                                    | `S001` "expected `:`". A generic function is no value in any case (#719, row 8)                                                  |
| A wrapper `fn bits(comptime W: Nat, comptime LO: Nat, comptime N: Nat, x: UInt[W])` in the file, then `insn.bits(7, 5)` | Valid                                                                                                                            |
| `rd := insn.b(7, 5);`                                                                                                   | `S003` "`b` is not a function; a receiver call `a.f()` needs a function `f`, so write `b(a)` to call a type or a function value" |

Thus the language cannot bring a package function into scope under a bare name. An `import` binds only a package, and a path of more parts is `S004` "until source namespaces come" (section 5.6, slice 5). The only way to a receiver form is a wrapper in each file, which repeats the signature of each function.

The last row shows a second fault. The fix `b(a)` is false: an import alias is no value. The text is false for a module and for a constant of type `Int` too, which `tests/source/check/s003_method_module.si` and `s003_method_constant.si` pin. [ADR 0022](0022-normative-message-texts.md) asks for a fix that works.

### The rules of today

| Rule                                                                                                                                      | Where                                                                                               |
| ----------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------- |
| `x.m(args)` calls the function `m`. `m` resolves in the item scope, then in the prelude, and never to a local.                            | Section 5.6, **Receiver calls**                                                                     |
| The receiver binds to the first parameter of `m` without a written `comptime` mark.                                                       | Section 5.6, **Receiver binding**                                                                   |
| "`x.m(args)` still names a function of the file or of the prelude. A function of a dependency needs `a::f(x)`."                           | Section 5.6, slice 5, **Receiver calls**                                                            |
| A path resolves its first part by the ordinary scoping. An import alias gives a `pub` item of its package, and an enum gives a variant.   | Section 5.6, slice 5, **Paths**                                                                     |
| A receiver call counts its receiver. A short call leaves out each inferable parameter, and the receiver never binds to one.               | [ADR 0043](0043-a-call-can-leave-out-the-static-arguments-that-argument-types-fix.md), **Receiver** |
| A receiver call charges as the call that it binds to: its node 1, its function name 1. A path `a::x` charges 1 for its node.              | Cost spec, **Receiver calls** and C2                                                                |
| "A receiver call is only a way to write a call. The language has no methods and no classes. The type of the receiver does not select it." | Book, chapter 5                                                                                     |

The book defines the receiver call as a second spelling of a plain call. The callee of a plain call is a name or a path. The callee of a receiver call is a name only. Thus the form of the call and the form of the name depend on each other today, and no rule gives a reason.

### Prior art

- **D and Nim.** Uniform function call syntax: `x.f(y)` is `f(x, y)`, and the ordinary lookup at the call finds `f`. In D, a module path after the dot reads as a member access, so a qualified function has no dot form.
- **Lean 4.** Generalized field notation: `x.f` with `x : T` finds `T.f` in the namespace `T`. Each file can add to a namespace. `x |>.f` and `f <| x` are other spellings.
- **Rust.** A method comes from an `impl` block of the type of the receiver or from a trait in scope. A free function of a module has no dot form. `Trait::f(x)` is the qualified call.
- **Zig.** `x.f()` finds `f` only among the declarations of the type of `x`. A function of another file has no dot form, so users write `b.f(x)`.
- **Koka.** The dot is syntax for a call with the receiver first. Overloading on the types selects among functions of one name.
- **F#, Elixir, Gleam.** A pipe `x |> f(y)` inserts `x` as an argument of `f`, the last argument in F# and the first in Elixir and Gleam.

## Decision

### Option A: a path after the dot

The function of a receiver call is a name or a path. `x.p(args)` is the plain call `p(...)` with the receiver bound by the rule **Receiver binding**, for each name or path `p` to a function:

```text
let rd = insn.b::bits(7, 5);                 // b::bits(7, 5, insn)
let funct3 = insn.b::bits(12, 3).b::bits(0, 3);
let y = taps.b::select_or(index, 0);         // b::select_or(taps, index, 0)
let wide = insn.std::prelude::resize(UInt[64]);
```

Reasons:

- **One concept for each thing.** The call form and the name form become independent. A receiver call takes each name or path to a function, so the rule "`x.p(a)` is a call of `p`" has no exception for packages.
- **No new concept.** The language gets no keyword, no token, no new item kind, and no namespace for a type. The resolver reuses the path rule of the plain call, so each path error keeps its text and position.
- **Errors at the right place.** The resolver (pass 3) finds the function before any type is known. An error is at the path in the source of the caller, as for `b::f(x)` today.
- **The library is not second class.** A function of `base` joins a chain as a function of the file does.
- **It closes nothing.** An item import and a lookup by the type of the receiver stay open (see **Alternatives**). With either, the path form stays the form that names the package of the function.

### Grammar

A receiver call gets a second callee form. The postfix rules of an expression become:

```text
postfix  = primary, { "(", [ arguments ], ")" | "[", arguments, "]" | ".", DEC | ".", member } ;
member   = IDENT, [ [ "::", IDENT, [ "::", IDENT ] ], "(", [ arguments ], ")" ] ;
```

- This deviates from the v0.1 grammar of `doc/reference/SILICON_GRAMMAR.ebnf`, whose postfix rule has only a name or a number after the dot. The front-end spec records the deviation, as for its other deviations.
- A `member` without a path and without `(` is a field. A `(` right after the name of a `member` always starts the arguments of a receiver call, never a call of the field. Thus `x.f(a)` has one parse.
- After `.` and a name, the token `::` selects the path form. Today no form continues after a postfix with `::`, so each source that parses today keeps its tree.
- The path has two or three parts, as a path in an expression has: `a::f`, `a::E::V`, and `std::prelude::f`.
- A fourth part is `S004` "Path of four parts" at the third `::`, as for each path.
- A missing name after `::` is `S001` "expected a name", as at the variant name of a path.
- The parser reads the whole path, then needs `(`. Another token is `S001` `` expected `(` `` at that token. Thus `x.b::f` and `x.b::f[3]` are `S001`.
- A selector stays a number. `t.0::f(x)` stays `S001` at the `::`.
- `(x.f)(args)` stays the call of a field. No field form gets a path.

The AST node `method` gets a callee: a name, as today, or a path with the fields of the node `path`. The dump writes a name as today and a path as a `(path ...)` node, for example `(method (name "insn") (path "b" "bits") ((num 7) (num 5)))`. `Print` writes `insn.b::bits(7, 5)`. The theorem `parse_print` covers the new form.

### Resolution

The resolver takes a receiver call in this order. Steps 1, 2, 5, and 6 are the steps of today:

1. The call gets its call site. Call sites count in pre-order, so the call comes before its receiver (section 7.3).
2. The receiver resolves.
3. The callee resolves:
   - A name resolves as today: in the item scope, then in the prelude, never to a local. A name that the item scope and the prelude do not declare is `S003` at the name. When the ordinary scoping at the call finds a declaration of the name, the text is row 8 (`s003_method_local.si`). Else it is the text of an undeclared name, as today (`s003_method_unknown.si`).
   - A path resolves as the callee path of a plain call. Its first part resolves by the ordinary scoping, so a local or a parameter with the name of an import alias shadows the alias. An import alias gives a `pub` item of its package, `std::prelude::f` gives a prelude item, and an enum gives a variant.
   - Each error of a path keeps its code, its text, and its position. These are "Unknown dependency", "No item in the package", "Private item", "Path without an enum", the paths of `std`, and the variant texts.
4. The target must be a function: a `fn` item, a `comptime fn` item, or a prelude function. Else the call is `S003` (**Texts**, below). This check replaces the module check of a path. Thus a path to a module gets the receiver text, not the module text of a path. Step 4 runs only when step 3 resolves without an error, so the error of a path is the error of the call.
5. The receiver binds to the first parameter of the target without a written `comptime` mark. If each parameter has the mark, pass 4 reports `S007`, as today.
6. The explicit arguments resolve in their order.

After step 4, the resolved node holds the same reference as the plain call of the path. Pass 4, pass 5, the lowering, and the cost model thus need no new rule. The name of the call frame is the item name of the function, for example `bits$3c`, as for the plain call.

Thus each rule of a call applies to both forms. A `mut` receiver follows the window rule of `S008` in both forms. A path to the prelude `push` or `pop` makes the receiver the first `mut` actual. A path to the prelude `read_port` or `write_port` is that memory port call for the checks of the memory order and the memory port order.

### Texts

Each cause has its own text, and each fix is a valid step for each case of its cause. `{x}` is the bare name, or the parts of the path joined by `::` with no spaces. Each text is at the name, or at the start of the path.

<!-- vale off -->

| No. | Cause                                                                                                                                                                    | Code           | Text                                                                                                                                                                                                   |
| --- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | -------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| 1   | A struct: a `struct` item of the file or of a package, or a prelude struct (`ReadResponse`, `PortKey`). Both forms.                                                      | `S003`         | Changed: "`{x}` is a struct, not a function; a receiver call `a.f()` names only a function, so build a `{x}` with its constructor, or name a function after the dot"                                   |
| 2   | A constant: a `const` item of the file or of a package. Both forms.                                                                                                      | `S003`         | Changed: "`{x}` is a constant, not a function; a receiver call `a.f()` names only a function, so write `{x}(a)` if `{x}` holds a function value, or name a function after the dot"                     |
| 3   | A type that is not a struct: a `type` item, an `enum` item, or a prelude type, for example `Bool`, `UInt`, or `Reg`. Both forms.                                         | `S003`         | Changed: "`{x}` is a type, not a function; a receiver call `a.f()` names only a function, so name a function after the dot"                                                                            |
| 4   | A module: a `module` item or an `extern module` item. Both forms.                                                                                                        | `S003`         | Changed: "`{x}` is a module, not a function; a receiver call `a.f()` names only a function, so name a function after the dot"                                                                          |
| 5   | A variant, for example `E::V` or `a::E::V`. Path form only.                                                                                                              | `S003`         | New: "`{x}` is a variant, not a function; a receiver call `a.f()` names only a function, so name a function after the dot"                                                                             |
| 6   | A bare name that is an import alias `{z}`, or the name `std` when the file has no item `std`, when the ordinary scoping at the call finds that alias or the package.     | `S003`         | New: "`{z}` names a package, not a function; a receiver call `a.f()` names only a function, so name a function of its package by a path, as in `a.{w}::f()`"                                           |
| 7   | The same bare name, when the ordinary scoping at the call finds another declaration, for example a local, a parameter, a port, a register, or a port family.             | `S003`         | New: "`{z}` names a package, not a function; a receiver call `a.f()` names only a function, so name a function after the dot"                                                                          |
| 8   | A bare name with no item and no prelude declaration, when the ordinary scoping at the call finds a declaration, for example a local, a parameter, a port, or a register. | `S003`         | New: "`{x}` is a local declaration, not a function item; a receiver call `a.f()` never names a local declaration, so write `{x}(a)` if `{x}` holds a function value, or name a function after the dot" |
| 9   | The path names no item: an unknown dependency, no item in the package, a private item, a path without an enum, a path of `std`, or four parts.                           | `S003`, `S004` | Unchanged texts and positions of the path                                                                                                                                                              |
| 10  | A token other than `(` after the path.                                                                                                                                   | `S001`         | "expected `(`", at that token                                                                                                                                                                          |
| 11  | The target has no parameter without `comptime`, or another number of arguments.                                                                                          | `S007`         | Unchanged texts, at the start of the receiver. `{f}` is the path as the source writes it, for example `b::select_or`.                                                                                  |

<!-- vale on -->

- Section 6.2 names the texts of rows 1 to 8 by their causes. Each name is "Receiver call of" and the cause: "a struct", "a constant", "a type", "a module", "a variant", "an import alias", "a hidden import alias", or "a local".
- Row 9 includes a path `E::W` or `a::E::W` to a variant that the enum does not declare. It keeps the text "Unknown variant" at the second part.
- A bare name with no declaration at the call keeps the `S003` text of an undeclared name (step 3). The item scope, the prelude, and the ordinary scoping count.
- Row 8 holds for each declaration that the ordinary scoping finds, for example a local, a parameter, a port, a register, or a port family. A receiver call never names such a declaration. Its fix `{x}(a)` names its condition, so it is true also for a value that is no function.
- In rows 6 and 7, `{z}` is the bare name. In row 6, `{w}` is `std::prelude` when `{z}` is the name `std` and the file has no item `std`. Else `{w}` is `{z}`, also for an import alias with the name `std`. Rows 6 and 7 say that `{z}` names a package. This is true for an import alias and for the built-in package `std`, as in the text "Import alias as a value".
- Row 6 needs the alias in the path of its fix. A local `std` or `b` hides the alias in a path (`tests/source/check/s003_std_receiver_with_local.si`), so the fix `a.std::prelude::f()` gives "Path without an enum". Row 7 takes that cause, and its fix names no path. The resolver knows the ordinary scoping at the call, so it selects the row with no new walk.
- The fix of row 1 is valid for each struct. A struct without fields has the constructor `P()`. A generic struct has a specialization, for example `Valid[UInt[8]](a, true)`. The old fix `{x}(a)` stays in row 2, where it is true only for a function value, so the text names that condition.
- Rows 1 to 4 replace the text "Receiver call of a non-function" of section 6.2. That text named the fix `{x}(a)` for each cause. That fix is false for a module, a constant of type `Int`, an import alias, and `std`.
- Section 5.6 gives `std` without a path "the text of an import alias" in a receiver call. Rows 6 and 7 make this rule true.
- `{f}` of section 6.2 becomes "the name or the path after the dot" for a receiver call.

### Constructors stay outside the receiver form

`x.P()` for a struct `P` and `x.E::V()` for a variant stay `S003` (rows 1 and 5). The receiver form takes a name or a path to a function, not a constructor. No library or port showed a need for a constructor with a receiver. A later ADR can add it with evidence.

### Interaction with ADR 0043

- The number of arguments of a receiver call counts its receiver, as today. The number selects the full form or the short form before the arguments evaluate.
- An inferable parameter has a written `comptime` mark, so the receiver never binds to one. The receiver is a source when it binds to a parameter without `comptime`, and the walk reads its type as for each other argument.
- Examples on `base`: `bits(comptime W, comptime LO, comptime N, x: UInt[W])` has one inferable parameter, `W`. Thus `insn.b::bits(7, 5)` has 3 arguments, because the receiver counts, and it is the short form, with `W` from `insn`. `insn.b::bits(32, 7, 5)` has 4, the full form. `index.b::index_to_onehot(8)` binds `index` and gives `N = 8`.
- The texts of ADR 0043 name `{decl}`, the plain call, also for a receiver call. That stays true for a path.

### Interaction with shadowing

- The bare form does not change. A local never hides the function of a bare receiver name, and a function of the file hides a prelude function.
- The path form follows the path rule. A local `b` hides the import alias `b`, so `x.b::f()` is "Path without an enum" at the path, as `b::f(x)` is.
- A function `bits` of the file and the function `b::bits` of a package do not compete. The bare form names the first, and the path form names the second.
- `std` keeps its rules. A user item or a local `std` hides the package `std` in a path.

### Cost

The charges do not change. A receiver call charges its node, then its function name, then its arguments, then the copies in the binding order (cost spec, **Receiver calls**). A path charges 1 for its node, as the callee of a plain call does. Thus `x.b::f(a)` and `b::f(x, a)` charge the same units when the receiver binds to the first parameter. The resolver walks no new structure. The cost spec gets one sentence: the function name of a receiver call is a name or a path, and it charges 1.

### Examples

Valid, with `import base as b;`:

```text
rd := insn.b::bits(7, 5);
funct3 := insn.b::bits(12, 3);
sign := insn.b::bit(31);
y := taps.b::select_or(index, 0);
words := words.b::update(index, value, enable);
joined := high.b::cat(low);
wide := insn.std::prelude::resize(UInt[64]);
```

Errors:

```text
rd := insn.b::bits;               // S001 "expected `(`" at `;`
rd := insn.b::bitz(7, 5);         // S003 "No item in the package" at `bitz`
rd := insn.b::Valid(7, 5);        // S003 row 1 "`b::Valid` is a struct, ..." at `b`
rd := insn.b(7, 5);               // S003 row 6 "`b` names a package, ... as in `a.b::f()`"
let g = id; y := x.g();           // S003 row 8 "`g` is a local declaration, ..." at `g`
let b = 1; rd := insn.b(7, 5);    // S003 row 7: the local `b` hides the alias in a path
let b = 1; rd := insn.b::bits(7, 5);  // S003 "Path without an enum" at `b`
rd := insn.b::bits(7, 5, 3, 1);   // S007: 5 arguments, `b::bits` takes 4, or 3 without `W`
k := x.E::B();                    // S003 row 5 "`E::B` is a variant, ..." at `E`
```

### Slices

One pull request, below 1,500 changed lines outside test data. No commit touches `lean/` and `crates/` together:

1. **Spec.** `docs(design)`: the front-end spec, the cost spec (one sentence), row F80 of `doc/design/2026-12-23-frontend-history.md`, and the term "receiver call" of `CONTEXT.md`. The front-end spec changes in these parts:
   - both **Receiver calls** items of section 5.6, and the grammar;
   - the row `S003` of section 6.1;
   - the texts, the positions, and `{f}` of section 6.2;
   - the dump of section 11.1.
2. **Lean.** `feat(lean)`: `Syntax`, `Parse`, `Print`, and `Resolve`, the proof `parse_print`, and the new unit tests. Then `test(lean)`, test only: the five changed expectations of the old text in `lean/Silicon/Source/Test/Resolve.lean`.
3. **Rust.** `feat(parse)` and `feat(resolve)`: the parser, the dump, the resolver, and the list `api.txt` of each crate whose public items change. Then `test(resolve)`, test only: the helper `not_a_function` and its uses in `crates/resolve/src/tests.rs`.
4. **Tests.** `test(...)`, test only: the new source files, and the new expected texts of seven files of `tests/source/check/`. `s003_method_struct.si` and `s003_method_prelude_struct.si` get row 1, `s003_method_constant.si` row 2, `s003_method_module.si` row 4, `s003_std_as_receiver.si` row 6, `s003_std_receiver_with_local.si` row 7, and `s003_method_local.si` row 8.
5. **`srcgen`.** `feat(srcgen)`: a call of a package function in the receiver form. The oracle is that of section 10.4. A function with no leading `comptime` parameter gives the same `.sil` in both forms.
6. **Book and library.** `test(doc)` for the example files, then `docs(doc)` for chapter 5 (**Receiver calls**), chapter 10, and `lib/base/README.md`.

### Done criteria

- `just ci` exits with 0 on the head of the pull request. This runs both front ends on each source file, `silicon-check validate`, the rule `arch-codes`, the rule `book-examples`, and `lake build` with no `sorry`.
- A source file in `tests/source/lib/base/` calls `bits`, `bit`, `cat`, `select_or`, and `update` in the receiver form with a path, next to the plain form. Its STEP vectors give equal outputs for the two forms.
- One file in `tests/source/check/` for each row of **Texts** and each error of **Examples**, each with its `expected-error` and `expected-message`. Rows 1 to 8 each have a file for the bare form, where the row allows it, and for the path form.
- `grep -rn "to call a type or a function value" lean crates doc/design tests` finds nothing.
- `grep -n "A function of a dependency needs" doc/design/2026-10-09-frontend.md` finds nothing.
- `srcgen` draws the new form: a test of `crates/srcgen` finds a receiver call with a path in its drawn programs. The rule `srcgen-size` passes.

## Consequences

- A function of a package joins a chain. `insn.b::bits(12, 3).b::bits(0, 3)` reads from left to right.
- The receiver call stays syntax for a call. No type selects a function, so the book sentence "The type of the receiver does not select it" stays true.
- A chain with a path is longer than a chain with a bare name. A shorter form needs an item import or a lookup by type, each with its own ADR.
- Seven check files change their expected text. Each new text is true for each case of its cause.
- A chain repeats the alias at each call, for example `insn.b::bits(12, 3).b::bits(0, 3)`. This repeat is accepted until the decision on source namespaces brings an item import.
- #719, row 4, closes with the pull request of the slices.

## Alternatives considered

- **(B) Import of a function under a bare name: `import base::bits as bits;` or `use b::bits;`.** Then `insn.bits(7, 5)` works with no change of the receiver call, because the receiver resolves in the item scope. But it adds an item kind, an alias of an item, with its own rules for `S002`, `pub`, and re-export. The spec reserves an `import` path of more parts for source namespaces, and a `use` adds a keyword. A chain needs one line for each function in each file. Not now: it belongs to the decision on source namespaces. Option A does not close it.
- **(C) Lookup by the type of the receiver.** `x.f()` finds `f` in the namespace of the type of `x`, as in Lean 4, or in each imported package, as an extension function. The language has no namespace for a type. A type is a static value, so the type of `x` in a generic function is known only in pass 5, for each instantiation. Name resolution then moves into the evaluator, the generic pre-check cannot resolve the name, and `S003` depends on the instantiation. `UInt` is a prelude type, so `bits` of `base` is in no namespace of `UInt`. Extension functions of two packages with one name need an overload rule. This is the ground of type classes and generic dispatch, and it needs its own ADR. Option A keeps it open: such a lookup can apply to a bare name that names no function, and the path stays the explicit form.
- **(D) A pipe operator: `insn |> b::bits(7, 5)`.** A new token and a new precedence level. It is a second call form with the same binding rule as the receiver call, so the language then has two concepts for one thing. One concept needs the removal of the receiver call, which chapters 5 and 6 of the book and each chain of the prelude use.
- **(E) No change.** A port writes each chain from the inside out, or writes a wrapper with the full signature for each function in each file. The functions of a package stay second class against the functions of the file and of the prelude. The false text of "Receiver call of a non-function" stays.
- **A path between the receiver and the dot: `insn.(b::bits)(7, 5)`.** Parentheses after the dot are a new form, and `(x.f)(a)` already calls a field. The form reads as a call of a function value.

## Decisions

- Option A: a path after the dot, with no new keyword, token, or item kind. Reason: the receiver call then takes each name or path to a function, and the item import and the lookup by type stay open.
- One text for each cause, not one text for all names that are not functions. Reason: each fix must be true for its cause, and the fix `{x}(a)` is true only for some causes. Rows 1 and 2 keep a fix with the constructor or the function value.
- An import alias that the scoping at the call finds gets the path form as its fix. A hidden alias gets a fix with no path. Reason: `x.b()` is the likely mistake of a user who wants `x.b::f()`, and the path fix fails when a local hides the alias.
- A bare name of a local declaration gets its own text, not the text of an undeclared name. Reason: the name is declared. `x.g()` for a local function value `g` is a likely mistake, so the text names the fix `g(x)`.
- A constructor has no receiver form: `x.P()` and `x.E::V()` stay errors. Reason: no need exists, and a later ADR can add it.
- No item import now, so a chain repeats the alias. Reason: the item import belongs to the decision on source namespaces.
