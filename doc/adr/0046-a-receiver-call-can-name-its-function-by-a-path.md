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

LSF job 26680888 ran these sources with the Rust front end on `main` at `84bb729b`. Each file has `import base as b;`. The Lean resolver (`Resolve.method`) and the Lean parser (`Parse.suffixes`) have the same rules:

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

The function of a receiver call is a name or a path, as the callee of a plain call is. `x.p(args)` is the plain call `p(...)` with the receiver bound by the rule **Receiver binding**, for each callee `p` that a plain call accepts:

```text
let rd = insn.b::bits(7, 5);                 // b::bits(7, 5, insn)
let funct3 = insn.b::bits(12, 3).b::bits(0, 3);
let y = taps.b::select_or(index, 0);         // b::select_or(taps, index, 0)
let wide = insn.std::prelude::resize(UInt[64]);
```

Reasons:

- **One concept for each thing.** The call form and the name form become independent. A receiver call takes each callee that a plain call takes, so the rule "`x.p(a)` is a call of `p`" has no exception for packages.
- **No new concept.** The language gets no keyword, no token, no new item kind, and no namespace for a type. The resolver reuses the path rule of the plain call, so each path error keeps its text and position.
- **Errors at the right place.** The resolver (pass 3) finds the function before any type is known. An error is at the path in the source of the caller, as for `b::f(x)` today.
- **The library is not second class.** A function of `base` joins a chain as a function of the file does.
- **It closes nothing.** An item import and a lookup by the type of the receiver stay open (see **Alternatives**). With either, the path form stays the explicit form, as `Trait::f(x)` in Rust and `T.f x` in Lean.

### Grammar

A receiver call gets a second callee form. The postfix rules of an expression become:

```text
suffix   = "(" args ")"
         | "[" args "]"
         | "." NAME "(" args ")"                       (* receiver call, today *)
         | "." NAME "::" NAME [ "::" NAME ] "(" args ")"  (* receiver call with a path, new *)
         | "." NAME                                     (* field *)
         | "." NUMBER ;                                 (* selector *)
```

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
   - A name resolves as today: in the item scope, then in the prelude, never to a local.
   - A path resolves as the callee path of a plain call. Its first part resolves by the ordinary scoping, so a local or a parameter with the name of an import alias shadows the alias. An import alias gives a `pub` item of its package, `std::prelude::f` gives a prelude item, and an enum gives a variant.
   - Each error of a path keeps its code, its text, and its position. These are "Unknown dependency", "No item in the package", "Private item", "Path without an enum", the paths of `std`, and the variant texts.
4. The target must be a function: a `fn` item, a `comptime fn` item, or a prelude function. Else the call is `S003` (**Texts**, below). This check replaces the module check of a path. Thus a path to a module gets the receiver text, not the module text of a path.
5. The receiver binds to the first parameter of the target without a written `comptime` mark. If each parameter has the mark, pass 4 reports `S007`, as today.
6. The explicit arguments resolve in their order.

After step 4, the resolved node holds the same reference as the plain call of the path. Pass 4, pass 5, the lowering, and the cost model thus need no new rule. The name of the call frame is the item name of the function, for example `bits$3c`, as for the plain call.

### Texts

<!-- vale off -->

| Case                                                                                                               | Code           | Text                                                                                                                                  | Position                           |
| ------------------------------------------------------------------------------------------------------------------ | -------------- | ------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------- |
| The bare name or the path names no function, for example a module, a struct, a constant, or a variant. Both forms. | `S003`         | Changed: "`{x}` is not a function, so a receiver call `a.f()` cannot name it; after the dot, name a function or a path to a function" | The name, or the start of the path |
| The bare name is an import alias, also the undeclared name `std`.                                                  | `S003`         | New: "`{z}` is an import alias, not a function; name a function of its package by a path after the dot, as in `a.{w}::f()`"           | The name                           |
| The path names no item, for example a private item or an unknown dependency.                                       | `S003`, `S004` | Unchanged texts of the path                                                                                                           | Unchanged positions of the path    |
| A token other than `(` after the path.                                                                             | `S001`         | "expected `(`"                                                                                                                        | That token                         |
| The target has no parameter without `comptime`, or another number of arguments.                                    | `S007`         | Unchanged texts. `{f}` is the path as the source writes it, for example `b::select_or`.                                               | The start of the receiver          |

<!-- vale on -->

- `{x}` is the name or the whole path as the source writes it. `{z}` is the import alias. `{w}` is `std::prelude` for the package `std`, and `{z}` for each other alias.
- The changed text replaces the text "Receiver call of a non-function" of section 6.2 for both forms. Its fix names a valid step for each cause. The causes are a module, a struct, a type alias, an enum, a constant, a function value in a constant, and a variant.
- Section 5.6 gives `std` without a path "the text of an import alias" in a receiver call. The new text makes this rule true.
- `{f}` of section 6.2 becomes "the name or the path after the dot" for a receiver call.

### Interaction with ADR 0043

- The number of arguments of a receiver call counts its receiver, as today. The number selects the full form or the short form before the arguments evaluate.
- An inferable parameter has a written `comptime` mark, so the receiver never binds to one. The receiver is a source when it binds to a parameter without `comptime`, and the walk reads its type as for each other argument.
- Examples on `base`: `insn.b::bits(7, 5)` has 3 arguments, the short form of `bits`, with `W` from `insn`. `insn.b::bits(32, 7, 5)` has 4, the full form. `index.b::index_to_onehot(8)` binds `index` and gives `N = 8`.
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
rd := insn.b::Valid(7, 5);        // S003 "`b::Valid` is not a function, ..." at `b`
rd := insn.b(7, 5);               // S003 "`b` is an import alias, not a function; ... as in `a.b::f()`"
let b = 1; rd := insn.b::bits(7, 5);  // S003 "Path without an enum" at `b`
rd := insn.b::bits(7, 5, 3, 1);   // S007: 5 arguments, `b::bits` takes 4, or 3 without `W`
k := E::A.E::B();                 // S003 "`E::B` is not a function, ..." at `E`
```

### Slices

One pull request, below 1,500 changed lines outside test data. No commit touches `lean/` and `crates/` together:

1. **Spec.** `docs(design)`: the front-end spec, the cost spec (one sentence), row F80 of `doc/design/2026-12-23-frontend-history.md`, and the term "receiver call" of `CONTEXT.md`. The front-end spec changes in these parts:
   - both **Receiver calls** items of section 5.6, and the grammar;
   - the row `S003` of section 6.1;
   - the texts, the positions, and `{f}` of section 6.2;
   - the dump of section 11.1.
2. **Lean.** `feat(lean)`: `Syntax`, `Parse`, `Print`, and `Resolve`, the proof `parse_print`, and unit tests.
3. **Rust.** `feat(parse)` and `feat(resolve)`: the parser, the dump, the resolver, and the list `api.txt` of each crate whose public items change.
4. **Tests.** `test(...)`, test only: the new source files, and the new expected texts of six files of `tests/source/check/`. Four `s003_method_*` files get the changed text, and the two `s003_std_*` receiver files get the text of an import alias.
5. **`srcgen`.** `feat(srcgen)`: a call of a package function in the receiver form. The oracle is that of section 10.4. A function with no leading `comptime` parameter gives the same `.sil` in both forms.
6. **Book and library.** `test(doc)` for the example files, then `docs(doc)` for chapter 5 (**Receiver calls**), chapter 10, and `lib/base/README.md`.

### Done criteria

- `just ci` exits with 0 on the head of the pull request. This runs both front ends on each source file, `silicon-check validate`, the rule `arch-codes`, the rule `book-examples`, and `lake build` with no `sorry`.
- A source file in `tests/source/lib/base/` calls `bits`, `bit`, `cat`, `select_or`, and `update` in the receiver form with a path, next to the plain form. Its STEP vectors give equal outputs for the two forms.
- One file in `tests/source/check/` for each error case of **Texts** and **Examples**, each with its `expected-error` and `expected-message`.
- `grep -rn "to call a type or a function value" lean crates doc/design tests` finds nothing.
- `grep -n "A function of a dependency needs" doc/design/2026-10-09-frontend.md` finds nothing.
- `srcgen` draws the new form: a test of `crates/srcgen` finds a receiver call with a path in its drawn programs. The rule `srcgen-size` passes.

## Consequences

- A function of a package joins a chain. `insn.b::bits(12, 3).b::bits(0, 3)` reads from left to right.
- The receiver call stays syntax for a call. No type selects a function, so the book sentence "The type of the receiver does not select it" stays true.
- A chain with a path is longer than a chain with a bare name. A shorter form needs an item import or a lookup by type, each with its own ADR.
- Six check files change their expected text. Each new text is true for each of their causes.
- #719, row 4, closes with the pull request of the slices.

## Alternatives considered

- **(B) Import of a function under a bare name: `import base::bits as bits;` or `use b::bits;`.** Then `insn.bits(7, 5)` works with no change of the receiver call, because the receiver resolves in the item scope. But it adds an item kind, an alias of an item, with its own rules for `S002`, `pub`, and re-export. The spec reserves an `import` path of more parts for source namespaces, and a `use` adds a keyword. A chain needs one line for each function in each file. Not now: it belongs to the decision on source namespaces. Option A does not close it.
- **(C) Lookup by the type of the receiver.** `x.f()` finds `f` in the namespace of the type of `x`, as in Lean 4, or in each imported package, as an extension function. The language has no namespace for a type. A type is a static value, so the type of `x` in a generic function is known only in pass 5, for each instantiation. Name resolution then moves into the evaluator, the generic pre-check cannot resolve the name, and `S003` depends on the instantiation. `UInt` is a prelude type, so `bits` of `base` is in no namespace of `UInt`. Extension functions of two packages with one name need an overload rule. This is the ground of type classes and generic dispatch, and it needs its own ADR. Option A keeps it open: such a lookup can apply to a bare name that names no function, and the path stays the explicit form.
- **(D) A pipe operator: `insn |> b::bits(7, 5)`.** A new token and a new precedence level. It is a second call form with the same binding rule as the receiver call, so the language then has two concepts for one thing. One concept needs the removal of the receiver call, which chapters 5 and 6 of the book and each chain of the prelude use.
- **(E) No change.** A port writes each chain from the inside out, or writes a wrapper with the full signature for each function in each file. The functions of a package stay second class against the functions of the file and of the prelude. The false text of "Receiver call of a non-function" stays.
- **A path between the receiver and the dot: `insn.(b::bits)(7, 5)`.** Parentheses after the dot are a new form, and `(x.f)(a)` already calls a field. The form reads as a call of a function value.

## Decisions that the owner must confirm

- Option A: a path after the dot, with no new keyword, token, or item kind. Reason: the receiver call then takes each callee that a plain call takes, and the item import and the lookup by type stay open.
- One changed text for "Receiver call of a non-function", for the bare form and the path form. Reason: the text of today names a false fix for a module, a constant, and an import alias. Six check files change their expected text.
- A new text for an import alias in a receiver call, with the path form as its fix. Reason: `x.b()` is the likely mistake of a user who wants `x.b::f()`.
- No item import now. Reason: it belongs to source namespaces, and option A covers the chains of the library.
