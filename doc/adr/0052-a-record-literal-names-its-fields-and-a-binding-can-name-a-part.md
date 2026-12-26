# 52. A record literal names its fields, and a `:=` can bind one part of a resource

- Status: accepted
- Date: 2026-12-26

## Context

The owner read ported hardware code and judged it by how it reads (#841). On 2026-12-26, the owner decided to start an ADR for two gaps of the style pilot (#837). The owner gave a standing direction. It asks for orthogonal concepts, a merge of the concepts that overlap, and few keywords. It also asks for no silent mistake, and for a language that serves more than one design.

The two gaps:

- **A record value has no field names.** A source builds a struct value by position: `Parcel(word.pc | UPPER_PARCEL, halves[1], word.xcpt, word.replay)`. Two values of one type in the wrong order compile with no message. `Params` of `lib/tilelink` has five `Nat` fields and one `Bool` field.
- **A `:=` binds a whole resource.** A `:=` to one field of an output is `S017`. Thus the pilot builds the output record in a `let mut` local, then it binds the output one time.

The questions of #841:

- the form of a named value, and a short form for a local with the name of the field;
- a partial value with defaults, and the fate of the positional form;
- a `:=` to disjoint fields, and a partial reset of a record register.

### What exists today

Each fact comes from `main` at `9a13ec15`. LSF job 27539425 ran each source of the table with `silicon elab` and `silicon-check elab`. The two front ends gave the same output for each source.

| Source                                                         | Both front ends                                                                                                           |
| -------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------- |
| `y := P(a: x, b: !x);`                                         | `S001` "expected `,` or `)`"                                                                                              |
| `y := P(a = x, b = x);`                                        | `S001` "expected `,` or `)`"                                                                                              |
| `y := P { a: x, b: !x };`                                      | `S001` "expected `;`"                                                                                                     |
| `y := f(a: x, b: x);` with a `fn f`                            | `S001` "expected `,` or `)`"                                                                                              |
| `y := P(x);` for a struct of two fields                        | `S007` "a struct constructor takes 0 or 2 argument(s), but it has 1; pass one value for each field, or none for the zero" |
| `y := Perm(w, r, x);` with three `Bool` fields `r`, `w`, `x`   | Valid. The core IR has `(assign y$r w)` and `(assign y$w r)`.                                                             |
| `y := Parcel(bits, pc);` with `UInt[32]` and `UInt[16]`        | `S010` "expected UInt[32], but the value is UInt[16]"                                                                     |
| `let mut o = P(); o.a = x; o.b = !x; y := o;`                  | Valid. Two `let` lines and two `assign` lines.                                                                            |
| `y := P(x, !x);`                                               | Valid. Two `assign` lines and no `let`.                                                                                   |
| `o.c = x;` on a `let mut` local of `P`                         | `S010` "`P` has no field `c`; select a field that `P` declares"                                                           |
| `y.a := x;` on an output, `w.a := x;` on a wire                | `S017` "a `:=` target is a whole resource, not a part of a value; bind the whole resource, for example `r := P(a, b);`"   |
| `line[0] := x;` on a register of `[UInt[8]; 2]`                | The same `S017`                                                                                                           |
| `c.p.a := x;` on a struct input `p` of a child `c`             | The same `S017`                                                                                                           |
| `p.a := true;` on an own input `p`                             | The same `S017`, not the text "`:=` target kind"                                                                          |
| `s.a := x;` on a `let` local                                   | The same `S017`                                                                                                           |
| `reg r: P = P(_, false);`                                      | `S003` "`_` is not declared"                                                                                              |
| `output u: ();` with no `:=`                                   | `S018` "`u` has no binding; bind it with `u := ...;`, or remove its declaration"                                          |
| `if (x) { y := x; } else { y := !x; }`                         | `S001` "expected `}`": an arm of a hardware `if` is an expression                                                         |
| `comptime if (K) { y := x; } else { y := !x; }`                | Valid                                                                                                                     |
| `comptime for i in 0..N { o[i] = !x[i]; }` with a constant `N` | Valid                                                                                                                     |

The rules behind the table:

- **The constructor is a call.** `P(a, b)` calls the struct type `P` (front-end spec, section 5.6). The arguments are the fields in declaration order. `P()` is always the zero, never a constructor with no arguments. `P[8](x, y)` constructs a specialization. A local that holds a type can stand before the parentheses.
- **The constructor code.** Lean: `structArity` in `Source/Check.lean` (pass 4) and `recordOf` in `Source/Eval/Typed.lean` (pass 5). Rust: `call` in `crates/typeck/src/walk.rs` (pass 4) and `record` in `crates/elab/src/eval/record.rs` (pass 5).
- **The target walk.** Section 5.2 runs the steps of a `:=` target from the root outward. A step is `S017` "Part as a `:=` target" on each base other than an `Instance` handle or a container of handles. Lean: `targetStep` and `fieldTarget` in `Source/Eval/Target.lean`. Rust: `target_step` and `field_target` in `crates/elab/src/eval/target.rs`.
- **The binding rule.** `S018` counts the bindings of each resource. Lean: `Need.count` in `Source/Eval/Basic.lean`, and `bindTarget` and `bindings` in `Source/Eval/Inst/Bind.lean`. Rust: `bind_target` and `bindings` in `crates/elab/src/eval/inst/bind.rs`.
- **The lowering of a binding.** The loop over `b.binds` in `Source/Flatten.lean` gives one core statement for each leaf of the bound value: `next` for a register, `let` for a wire, and `assign` for an output. A child input gets one connection for each leaf. Rust has the same loop in `crates/elab/src/flatten.rs`.
- **A place.** `=` on a `let mut` local takes a place with steps: a field, a selector `.N`, a static index, and `@field` (section 5.2, [ADR 0044](0044-place-update-binds-only-the-new-part.md)). The `:=` target parses with the same steps. Only the evaluation refuses them.
- **No conditional binding.** An arm of a hardware `if` or `match` is an expression, so it holds no `:=`. A `comptime if` selects its statements in elaboration. Thus the set of bindings of an instantiation is static.

### The measurement

LSF job 27537680 scanned the `.si` files of `lib/` (5 files) and `tests/` (2,673 files) on `main` at `9a13ec15`. It also scanned `lib/rocket/lib.si` of the pilot branch `refactor/rocket-style-pilot`. A script read each `struct` item and each call of a struct name with parentheses. The scan reads text, not the parse tree. The section "Open" names its limits.

**Constructor calls.**

| Measure                                                   | `lib/` | `tests/` |
| --------------------------------------------------------- | ------ | -------- |
| Calls with arguments                                      | 239    | 755      |
| Zero calls `T()`                                          | 4      | 239      |
| Calls with 2 arguments                                    | 140    | 332      |
| Calls with 3 or more arguments                            | 99     | 293      |
| Calls with 4 or more arguments                            | 85     | 183      |
| Calls of a struct with two adjacent fields of one type    | 121    | 302      |
| Calls of a struct with any two fields of one type         | 123    | 305      |
| Calls with 3 or more arguments and two fields of one type | 97     | 189      |

The type of a field is its declared text, before a specialization. Thus `Valid[T]` has two types, also for `T = Bool`.

The structs of `lib/` with the most calls are tables: `DecodeRow` (70 calls, 2 fields), `Expanded` (28 calls, 4 fields), `Encoding` (23 calls, 2 fields), `CompletionRow` and `Completion` (17 calls each). `IntCtrlSigs` is the widest record: 28 fields, with 17 adjacent pairs of one type. `CacheBack`, `CacheResponse`, and `CacheRequest` have 13 to 15 fields. `Node` has 11, and `CachePerf` has 10 `Bool` fields.

**Swap risk.** A swap of two fields of different types is `S010`, so `Parcel` of the pilot is safe. Its fields `pc`, `bits`, `xcpt`, and `replay` have four types. A swap of two fields of one type is silent. Examples from `lib/`:

- `tl::Params(8, 16, 2, 1, 2, false)`: five `Nat` fields in a row, in 11 test files.
- `Permissions(machine, machine, machine)` and `FetchExceptions`: three `Bool` fields.
- `MachineStatus(mstatus_v, mstatus_mpv, mstatus_gva, mstatus_mpp, ...)`: three `Bool` fields in a row, then a `UInt[2]`.
- `D[P](opcode, 0, size, source, 0, true, 0, data)` of `tl::Error`: a literal `0` fits each `UInt` field.

**Build-up in a local.** The corpus has one `let mut x = T();` with field writes after it: `out` of the pilot, with six writes. `lib/soc` has a second form: `let mut n = node(name, CLIENT);`, then one to four writes such as `n.ids = ids;`. Four functions of `lib/soc` use it, with 11 writes. The function `up_of` of `lib/soc` updates four fields of a copy `u` in the same way.

**Wanted part bindings.** `lib/` declares 16 outputs, wires, and registers of a struct type or a generic type `T`. Most of them take a whole value from another value, for example `in_d := hd.deq;`. Four bind a value that the module builds from its parts:

- `inst` of the pilot `InstructionBuffer`: six fields through the local `out`, then `b::Valid[Instruction](out, valid)`.
- `reg_mstatus` of `CSRFile`: six `let` lines, then one positional constructor over two lines.
- `reg_dcsr` of `CSRFile`: four fields, each a hardware `if`, in one positional constructor of two lines.
- `in_d` of `tl::Error`: a `b::Valid` of a `D[P]` with eight positional fields.

**Pins of `S017` on a part.** Ten source files pin the text "Part as a `:=` target": `array_part.si` (book, chapter 5), `group_part.si` (book, chapter 9), and eight files `s017_*_target.si` or `s017_*_connect.si` of `tests/source/check/`. `partAt` in `lean/Silicon/Source/Test/Elab.lean` holds it too. Three more files pin the code `S017` on a part with no message line: `s017_part_assign_output.si`, `s017_part_assign_register.si`, and `s017_part_assign_wire.si`. A search for the code with a part target in the next two lines found no other such file.

## Decision

### 1. The form: a record literal `P { f: e, g: e }`

A struct value with named fields is a record literal. It is a struct path, then braces with one entry for each field:

```text
Parcel { pc: word.pc | UPPER_PARCEL, bits: halves[1], xcpt: word.xcpt, replay: word.replay }
```

This ADR compares four candidates on five real excerpts.

- **(a) A record literal, `P { f: e }`, as in Rust.** The braces mark a value with names. The field form `f: e` repeats the declaration form `f: T`.
- **(b) Named arguments in the plain call, `P(f: e)` or `P(f = e)`.** No bracket gets a new meaning. The form suggests named arguments for each call.
- **(b') A named call with its own opener, `P$(f: e)`, as in Spade.** This is the call form at its best. The opener `$(` tells a named list from a positional list. Thus a bare name `f` can mean `f: f`, as in (a). Spade takes `$(` for each call: a function, a hardware unit, and a struct.
- **(c) A builder on the zero.** This is the `let mut` form of today: `let mut p = P(); p.f = e;`. A chain such as `P().with_f(e)` needs a generated function for each field. `T()` needs a hardware data type, so `tl::Params()` and the zero of `Node` are `S010`.

The five excerpts. The candidate (c) needs one statement for each field, so the table shows its first line only.

| Excerpt                                    | Today                                                                |
| ------------------------------------------ | -------------------------------------------------------------------- |
| `Parcel` of the pilot                      | `Parcel(word.pc \| UPPER_PARCEL, halves[1], word.xcpt, word.replay)` |
| `tl::Params` of the tests                  | `tl::Params(8, 16, 2, 1, 2, false)`                                  |
| `b::Valid[Instruction]` of the pilot       | `b::Valid[Instruction](out, available >= 1 && complete)`             |
| The decode row body `sigs` of `lib/rocket` | `IntCtrlSigs(legal, fp, rocc, branch, ..., amo, dp, false)`          |
| The TileLink message of `tl::Error`        | `D[P](opcode, 0, size, source, 0, true, 0, data)`                    |

```text
(a) Parcel { pc: word.pc | UPPER_PARCEL, bits: halves[1], xcpt: word.xcpt, replay: word.replay }
(b) Parcel(pc: word.pc | UPPER_PARCEL, bits: halves[1], xcpt: word.xcpt, replay: word.replay)
(b') Parcel$(pc: word.pc | UPPER_PARCEL, bits: halves[1], xcpt: word.xcpt, replay: word.replay)
(c) let mut upper = Parcel(); upper.pc = word.pc | UPPER_PARCEL; upper.bits = halves[1]; ...

(a) tl::Params { address: 8, data: 16, source: 2, sink: 1, size: 2, cached: false }
(b) tl::Params(address: 8, data: 16, source: 2, sink: 1, size: 2, cached: false)
(b') tl::Params$(address: 8, data: 16, source: 2, sink: 1, size: 2, cached: false)
(c) no form: tl::Params() is S010, because Params holds Nat fields

(a) b::Valid[Instruction] { data: out, valid: available >= 1 && complete }
(b) b::Valid[Instruction](data: out, valid: available >= 1 && complete)
(b') b::Valid[Instruction]$(data: out, valid: available >= 1 && complete)
(c) let mut v = b::Valid[Instruction](); v.data = out; v.valid = available >= 1 && complete;

(a) IntCtrlSigs { legal, fp, rocc, branch, jal, jalr, rxs2, rxs1, sel_alu2, sel_alu1, ..., dp, vec: false }
(b) IntCtrlSigs(legal: legal, fp: fp, rocc: rocc, branch: branch, jal: jal, ..., dp: dp, vec: false)
(b') IntCtrlSigs$(legal, fp, rocc, branch, jal, jalr, rxs2, rxs1, sel_alu2, sel_alu1, ..., dp, vec: false)
(c) let mut s = IntCtrlSigs(); s.legal = legal; s.fp = fp; ...   (28 statements)

(a) D[P] { opcode, param: 0, size, source, sink: 0, denied: true, data: 0, corrupt: data }
(b) D[P](opcode: opcode, param: 0, size: size, source: source, sink: 0, denied: true, data: 0, corrupt: data)
(b') D[P]$(opcode, param: 0, size, source, sink: 0, denied: true, data: 0, corrupt: data)
(c) let mut m = D[P](); m.opcode = opcode; m.size = size; ...
```

The last line shows a gain of the names that no type check gives. The local `data` of `tl::Error` is a `Bool`: "the response has data". Form (a) puts `data: 0` and `corrupt: data` side by side, so a reader sees the odd name.

**The comparison.** A local with the name of its field is common: `sigs` has 27 of 28, `pmp_entry` has 7 of 7, and `D[P]` has 3 of 8.

| Point                            | (a) `P { f: e }`          | (b) `P(f: e)`                      | (b') `P$(f: e)`                                |
| -------------------------------- | ------------------------- | ---------------------------------- | ---------------------------------------------- |
| Short form for `f: f`            | `P { f }`                 | None: `P(f)` is a positional value | `P$(f)`                                        |
| New token                        | None                      | None                               | `$`, which is `S001` "invalid character" today |
| Reads as                         | A value with names        | A call                             | A call with names                              |
| Suggests names for a function    | No                        | Yes                                | Yes, and Spade gives them                      |
| Clash in the grammar             | A `comptime for` bound    | None                               | None                                           |
| Clash with a brace concatenation | One name tells them apart | None                               | None                                           |

**The decision is (a).** The owner decided it on 2026-12-26, together with the concatenation of ADR 0049 (section 1.1). The reasons:

- **A value form, not a call.** (b) and (b') put names in a call, so a reader expects `f$(a: x)` for a function too. Section 2.7 gives the cost of names for each call. (a) is a value form of its own, as an array literal `[a, b]` is.
- **The short form with no new token.** (a) and (b') both have it. (b') needs the new token `$` for it.
- **No silent default.** (c) starts from the zero, so a forgotten field keeps 0 with no message. (a), (b), and (b') can refuse a missing field.

(b') is the strong alternative. It is the right form if names come to each call later, because one opener then serves each kind of call. Point (b) of section "Decided questions" keeps that path open for a later ADR.

The brace form has one clash in the grammar of today. A `comptime for` header ends in an expression, and its block follows: `comptime for i in 0..N {`. With (a), `N {` can start a record literal. The rule of Rust applies: the bounds of a `comptime for` header take no record literal outside parentheses or brackets. A bound is an `Int`, so a whole record there is a type error, and a field of a literal there is rare. Each other `{` of the language follows a `)`, a keyword, or a type, not an expression. These are `if (c) {`, `match (e) {`, `else {`, `domains() {`, `-> T {`, and `with {`.

### 1.1 One joint decision with the concatenation of ADR 0049

The review of [ADR 0049](0049-a-uint-takes-a-bit-range-and-a-bit-index.md) compared two forms of a concatenation: the brace form `{a, b, c}` and the operator `a ## b`. The record literal and the brace form would use one bracket. `{` opens five constructs today: a block, the arms of an `if`, the arms of a `match`, a body, and a domain map. With both brace forms, it also opens a record literal and a concatenation. A record with short entries, `Parcel { pc, bits }`, then differs from the concatenation `{pc, bits}` by one name. Thus the owner decided the two forms together.

The excerpt is `InstructionBuffer` of the pilot. It joins two parcels and builds the kept parcel:

```text
today:
    let raw = if (held) { b::cat(first, kept.bits) } else { b::cat(halves[1], first) };
    let upper = Parcel(word.pc | UPPER_PARCEL, halves[1], word.xcpt, word.replay);

A. record braces, concatenation braces:
    let raw = if (held) { {first, kept.bits} } else { {halves[1], first} };
    let upper = Parcel { pc: word.pc | UPPER_PARCEL, bits: halves[1], xcpt: word.xcpt, replay: word.replay };

B. record braces, concatenation ##:
    let raw = if (held) { first ## kept.bits } else { halves[1] ## first };
    let upper = Parcel { pc: word.pc | UPPER_PARCEL, bits: halves[1], xcpt: word.xcpt, replay: word.replay };

C. record call form, concatenation braces:
    let raw = if (held) { {first, kept.bits} } else { {halves[1], first} };
    let upper = Parcel$(pc: word.pc | UPPER_PARCEL, bits: halves[1], xcpt: word.xcpt, replay: word.replay);

D. record call form, concatenation ##:
    let raw = if (held) { first ## kept.bits } else { halves[1] ## first };
    let upper = Parcel$(pc: word.pc | UPPER_PARCEL, bits: halves[1], xcpt: word.xcpt, replay: word.replay);
```

The parse rule and the confusion of each combination:

| Combination | Parse rule                                                                                     | What a reader can confuse                                                                 |
| ----------- | ---------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------- |
| A           | A `{` after a head is a record suffix. A `{` at the start of an expression is a concatenation. | `Parcel { pc, bits }` and `{pc, bits}`. Also `if (c) {a, b}`, which is `S001` (ADR 0049). |
| B           | A `{` after a head is a record suffix. `##` is a binary operator with its own level.           | The precedence of `##` next to `+%` and `<<`, as ADR 0049 shows.                          |
| C           | `$(` after a head is a named call. A `{` at the start of an expression is a concatenation.     | `P(a, b)` and `P$(a, b)`: one character tells position from name.                         |
| D           | `$(` after a head is a named call. `##` is a binary operator.                                  | `P(a, b)` and `P$(a, b)`, and the precedence of `##`.                                     |

What a mistake does in A. A dropped head turns `Parcel { pc, bits }` into a concatenation. Its type is a `UInt`, so a `Parcel` target gives `S010`. A `UInt` target of the same width takes it with no message. That case needs a record of two `UInt` fields and a target of their summed width, so it is rare, but it is silent.

**The decision: B.** The owner decided it on 2026-12-26. A record literal uses braces, `Parcel { pc: e, bits: e }`, with the short form `Parcel { pc, bits }` and the update form `..base`. A concatenation is the binary operator `a ## b` of ADR 0049, with the first operand in the high bits. The record braces win on their own, by section 1. With them, `##` keeps `{` at six constructs and removes the one silent confusion of A. The brace concatenation `{a, b, c}` is not taken, and ADR 0049 gives the reasons in its section "Alternatives considered". C and D keep `{` free, but they need `$` and give names to a call.

### 2. The rules of a record literal

#### 2.1 The grammar

```text
suffix       = ... | record_suffix ;   (* only after a head, see below *)
record_suffix = "{", [ record_body ], "}" ;
record_body  = record_field, { ",", record_field }, [ ",", [ "..", expr ] ]
             | "..", expr ;
               (* the base comes last; a "," must stand before it after a field; no "," follows it *)
record_field = IDENT, [ ":", expr ] ;
head         = name | path | head, "[", args, "]" ;
```

- **A suffix, not a primary.** Both parsers read `P[T]` as a name with an `index` suffix: `Parse.suffixes` in Lean, `postfix_expr` in Rust. Thus the record literal is one more suffix. The parser reads a `{` as a record suffix only after a head: a name, a path, or an index of a head.
- **The head.** Examples: `Parcel`, `b::Valid[Instruction]`, `D[P]`, and a local `T` that holds a type. A call result or another expression is no head. A source binds it to a local first: `let T = mk(8); T { a: x }`.
- **The order.** The fields can come in any order. The printer keeps the written order.
- **No mixed form.** An entry is `f: e` or a name `f`. A value with no name, for example `P { x + 1 }`, is `S001`.
- **The base and the commas.** After a field, a `,` stands before `..`: `P { a: x, ..b }`. No `,` follows the base. Thus `P { a: x ..b }` and `P { ..b, }` are `S001`.
- **No literal in a `for` bound.** The two bounds of a `comptime for` header read no record literal, unless parentheses or brackets hold it. The printer must then write parentheses around a record literal in a bound. Else the print of `for i in 0..(P { n: 2 }.n)` parses again as another tree, and `parse_print` fails. Such a bound is rare, but the parser and the printer still need the rule.

#### 2.2 The short form

`P { pc, bits }` means `P { pc: pc, bits: bits }`. The name resolves as each name of an expression does: a local, a port, a register, a wire, or a constant. A register or a wire is read in a data context, as for a positional argument.

#### 2.3 A missing field is an error

Each field of the struct needs exactly one value. A missing field is `S007`, as a missing positional argument is. The text names the field and the update form:

```text
error[S007]: 5:10: the record literal of `Parcel` has no value for `replay`; give it a value, or take the rest from a value with `..v`
```

A partial literal with zero defaults would be a silent mistake. The zero stays one explicit form, `T()`. A source that wants the zero for the other fields writes `..T()` with the update form below. A record with a static field has no zero, so its source names a start value.

The owner did not ask for default values in a struct declaration. The pilot lists them as gap 11: `a: Bool = false` is `S001`. This ADR adds no such default. A default in the declaration makes each missing field silent at each literal. The update form and a function that returns a start value cover the need. `node` of `lib/soc` is such a function.

#### 2.4 The update form `..base`

`P { f: e, ..b }` is the value `b` with the field `f` changed. `b` is an expression of the type `P`. Each field without an entry takes its value from `b`. The update form covers three uses:

- **The zero of the rest.** `FetchExceptions { pf: true, ..FetchExceptions() }`.
- **A builder with defaults.** `Node { ids, emits, supports, ..node(name, CLIENT) }` in `lib/soc`.
- **A hold of a register.** `r := P { count: r.count +% 1, ..r };` keeps each other field of `r`.

The base has the same type as the literal, and its typed use gives the `S010` text of today when it differs. A literal with a base and an entry for each field is valid. The base then has no effect, and its evaluation still runs.

#### 2.5 The evaluation and the charge

The order is normative, as for each expression (section 5.2):

1. The head evaluates to a struct type, with its specialization. A head that is no struct type is `S010`.
2. The value of each entry evaluates, in written order. A short entry reads its name.
3. The base evaluates.
4. Each entry gets its typed use at the type of its field, in written order.
5. The base gets its typed use at the type of the literal.
6. The record takes its fields in declaration order, as `recordOf` does.

The charge equals the charge of the positional constructor with the same values in the same order. The base pays its copy as an argument does. The name of a field costs nothing, because the resolver maps it to its index.

The field checks run in pass 5 only, in the order of the entries. An unknown field is `S010` with the text "No field" of today, the text of `o.c`. One fault then has one code, in a read and in a literal. `S010` is a code of pass 5, so the other checks of the literal wait for pass 5 too. Thus a misspelled name gives its `S010` before the `S007` of the field that it misses. A second entry for one field is `S007` at the name of the entry. A missing field is `S007` at the head of the literal, after each other check.

#### 2.6 The positional form stays

`P(a, b)` stays valid with its meaning of today. The reasons:

- The tables of `lib/rocket` are positional by nature. `DecodeRow`, `Expanded`, `Encoding`, and `Completion` have 138 of the 239 calls of `lib/`. A row with 28 names does not fit a line, and a comment above the table names its columns.
- A record of one or two fields reads well by position: `b::Valid[T](x, v)`, `tl::Range(base, size)`.
- The positional form is the call of a type. `UInt[8](x)` and `E::V(x)` have the same form.

Thus the language has two forms for one value. They differ in one point: the record literal names each field. Section 2.7 shows why a merge into the call form costs more. Point (c) of section "Decided questions" gives the rules that could limit the positional form, and why the language takes none.

#### 2.7 Named arguments for each call: not in this ADR

A constructor is a call today, so the owner asks whether names belong to each call. The cost of names for each call:

- **A function value has no names.** The type `fn (UInt[8]) -> Bool` holds no parameter name. A call through a function value then takes no names, and a direct call takes them. The two calls of one function would differ.
- **A parameter name becomes an interface.** A rename of a parameter of a package function then breaks each caller. A field name is an interface already, because `x.f` reads it.
- **Each kind of call needs a rule.** The kinds are functions, receiver calls, instances, struct specializations `P[W: 8]`, enum variants, and the builtins of the prelude. A variant payload has no names. A builtin such as `reinterpret(T, x)` needs a name for each parameter in the spec.
- **The interplay with other rules.** Names meet the static arguments that a call can leave out ([ADR 0043](0043-a-call-can-leave-out-the-static-arguments-that-argument-types-fix.md)). They also meet a receiver call and a default for a static parameter (#719, finding 2 of `util`).

The one function in the corpus with a long list is `sigs` of `lib/rocket`, with 27 parameters. It exists only to build an `IntCtrlSigs` from a table row. With form (a), its body becomes one record literal with the short form. Its table stays positional.

Form (a) keeps the call syntax free. A later ADR can add names to calls with evidence from a port.

#### 2.8 Generic structs

The head carries the static arguments: `b::Valid[Instruction] { data: out, valid: v }`. A struct with parameters and no arguments is `S007` today, also before parentheses. The literal keeps that rule. An inference of the arguments from the field values waits for its own ADR (point h).

#### 2.9 The printer and the dump

- **The printer.** It writes `P { f: e, g: e }` in the written order, on one line, with a space inside each brace. It writes the short form `f` when the value is the plain name `f`. It writes `..b` last. `P {}` has no space inside the braces. It writes parentheses around a record literal in a bound of a `comptime for` header (section 2.1). `parse_print` keeps its statement, because the AST holds the written order and no flag for the short form.
- **The dump.** `(record PATH ((f E) (g E)) BASE)`, where `BASE` is `none` or `(some E)`, as an `Option` of section 11.1. A short entry dumps as `(f (name f))`.

### 3. A binding of one part

#### 3.1 The rule

A `:=` target is a resource, and then zero or more steps into its data value. A resource is a wire, a register, an own output, a child input, or an entry of a family. The steps are a field `.f`, a selector `.N`, a static index `[k]`, and `@field` with a static key. They are the steps of a place of ADR 0044. The target then names a part of the resource. A target with no step names the whole resource.

The binding rule `S018` becomes a rule over the leaves:

- **Exactly once.** The parts that the bindings of one resource name are disjoint. Together they cover each leaf of its type.
- **A whole binding and a part binding conflict.** `out := v;` and `out.a := e;` both bind the leaf `out.a`. That is a second binding.
- **Nested parts.** `out.a := e;` and `out.a.b := f;` overlap. `out.a.b := e;` and `out.a.c := f;` do not.
- **A part with no leaf.** A field of type `()` or of an empty struct needs no binding. Two bindings of the same path are still a second binding.
- **At least one binding.** A resource with no binding is `S018`, as today. Thus `output u: ();` keeps its error.
- **A static index.** `line[0] := x; line[1] := line[0];` binds two elements. The index is static, as each index of a target is today (`S011`). A `comptime for` can bind each element: `comptime for i in 0..N { taps[i] := f(i); }`.
- **Enums.** An enum value has no field (`S010` "Field of an enum"). Thus an enum resource is one part, and a step into it is the `S010` of a read.
- **No bit range and no bit index (`r[7:4]`, `r[3]` on a `UInt`).** A range and a bit index of ADR 0049 are no part. A `UInt` is one leaf. Their `S017` "Bit range as a target" stays.
- **No hardware condition.** An arm of a hardware `if` holds no `:=`. A `comptime if` selects its bindings in elaboration. Thus the parts of each resource are static, and the check needs no path condition.

The rule has the rule of today as its special case. A design with whole bindings only keeps each result and each text.

#### 3.2 The order of the target walk

The walk of section 5.2 keeps its order: the keys first, then one walk from the root. A step changes in one case. A step on the handle of a resource selects a part, where it gives `S017` today. The handle then holds the path of the part and its type. These are the cases of a step:

| Base of the step                                       | Today                          | After                                             |
| ------------------------------------------------------ | ------------------------------ | ------------------------------------------------- |
| Own wire, register, output, or entry, or a part of one | `S017` "Part as a `:=` target" | Selects the part                                  |
| Child input, or a part of one                          | `S017` "Part as a `:=` target" | Selects the part                                  |
| Own input, or a part of one                            | `S017` "Part as a `:=` target" | `S017` "`:=` target kind", as for a whole input   |
| Child output, or a part of one                         | `S017` "Part as a `:=` target" | `S017` "Child output as a `:=` target"            |
| `Instance` handle, container of handles                | Selects                        | Selects, as today                                 |
| A local data value, for example `let s = P(1, 2);`     | `S017` "Part as a `:=` target" | `S017` "Part as a `:=` target", with its new text |

The kind of the resource thus decides the text for a part, as for a whole resource. The probe of an own input shows today's text, which names a part, not an input. After the change, the text names the real fault.

#### 3.3 The diagnostics

The texts of today stay for whole bindings. Two new texts name a part with its path in the source form, for example `inst.data.raw`:

- **A second binding of a part.** The error is at the later `:=`. It names the new part and the earlier part that it overlaps. When the two paths are equal, the text of today applies.
- **A part with no binding.** The error is at the declaration, as today. It names the first free part in declaration order. A free part is the largest part with no bound leaf. Thus a free `out.xcpt1` gives `out.xcpt1`, not its three `Bool` leaves. When no leaf of the resource has a binding, the text of today applies.
- **A register part with no binding.** The text also names the two forms of a hold: `r.f := r.f;` for the part, or `..r` in a whole binding. A register is the one resource where a reader expects a hold, so the text says that the part does not hold.

The positions compete by the rule of section 6.2: the first by position wins.

```text
error[S018]: 12:5: `inst.data.raw` has no binding; bind it with `inst.data.raw := ...;`, or bind the whole `inst` once
error[S018]: 19:5: `out.a` overlaps the binding of `out` at 14:5, and the declaration is at 4:5; bind each part of `out` once
error[S018]: 7:5: the register part `reg_dcsr.v` has no binding and does not hold; bind it, keep it with `reg_dcsr.v := reg_dcsr.v;`, or write `..reg_dcsr` in a whole binding
```

#### 3.4 The drive check in Lean and in Rust

- **The record of a resource.** `Need.count` becomes a list of the bound parts, each with its path, its position, and its call frame. Rust keeps a mark for each leaf and a set of the bound paths, so each check costs the leaf count of the part.
- **At each `:=`.** `bindTarget` and `bind_target` check the new part against the bound parts. An overlap records the `S018` breach at the `:=`.
- **At the end of the body.** `bindings` checks the cover. A resource with part bindings has a full cover when the count of its marked leaves equals its leaf count. Only the error text needs a walk, to find the first free part.
- **The charge.** A whole binding charges as today, so the fuel of each program of today stays. A part binding pays 1 for each step, as a step of a place does. It also pays the leaf count of its part for the marks. Thus the Rust work stays in the bound of section C3 of the cost spec.
- **The lowering.** A `Bind` of `Flatten` holds the path of its part and the type of the part. The loop over `b.binds` gives one statement for each leaf of the part, with the leaf name of the resource. The tag check of a wire with a domain finds the wire by the root of the path.
- **The proofs.** `bindTarget_f` and `target_f` of `Source/Proof/Fuel/Inst.lean` get the new helper calls in their `follows` lists. The cover check is a pure function, so it needs no fuel lemma. No theorem statement changes. The core checker still refuses two drivers of one core name, so a fault of the front end cannot reach the core IR.

#### 3.5 Registers: each leaf has exactly one binding, with no implicit hold

A register with part bindings follows the same rule as a wire: each leaf needs exactly one binding. A leaf without a binding is `S018`. It does not hold its value.

Hardware engineers expect a hold for a register. The reasons for the rule:

- **One rule for each resource.** A register with no `:=` at all is `S018` today, not a hold. A hold for a part only would make the two cases differ.
- **No silent mistake.** A forgotten `r.count := ...;` would compile to a register that never changes. The language has no warning to show it.
- **The hold has a short form.** `r := P { count: r.count +% 1, ..r };` keeps each other field. `r.flag := r.flag;` keeps one field. Each states the hold in the source.

The owner decided this rule on 2026-12-26. Point (d) of section "Decided questions" shows the cost of each choice.

#### 3.6 When each form reads better

| Situation                                                        | Better form                                 |
| ---------------------------------------------------------------- | ------------------------------------------- |
| Each field has a short value                                     | A record literal in one `:=`                |
| Each field has its own logic over several lines                  | One part binding for each field             |
| A record goes to more than one place                             | A record literal in a `let`, then each `:=` |
| One field changes, the others hold                               | `r := P { f: e, ..r };`                     |
| The value is the same record with other names, a wire, or a port | A whole binding, `out := x;`                |
| Many updates in elaboration, for example a loop with conditions  | A `let mut` local, then one binding         |

The `let mut` build-up of today stays valid. It keeps one silent mistake: it starts from `T()`, so a forgotten field stays 0. A part binding refuses a forgotten field with `S018`.

#### 3.7 One concept of a place

ADR 0044 gave the place update `p = e` on a `let mut` local. This ADR gives the part binding `p := e` on a resource. The two share one concept: a root and static steps.

| Point         | Place update `=`                        | Part binding `:=`                            |
| ------------- | --------------------------------------- | -------------------------------------------- |
| Root          | A `let mut` local or a `mut` formal     | A wire, a register, an output, a child input |
| Steps         | Field, selector, static index, `@field` | The same                                     |
| How often     | Any count, in source order              | Each leaf exactly once                       |
| Core IR       | New `let` lines for the new leaves      | One statement for each leaf of the part      |
| Range of 0049 | `S010` "Bit range as a place"           | `S017` "Bit range as a target"               |

The parser already reads the same steps on both sides. The evaluators share the walk of the steps, and only the root and the count rule differ.

### 4. A register of a record with a partial reset: the next ADR

The pilot needs a register whose `valid` field resets and whose data has no reset (finding 7). [ADR 0047](0047-a-register-can-have-no-reset-value.md) decided "all or none" for an aggregate register. It rejected a partial reset value, because it "needs a value that is no value inside a literal".

The record literal gives such a value a clear home. The recommended form for the next ADR:

```text
reg kept: b::Valid[Parcel] = b::Valid[Parcel] { data: _, valid: false };
```

The rule: in the reset value of a `reg`, a field value of a record literal can be `_`. Such a field gets no reset, and nested literals can hold `_` too. A `_` at any other place keeps its meaning of today. The options:

| Form                                                                   | Effect                                                                  |
| ---------------------------------------------------------------------- | ----------------------------------------------------------------------- |
| `P { data: _, valid: false }`, recommended                             | Each free field shows its name. `_` keeps one meaning: no value here.   |
| `P { valid: false, .._ }`                                              | Short for a wide record. The free fields have no name in the source.    |
| Two registers, as today                                                | No change. The record splits into two declarations.                     |
| A reset clause for each field, for example `reset kept.valid = false;` | A new statement form, and a register then has two places for its reset. |

The partial reset belongs to the next ADR, because it changes a decision of an accepted ADR. It also touches its own layers: `Flatten` with one reset for each leaf, the name map with `-` for each free leaf, and `cargo xtask sec`. This ADR makes the form possible and leaves it out.

### 5. Semantics and lowering

The core IR does not change. A struct is a set of leaves in the core IR. A part binding lowers to the statements that a whole binding gives for its leaves. The probes show the forms of today:

- `y := P(x, !x);` gives `(assign y$a x)` and `(assign y$b (xor x (const 1 1)))`.
- The build-up `let mut o = P(); o.a = x; o.b = !x; y := o;` gives two more `let` lines: `o$a` and `o$1v$b`.

`y.a := x; y.b := !x;` lowers to the two `assign` lines of the first form, in the order of the bindings. A record literal gives the same core IR as the positional constructor with the same values in the same order. A written order that differs from the declaration order changes the evaluation order. It can thus change the numbers in the names of temporaries, but not the logic.

The emitted SystemVerilog has one `assign` for each leaf of an output, as today. A part binding of a child input gives one connection for each leaf, as today. The library slice checks that the SystemVerilog of each migrated module is equal, or that LEC proves it equal.

### 6. Diagnostics

No code is new, and no code goes away. The rule `arch-codes` sees no change. An unknown field of a literal reuses the row `S010` "No field" of today. The new and changed rows of section 6.2, in its form:

| Code   | Case                                  | Message                                                                                                                            |
| ------ | ------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------- |
| `S001` | Entry of a record literal (new)       | an entry of a record literal is `f: e`, or a name `f` for `f: f`; write the name of the field before its value                     |
| `S007` | Field twice in a record literal (new) | the field `{f}` has a value here and at {b}; give each field one value                                                             |
| `S007` | Field without a value (new)           | the record literal of `{T}` has no value for `{f}`; give it a value, or take the rest from a value with `..v`                      |
| `S010` | Record literal of no struct (new)     | `{x}` is not a struct type; a record literal needs a struct before `{`                                                             |
| `S017` | Part as a `:=` target (changed)       | a `:=` target is a resource or a part of one, not a part of a local value; assign the local with `=`                               |
| `S018` | Overlapping binding (new)             | `{p}` overlaps the binding of `{q}` at {b}, and the declaration is at {d}; bind each part of `{r}` once                            |
| `S018` | Part without a binding (new)          | `{p}` has no binding; bind it with `{p} := ...;`, or bind the whole `{r}` once                                                     |
| `S018` | Register part without a binding (new) | the register part `{p}` has no binding and does not hold; bind it, keep it with `{p} := {p};`, or write `..{r}` in a whole binding |

Each row names its fix. The rule `spec-texts` reads the rows and the literals of both front ends in both directions.

The changed row keeps its case name, so the inventory of `spec-texts` keeps its key. Section 6.1 changes the rule text of `S017`. Its sentence "Slice 2: a `:=` target is a whole resource, never a part such as `r.a`" goes away. The new sentence is "a `:=` target is a resource or a part of one". The rule text of `S018` gets "each leaf of each wire, register, output, and child input has exactly one binding".

The pins of today change in this way:

| File                                                                                                       | After                                                                                                          |
| ---------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------- |
| `book/ch05/array_part.si`, `book/ch09/group_part.si`                                                       | Valid. The book shows them as the form of a part binding.                                                      |
| `check/s017_helper_part_target.si`                                                                         | Valid. It moves to `tests/source/elab/`.                                                                       |
| `check/s017_part_assign_output.si`, `check/s017_part_assign_register.si`, `check/s017_part_assign_wire.si` | Valid: each binds both parts. They pin the code only, with no message line. They move to `tests/source/elab/`. |
| `check/s017_family_part_target.si`, `check/s017_scalar_part_target.si`                                     | `S018` "Part without a binding" for `gnt[0].1` and `gnt.1`                                                     |
| `check/s017_target_below_handle.si`                                                                        | `S018` "Overlapping binding": `r.a` overlaps `r`                                                               |
| `check/s017_indexed_connect.si`, `check/s017_selected_connect.si`, `check/s017_target_data_index.si`       | The new `S017` text of a local value                                                                           |
| `check/s017_field_part_target.si`                                                                          | `@field(r, "a")` on a `UInt[4]` register: the text of `@field` on a `UInt`                                     |
| `lean/Silicon/Source/Test/Elab.lean`, `partAt`                                                             | The new `S017` text                                                                                            |

### 7. The section on structs in the book

Chapter 5 gets the record literal after the positional constructor, with the short form and the update form. The section "An array in a register" says today: "A `:=` target is a whole register, wire, or output. This keeps the binding rule simple". It gets the part binding and the rule of each leaf. `array_part.si` becomes its example. Chapter 9 gets `group_part.si` as a valid example. Appendix B gets the new rows.

### 8. Before and after: three excerpts of `lib/`

#### 8.1 The pilot `InstructionBuffer`

Before, from the pilot branch, lines 714 to 728:

```text
    held := !kill && (load || stays);
    let upper = Parcel(word.pc | UPPER_PARCEL, halves[1], word.xcpt, word.replay);
    kept := if (load) { upper } else { kept };

    pc := if (held) { kept.pc } else { word.pc };
    let replay_first = kept_replay || (word.replay && available >= 1 && !held);
    let replay_second = word.replay && available >= 2;
    let mut out = Instruction();
    out.xcpt0 = if (held) { kept.xcpt } else { word.xcpt };
    out.xcpt1 = if (rvc) { FetchExceptions() } else { word.xcpt };
    out.replay = replay_first || (!rvc && replay_second);
    out.rvc = rvc;
    out.inst = expand(raw);
    out.raw = raw;
    inst := b::Valid[Instruction](out, available >= 1 && complete);
```

After, with part bindings:

```text
    held := !kill && (load || stays);
    let upper = Parcel { pc: word.pc | UPPER_PARCEL, bits: halves[1], xcpt: word.xcpt, replay: word.replay };
    kept := if (load) { upper } else { kept };

    pc := if (held) { kept.pc } else { word.pc };
    let replay_first = kept_replay || (word.replay && available >= 1 && !held);
    let replay_second = word.replay && available >= 2;
    inst.valid := available >= 1 && complete;
    inst.data.xcpt0 := if (held) { kept.xcpt } else { word.xcpt };
    inst.data.xcpt1 := if (rvc) { FetchExceptions() } else { word.xcpt };
    inst.data.replay := replay_first || (!rvc && replay_second);
    inst.data.rvc := rvc;
    inst.data.inst := expand(raw);
    inst.data.raw := raw;
```

After, with one record literal:

```text
    inst := b::Valid[Instruction] {
        data: Instruction {
            xcpt0: if (held) { kept.xcpt } else { word.xcpt },
            xcpt1: if (rvc) { FetchExceptions() } else { word.xcpt },
            replay: replay_first || (!rvc && replay_second),
            rvc,
            inst: expand(raw),
            raw,
        },
        valid: available >= 1 && complete,
    };
```

The local `out` and its zero go away. Before, a forgotten `out.raw = raw;` gives a zero field with no message. After, it is `S018` for `inst.data.raw` or `S007` for `raw`. The register `kept` keeps `= _` until the next ADR gives a partial reset.

#### 8.2 The status register of `CSRFile`

Before, `lib/rocket/lib.si`, lines 1725 to 1733:

```text
    let w_mstatus = csr_wen && d_mstatus;
    let mstatus_mie = if (mret) { st.mpie } else { if (machine_trap) { false } else { st.mie } };
    let mstatus_mpie = if (mret) { true } else { if (machine_trap) { st.mie } else { st.mpie } };
    let mstatus_mpp = if (mret || machine_trap) { UInt[2](3) } else { st.mpp };
    let mstatus_mpv = if (mret) { false } else { if (machine_trap) { st.v } else { st.mpv } };
    let mstatus_gva = if (machine_trap) { io_gva } else { st.gva };
    let mstatus_v = !insn_ret && !(exception && !(trap_to_debug && reg_debug)) && st.v;
    reg_mstatus := MachineStatus(mstatus_v, mstatus_mpv, mstatus_gva, mstatus_mpp, if (w_mstatus) { b::bit(7, wdata) } else { mstatus_mpie },
        if (w_mstatus) { b::bit(3, wdata) } else { mstatus_mie });
```

After:

```text
    let w_mstatus = csr_wen && d_mstatus;
    let mie = if (mret) { st.mpie } else { if (machine_trap) { false } else { st.mie } };
    let mpie = if (mret) { true } else { if (machine_trap) { st.mie } else { st.mpie } };
    reg_mstatus.v := !insn_ret && !(exception && !(trap_to_debug && reg_debug)) && st.v;
    reg_mstatus.mpv := if (mret) { false } else { if (machine_trap) { st.v } else { st.mpv } };
    reg_mstatus.gva := if (machine_trap) { io_gva } else { st.gva };
    reg_mstatus.mpp := if (mret || machine_trap) { UInt[2](3) } else { st.mpp };
    reg_mstatus.mpie := if (w_mstatus) { b::bit(7, wdata) } else { mpie };
    reg_mstatus.mie := if (w_mstatus) { b::bit(3, wdata) } else { mie };
```

The six `Bool` and `UInt[2]` values no longer depend on their position. The nested `else { if (...) }` chains stay: issue #846 asks for `else if`. The positional constructor of today has three `Bool` fields in a row, `v`, `mpv`, and `gva`. Each line now names the field that it writes, as the Chisel source does.

#### 8.3 The node builders of `lib/soc`

Before, `lib/soc/lib.si`, lines 86 to 95:

```text
comptime fn node(name: String, kind: Nat) -> Node {
    return Node(name, kind, list(Ids), NO_SIZES, NO_SIZES, list(tl::Range), 0, 0, 0, 0, false);
}
pub comptime fn client(name: String, ids: List[Ids], emits: Sizes, supports: Sizes) -> Node {
    let mut n = node(name, CLIENT);
    n.ids = ids;
    n.emits = emits;
    n.supports = supports;
    return n;
}
```

After:

```text
comptime fn node(name: String, kind: Nat) -> Node {
    return Node {
        name, kind, ids: list(Ids), emits: NO_SIZES, supports: NO_SIZES, ranges: list(tl::Range),
        beat: 0, sinks: 0, min: 0, max: 0, early: false,
    };
}
pub comptime fn client(name: String, ids: List[Ids], emits: Sizes, supports: Sizes) -> Node {
    return Node { ids, emits, supports, ..node(name, CLIENT) };
}
```

Four `Nat` zeros in a row become four named zeros. The builder of a client becomes one expression, and the builders `manager`, `width`, and `fragmenter` follow it. The record literal serves static records, so it is a feature of elaboration too, not only of hardware.

### 9. The slices

Each slice is below 1,500 changed lines outside test data. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`). The two features are independent: the record literal changes the syntax, and the part binding changes only the evaluator. Thus each gets its own pull request.

1. **The spec.** One pull request with prose only. It changes five sections of the front-end spec. Section 5.2 gets the target walk, and section 5.6 gets the record literal. Section 6.1 gets the rules of `S017` and `S018`. Section 7.5 gets the lowering of a part, and section 11.1 gets the dump. It adds a departure line in section 1 and a decision row of the history. The rows of section 6.2 come with the code. `cargo xtask check` reports a row without its literals as a warning only, and `just ci` runs it strict. Done: `just ci` passes, and no file below `lean/`, `crates/`, or `tests/` changes. Estimate: 150 to 250 lines.

2. **Acceptance.** The owner sets this ADR to `accepted`. Done: only the status line changes.

3. **The part binding.** One pull request with these commits, in order:

   1. `feat(lean)`: `Target.own` with a part path, the walk of `targetStep`, `Need` with its parts, `bindTarget`, and `bindings`. Also the `Breach` texts of `Eval/Basic.lean`, the `Bind` of `Flatten`, and the fuel proofs. The same commit adds the rows "Overlapping binding" and "Part without a binding". It also changes the text of "Part as a `:=` target". `lake build` fails at this commit, because `partAt` of `Test/Elab.lean` holds the old text. A code commit cannot change a test value, as in pull request #790 of ADR 0047.
   2. `test(lean)`: `partAt`, and new `#guard` cases of each rule of section 3.1. `lake build` passes with no `sorry`.
   3. `feat(elab)`: `target.rs`, `inst/bind.rs`, the work state of the bindings, and `flatten.rs`.
   4. `test(elab)`: the Rust unit tests that hold the old text, alone.
   5. `feat(srcgen)`: a `Place` for a part of a resource, and a generator choice that splits a whole binding into part bindings. The generator stays within `srcgen-size`. Then `diff-si` meets the feature.
   6. `test`: the pins of section 6, also the three files `s017_part_assign_output.si`, `s017_part_assign_register.si`, and `s017_part_assign_wire.si`, which pin the code `S017` only. Then new files in `tests/source/check/`, `elab/`, and `run/`, and the lines of `tests/inventory/spec-texts.txt`. This commit makes `just ci` pass.

   Done: `just ci` passes. The two front ends give equal core text for each new file. `y.a := x; y.b := !x;` gives the core IR of `y := P(x, !x);`. The fuel of each budget file of today stays. Estimate: 500 to 800 lines outside test data.

4. **The record literal.** One pull request in the commit order of slice 3:

   1. `feat(lean)`: `Expr.record` in `Source/Syntax.lean`, then `Parse`, `Print`, `Resolve`, `Check` (pass 4), `Eval/Scan`, `Eval` and `recordOf` (pass 5), and the proofs of `Source/Proof/ParsePrint/` and `Source/Proof/Fuel/`. The same commit adds the rows of the record literal.

   2. `test(lean)`: the dump pins and new cases.

   3. `feat(parse)`: `crates/parse` (`ast.rs`, `expr.rs`, `lower.rs`, `dump.rs`, and `item.rs`), `crates/resolve/src/walk.rs`, `crates/typeck/src/walk.rs`, and `crates/elab/src/eval/record.rs`. A new public AST item, for example a `RecordExpr` node, goes into `crates/parse/api.txt` in this commit (rule `api-allowlist`).

      The error recovery `skip_item` of `crates/parse/src/item.rs` counts braces, and it ends an item after the first `}` at depth 0. A record literal in a `const` item, `const P: tl::Params = tl::Params { address: 8 };`, has such a `}`. After a syntax error inside the literal, the skip thus stops at its `}` and leaves the `;`. The next item then starts at the `;`, and the parser can report a second error there. The first error stays the reported error of the file, so no suite result changes. The commit still makes `skip_item` stop only at a `;` in a `const` item, so that a later message of the recovery stays clean.

   4. `test(parse)`: the dump pins, and a round trip of each form against the text of the Lean `Print`.

   5. `feat(srcgen)`: the printer of the generator writes some records as literals, with a shuffled order and the short form.

   6. `test`: the source suites and the inventory lines.

   Done: `just ci` passes. A record literal gives the core IR of the positional constructor with the same values in the same order. Estimate: 900 to 1,400 lines outside test data, most of it in the proofs of `parse_print`. Above 1,500 lines, the update form `..base` moves to its own pull request.

5. **The library.** `InstructionBuffer` (section 8.1), `CSRFile` (section 8.2), `tl::Error`, and the builders of `lib/soc` (section 8.3) change in a `refactor(lib)` commit. The constants `tl::Params` of the 11 test sources below `tests/source/lib/tilelink/` change in their own `test` commit, because these files are test expectations. Done: `just ci` passes, the `sec` pairs of the inventory keep their results, and the SystemVerilog of each changed module is byte-equal or proven equal by LEC. Estimate: 150 to 300 lines.

6. **The book.** Section 7. Done: `just ci` passes with `book-examples`. Estimate: 150 to 250 lines.

The total is about 2,000 to 3,000 lines in four or five pull requests. No estimate comes from a draft. The estimate of the proofs of `parse_print` is the largest risk. Slices 3 and 4 can merge in either order.

## Consequences

- A record value can name its fields, and a swap of two values of one type is then visible in the source.
- A local with the name of its field gives a short literal, so a builder such as `sigs` shrinks to one expression.
- A forgotten field is an error in each new form: `S007` in a literal, `S018` for a part binding. The `let mut` build-up keeps its silent zero, and the house style can prefer the new forms.
- A module can bind the fields of an output, a wire, a register, and a child input in separate statements. The binding rule counts leaves, not names.
- A register has no implicit hold. A hold is `..r` or `r.f := r.f;`.
- The core IR, the core checker, and the SystemVerilog do not change.
- The draft ADR 0048 (pull request #789) says that a step into a channel member is `S017`. With this ADR, such a step is a part binding. That draft must follow this rule, or state an exception.
- ADR 0044 named "a `:=` to a part of a wire or of a register" as its alternative (D), for the cost of a fill. ADR 0044 made the fill linear, so cost is no reason here. This ADR adds the part binding for reading, and #719 row 2 does not change.
- ADR 0049 keeps a bit range out of each target. A later ADR can refine the leaf rule to bits, if a use shows up.
- The review of the pilot opened three related issues. #845 asks for the inference of the arguments of a generic struct (point h). #846 asks for `else if`, and #847 for a short conversion from a `Bool` to a count.

## Alternatives considered

- **(b) Named arguments in the plain call.** No short form, and it suggests names for each call. Section 2.7 gives the cost.
- **(b') A named call `P$(f: e)`.** It has the short form, but it needs the token `$`, and it reads as a call with names. It is the form to take if names come to each call later.
- **(c) A builder on the zero.** It keeps the silent zero of a forgotten field.
- **The combinations A, C, and D.** Section 1.1 shows them. A puts a record literal and a brace concatenation on one bracket, so a dropped head can give a silent `UInt`. C and D need the token `$` and put names in a call.
- **`P(f = e)`.** `=` is a statement today, and `P(valid == v)` with a typo would be a valid `Bool` argument.
- **A partial literal with zero defaults.** A forgotten field becomes silent. `..P()` says it in the source.
- **Default values in a struct declaration.** The same silent mistake at each literal.
- **Only the named form, with no positional form.** 239 calls of `lib/` change, and the tables lose their compact rows.
- **A hold for each leaf of a register without a binding.** Section 3.5 gives the reasons.
- **Fields only, with no index step in a part binding.** The place of ADR 0044 takes a static index. One concept of a place needs both.
- **A part binding only for outputs.** A wire and a register have the same binding rule, and a child input has it too.

## Decided questions

The owner decided (a), (d), and (f) on 2026-12-26: the update form `..base` is a part of decision (a). The acceptance of this ADR takes the recommendation of the review for each other point. Each point shows two code forms from the corpus:

- **(a) The record form, jointly with the concatenation of ADR 0049.** Section 1.1 shows the four combinations on one excerpt.

  ```text
  record braces: in_d := b::Valid[D[P]] { data: D[P] { opcode, param: 0, size, source, sink: 0, denied: true, data: 0, corrupt: data }, valid: busy };
  named call:    in_d := b::Valid[D[P]]$(data: D[P]$(opcode, param: 0, size, source, sink: 0, denied: true, data: 0, corrupt: data), valid: busy);
  ```

  Decided by the owner on 2026-12-26: combination B, record braces and the concatenation `a ## b`. The brace concatenation is not taken.

- **(b) Named arguments for each call.**

  ```text
  names for each call: DecodeRow(by_funct7(OP_OP, 0, 1), sigs(legal: YES, fp: NO, rocc: NO, ...))
  constructors only:   DecodeRow(by_funct7(OP_OP, 0, 1), sigs(YES, NO, NO, ...))
  ```

  Decision: not now. The record literal covers each measured use, and a function value has no names. If names come to each call later, the opener `$(` of Spade (b') serves each kind of call.

- **(c) A limit on the positional form.**

  ```text
  free:            const P: tl::Params = tl::Params(8, 16, 2, 1, 2, false);
  named required:  const P: tl::Params = tl::Params { address: 8, data: 16, source: 2, sink: 1, size: 2, cached: false };
  ```

  The rules and their cost in the measurement:

  | Rule                                            | Calls of `lib/` that change | Calls of `tests/` that change |
  | ----------------------------------------------- | --------------------------- | ----------------------------- |
  | None, the decision                              | 0                           | 0                             |
  | Positional only up to 3 fields                  | 85                          | 183                           |
  | Positional only up to 2 fields                  | 99                          | 293                           |
  | Positional only when no two fields share a type | 123                         | 305                           |

  A rule on the types after a specialization depends on the instantiation. Then `b::Valid[T](x, v)` is valid for `T = UInt[8]` and an error for `T = Bool`. A rule on the declared types misses `D[P]`, whose widths can be equal. Decision: no rule in the language. The house style of the pilot names the literal for three fields or more, except in tables.

- **(d) A register leaf without a binding.**

  The cost shows in a register record where a state machine changes one field in one state. Take `reg_mstatus` of `CSRFile` with six fields. Assume a module that changes only `mpp`, on a trap. Each leaf bound, with part bindings:

  ```text
  reg_mstatus.mpp := if (machine_trap) { UInt[2](3) } else { reg_mstatus.mpp };
  reg_mstatus.v := reg_mstatus.v;
  reg_mstatus.mpv := reg_mstatus.mpv;
  reg_mstatus.gva := reg_mstatus.gva;
  reg_mstatus.mpie := reg_mstatus.mpie;
  reg_mstatus.mie := reg_mstatus.mie;
  ```

  Each leaf bound, with the update form:

  ```text
  reg_mstatus := MachineStatus { mpp: if (machine_trap) { UInt[2](3) } else { reg_mstatus.mpp }, ..reg_mstatus };
  ```

  Implicit hold:

  ```text
  reg_mstatus.mpp := if (machine_trap) { UInt[2](3) } else { reg_mstatus.mpp };
  ```

  Under the first rule, part bindings cost one hold line for each other field: 5 here, and 27 for a record of the size of `IntCtrlSigs`. The update form costs one line, but it changes the form of the statement. Under both rules, the changed field writes its own `else { reg_mstatus.mpp }`, because an arm of a hardware `if` holds no `:=`. The hold rule thus saves only the lines of fields that the module never changes. In `CSRFile` of today, each field of `reg_mstatus` and `reg_dcsr` changes, so no hold line occurs.

  Decided by the owner on 2026-12-26: each leaf bound. A register leaf with no binding is `S018`, and no leaf holds by itself. The update form keeps the cost at one line. The hold rule would also need a rule for a register with no binding at all.

- **(e) The partial reset in this ADR or the next.**

  ```text
  today:     reg kept: Parcel = _;  reg held: Bool = false;
  next ADR:  reg kept: b::Valid[Parcel] = b::Valid[Parcel] { data: _, valid: false };
  ```

  Decision: the next ADR, with the form `P { data: _, valid: false }` as its starting point.

- **(f) The update form `..base` in this ADR.**

  ```text
  with:    return Node { ids, emits, supports, ..node(name, CLIENT) };
  without: let mut n = node(name, CLIENT); n.ids = ids; n.emits = emits; n.supports = supports; return n;
  ```

  Decided by the owner on 2026-12-26, as a part of (a): yes. It is the explicit form of a partial value, and it gives the hold of a register a short form.

- **(g) A static index in a part binding.**

  ```text
  with an index:   comptime for i in 0..N { taps[i] := f(i); }
  fields only:     let mut t = [UInt[8]; N](); comptime for i in 0..N { t[i] = f(i); } taps := t;
  ```

  Decision: yes, for one concept of a place.

- **(h) The arguments of a generic struct from its fields.**

  ```text
  explicit: b::Valid[Instruction] { data: out, valid: v }
  inferred: b::Valid { data: out, valid: v }
  ```

  Decision: not in this ADR. A struct use without its arguments is `S007` today. An inference would follow ADR 0043, in its own ADR. Issue #845 tracks it.

## Open

Claims that this ADR did not verify:

- **The recovery of the parsers.** Section 9 says that a second error after `skip_item` changes no suite result, because the first error decides. This ADR did not run such a source.

- **The form of Spade.** The named call `f$(a: x, b)` and its short form come from the documentation of Spade, not from a run.

- **The measurement is a text scan.** It misses a constructor through a local that holds a type. It also takes the struct `P` of one test file for each other file with a struct `P`.

- **The size of slices 3 and 4.** No draft exists. The proofs of `parse_print` for an entry list and an optional base are the largest unknown.

- **The margin of `srcgen-size`.** This ADR did not measure it.

- **The SystemVerilog of the migrated modules.** This ADR expects an equal text or a short LEC, but did not measure it.

- **The text of `s017_field_part_target.si`.** The new text is the text of `@field` on a `UInt`. This ADR did not run it.

- **The cover check in O(1).** It needs the leaf count of the type of each resource. The type metadata holds it (section 5.4), but this ADR did not check the Rust state for it.

## Decisions that the owner must confirm

- A struct value with named fields is a record literal `P { f: e }`, with the short form `P { f }` and the update form `P { f: e, ..b }`. Reason: the short form with no new token, and no names in a call.
- The record form and the concatenation of ADR 0049 are one decision: combination B, record braces with the operator `a ## b`. The owner decided it on 2026-12-26. The brace concatenation `{a, b, c}` is not taken. Reason: no silent confusion of a short record literal with a concatenation (section 1.1).
- A record literal names each field once. A missing field is `S007`, and the zero of the rest is `..P()`. Reason: no silent default.
- The positional constructor stays, with no limit. Reason: the tables of `lib/rocket`, and records of one or two fields.
- Named arguments for functions and instances are not part of this ADR. Reason: a function value has no names, and each kind of call needs a rule.
- A `:=` target can name a part of a resource with static steps. Each leaf has exactly one binding, and a whole binding and a part binding conflict. Reason: one rule over leaves, with the rule of today as its special case.
- A register leaf without a binding is `S018`, with no implicit hold. The owner decided this on 2026-12-26. Reason: one rule for each resource, and the hold has the short form `..r`.
- The core IR does not change, and no error code is new.
- The partial reset of a record register belongs to the next ADR, with the form `P { data: _, valid: false }`.
- The slices are the spec, the acceptance, the part binding, the record literal, the library, and the book.
