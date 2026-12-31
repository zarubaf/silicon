# 54. A `match` arm can list patterns: `A | B => x`

- Status: accepted
- Date: 2026-12-31

## Context

The house-style rewrite of `MulDiv` (#932) found the gap of issue #936. A `match` arm has one pattern, so a test for one of two states needs two arms with the same value. An enum has no `==`, so a `match` is the only test of a variant. The owner said on an earlier gap of the language: "look at good languages how they handle this. This really needs to be more solid."

### What exists today

Each fact comes from `main` at `d1629031`.

| Layer              | Fact                                                                                                                                                                                                                                                                                     |
| ------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Decision           | [ADR 0027](0027-match-patterns-are-literals-and-variants.md): a pattern is an integer literal, also with `-`, or `true`, or `false`. It can also be a variant path with one binder or `_` for each payload value, or `_`. A constant, a static expression, and a range are not patterns. |
| Spec               | Front-end spec, section 5.6, **Pattern syntax errors**. A `\|` after a pattern is `S001` at that token. The spec names it with a bare name, a nested pattern, an expression, and a range.                                                                                                |
| Lean parser        | `pattern` in `Parse.lean` reads one pattern, then expects `=>`. Each other token is `S001` with `patternText`.                                                                                                                                                                           |
| Rust parser        | `pattern` and `variant_pattern` in `crates/parse/src/expr.rs`, with the same text.                                                                                                                                                                                                       |
| AST and dump       | `Pattern` has the cases `wild`, `int`, `bool`, and `variant` (`Syntax.lean`, `crates/parse/src/ast.rs`). An `Arm` holds one pattern. The dump is `(arm <pat> <value>)`.                                                                                                                  |
| Arm checks         | Each arm runs these steps in order: the pattern charge, the kind check (`S010`), and the fit check (`S012`). Then the coverage share, and the check for a value of an earlier arm (`S021`).                                                                                              |
| Ordered map        | The checks keep one map from each value of a pattern to the first arm that matches it. A key is an integer in the order of the type.                                                                                                                                                     |
| Coverage           | The check counts each value of the scrutinee type, not only the declared tags (ADR 0021). A `_` that matches no value is `S021`.                                                                                                                                                         |
| Static scrutinee   | The selection finds the value in the ordered map, and only the selected arm evaluates.                                                                                                                                                                                                   |
| Hardware scrutinee | Each arm evaluates once, under its guard. Arm `i` gets the select `(icmp eq x c_i)`. The select of `_` is `(xor (or s_0 ... s_(n-1)) (const 1 1))`. A result leaf is `(or (and (replicate s_0 w) v_0) ...)` over the arms (section 7.4).                                                 |
| Elaborator         | `patternKey`, `coverArm`, `matchArms`, and `matchHw` in `Eval/Match.lean`. `pattern_key`, `cover_arm`, `match_arms`, `hw_match`, and `arm_selects` in `crates/elab/src/eval/matching.rs`.                                                                                                |
| Generator          | `srcgen` draws `match` programs (`crates/srcgen/src/build/hw_match.rs`, `matches.rs`), and its evaluator predicts their values.                                                                                                                                                          |

LSF job 29902193 ran these probes on `main` at `d1629031` with `silicon` and `silicon-check`. The two front ends gave the same output for each probe:

| Source                                                         | Result                                                                                                                                                      |
| -------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `y := match (s) { 0 \| 1 => a, _ => b };`                      | `S001` "expected a pattern: an integer, `true`, `false`, `E::V(..)`, or `_`; compare with a constant in an `if`" at the `\|`                                |
| `y := match (s) { 0, 1 => a, _ => b };`                        | The same `S001` at the `,`                                                                                                                                  |
| `y := match (p) { P::A \| P::B => true, _ => false };`         | The same `S001` at the `\|`                                                                                                                                 |
| `y := match (s) { 0 => a, 1 => a, _ => b };` with `s: UInt[2]` | Two selects `y$0t` and `y$1t`, and `(or (or (and (replicate y$0t 8) a) (and (replicate y$1t 8) a)) (and (replicate (xor (or y$0t y$1t) (const 1 1)) 8) b))` |

The last probe shows the workaround in the circuit: the value `a` goes into two `and` terms.

### The places in `lib/`

`lib/rocket` has 10 lines `TODO(#936)`: `muldiv.si` (1), `hellacache.si` (1), `core.si` (3), `csr.si` (2), `pmp.si` (2), and `alu.si` (1).

A scan of `lib/` read each `match` and grouped the arms other than `_` by the text of their expression, with the blanks normalized. Equal text in one `match` gives the same value, because an arm is pure and no arm of a group has a binder.

| Measure                                              | Count                                             |
| ---------------------------------------------------- | ------------------------------------------------- |
| `match` expressions in `lib/`                        | 45                                                |
| `match` expressions with a group of two or more arms | 25: 10 with a `TODO(#936)`, 15 without            |
| Groups                                               | 32: 31 of variant patterns, 1 of integer patterns |
| Arms in a group                                      | 95                                                |
| Arms that a list removes                             | 63                                                |
| Groups with the value `true` or `false`              | 19                                                |
| Patterns of a group with a binder                    | 0                                                 |

Three excerpts:

```text
lib/rocket/hellacache.si:
fn is_amo(cmd: MemoryCommand) -> Bool {
    return match (cmd) {
        MemoryCommand::XaSwap => true,
        MemoryCommand::XaAdd => true,
        ... seven more arms with `=> true` ...
        _ => false,
    };
}

lib/rocket/pmp.si:
    return match (entry.cfg.a) {
        PMPAddressMatch::Off => false,
        PMPAddressMatch::Tor => bottom <= addr && addr < top,
        PMPAddressMatch::Na4 => in_region,
        PMPAddressMatch::Napot => in_region,
    };

lib/rocket/rvc.si, integer patterns:
    let ca_funct3 = match (c[12] ## c[6:5]) {
        0b0_00 => isa::F3_ADD,
        ...
        0b1_00 => isa::F3_ADD,
        0b1_01 => isa::F3_ADD,
        ...
    };
```

### What the workaround costs

- A value of a group stands in each arm of the group. A change of the value must change each copy, and a missed copy gives a wrong value with no error.
- The circuit holds one `and` term for each arm, also when the arms have one value.
- Helper functions such as `writes`, `sets_or_clears`, and `is_amo` exist to name a set of variants, and each body lists one arm for each variant.
- The hardware style guide lists the gap with the form "One arm for each pattern, with the same value".

## Decision

### 1. The grammar

An arm holds a list of one or more patterns, separated by `|`. The rule of an arm in section 5.6 changes:

```text
before: arm = pattern, "=>", expr ;
after:  arm = pattern, { "|", pattern }, "=>", expr ;
```

`pattern` keeps its forms of ADR 0027. A list of two or more patterns has two restrictions, and each is `S001`:

- No pattern of the list is `_`. The pattern `_` stands alone in its arm, because it takes each other value.
- No variant pattern of the list has a binder. Each payload value takes `_`, for example `Op::Load(_) | Op::Store(_, _)`. Section 3 gives the reason.

No `|` comes before the first pattern or after the last pattern. A list is one level deep, because a pattern holds no other pattern.

**No clash with the bit OR.** A pattern is never an expression. After a pattern, the parser reads `|` or `=>`, and each other token is `S001` with the text of today. The expression of the arm starts after `=>`, so a `|` there is the bit OR of today. Thus `0 | 1 => a | b` reads the patterns `0` and `1` and the value `a | b`. Each source that parses today keeps its parse, because `|` after a pattern is `S001` today.

### 2. The checks

Each pattern of a list runs the arm checks of today, in list order. These are the pattern charge, the kind check (`S010`), and the fit check (`S012`). Then the coverage share, and the check for a value that an earlier pattern matches (`S021`). The first error stops the checks, as today. These rules follow:

- **Kind.** Each pattern has the kind of the scrutinee type. `1 | true` on a `UInt` is `S010` at `true`, and `P::A | Q::B` on a `P` is `S010` at `Q::B`.
- **Fit.** Each literal fits the scrutinee type. `0 | 4` on a `UInt[2]` is `S012` at `4`.
- **A value twice.** A pattern that matches a value of an earlier pattern is `S021` "Second match of a value". The earlier pattern can be in an earlier arm or earlier in the same list. `{b}` of the text is the position of that earlier pattern. Thus `A | A => x` is `S021` at the second `A`.
- **Coverage.** The ordered map holds each value once, so the coverage check counts the values of all lists with no change. A `_` after arms that cover each value is `S021`, as today.
- **An arm after `_`.** It is `S021` at the first pattern of its list, with the text of today.
- **Scrutinee types.** A list takes each scrutinee type of today: `Bool`, `UInt[W]`, `SInt[W]`, `Int`, `Nat`, and an enum. `true | false` covers a `Bool`.

The arm expression evaluates once, and its type joins with the other arms by the rule of today. A list does not change the number of arms. The walk of a hardware `match` thus sees `m` arms, as before. So does the select of integers of [ADR 0050](0050-literals-take-the-type-of-their-use-and-a-call-gives-a-width.md).

### 3. No binder in a list

By section 7.4, a binder of a variant pattern reads the payload bits of its variant. In a list of two variants, one name would read the bits of the variant that matched. Its value would be a `mux` of two unpacks by the selects. That is a new construct of the elaborator. Rust and OCaml permit it with a rule: each pattern of the list binds the same names with the same types. No group of `lib/` needs it. A later ADR can add the rule of Rust with no break, because each such source is `S001` now (decided question 2).

**When the checks run.** The parser reads the whole list first. The check for `_` and the check for a binder run when the list ends at `=>`. Thus a syntax error inside the list comes first, for example a bad token after a `|`. Both parsers follow this order, so both front ends report the same first error. Of the two checks, the first `_` or binder of the list in source order gives the error.

### 4. The meaning: one select for each arm

A list adds no core construct. It changes only the select of its arm.

**Static scrutinee.** Each value of each pattern of the list maps to the arm in the ordered map. The selection finds the value in the map, as today, and only the selected arm evaluates.

**Hardware scrutinee.** Let arm `i` have the patterns with the keys `c_1` to `c_p`. Its select is the `or` chain of the compares, in list order:

```text
p = 1:   s_i = (icmp eq x c_1)                                   ; the select of today
p >= 2:  s_i = (or (or (icmp eq x c_1) (icmp eq x c_2)) ... (icmp eq x c_p))
```

For a variant, `x$tag` takes the place of `x`, as today. The lowering builds the left spine of the `or` chain in a loop. The chain so far binds to a temporary when its height reaches 64, as the lowering of `rest` does with `deep` in `crates/elab/src/flatten.rs` (section 7.4). Thus a long list follows the height rule of the select of `_`. The select of `_` and each result leaf read the arm selects `s_i` by the rows of today. The nodes `icmp eq` and `or` exist in the core IR, so the Lean semantics of the core IR need no new rule. A build validates the emitted core IR as today.

LSF job 29928015 ran an `if` with the same select on `main` at `d1629031`. `y := if (s == 0 || s == 1) { a } else { b };` gives `(assign y (mux (or (icmp eq s (const 2 0)) (icmp eq s (const 2 1))) a b))` in both front ends. That is the select form that a list gives.

**Example.** The probe above with a list. The core text is the expected result, not a probe:

```text
source:  y := match (s) { 0 | 1 => a, _ => b };
core:    (let y$0t (bits 1) (or (icmp eq s (const 2 0)) (icmp eq s (const 2 1))))
         (assign y (or (and (replicate y$0t 8) a) (and (replicate (xor y$0t (const 1 1)) 8) b)))
```

**The same values as the workaround.** Take the `p` arms of the workaround, each with a copy of the expression. For each scrutinee value, the arm with a list gives the same value. At most one compare of a `match` is 1, and the copies have one value. Thus the OR of the `p` terms equals one term with the OR of the selects. The rewrite of `lib/` thus keeps the behavior, and each `sec` pair of a library design proves it on the new core text.

**Why not a copy of the arm for each pattern.** Take a rewrite of `A | B => e` into `A => e, B => e` before the checks. It evaluates `e` two times. The circuit then holds two copies, and the charges double. The names of the second copy shift, and a diagnostic in `e` comes two times. A nested `match` in `e` with lists multiplies the copies. One select for each arm avoids each of these effects.

**Marks.** Only the `or` reads a compare of a list, so a compare of a list gets no mark. The arm select `s_i` gets a mark by the use count of today. A source with no list thus keeps its core text and its fuel byte for byte, and no pin changes.

**Charges.** Each pattern of a list charges its pattern charge of today. Each compare charges the size of its key constant, as a select of today does. The `or` chain charges `p - 1` hardware operations before its nodes exist. Slice 1 writes the exact rows into section C2 of the cost spec.

### 5. The AST and the dump

The list is part of the arm, as in Lean 4: `Arm.mk (pats : List Pattern) (value : Expr)` in Lean, and `Arm { pats: Vec<Pattern>, value: Expr }` in Rust. `Pattern` keeps its four cases. A pattern thus holds no list, and no AST holds a nested list. The dump of an arm with one pattern stays `(arm <pat> <value>)`, so the dump of each source of today does not change. An arm with two or more patterns dumps as `(arm (<pat> ...) <value>)`. The parser makes a list of at least one pattern. In a list of two or more, no pattern is `_` and none has a binder. The precondition of `parse_print` (section 10.3) gets a clause with these rules. `Print.lean` writes the patterns with `|` between them. A later test form such as `x is A | B` would need a list of patterns outside an arm, so it needs its own ADR (decided question 3).

### 6. Decode covers, ranges, and #934

`system_instruction` in `lib/rocket/csr.si` decodes the field `funct12` by covers. WFI is each value from 0x100 to 0x1FF. A return is each value from 0x300 to 0x303 and from 0x400 to 0x7FF. CEASE is each value from 0x304 to 0x307. A list of literals cannot write a cover of 256 or 1,024 values in a readable form. The covers need a range pattern or a mask pattern with don't-care digits. ADR 0027 excludes ranges, and ADR 0050 gives don't-care digits to a later ADR. This ADR adds neither.

Issue #934 is a separate gap. A `sec` pair compares the two sides on each value of an input. A rewrite with a `_` arm must thus keep the result of each code without a variant. A list does not change this rule. Each value without a variant still selects the `_` arm.

A later range or mask pattern joins a list as one more pattern kind, for example `0x100..=0x1FF | 0x304`. The rules of section 2 then hold for each pattern of the list, with the coverage share of a range.

### 7. Other languages

- **Rust.** `A | B => e`, also nested in a pattern. Each pattern of a list binds the same names with the same types. Silicon takes the token `|`, with no binder (section 3).
- **OCaml and F#.** `| A | B -> e`. Each pattern binds the same names. Silicon takes the token `|`.
- **Lean 4.** `| .a | .b => e`. The list belongs to the arm of a `match`, and each pattern binds the same names. Silicon takes the place of the list in the arm (section 5).
- **Haskell.** The extension `OrPatterns` of GHC 9.12 writes `(A; B)`, nested in a pattern. A list binds no name. Silicon takes the rule of no binder.
- **Scala and Python 3.10.** `case A | B =>` and `case A() | B():`. Scala permits no binder in a list, and Python asks for the same names. Silicon takes the rule of Scala.
- **VHDL.** `when "00" | "01" =>`, and ranges `0 to 3`. A list has no binder. VHDL shows the token `|` for a list of choices in a hardware language.
- **Swift.** `case .a, .b:`. Each pattern binds the same names with the same types. Silicon does not take `,` (alternatives).
- **Zig.** `a, b => e`, and ranges `1...5`. A list has one capture of one type. Silicon does not take `,`.
- **SystemVerilog.** `case` items `2'b00, 2'b01: ...`, `inside` with ranges, and `casez` with `?`. A list has no binder. Ranges and `?` wait for their own ADR.
- **Chisel.** `switch (x) { is (a, b) { ... } }`. A list has no binder. Silicon takes the list, but not the form of a function call.
- **Bluespec SystemVerilog.** `case` items `2, 3: ...`. A list has no binder. Silicon does not take `,`.

Rust, OCaml, Scala, Python, and VHDL write a list with `|`. Swift, Zig, SystemVerilog, and Bluespec write it with `,`. Silicon takes `|`, because in Silicon a `,` ends an arm (alternatives). The coverage rules stay those of ADR 0021: each pattern counts for coverage, and a value in two patterns is an error.

### 8. The texts

No code is new. The rule `arch-codes` sees no change. Section 6.2 gets two new rows of `S001`:

```text
S001  `_` in a list of patterns (new):
      the pattern `_` matches each other value, so it stands alone in its arm; remove `_` or the other patterns of the arm
S001  Binder in a list of patterns (new):
      a pattern of a list binds no name; write `_` for each payload value, or give the variant its own arm
```

Two rows keep their text:

- `S001` "Pattern" now applies at a token after a pattern that is not `|` and not `=>`.
- In `S021` "Second match of a value", `{b}` is the position of the earlier pattern, also in the same list.

The position of the new `S001` texts is the `_` and the binder. The rule `spec-texts` reads the new rows and the literals of both front ends.

### 9. Before and after

```text
before: let done = match (state) {
            Phase::DoneMultiply => true,
            Phase::DoneDivide => true,
            _ => false,
        };
after:  let done = match (state) { Phase::DoneMultiply | Phase::DoneDivide => true, _ => false };

before: PMPAddressMatch::Na4 => in_region,
        PMPAddressMatch::Napot => in_region,
after:  PMPAddressMatch::Na4 | PMPAddressMatch::Napot => in_region,

before: CSRAddress::Mcycle => cycle[31:0],
        CSRAddress::Mcycleh => cycle[63:32],
        CSRAddress::Cycle => cycle[31:0],
        CSRAddress::Cycleh => cycle[63:32],
after:  CSRAddress::Mcycle | CSRAddress::Cycle => cycle[31:0],
        CSRAddress::Mcycleh | CSRAddress::Cycleh => cycle[63:32],

before: 0b0_00 => isa::F3_ADD,
        0b1_00 => isa::F3_ADD,
        0b1_01 => isa::F3_ADD,
after:  0b0_00 | 0b1_00 | 0b1_01 => isa::F3_ADD,
```

A long list goes on several lines, with each `|` at the start of a line. The hardware style guide gives the layout:

```text
fn is_amo(cmd: MemoryCommand) -> Bool {
    return match (cmd) {
        MemoryCommand::XaSwap
            | MemoryCommand::XaAdd
            | MemoryCommand::XaXor
            | MemoryCommand::XaOr
            | MemoryCommand::XaAnd
            | MemoryCommand::XaMin
            | MemoryCommand::XaMax
            | MemoryCommand::XaMinu
            | MemoryCommand::XaMaxu => true,
        _ => false,
    };
}
```

The rewrite of `lib/` changes the core text of each changed `match`: one select and one `and` term for each group, not one for each arm. The `STEP` vectors of the library tests stay equal, and the `sec` pairs prove the equality.

### 10. The slices

Each slice stays below 1,500 changed lines. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`).

| Slice             | Content                                                                                                                                                                                                                                                                                                                                                                                                                                                                              | Lines     | Done when                                                                                                                                          |
| ----------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | --------- | -------------------------------------------------------------------------------------------------------------------------------------------------- |
| 1. Spec           | `docs(design)`: the departure in section 1. Section 5.6 gets the patterns, the checks, and the ordered map. Section 7.4 gets the select row, and section 6.2 gets the texts. Section 10.3 gets the theorem rows, and section C2 gets the charges. The history document gets a decision row, and row F25 gets a reference to this ADR.                                                                                                                                                | about 200 | `just ci` passes. No file below `lean/`, `crates/`, or `tests/` changes.                                                                           |
| 2. Acceptance     | `docs(adr)`: the owner sets the status to `accepted`.                                                                                                                                                                                                                                                                                                                                                                                                                                | 1         | Only the status line changes.                                                                                                                      |
| 3. Lean           | `feat(lean)`: the list of `Arm` in `Syntax.lean`, `pattern` and `arms` in `Parse.lean`, and the dump and the printer in `Print.lean`. Also `Resolve.Pattern` and the variant paths in `Resolve.lean`, the patterns of `Check.lean`, and `patternKey`, `matchArms`, and `matchHw` in `Eval/Match.lean`. The users of a pattern in `Proof/Names.lean` and `Proof/ParsePrint/Erase.lean` follow. The proofs of `parse_print`, the fuel, and the theorem rows follow. Then `test(lean)`. | about 600 | `lake build` passes with no `sorry`.                                                                                                               |
| 4. Rust           | `feat(parse)`, `feat(resolve)`, `feat(typeck)`, and `feat(elab)` in that order: the list of `Arm`, the parser and the dump, the walks, the scan, and `pattern_key`, `match_arms`, `hw_match`, and `arm_selects`. A `test` commit after each code commit, then `test` for the pins.                                                                                                                                                                                                   | about 900 | `just ci` passes. Each test of the table below gives the same output in both front ends (`just diff`).                                             |
| 5. Generator      | `feat(srcgen)`: the generator draws a list for some arms, and its evaluator maps each value of the list to the arm.                                                                                                                                                                                                                                                                                                                                                                  | about 120 | `just diff-si` passes, and the rule `srcgen-size` passes.                                                                                          |
| 6. Book and style | `test(doc)`, then `docs(doc)`: chapter 7, section on numbers and patterns, says that an arm can list patterns. The row of #936 goes out of the known gaps of the hardware style guide, and the layout of section 9 goes in.                                                                                                                                                                                                                                                          | about 150 | `just ci` passes, with the rule `book-examples`.                                                                                                   |
| 7. Library        | The 32 groups of the 25 `match` expressions of `lib/`, and the 10 lines `TODO(#936)`. The commit is `refactor(lib)` when no test changes, else `feat(lib)` and a `test` commit for each changed pin of fuel or names.                                                                                                                                                                                                                                                                | about 250 | `just ci` passes. The `STEP` vectors of `tests/source/lib/` do not change, and each `sec` pair passes. `grep -rn "TODO(#936)" lib/` finds nothing. |

The tests of slices 3 and 4, each with the same output in both front ends:

<!-- vale off -->

| Kind   | Source                                                                                                | Result                                                           |
| ------ | ----------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------- |
| Accept | `match (s) { 0 \| 1 => a, _ => b }` on `UInt[2]`, hardware                                            | The core of section 4. `run` gives the values of the workaround. |
| Accept | `match (p) { P::A \| P::B => 1, P::C => 2, _ => 3 }` on an enum of three variants and a tag of 2 bits | One select for each arm                                          |
| Accept | `match (c) { true \| false => x }`                                                                    | `x`, with full coverage and no `_`                               |
| Accept | A list on a static scrutinee in a `comptime fn`                                                       | The value of the arm of the list                                 |
| Accept | `match (s) { 0 \| 1 \| 2 \| 3 => x }` on `UInt[2]`                                                    | Full coverage with one arm                                       |
| Accept | `0 \| 1 => a \| b`                                                                                    | The patterns `0` and `1`, and the value `a \| b`                 |
| Reject | `A \| _ => x`                                                                                         | `S001` "`_` in a list of patterns" at the `_`                    |
| Reject | `Op::Load(v) \| Op::Store(v) => v`                                                                    | `S001` "Binder in a list of patterns" at the first `v`           |
| Reject | `1 \| true => x` on `UInt[2]`                                                                         | `S010` at `true`                                                 |
| Reject | `0 \| 4 => x` on `UInt[2]`                                                                            | `S012` at `4`                                                    |
| Reject | `A \| A => x`                                                                                         | `S021` "Second match of a value" at the second `A`               |
| Reject | `A => x, B \| A => y`                                                                                 | `S021` "Second match of a value" at the second `A`               |
| Reject | `0 \| 1 \| 2 \| 3 => x, _ => y` on `UInt[2]`                                                          | `S021` at the `_`, which matches no value                        |
| Reject | `0 \| 1 => x` on `UInt[2]` with no `_`                                                                | `S021`, the value 2 is not covered                               |
| Reject | `\| A => x` and `A \| => x`                                                                           | `S001` "Pattern" at the first `\|` and at the `=>`               |

<!-- vale on -->

## Consequences

- A set of values with one result is one arm. The 25 `match` expressions of `lib/` lose 63 arms, and the 10 lines `TODO(#936)` go.
- The circuit of a group has one `and` term, not one for each value.
- The core IR, the Lean semantics of the core IR, and translation validation do not change. A list uses the core nodes `icmp eq` and `or` of today.
- Each source of today keeps its dump, its core text, its fuel, and its diagnostics.
- The work is in both parsers, the resolver, the elaborator of `match`, the generator, the spec, the book, and the style guide. `srcgen` grows, so slice 5 must keep the rule `srcgen-size`. The review of PR #996 measured 71.6% on `main` at `d1629031`: 24,912 lines of `srcgen` against 34,817 lines of `elab`, below the ceiling of 83%.
- A long list repeats the enum name in each pattern, for example `MemoryCommand::` nine times in `is_amo`. The language has no import of variants, and this ADR adds none.
- The token `|` has two meanings, a list of patterns before `=>` and the bit OR after it. The grammar keeps them apart, but a reader sees both in one arm.

## Alternatives considered

- **`,` between patterns (Swift, Zig, SystemVerilog, Bluespec, Chisel `is(a, b)`).** In Silicon a `,` ends an arm. The parser can read `A, B => x` only by the token after `B`. A deleted `=> v` then gives a valid source with another meaning and no error. Take the arms `A => 1, B => 2, C => 2`. A deleted `=> 2` after `B` gives `A => 1, B, C => 2`, and `B` gets the value of `C`. This is a silent mistake.
- **A keyword `or`.** It takes a name from each program, and the owner prefers few keywords. It reads as the logical OR of two conditions, not as a choice of values.
- **A named set of patterns.** An example is `const SHIFTS = [AluFn::Sr, AluFn::Sra];` with the test `x in SHIFTS`. ADR 0027 excludes a constant as a pattern. A bare name is then a constant or a binder, which is the trap of Rust. A set as a value needs a set type or an operator `in`. The coverage check then reads a value, not a pattern.
- **A helper function for each set.** It is the workaround of today, for example `writes` and `is_amo`. It names the set, but its body still has one arm for each value. With lists, a helper function stays a good tool to name a set, and its body gets short.
- **Range patterns only, for example `1..=3`.** None of the 32 groups is a range of values. 31 groups are variants, whose tag order is a detail of the encoding. The one group of integers, `0b000`, `0b100`, and `0b101`, is not contiguous. Ranges serve the decode covers of section 6, and they wait for their own ADR.
- **A copy of the arm for each pattern.** Section 4 gives the reasons: the expression evaluates once for each pattern.
- **A guard, for example `A if c => x`.** With a guard, the coverage of an arm depends on a value. The coverage check of today then does not hold. It does not close this gap.

## Decided questions

The owner took each recommendation on 2026-12-31:

- **(1) The separator.** Decided: `|`, as Rust, OCaml, Lean 4, Scala, Python, and VHDL. A `,` ends an arm in Silicon, so `,` would make a deleted `=> v` a silent mistake.

  ```text
  valid:  0b0_00 | 0b1_00 | 0b1_01 => isa::F3_ADD,
  S001:   0b0_00, 0b1_00, 0b1_01 => isa::F3_ADD,
  ```

- **(2) Binders in a list.** Decided: no binder now. Each payload value of a pattern in a list is `_` (section 3). No place of `lib/` needs a binder, and the rule of Rust can come later with no break.

  ```text
  valid:  Op::Load(_) | Op::Store(_, _) => true,
  S001:   Op::Load(v) | Op::Store(v, _) => v,
  ```

- **(3) A test expression.** Decided: a separate issue, #998. 19 of the 32 groups give `true` or `false`, with `_` for the other value, and a form such as `x is A | B` would replace such a `match`. The form is a second concept, a test of a pattern. It needs its own ADR for three reasons. In an expression, `|` is the bit OR, so `x is A | b` reads as the list `A | b` or as `(x is A) | b`. The form also needs a precedence next to `==`, and a place in a condition. The list of this ADR is its base.

  ```text
  today and with this ADR:  let done = match (state) { Phase::DoneMultiply | Phase::DoneDivide => true, _ => false };
  issue #998:               let done = state is Phase::DoneMultiply | Phase::DoneDivide;
  ```

## Claims not verified

- The size of the change to the proofs of `parse_print` and of the fuel. Slice 3 measures it.
- That each `sec` pair of `lib/rocket` and `lib/tilelink` passes on the new core text. Slice 7 runs them.
