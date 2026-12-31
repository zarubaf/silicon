# 53. An `else` arm can be the next `if`: `if (a) { x } else if (b) { y } else { z }`

- Status: accepted
- Date: 2026-12-31

## Context

The review of the style pilot (#837) found the gap of issue #846. A select of three values needs an `if` in the braces of the `else` arm, and each more value adds one level of braces. The short form `else if` is `S001`. The owner said on an earlier gap of the language: "look at good languages how they handle this. This really needs to be more solid."

### What exists today

Each fact comes from `main` at `d1629031`.

| Layer          | Fact                                                                                                                                                                                                                                                                                                     |
| -------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Grammar        | `conditional = "if", "(", expr, ")", "{", expr, "}", "else", "{", expr, "}"` in `doc/reference/SILICON_GRAMMAR.ebnf`. Each arm holds one expression. The `else` is not optional.                                                                                                                         |
| `comptime if`  | A statement: `ct_if = "comptime", "if", "(", expr, ")", block, [ "else", block ]`. Its `else` is optional, and its arms hold statements.                                                                                                                                                                 |
| Lean parser    | `Parse.lean` reads `kw "else"`, then `symOr "{" elseArm`. `elseArm` throws `S001` with `elseIfText` at an `if`, and `` expected `{` `` at each other token. `ctElse` does the same after a `comptime if`.                                                                                                |
| Rust parser    | `cond_form` in `crates/parse/src/expr.rs` and `comptime_stmt` in `crates/parse/src/stmt.rs` give the same two texts.                                                                                                                                                                                     |
| AST and dump   | `Expr.cond (pos) (cond yes no : Expr)`. The dump is `(cond <cond> <yes> <no>)`, and `pos` does not print.                                                                                                                                                                                                |
| Spec texts     | Section 6.2 of the front-end spec has the rows "`else if`" and "`else if` after a `comptime if`". The text names the nested form: `` write `else { if (c) { a } else { b } }` ``.                                                                                                                        |
| Missing `else` | `if (a) { 1 };` is `S001` `` expected `else` `` (pin `tests/source/parse/s001_if_no_else.si`).                                                                                                                                                                                                           |
| Height         | Each AST node adds 1 to the height of an expression. A height above the syntax depth N is `S001` "Expression height" (section 6.2). The default N is 4096 (`DEFAULT_SYNTAX_DEPTH` in `crates/parse/src/lib.rs`).                                                                                         |
| Recursion      | The Rust unit test `a_chain_of_else_if_is_a_syntax_error_without_deep_recursion` parses a chain of 1,000,000 `else if` and expects the `S001` at the first one.                                                                                                                                          |
| Elaboration    | A static condition selects one arm, and only that arm evaluates. A hardware condition evaluates both arms and makes one `mux` (section 5.6). By [ADR 0050](0050-literals-take-the-type-of-their-use-and-a-call-gives-a-width.md), nested `if` expressions of static integers are one select of integers. |
| Pins           | `tests/source/parse/s001_else_if.si`, `s001_comptime_else_if.si`, `s001_comptime_else_comptime_if.si`, `s001_else_without_brace.si`, and the book files `tests/source/book/ch02/else_if.si` and `select.si`.                                                                                             |
| Printer        | `Print.lean` prints a source AST for the theorem `parse_print` (section 10.3). It writes an `if` in an `else` arm in braces. No command formats a source file: `silicon fmt` prints core IR.                                                                                                             |

LSF job 29902193 ran two probes on `main` at `d1629031` with `silicon` and `silicon-check`. The two front ends gave the same output for each probe:

| Source                                                | Result                                                                                                                      |
| ----------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- |
| `y := if (c) { a } else { if (d) { b } else { 0 } };` | Dump `(cond (name "c") (name "a") (cond (name "d") (name "b") (num 0)))`, core `(assign y (mux c a (mux d b (const 8 0))))` |
| `y := if (c) { a } else { if (d) { a } };`            | `S001` `` expected `else` `` at the `;`                                                                                     |

### The places in `lib/`

A scan of the `.si` files for an `else` arm that holds only an `if` found 13 such arms in 11 chains. The scan reads the text `else`, `{`, and `if (` with only blanks between them.

| Package    | File        | Arms | Chains |
| ---------- | ----------- | ---- | ------ |
| `rocket`   | `core.si`   | 6    | 5      |
| `rocket`   | `csr.si`    | 3    | 2      |
| `rocket`   | `muldiv.si` | 2    | 2      |
| `rocket`   | `alu.si`    | 1    | 1      |
| `tilelink` | `lib.si`    | 1    | 1      |
| All        |             | 13   | 11     |

The code of `tests/` and of the book examples has 49 more such arms, 33 of them in the flat designs of `tests/sec/designs/`. No `comptime if` of `lib/` has another `comptime if` in its `else` block.

Three excerpts:

```text
lib/rocket/core.si, the write data of the register file:
    let rf_wdata = if (dmem_resp_valid && dmem_resp_xpu) {
        dmem_resp.data.data
    } else {
        if (ll_wen) {
            ll_wdata
        } else {
            if (csr::is_command(wb_ctrl.csr)) { csr.rw_rdata } else { wb_reg.wdata }
        }
    };

lib/rocket/alu.si, one line of 128 characters:
    let slt = if (in1[MSB] == in2[MSB]) { sum[MSB] } else { if (cmp_unsigned(func)) { in2[MSB] } else { in1[MSB] } };

lib/rocket/muldiv.si:
    state := if (start) { first } else { if (stop) { Phase::Ready } else { worked.state } };
```

### What the workaround costs

- Each more condition adds one level of braces and 4 columns of indent. The chain of `rf_wdata` ends with three `}` on three lines.
- The conditions are a list in the order of priority, but the source shows them as a tree. A reader must count braces to see that each `if` is in the `else` arm, not in the first arm.
- The hardware style guide lists the gap with the form "An `if` in the `else` arm, or a local for each step". A local for each step adds names that have no meaning of their own.
- Every language that the users of the reference designs know has the short form. A new user writes it and gets `S001`.

## Decision

### 1. The grammar

An `else` arm is a block or the next `if` expression. The rule `conditional` of the v0.1 grammar changes:

```text
before: conditional = "if", "(", expr, ")", "{", expr, "}", "else", "{", expr, "}" ;
after:  conditional = "if", "(", expr, ")", "{", expr, "}", "else", ( "{", expr, "}" | conditional ) ;
```

The rule `ct_if` does not change. Section 1 of the front-end spec records the change as a departure from the v0.1 grammar. The history document gets a decision row.

The parser decides at the token after `else`. A `{` starts a block arm, and the keyword `if` starts the next `if` expression. Today the `if` there is `S001`, so each source that parses today keeps its parse, and each new parse was `S001` before.

### 2. The meaning: a short form of the nested `if`

`else if` is pure syntax. The parser builds the node of the nested form:

```text
source:     if (a) { x } else if (b) { y } else { z }
same AST:   if (a) { x } else { if (b) { y } else { z } }
node:       Expr.cond pa a x (Expr.cond pb b y z)
dump:       (cond (name "a") (name "x") (cond (name "b") (name "y") (name "z")))
```

`pa` is the position of the first `if`, and `pb` is the position of the second `if`. The nested form puts the inner node at its `if` too. Thus both forms give the same AST with the same positions. They give the same dump, the same fuel, and the same core text. Up to the syntax depth N, they also give the same diagnostics. Above N, the two forms fail in different ways. The nested form gives `S001` "Bracket depth" at a `{`, because its braces nest. A chain gives `S001` "Expression height" at its first `if` (section 5).

The resolver, the type rules, the evaluation, and the lowering do not change, because they see only the AST. These rules of today then apply with no new text:

- **Type.** The type of the chain is the type of the outer `if`: the join of its first arm and the inner `if`, by the operand rule. A chain of different static integers is one select of integers. It waits for its type, by section 1 of [ADR 0050](0050-literals-take-the-type-of-their-use-and-a-call-gives-a-width.md).
- **Priority.** The first condition that is true selects its arm. A hardware chain lowers to a chain of `mux` nodes, `(mux a x (mux b y z))`.
- **Static and hardware conditions.** A static condition selects one arm, and only that arm evaluates. A chain can mix both kinds, as the nested form can.
- **Purity.** Each arm holds one expression, with no `:=`, as today.

### 3. The last `else` is not optional

A chain ends with `else { expr }`. `if (a) { x } else if (b) { y };` is `S001` `` expected `else` `` at the `;`, the text of today for an `if` without `else`. A hardware `if` is a multiplexer, so it needs a value for each value of its conditions. A default value would be a silent value, and the 2-state semantics have no `X` for a missing case.

### 4. The texts of `S001`

- The row "`else if`" of section 6.2 goes away, because the form is valid.
- A token after the `else` of an `if` expression that is not `{` and not `if` gets the text `` expected `{` or `if` ``. Today it is `` expected `{` ``. The pin `s001_else_without_brace.si` changes in a test commit.
- After a `comptime if`, `else if` and `else comptime if` stay `S001` (decided question 1). A `comptime if` is a statement, and the language has no hardware `if` statement. The text of today says "the language has no `else if`", which is false after this ADR. The row "`else if` after a `comptime if`" thus gets a new text: `` the `else` of a `comptime if` is a block; write `else { comptime if (c) { ... } }` ``. Three places change together: `ctElseIfText` in `Parse.lean`, the text in `comptime_stmt` of `crates/parse/src/stmt.rs`, and the row of section 6.2.

No code is new, and no code goes away. The rule `arch-codes` sees no change. The rule `spec-texts` sees one row less, one changed row, and two changed literals.

### 5. Height and recursion

Each `else if` adds one `cond` node, so a chain of `k` conditions has a height of at least `k + 1`. The syntax depth N bounds the chain, as it bounds the nested form. A chain above N is `S001` "Expression height" at the first `if`, by the rule of today. The braces of a chain do not nest, so the bracket depth does not grow.

Each other recursion of the parser that can repeat without limit first reads a bracket, so the lexer bounds it at the depth N. A link of `else if` reads no bracket before the next `if`. A parser that reads the chain by recursion thus grows its native stack with the length of the chain, for each input. Thus both parsers read a chain in a loop:

- The Lean parser reads the links in a loop, then builds the nested `cond` nodes from the last link back.
- The Rust parser reads the links in a loop. It opens no `CondExpr` node after the height passes N, as `chain_at` in `crates/parse/src/parser.rs` does for the other chains. The tokens of the rest of the chain stay in the outer node.
- The lists of the chains that a parser reads in a loop get the links of an `else if` chain. These are the doc comment of `Parse.lean` on the syntax depth and the list of section C2 of the cost spec on the native stack.

The unit test of the chain of 1,000,000 links then expects `S001` "Expression height" at column 14, the first `if`, with no stack overflow. Each front end gets the same test with the default depth and with the depth 65536.

### 6. The printer and the proof

`Print.lean` keeps the nested form for an `if` in an `else` arm. The printed text then parses to the same AST, and the statement of `parse_print` does not change. The printer writes braces, so the proof follows only the `{` branch of the parser after `else`. A printer that writes `else if` would also satisfy the theorem, but no user reads this printer.

### 7. Other languages

| Language                | Form                                                                               | What Silicon takes                                            |
| ----------------------- | ---------------------------------------------------------------------------------- | ------------------------------------------------------------- |
| Rust                    | `if a { x } else if b { y } else { z }`. The grammar is `else (block \| if_expr)`. | The same grammar rule                                         |
| Swift, Zig, C, Java, Go | `else if`                                                                          | The same keywords                                             |
| SystemVerilog, Verilog  | `else if` in a procedural block. `unique if` and `priority if` add checks.         | The keywords. The checks are the role of `match` (section 8). |
| Bluespec SystemVerilog  | `else if`                                                                          | The same keywords                                             |
| VHDL, Ada               | `elsif`                                                                            | Not taken: a new keyword                                      |
| Python                  | `elif`, and `x if c else y` as an expression                                       | Not taken: a new keyword                                      |
| Chisel                  | `when (a) { } .elsewhen (b) { } .otherwise { }`                                    | Not taken: three words for one concept                        |
| OCaml                   | `if a then x else if b then y else z` for free, because `else` takes an expression | The effect, with the braces of Silicon                        |
| Lean 4                  | `if a then x else if b then y else z` for free, because `else` takes a term        | The effect, with the braces of Silicon                        |
| Haskell                 | `if a then x else if b then y else z`, and the extension `MultiWayIf`              | Not taken: a second form                                      |
| Kotlin                  | `when { a -> x; b -> y; else -> z }`                                               | Not taken (alternatives)                                      |

The usual form in C, Rust, Verilog, and Bluespec is `else if` with no new keyword. Silicon takes it with the grammar of Rust.

### 8. A chain and a `match`

A chain is a priority multiplexer. A `match` is a parallel multiplexer with a coverage check ([ADR 0021](0021-enums-and-a-pure-match.md)). The two forms stay separate. The hardware style guide gets this rule: a chain whose conditions compare one value with constants is a `match` (decided question 2). A list of flags and values of one type in the order of priority stays `b::first_valid` or `b::priority_select`, as the style guide says today.

### 9. Before and after

```text
before: let rf_wdata = if (dmem_resp_valid && dmem_resp_xpu) {
            dmem_resp.data.data
        } else {
            if (ll_wen) {
                ll_wdata
            } else {
                if (csr::is_command(wb_ctrl.csr)) { csr.rw_rdata } else { wb_reg.wdata }
            }
        };
after:  let rf_wdata = if (dmem_resp_valid && dmem_resp_xpu) {
            dmem_resp.data.data
        } else if (ll_wen) {
            ll_wdata
        } else if (csr::is_command(wb_ctrl.csr)) {
            csr.rw_rdata
        } else {
            wb_reg.wdata
        };

before: let slt = if (in1[MSB] == in2[MSB]) { sum[MSB] } else { if (cmp_unsigned(func)) { in2[MSB] } else { in1[MSB] } };
after:  let slt = if (in1[MSB] == in2[MSB]) { sum[MSB] } else if (cmp_unsigned(func)) { in2[MSB] } else { in1[MSB] };

before: state := if (start) { first } else { if (stop) { Phase::Ready } else { worked.state } };
after:  state := if (start) { first } else if (stop) { Phase::Ready } else { worked.state };
```

The AST of each pair is equal, so the core text, the fuel, and the names of each library design stay equal. The rewrite of `lib/` is thus a `refactor(lib)` with no change of a test.

### 10. The slices

Each slice stays below 1,500 changed lines. No commit touches `lean/` and `crates/` together. A changed test value goes in its own commit after its code commit (`doc/guide/commits.md`).

| Slice             | Content                                                                                                                                                                                                                                                                       | Lines     | Done when                                                                                                                            |
| ----------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------- | ------------------------------------------------------------------------------------------------------------------------------------ |
| 1. Spec           | `docs(design)`: the departure of section 1, the rows of section 6.2, and the decision row of the history document. The changed rows keep their old text until slice 3 or 4.                                                                                                   | about 80  | `just ci` passes. No file below `lean/`, `crates/`, or `tests/` changes.                                                             |
| 2. Acceptance     | `docs(adr)`: the owner sets the status to `accepted`.                                                                                                                                                                                                                         | 1         | Only the status line changes.                                                                                                        |
| 3. Lean           | `feat(lean)`: the parser reads an `else if` chain in a loop, and the texts of the other token and of `ctElseIfText` change. The proof of `parse_print` follows. Then `test(lean)`: the cases of `lean/Silicon/Source/Test/`.                                                  | about 250 | `lake build` passes with no `sorry`. The dump of the short form equals the dump of the nested form.                                  |
| 4. Rust           | `feat(parse)`: `cond_form` reads the chain in a loop, with no `CondExpr` node above the height N, and the text of `comptime_stmt` changes. Then `test(parse)`: the unit test of the long chain. Then `test`: the pins.                                                        | about 300 | `just ci` passes. The tests of the table below pass in both front ends, and `just diff` shows equal output.                          |
| 5. Book and style | `test(doc)`: `ch02/else_if.si` becomes a valid example with source vectors, and `ch02/select.si` takes the short form. Then `docs(doc)`: the section of chapter 2 on `if`, and the rule of section 8 in the hardware style guide. The row of #846 goes out of its known gaps. | about 120 | `just ci` passes, with the rule `book-examples`.                                                                                     |
| 6. Library        | `refactor(lib)`: the 11 chains of `lib/`.                                                                                                                                                                                                                                     | about 60  | `just ci` passes, and no file below `tests/` changes. The scan of the context finds no `else` arm of `lib/` that holds only an `if`. |

The tests of slices 3 and 4:

| Kind   | Source                                                                | Result in both front ends                                                            |
| ------ | --------------------------------------------------------------------- | ------------------------------------------------------------------------------------ |
| Accept | `y := if (m == 0) { a } else if (m == 1) { b } else { 0 };`           | The dump of the nested form. `run` gives the same `STEP` vectors as the nested form. |
| Accept | A chain of three static conditions in a `comptime fn`                 | The value of the first true condition                                                |
| Accept | `let v: UInt[2] = if (a) { 1 } else if (b) { 2 } else { 0 };`         | One select of integers at `UInt[2]`                                                  |
| Accept | A chain with a static first condition and a hardware second condition | The core text of the nested form                                                     |
| Reject | `if (a) { x } else if (b) { y };`                                     | `S001` `` expected `else` `` at the `;`                                              |
| Reject | `if (a) { x } else 0;`                                                | `S001` `` expected `{` or `if` `` at the `0`                                         |
| Reject | `comptime if (c) { } else if (d) { }`                                 | `S001` "`else if` after a `comptime if`" with its new text                           |
| Reject | `let t = if (a) { 1 } else if (b) { 2 } else { 3 };`                  | `S011` "Select of integers without a type" at the first `if`                         |
| Accept | A chain of 4,000 links at the default depth 4096                      | The dump of the nested form, with no stack overflow                                  |
| Reject | A chain of 4,100 links at the default depth 4096                      | `S001` "Expression height" at the first `if`                                         |
| Reject | A chain of 1,000,000 links, in each front end                         | `S001` "Expression height" at the first `if`, with no stack overflow                 |

## Consequences

- A chain of conditions reads as a list in the order of priority. The 11 chains of `lib/` lose 13 levels of braces.
- The AST, the dump, the elaboration, the core IR, and the Lean semantics do not change. Translation validation needs nothing new, because no core construct is new.
- The work is in the two parsers, the proof of `parse_print`, the spec texts, the book, and the style guide. `srcgen` does not change, so the rule `srcgen-size` sees no change.
- A `comptime if` keeps its `else` block. Its `else if` stays `S001` with a new text that names the block.
- The parser has one more choice after `else`. Each source that parses today keeps its parse.

## Alternatives considered

- **`elif` or `elsif` (Python, VHDL, Ada, Ruby).** It is one more keyword, so it takes a name from each program. The owner prefers few keywords. The users of the reference designs write `else if` in Verilog, C, and Rust.
- **A table expression `cond { a => x, b => y, _ => z }` (Lisp `cond`, Kotlin `when`, Chisel `MuxCase`, Haskell `MultiWayIf`).** It is a second form for the priority multiplexer, next to `if`. It has the arms of a `match`, but its arms have a priority and no coverage check. A reader then mistakes one form for the other. It also needs a new keyword.
- **A priority `match` on Booleans.** An example is `match (true) { a => x, b => y, _ => z }`. By [ADR 0027](0027-match-patterns-are-literals-and-variants.md), a pattern is a literal, not an expression. A `match` is a parallel multiplexer whose arms match disjoint values. Conditions have neither property, so this form breaks both rules of ADR 0021.
- **A library function such as `b::priority_select`.** It exists, and the style guide uses it for a list of flags and values of one type. For two or three conditions with arms of different expressions, a list literal of records is longer than the chain.
- **An optional last `else`, as in a statement language.** The missing arm needs a value. A zero would be a silent value, and the 2-state semantics have no `X`.
- **No change.** The error text already names the nested form. But the cost of the nested form grows with each condition, and the change touches only the parsers.

## Decided questions

The owner took each recommendation on 2026-12-31:

- **(1) `else` and `comptime if`.** Decided: no short form now. `else { comptime if (c) { ... } }` stays the only form, because no `comptime if` of `lib/` has one in its `else` block. The form `else comptime if (c) { ... }` can come later with no break, because the source is `S001` now. The form `else if (c) { ... }` after a `comptime if` would hide the stage of the condition.

  ```text
  valid:  comptime if (N == 0) { ... } else { comptime if (N == 1) { ... } }
  S001:   comptime if (N == 0) { ... } else comptime if (N == 1) { ... }
  ```

- **(2) A rule of the style guide.** Decided: yes. A chain whose conditions compare one value with constants is a `match`, and a reviewer rejects the chain. A `match` shows that the cases are disjoint and complete, and its coverage check finds a missing case.

  ```text
  rejected: if (m == 0) { a } else if (m == 1) { b } else { c }
  written:  match (m) { 0 => a, 1 => b, _ => c }
  ```

## Claims not verified

- The size of the change to the proof of `parse_print`. Slice 3 measures it.
- The column 14 of the long chain in the Rust unit test. The test of slice 4 pins it.
