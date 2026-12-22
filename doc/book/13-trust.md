# Diagnostics and trust

The compiler tells you two kinds of things. It tells you what your program did while it built the circuit, and it tells you that a design is wrong. This chapter shows how to get the first kind, and how to read the second kind. Then it asks the question behind each chapter of this book: how much can you rely on the result?

The chapter goes in this order. It first shows the function `diagnostic` and the command `observe`. Then it reads an error line, gives the order of the errors, and shows six codes that the chapters 1 to 8 did not show. A short section collects the budgets. The second half shows what the word `validated` covers, what checks the SystemVerilog, and what [the trust boundary](../trust.md) says about each part. The last section lists the known limits.

The examples are in [`tests/source/book/ch13/`](../../tests/source/book/ch13). The link above an example names its file.

## `diagnostic` and `observe`

Elaboration executes a program, and a program needs a way to show a value. In software, this is a print statement. In Silicon, it is the builtin function `diagnostic(message, value)`. A call adds one **observation record** to a list, and the command `observe` prints the list.

[`observe.si`](../../tests/source/book/ch13/observe.si) is a delay line with five calls of `diagnostic`:

```si ch13/observe.si
// Chapter 13: `diagnostic` records a value of elaboration, and `observe` prints the records.
// TOP Pair()
fn stages(depth: Nat) -> Nat {
    let n = if (depth < 2) { 1 } else { depth - 1 };
    diagnostic("stages", n);
    return n;
}
module Delay(comptime DEPTH: Nat) {
    input d: UInt[8];
    output q: UInt[8];
    diagnostic("depth", DEPTH);
    let n = stages(DEPTH);
    let mut value = d;
    comptime for i in 0..n {
        reg stage: UInt[8] = 0;
        stage := value;
        value = stage;
        diagnostic("register", stage);
    }
    diagnostic("output", value);
    q := value;
}
module Pair() {
    input d: UInt[8];
    output a: UInt[8];
    output b: UInt[8];
    output c: UInt[8];
    instance x = Delay(3);
    instance y = Delay(3);
    instance z = Delay(1);
    x.d := d;
    y.d := d;
    z.d := d;
    a := x.q;
    b := y.q;
    c := z.q;
    diagnostic("children", ["x", "y", "z"]);
}
// STEP in=(clock$0rst true d 7) out=(a 0 b 0 c 0)
// STEP in=(clock$0rst false d 7) out=(a 0 b 0 c 0)
// STEP in=(clock$0rst false d 9) out=(a 0 b 0 c 7)
// STEP in=(clock$0rst false d 9) out=(a 7 b 7 c 9)
// OBSERVE: (record 11 5 Delay$3 () (string "depth") (int 3))
// OBSERVE-NEXT: (record 5 5 Delay$3 ((call stages 12 13)) (string "stages") (int 2))
// OBSERVE-NEXT: (record 18 9 Delay$3 () (string "register") (reg (uint 8) i$0$stage))
// OBSERVE-NEXT: (record 18 9 Delay$3 () (string "register") (reg (uint 8) i$1$stage))
// OBSERVE-NEXT: (record 20 5 Delay$3 () (string "output") (hw (uint 8)))
// OBSERVE-NEXT: (record 11 5 Delay$1 () (string "depth") (int 1))
// OBSERVE-NEXT: (record 5 5 Delay$1 ((call stages 12 13)) (string "stages") (int 1))
// OBSERVE-NEXT: (record 18 9 Delay$1 () (string "register") (reg (uint 8) i$0$stage))
// OBSERVE-NEXT: (record 20 5 Delay$1 () (string "output") (hw (uint 8)))
// OBSERVE-NEXT: (record 37 5 Pair () (string "children") (array string ((string "x") (string "y") (string "z"))))
```

`observe` elaborates the design as `elab` does. It prints the records in the place of the core IR:

```sh
silicon observe tests/source/book/ch13/observe.si --top 'Pair()'
```

The output is the ten lines after `OBSERVE:` and `OBSERVE-NEXT:` at the end of the file. These lines are directives of the test of the example, as `STEP` is. The test fails if a front end prints other records.

A record has six fields. Read the second line of the output:

```text
(record 5 5 Delay$3 ((call stages 12 13)) (string "stages") (int 2))
```

- `5 5` is the line and the column of the call of `diagnostic`.
- `Delay$3` is the emitted name of the instantiation that ran the call.
- `((call stages 12 13))` is the list of the call frames, from the module body to the call. The module body called `stages` at line 12, column 13. A call in the module body has the empty list `()`.
- `(string "stages")` is the message.
- `(int 2)` is the value.

The ten records show four properties of elaboration.

**An instantiation elaborates one time.** The instances `x` and `y` are both `Delay(3)`. The output has the five records of `Delay$3` one time, not two times. Chapter 4 said that equal arguments give one module. The records show it: the body of `Delay(3)` runs when the statement of `x` needs it, and the statement of `y` uses the result. A record thus names an instantiation and not an instance.

**The records come in the order of the evaluation.** The record of `Pair` is the last line, although `Pair` is the top. The body of `Pair` runs first, but it reaches its `diagnostic` after the three `instance` statements. Each `instance` statement elaborates its child at that point.

**A static value has a value, and a hardware value has a type.** `DEPTH`, `n`, and the array of strings are static, so the records show them. The record of `value` shows `(hw (uint 8))`: a hardware value of 8 bits. Elaboration builds the circuit and does not run it, so a signal has no value yet. Use `run` to see the values of signals.

**A handle shows the name of its part.** `stage` is a handle of a register, as chapter 8 explained. Its records show the core names `i$0$stage` and `i$1$stage`: the loop made two registers, and each has its own name in the core IR.

A call of `diagnostic` changes nothing in the circuit. `elab`, `build`, and `cost` print no records, and the core IR of a design is the same with the calls and without them. A record costs fuel, as each work of elaboration does. A call is a graph effect, so the effect rule of chapter 6 applies. A function that an arm of a hardware `if` or `match` calls cannot run a `diagnostic`, and the error is `S016`.

Note: the v0.1 language proposal gives a record an instance path. The compiler gives a record the emitted name, because an instantiation elaborates one time.

## The records before an error

The records are most useful when elaboration fails. [`observe_error.si`](../../tests/source/book/ch13/observe_error.si) splits a word into equal parts, and its top selection has no valid split:

```si ch13/observe_error.si
// Chapter 13: the records before an error stay. They show the values that lead to the error.
// TOP Split(12, 5)
module Split(comptime TOTAL: Nat, comptime PARTS: Nat) {
    input d: UInt[TOTAL];
    output q: UInt[TOTAL];
    let width = TOTAL / PARTS;
    diagnostic("width of a part", width);
    diagnostic("bits without a part", TOTAL - width * PARTS);
    // expected-error S014 @+2
    // expected-message: static assertion failed: the parts do not fill the word
    static_assert(width * PARTS == TOTAL, "the parts do not fill the word");
    q := d;
}
// OBSERVE: (record 7 5 Split$12$5 () (string "width of a part") (int 2))
// OBSERVE-NEXT: (record 8 5 Split$12$5 () (string "bits without a part") (int 2))
// OBSERVE-NEXT: error[S014]: 11:5:
```

```sh
silicon observe tests/source/book/ch13/observe_error.si --top 'Split(12, 5)'
```

`observe` prints the two records and then the error line. The message of the assertion says that the parts do not fill the word. The records say why: a part has 2 bits, and 2 bits have no part. The exit code is 1, as for each error of a design.

`elab` prints only the error line. When an error in a generator surprises you, add a `diagnostic` before it and run `observe`.

## How to read an error line

Each command prints an error of a design as one line:

```text
error[S014]: 11:5: static assertion failed: the parts do not fill the word
```

The line has these parts:

- **The code.** `S014` is the rule that the design breaks. A code starts with `S` for an error of the source. It starts with `C` for an error of the checker of contracts, as [chapter 12](12-contracts.md#when-the-checker-says-no) showed. [Appendix B](B-error-codes.md) lists each code.
- **The line and the column.** They name the place where the compiler found the error. For an error in a file of a dependency, the path of that file comes before the line, as in [chapter 10](10-packages.md).
- **The message.** It says what is wrong with the names and the values of your design. Many messages end with the fix after a `;`.

The code and the position are the stable parts. A script can rely on them, and the tests of the compiler compare them between the two front ends. The exit code of the command is 1 for such an error. Chapter 1 gave the other exit codes.

The compiler reports one error, the first one. The section [Which error comes first](#which-error-comes-first) says what "first" means.

Note: [the front-end spec](../design/2026-10-09-frontend.md), section 6.3, describes a longer form of an error with source lines, notes, and suggested edits. The command line does not have this form yet. Each command prints the one line.

## Which error comes first

The compiler works in passes. A pass checks one kind of rule on the whole design. The first pass with an error reports, and no later pass runs:

| Pass | It checks                                                                                    | Codes                                            |
| ---- | -------------------------------------------------------------------------------------------- | ------------------------------------------------ |
| 0    | The dependency map and the digests of its files                                              | `S023`                                           |
| 1    | The syntax                                                                                   | `S001`, `S004`                                   |
| 2    | That a name is unique in its scope                                                           | `S002`                                           |
| 3    | That each name has a declaration                                                             | `S003`                                           |
| 4    | Rules that need no evaluation: static positions, placement, argument counts, `mut` arguments | `S005` to `S008`                                 |
| 5    | Elaboration: types, stages, values, bindings, and each other rule                            | `S010` to `S019`, `S021`, `S022`, `S023`, `S024` |
| 6    | The lowered design                                                                           | `S020`                                           |

Pass 5 can also give `S007` and `S008`, for a call through a function value. Its `S023` is for the map entry of an `extern module`.

[`pass_order.si`](../../tests/source/book/ch13/pass_order.si) has two errors:

```si ch13/pass_order.si
// Chapter 13: the first pass with an error reports. The name rule runs before the type rule.
// TOP Sum()
module Sum() domains() {
    input a: UInt[8];
    input b: UInt[4];
    output y: UInt[8];
    y := a +% b;
    let limit = 3;
    // expected-error S002 @+2
    // expected-message: `limit` is already declared in this scope
    let limit = 4;
}
```

Line 7 adds two integers of different types, which is the `S010` of chapter 2. Line 11 declares `limit` again. The compiler reports line 11, although line 7 comes first in the file. The name rule is pass 2, and the type rule is pass 5. Remove line 11, and the next run reports line 7.

Thus a clean run of an early pass does not mean that the design is correct. Fix the error, and run again.

In the passes 1 to 4 and in pass 6, the first error is the one with the lowest line, then the lowest column. In a workspace with packages, the order of the files comes before the line. Pass 5 is different, because it executes the program. Its first error is the first one that the evaluation reaches. Two results follow:

- An error in a child comes before an error in a later statement of its parent. The parent reaches the child at its `instance` statement.
- A module that the top does not reach has no pass 5 error. Pass 5 checks instantiations, and a module without an instantiation does not run.

The binding rule `S018` reports late in pass 5. A missing binding shows at the end of the body of its instantiation, because only then is the count of the bindings final.

## Six more codes

This section gives examples for six codes that the chapters 1 to 8 only named or did not show.

**`S002`: a name twice.** `pass_order.si` above shows it.

**`S003`: a name without a declaration.** [`unknown.si`](../../tests/source/book/ch13/unknown.si) reads a name that no statement declares:

```si ch13/unknown.si
// Chapter 13: a name without a declaration.
// TOP Pass()
module Pass() domains() {
    input a: UInt[8];
    output y: UInt[8];
    // expected-error S003 @+2
    // expected-message: `b` is not declared
    y := b;
}
```

`S003` is also the code for a name of the wrong kind in a place that needs one kind. [Chapter 12](12-contracts.md#a-path-without-its-package) showed it for a contract path, and [chapter 10](10-packages.md) showed it for a path of a package.

**`S004`: a form that the language does not have.** `S001` is the code for text that does not match the grammar. For some forms that a user can expect, the parser has a better answer. It reads the form, and it gives `S004` with a message that names the form. Some of these forms are in the v0.1 language proposal and not in the compiler. [Chapter 12](12-contracts.md#limits) showed one: an attachment on an `extern module`. [`no_generic_enum.si`](../../tests/source/book/ch13/no_generic_enum.si) shows a form that the language does not have at all, an enum with a parameter:

```si ch13/no_generic_enum.si
// Chapter 13: an enum has no parameters. The parser knows the form and names it.
// TOP Pass()
// expected-error S004 @+2
// expected-message: an enum has no parameters; remove the parameters, and give each payload a fixed type
enum Option(comptime T: Type): UInt[1] {
    None = 0,
    Some(T) = 1,
}
module Pass() domains() {
    input a: UInt[8];
    output y: UInt[8];
    y := a;
}
```

**`S006`: a statement in the wrong place.** [`placement.si`](../../tests/source/book/ch13/placement.si) has a `return` in a module body:

```si ch13/placement.si
// Chapter 13: a `return` belongs to a function. A module body has none.
// TOP Pass()
module Pass() domains() {
    input a: UInt[8];
    output y: UInt[8];
    y := a;
    // expected-error S006 @+2
    // expected-message: a module body has no `return`
    return;
}
```

The same code rejects a declaration of hardware in a `comptime fn`, as chapter 8 said.

**`S007`: a wrong number of arguments.** [`arity.si`](../../tests/source/book/ch13/arity.si) calls a function of two parameters with one argument:

```si ch13/arity.si
// Chapter 13: a call has the number of arguments of its declaration.
// TOP Sum()
fn add(a: UInt[8], b: UInt[8]) -> UInt[8] {
    return a +% b;
}
module Sum() domains() {
    input a: UInt[8];
    output y: UInt[8];
    // expected-error S007 @+2
    // expected-message: `add` takes 2 argument(s), but it has 1
    y := add(a);
}
```

The rule is the same for an instance, a type with parameters, and a constructor of a struct. A top selection with a wrong number of arguments is `S007` too.

**`S013`: a static fault.** Some operations of elaboration have no result for some values. [`divide.si`](../../tests/source/book/ch13/divide.si) divides by its parameter:

```si ch13/divide.si
// Chapter 13: a static fault. The argument 0 makes the division fail.
// TOP Slots(0)
module Slots(comptime N: Nat) domains() {
    input d: UInt[8];
    output q: UInt[8];
    // expected-error S013 @+2
    // expected-message: division by zero
    let size = 64 / N;
    q := d;
}
```

This is an error of pass 5, so it depends on the argument. The same file elaborates with `--top 'Slots(4)'`. An index out of range and a `pop` of an empty list are other static faults that the earlier chapters named. [Chapter 9](09-keys.md#a-family-is-not-an-array) showed one more: a selection of a key that a family does not have. If a module needs a condition on its parameters, state it with a `static_assert` at the start of the body. The user of the module then gets your message and not a fault from a line in the middle.

## The budgets

Chapter 4 gave the two budgets of elaboration: the fuel and the nesting depth, both with the code `S015`. The parser has a third budget. This table has all three:

| Budget        | It limits                                                     | Default   | Flag             | Code   |
| ------------- | ------------------------------------------------------------- | --------- | ---------------- | ------ |
| Syntax depth  | The depth of brackets and the height of an expression or type | 4096      | `--syntax-depth` | `S001` |
| Nesting depth | Calls, instantiations, and constants in progress              | 1000      | `--depth`        | `S015` |
| Fuel          | The work of the elaboration, in cost units                    | 100000000 | `--fuel`         | `S015` |

The syntax depth is far above the depth of code that a human or a generator writes. A small value shows its message on the counter of chapter 1:

```sh
silicon elab tests/source/book/ch01/counter.si --top 'Counter()' --syntax-depth 2
```

```text
error[S001]: 8:14: an expression or a type is higher than 2 levels; raise --syntax-depth
```

The budgets exist for one reason: each run of the compiler ends. Without them, a recursion without an end, or a file with a million open brackets, takes the machine down. With them, each such input gets an error line at a defined place. The budgets are a part of the language, so both front ends stop at the same place with the same code.

A budget value is an input of a build, as the source and the top selection are. The validation of a build uses the values of the build. Raise a budget when a correct design needs more, and give each tool of your flow the same value.

## What a build validates

Chapter 1 said that the word `validated` is the important part of a build. This section shows what it covers.

A build has three steps:

1. The Rust front end elaborates the source and writes the core IR to the `.sil` file.
2. `silicon-check validate` checks that file.
3. The backend makes the SystemVerilog from the core IR.

Step 2 is the validation. `silicon-check` is the Lean program, and it does three things. It elaborates the same source with the Lean reference elaborator. It reads the `.sil` file and checks it with the Lean checker of the core IR. Then it compares the two designs in their canonical text, byte for byte. A build also compares the name map in the same way.

You can run the step by hand. The development shell sets the variable `SILICON_CHECK` to the path of `silicon-check`:

```sh
mkdir -p out
silicon elab tests/source/book/ch01/counter.si --top 'Counter()' > out/counter.sil
"$SILICON_CHECK" validate tests/source/book/ch01/counter.si --top 'Counter()' out/counter.sil
```

```text
ok
```

Now make the file wrong, as a defect of the Rust front end can. This command changes the step of the counter from 1 to 2:

```sh
sed -i 's/(const 4 1)/(const 4 2)/' out/counter.sil
"$SILICON_CHECK" validate tests/source/book/ch01/counter.si --top 'Counter()' out/counter.sil
```

```text
mismatch at line 8: expected `    (next count (mux enable (add count (const 4 1)) count))`, found `    (next count (mux enable (add count (const 4 2)) count))`
```

The changed file is valid core IR, and it is a counter. It is only not the counter of the source. The exit code is 1, and a build stops here and writes no SystemVerilog.

This is translation validation. The project does not prove that the Rust front end is correct for each source. It checks the result of each run against the definition. The trust boundary states the result with care:

- **A validated build has the status Validated.** No proof covers the Rust front end. A mechanical check covers each run. One gap stays: another process can change the `.sil` file between the write of the compiler and the read of Lean.
- **A build with `--no-validate` has the status Trusted.** The command prints `not validated`, and no check covers that run. Use the flag for a fast look, never for a release.
- **A rejection has the status Validated for the first error.** A rejected design has no core IR to compare. The tests of the compiler compare the first code, line, and column of both front ends. They do this on the test files and on changed copies of generated programs. The changed copies do not reach the codes `S006`, `S014`, and `S020`, so only the test files compare these three ([#130](https://github.com/zarubaf/silicon/issues/130)).
- **The Lean reference elaborator has the status Trusted.** It is the definition of the language, so no other text can check it. Tests on random programs compare it with the core interpreter and with the Rust front end. A human reviews that it states the intent of the language design.
- **The comparison `silicon-check validate` has the status Trusted.** Its parts are the reference elaborator and the proven checker of the core IR. Its own code has no proof: it reads the files, orders the steps, and compares the lines.
- **The compiled `silicon-check` has the status Trusted.** The Lean compiler makes the program from the Lean text, and the Lean kernel does not check the compiled code.

Below the front end, the ground is firmer. The Lean checker and the Lean interpreter of the core IR have the status Proven. The Lean kernel checks the theorems of [the core IR spec](../design/2026-10-08-core-ir.md), section 6.3, about them. The theorems about the canonical form cover only a design without an extern. The theorem `eval_cost` is Proven too. It shows that the Lean reference elaborator stops in its fuel.

## From the core IR to SystemVerilog

The validation ends at the core IR. Step 3 of a build is a different matter, and the word `validated` does not cover it.

The backend lowers the core IR to MLIR, the input format of CIRCT. CIRCT then makes the SystemVerilog. The project checks this path in two parts:

- **The Lean reference lowering has the status Proven.** Lean has its own lowering from the core IR to MLIR, with a proof against a model of MLIR in Lean. The proof covers only a design without an extern. No proof shows that this model matches the meaning that CIRCT gives to the same operations. Tests compare the two.
- **The Rust lowering and the CIRCT passes have the status Validated.** LEC, logical equivalence checking, compares the SystemVerilog of the compiler with the MLIR of the Lean reference lowering. The tool is `circt-lec`.

The second point has the limit that matters most for you: LEC runs on the designs of the two test corpora of the repository. It does not run in `build`, so no check compares the SystemVerilog of your design. On the corpora, LEC also skips some designs, and the section [Known limits](#known-limits) gives these cases. The tools of LEC, for example `circt-lec` and the solver Z3, have the status Trusted.

The step from SystemVerilog to a circuit is outside Silicon. Synthesis, timing, and the checks of a clock domain crossing stay the work of the usual tools.

## The trust boundary

[The trust boundary](../trust.md) is the document with the authority. It gives each part of the project one status. These are the three main statuses:

- **Proven**: the Lean kernel checks a proof for all inputs.
- **Validated**: a mechanical check covers each run or each input of a corpus. No proof covers the part.
- **Trusted**: no check covers the part. The project assumes that it is correct.

This table has the parts that a user of the language meets. The document has the full list, with the check and the gap of each part:

| Part                                                            | Status                        |
| --------------------------------------------------------------- | ----------------------------- |
| The Lean checker and interpreter of the core IR                 | Proven                        |
| The Lean reference lowering and the Lean memory models          | Proven                        |
| A certificate of `silicon certify`                              | Proven                        |
| The Rust front end on a validated build                         | Validated                     |
| A rejection of the Rust front end                               | Validated for the first error |
| The observation records of `diagnostic`                         | Validated                     |
| The binding schema of the command `schema`                      | Validated                     |
| The attachment of the command `contract`                        | Validated for the first error |
| The emitted module names                                        | Validated                     |
| The Rust lowering, the Rust memory models, and the CIRCT passes | Validated                     |
| The tag check of a module with two or more domains              | Validated for the first error |
| The Rust front end on a build with `--no-validate`              | Trusted                       |
| The Lean reference elaborator                                   | Trusted                       |
| The comparison `silicon-check validate`                         | Trusted                       |
| The checker of certificates and the contract library            | Trusted                       |
| The compiled `silicon-check`                                    | Trusted                       |
| A black box and the crossing inputs of an extern                | Trusted                       |
| `circt-lec`, Z3, and the other tools of LEC                     | Trusted                       |

Some rows need a second look. The records of `diagnostic` have a second check outside the two front ends only where a test predicts them. For a record with a hardware value or a handle, only hand-written test lines do this, and the row names issue #244 for it. The front end does not read the Lean files, so the row of `contract` covers the names and the arguments only. The checker finds a wrong Lean name. A certificate has the status Proven, but its proof is relative to the Trusted rows of the checker and the library. Chapter 12 gave these conditions. A black box has the status Trusted in full. An `extern module` has no body, so the project assumes its behavior and the port dependencies of its map entry.

Read the table as a chain. A defect of the Rust front end shows in the validation. A defect of the Lean reference elaborator is a defect of the definition, and only a human or a test finds it. A defect of the backend shows in LEC if a corpus design reaches it.

## Known limits

The project records each known gap with an issue. These are the gaps that touch a user of the language today:

| Limit                                                                                                                                      | Issue                                                 |
| ------------------------------------------------------------------------------------------------------------------------------------------ | ----------------------------------------------------- |
| No proof covers the Rust front end. The validation checks each run                                                                         | [#134](https://github.com/zarubaf/silicon/issues/134) |
| No theorem shows that a design that the tag check accepts has no crossing. Both front ends come from one text, and only tests compare them | [#639](https://github.com/zarubaf/silicon/issues/639) |
| The theorem about the fuel of the tag check is about the count functions of Lean. No theorem relates them to the counts of the spec        | [#636](https://github.com/zarubaf/silicon/issues/636) |
| The work of the Lean front end for the port dependencies and for the tag check has no bound                                                | [#632](https://github.com/zarubaf/silicon/issues/632) |
| No theorem relates the order of the values in a binding schema to the order of the ports of the core IR                                    | [#618](https://github.com/zarubaf/silicon/issues/618) |
| The mutations of the tests do not reach the rejections with the codes `S006`, `S014`, and `S020`                                           | [#130](https://github.com/zarubaf/silicon/issues/130) |
| The kernel can compute a contract proof only for a flat design without a memory                                                            | [#613](https://github.com/zarubaf/silicon/issues/613) |
| `build` does not write a memory model. The SystemVerilog of a design with a memory instantiates a module that the build does not define    | [#654](https://github.com/zarubaf/silicon/issues/654) |
| LEC skips a design with a register whose next value is the register itself, and a memory model without a write port                        | [#20](https://github.com/zarubaf/silicon/issues/20)   |
| The main LEC skips a design whose SystemVerilog has an array lookup for a chain of choices                                                 | [#197](https://github.com/zarubaf/silicon/issues/197) |
| LEC reports a false failure for a name that is a SystemVerilog keyword. It never reports a false pass for it                               | [#21](https://github.com/zarubaf/silicon/issues/21)   |
| LEC rejects a design with a black box without a clock port. For each other black box, it checks the connections and not the behavior       | [#37](https://github.com/zarubaf/silicon/issues/37)   |

Chapter 12 gave the limits of a certificate. They are the hostile package ([#543](https://github.com/zarubaf/silicon/issues/543), [#544](https://github.com/zarubaf/silicon/issues/544)), the empty contract ([#545](https://github.com/zarubaf/silicon/issues/545)), and the two limits of the checker ([#593](https://github.com/zarubaf/silicon/issues/593), [#610](https://github.com/zarubaf/silicon/issues/610)).

Three properties have the status Out of scope, and no issue plans them. Silicon has two states for each bit, so it does not model `X` and `Z`. It does not verify a clock domain crossing, and it does not check timing. The dedicated tools of a flow do these checks. Two features have the status Not supported, and each has an open issue. They are the asynchronous reset ([#11](https://github.com/zarubaf/silicon/issues/11)), and a memory of the core IR with a synchronous read port or a write mask ([#12](https://github.com/zarubaf/silicon/issues/12)).

The list of limits is long, and that is the point of it. A tool that states where its checks end lets you put your own checks there.

## The errors of this chapter

| Code   | Rule                                               | Example              |
| ------ | -------------------------------------------------- | -------------------- |
| `S002` | A name is unique in its scope                      | `pass_order.si`      |
| `S003` | Each name has a declaration                        | `unknown.si`         |
| `S004` | An enum has no parameters                          | `no_generic_enum.si` |
| `S006` | A module body has no `return`                      | `placement.si`       |
| `S007` | A call has the number of arguments of its function | `arity.si`           |
| `S013` | A static division has a divisor that is not zero   | `divide.si`          |
| `S014` | A `static_assert` condition is true                | `observe_error.si`   |

[Appendix A](A-verilog.md) puts the forms of the book next to their SystemVerilog forms. [Appendix B](B-error-codes.md) lists each error code with the chapter that shows it.
