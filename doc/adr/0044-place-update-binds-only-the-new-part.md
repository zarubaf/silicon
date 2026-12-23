# 44. A place update binds only the leaves of its new part, and its charge does not grow with the root

- Status: proposed
- Date: 2026-12-23

## Context

Issue #725 measured a loop that fills an array with hardware values. At N = 1024, the core IR has 526,853 lines (23.5 MB), and the fuel is 6.3 million. The same array as a literal has 2,053 lines and 22,602 units of fuel. One call of `base::update` uses a third of the default fuel at N = 1024, and it fails with `S015` at about N = 1,800. `firtool` removes the extra lines, so the SystemVerilog is equal. Only the two front ends, the validation by `silicon-check`, and the input of `firtool` pay.

The cause is a rule of the spec, and both front ends follow it line for line:

| Where                                        | Rule                                                                                                             |
| -------------------------------------------- | ---------------------------------------------------------------------------------------------------------------- |
| Front-end spec, section 5.4, lines 957-967   | Step 4 charges the size of the new root. Step 6 makes "one core `let` for each hardware leaf of a rebound root"  |
| Front-end spec, section 7.3, lines 4782-4789 | "All its leaves share its version". A place update "binds each hardware leaf of the root again"                  |
| Cost spec, **Rebind**, lines 267-273         | "it charges the recursive size of the new root, the rebind charge"                                               |
| Lean                                         | `rebind` in `Eval/Agg.lean:177`, `Agg.bindAt` in `Eval/Container.lean:1086`, `rebind_f` in `Proof/Fuel.lean:851` |
| Rust                                         | `rebind` in `crates/elab/src/eval/agg.rs:1144`, `bind_agg` at line 724, `rebuild` at line 939                    |

Thus pass `i` of the loop adds one `let` with logic and one alias `let` for each other leaf. Both the text and the fuel grow as N squared. The core IR of the fill at N = 3 today, from both front ends on `main` at `28c96300`:

```text
(let i$0$a$0e (bits 1) (icmp eq x (const 2 0)))
(let i$1$a$0e (bits 1) i$0$a$0e)
(let i$1$a$1e (bits 1) (icmp eq x (const 2 1)))
(let i$2$a$0e (bits 1) i$1$a$0e)
(let i$2$a$1e (bits 1) i$1$a$1e)
(let i$2$a$2e (bits 1) (icmp eq x (const 2 2)))
(assign y$0e i$2$a$0e)
(assign y$1e i$2$a$1e)
(assign y$2e i$2$a$2e)
```

The source is `let mut a = [Bool; 3](); comptime for i in 0..3 { a[i] = x == i; } y := a;`.

### Why every leaf binds again today

The brief of #725 named three possible purposes of the version of a root. An LSF job ran seven hard cases in both front ends on `main` at `28c96300`. Both front ends gave equal bytes and equal fuel in each case. The findings:

1. **The join of two versions in a hardware `if`.** This join does not exist. A hardware arm cannot change a binding from before the arm: `S016` "Mutation in a hardware arm" (section 9.4, text table of section 6.2). An arm is one expression, so a block with an assignment in an arm is `S001` too. A hardware `if` joins two values leaf by leaf (section 7.4). It never joins two versions of a variable.
2. **A read of an old value.** A core name is bound one time and never changes. `let old = a; let pair = (a, 1); a[1] = z;` gives `old$0e` to `old$2e` and `pair$0e$0e` to `pair$0e$2e` as aliases of `a$0e` to `a$2e`. The old value thus refers to the old names, with or without the alias lines of the update. Rust keeps the old root in the log of a waiting read (`take_for_rebind`), and that log does not read a version.
3. **One version names the whole value.** This is the only real reason. Slice 2 made one binding count once. Thus all its leaves share its version (section 7.3). The place update reused this rule of a whole binding. The history document and the ADRs give no other reason. The rule of a list part already keeps the old names on purpose. Its Lean comment says so: "The hardware leaves of an aggregate root keep their names, so the root takes no new version". The comment is part of `changeAt` in `Eval/Agg.lean`, lines 131 to 140.

Thus no consumer of a name needs the alias lines. The consumers of the core IR read only ports, registers, memories, and instances. "A `let` has no name in the Verilog" (core IR spec, section on the names of the Verilog). `PREFIX.names` holds modules and externs only, and #699 adds ports and registers, not `let` names. LEC and the simulation oracle compare the ports and the state.

### The work of the path

The charge of today also pays for the copy of the path. Each front end builds each node on the path again from its parts: `Agg.rebuild` in Lean and `rebuild` in Rust. That work is O(width) for each node, so a flat array of N costs O(N) for each update even without the alias lines. A fully linear fill thus needs two changes: fewer `let` lines, and a refresh of each node on the path by a delta. `Agg.change` already refreshes by a delta for a static part.

## Decision

### The binding rule

A place update `p = e` with at least one step writes the new part `x` (the value after its typed use) at the place. Then these rules apply:

- **The new part.** When `x` has a hardware leaf, the root takes its next version, and each hardware leaf of `x` gets one core `let`. A reference in `x` expands into its leaves, as in a binding today.
- **The other parts.** Each other part keeps its node. A hardware leaf keeps its core name. A reference on the path expands one level, and its parts refer to the names of their leaves, with no `let`. A static part stays static.
- **A new part without a hardware leaf.** It gets no `let`, and the root takes no version. This is the rule of section 7.3: a binding counts only when at least one leaf gets a core name.
- **The kind of step does not matter.** An array index, a struct field, a tuple element, and a nest of them follow one rule. Only the leaves below the place are new.
- **A whole part.** An update that replaces an aggregate part, for example `s.xs = ys`, makes exactly the leaves of that part new.
- **A static change.** A `push`, a `pop`, and a change of a static part keep the rule of `Agg.change` and `changeAt`. They bind nothing.
- **A `mut` write-back.** A write-back into a place with a step is a place update, so it follows this rule. A write-back into a root without a step replaces the whole root, so all leaves are new, as today.

The root that held no hardware leaf before keeps its rule: its first counted binding gets no version field.

An example from the LSF job uses a struct `s` with five hardware leaves. The source `s.a[1].f = !s.a[1].f; s.h = s.a[0].f && b;` gives ten `let` lines today. Five are at version 1, and five are at version 2. The rule above gives two lines, `s$1v$a$1e$f` and `s$2v$h`.

### The name rule

A leaf keeps the core name of the binding that last wrote it. The version stays a field of the root, after the name of the binding, and the leaf fields follow it. Thus the leaves of one value can have names of different versions, for example `a$0e` and `a$1v$1e`. The grammar of section 7.3 does not change.

Each name stays unique. A version of a root in a frame belongs to one binding, and one binding names each leaf path at most one time. `names_injective` then gives different texts. The version counter is the counter of today, and the evaluation order fixes it, so both front ends give equal names. A new `let` has the name that the rule of today gives to the same leaf. Only the numbers after an update of a part without a hardware leaf move down by one, because that update takes no version now.

A version for each leaf is the alternative. It needs a counter for each leaf path, a version field after the leaf fields, and a change of each versioned name. No consumer reads the version of a leaf, so it gains nothing.

### The hardware `if`

The rule of section 7.4 does not change. After an update, the untouched leaves of two values can have the same name. A hardware `if` then gives `(mux c n n)` for such a pair, and it charges the pair as now. Such a `mux` equals `n`, so a later change can omit it. That change is a change of the `if` rule and its charge, not of this rule. It is not part of this ADR.

### The charge

Step 4 of the place update order becomes one charge of the sum below, at the same position. The other steps and their order do not change. Step 3 already charges the copy of `x`, and each step of the place already charges 1.

When the new root has a hardware leaf or its type has the handle flag, the rebind charge applies. It has two cases.

- **The normal case.** The type of the place is hardware data, and the type of the root has no handle flag. The charge is the size of `x` plus a path charge.
- **Any other case.** The charge is the size of the new root, as today. Examples are a place of a list type, of `Type`, or of a handle type, and a root of a type with the handle flag.

The path charge is the sum of the part counts of these container nodes on the path:

- each reference that expands, with the part count of the node that it gives;
- each static container that opens, because `x` has a hardware leaf;
- each node below the root without a hardware leaf after the update, because it becomes a static value.

The part count of a node is the number of its elements or fields. The stored numbers give each term before the change. The hardware leaves of a node after the update are its leaves, minus the leaves of the old part, plus the leaves of `x`. Thus the charge needs no walk, and both front ends compute one number at one position.

A node on the path that keeps its form refreshes its stored size and leaf count by the delta of the part. Its depth does not change, because each value of a hardware data type has the depth of its type. Thus the refresh is O(1) for each such node, and the charge of 1 for each step pays for it. Rust must refresh by this delta, and it changes a node in place when the root is not logged. The scaling suite checks this work. Lean can keep `Agg.set` with its rebuild, because only the charge is normative, and no counter measures the work of Lean (testing guide).

The fuel for each shape, with a fill that writes each element one time:

| Shape                                | Today               | After    | Terms of the path charge                   |
| ------------------------------------ | ------------------- | -------- | ------------------------------------------ |
| `[T; N]`, a fill                     | about N^2 / 2       | O(N)     | N one time, when the root opens or expands |
| `[[T; S]; S]`, `N = S * S`, a fill   | about N^2 / 2       | O(N)     | S for the root, then S for each row: N + S |
| A struct with `[T; N]` and `[T; M]`  | about (N + M)^2 / 2 | O(N + M) | 2 for the root, then N and M               |
| N updates of one element of `[T; N]` | about N^2           | O(N)     | N one time                                 |

One case keeps a cost in N for each update. An update that takes the last hardware leaf of a node pays the part count of the node, because the node becomes a static value. An update that gives it a hardware leaf again opens it and pays again. Each payment is the real work of the conversion.

### Compatibility

The change is visible. The core IR text and the fuel change for some programs. Each such program has a place update on a root with a hardware leaf. A write-back into a place with a step counts too. The fuel of each other program does not change. A search of `main` at `28c96300` gives the tests that pin such an output:

| Directory                     | Files  | Pins                                                                                                                 |
| ----------------------------- | ------ | -------------------------------------------------------------------------------------------------------------------- |
| `tests/source/elab`           | 3      | `binding_version_leaves`, `field_key_changed_core`, `parked_read_hardware_root`                                      |
| `tests/source/budget`         | 2 to 6 | `cost_aggregate_rebind` and `cost_parked_hardware_root` change. Four other files that name the rebind are candidates |
| `crates/elab/src`, unit tests | 5      | `eval/tests_bind.rs`, `eval/tests_if.rs`, `eval/tests_lit.rs`, `tests_leaves.rs`, `names/tests.rs`                   |
| `lean/Silicon/Source/Test`    | 2      | `Eval.lean` and `Flatten.lean`                                                                                       |

Some of these pins are of a whole binding, and they do not change. The other suites (`run`, `check`, `corpus`, `book`, `lib`, `packages`) compare the two front ends and the vectors, not a pinned text. Thus they change no expectation.

The emitted SystemVerilog must not change. A done criterion of the Rust slice checks this on the whole corpus. The simulation oracle and LEC pass. Each `.sv` file is byte-equal before and after, or the pull request lists each difference with its LEC result.

### The Lean side

- `rebind` changes its charge and binds `x` at the leaf path of the place, not the whole root. A pure helper gives the path charge from the stored numbers, and a pure helper gives the leaf fields of the keys.
- `rebind_f` keeps its statement. Its proof stays `unfold rebind; follows [...]` with the lemma list of its monadic calls. A pure helper needs no lemma. The proof change is a few lines.
- No theorem statement changes. `names_injective` and `prefix_injective` do not mention a version count. The fuel theorems relate a run to itself, so a new charge needs no new statement.
- The contracts path does not change. `Flatten.lower` and the actual machine read the core IR and its ports, registers, and memories, not a `let` name.

### The slices

Each slice is below 1,500 changed lines. No commit touches `lean/` and `crates/` together, and the test expectations change alone:

1. **Spec.** Sections 5.4 and 7.3 of the front-end spec, **Rebind** of the cost spec, and a new decision row. Done: `just ci`.
2. **Lean.** `rebind`, its two helpers, and `rebind_f`. Done: `lake build` with no `sorry`, and the fill of #725 at N = 3 gives the core IR below. A unit test checks that the delta numbers equal the numbers of the rebuild for each hardware data type of the suites.
3. **Test expectations.** The files of the table above, in one commit that changes only tests.
4. **Rust.** `rebind`, the path charge, the refresh by delta, and a new scaling template for the fill. Done: `just ci`, the measurements of #725 again for N = 16 to 1024 with linear growth, and the SystemVerilog criterion above.
5. **Book and library.** Remove each note on the N squared cost of a fill, if an earlier change added one. The example `tests/source/book/ch05/array_reg.si` stays as it is.

Slices 2, 3, and 4 land in one pull request with three commits. The diff suites need both front ends with the same rule. Thus no merged state has two rules, and `just ci` runs on the head of that pull request.

The core IR of the same fill at N = 3 after the change:

```text
(let i$0$a$0e (bits 1) (icmp eq x (const 2 0)))
(let i$1$a$1e (bits 1) (icmp eq x (const 2 1)))
(let i$2$a$2e (bits 1) (icmp eq x (const 2 2)))
(assign y$0e i$0$a$0e)
(assign y$1e i$1$a$1e)
(assign y$2e i$2$a$2e)
```

Each leaf has the name of the pass that wrote it. For N = 1024, the text has N `let` lines with logic and N `assign` lines, as the literal does.

## Consequences

### The library and the book

`base::update` and `base::index_to_onehot` become linear with no source change:

- `index_to_onehot` fills the static root `[Bool; N]()`. The first update opens the root with the charge N. Each later update binds one leaf and charges the size of its value.
- `update` binds `let mut next = items;` one time, with N `let` lines. Each update `next[i] = if (...) { value } else { items[i] }` then binds one leaf. The result binds N leaves one time.

`array_reg.si` of chapter 5 becomes linear too, so the book can keep the fill as the idiom to bind an array register. The `replicate` of ADR 0042 is a fill of the same form.

### What stays above linear

- A `let` of a hardware aggregate, a hardware argument, and a call result still bind each leaf. A loop that calls `update` N times thus stays N squared. This is the cost of N copies of a value with N leaves.
- A `push` into a list part of an aggregate keeps its charge of the part counts on the path (`Agg.pathWidth`). The width of such a tuple is small in each known use.

### `srcgen`

`srcgen` makes `Assign` of a whole root only, and it has no place update with a step. Its model thus does not change. The fixed suites and the agreement of the two front ends cover the new rule. A place update in the generator is a separate issue, within the rule `srcgen-size`.

## Alternatives considered

- **(A) A pass that removes the alias lines in the printer or in the lowering.** The work and the fuel stay N squared, and both front ends need one more identical pass.
- **(B) A change in one front end.** The core IR text and the fuel must stay equal in both front ends, so the diff suites fail.
- **(C) A larger default fuel.** It hides the cost and moves the limit from N of about 1,800 to a slightly larger N. The text stays N squared.
- **(D) A `:=` to a part of a wire or of a register.** It changes the binding rule `S018` for each resource, and a function that declares a wire cannot run in a `const` (#719, row 2).
- **(E) A new construct that builds an array: a comprehension, or a conversion from a `List`.** After this ADR, a fill is linear, so the cost gives no reason for it. A literal of N computed elements is a natural form, and the language has none. Such a construct needs its own ADR with evidence from a port, by the rule of #678.
- **(F) Keep the path charge of today, the part counts of each node on the path.** The text becomes linear, but the fuel of a flat fill stays N squared: about 1,000,000 units at N = 1024. The delta refresh removes this cost for a small change in Rust.

## Decisions that the owner must confirm

- A place update binds only the hardware leaves of its new part. Each other leaf keeps its name. Reason: no join of versions exists (`S016`), an old value keeps its own names, and no consumer reads a `let` name.
- The version stays a field of the root, and a leaf keeps the name of the version that wrote it. Reason: the grammar, the counter, and the name of each new leaf stay as today. A version for each leaf gains nothing.
- A new part without a hardware leaf takes no version. Reason: it is the rule of section 7.3 that a binding counts only with a core name.
- The rebind charge is the size of the new part plus the part counts of the nodes that expand, open, or become static. Any other case keeps the size of the new root. Reason: a flat fill, a matrix, and a struct of arrays become O(N), and each term pays for real work.
- Rust refreshes each node on the path by a delta, and Lean can keep its rebuild. Reason: only the charge is normative, and only Rust has the work counters.
- Some rules stay as today. They are the hardware `if`, the binding of a `let`, of an argument, and of a call result, and the charge of a list part. Reason: each is a separate rule with its own cost. #725 gives no evidence for a change of these rules.
- Slices 2, 3, and 4 land in one pull request. Reason: the diff suites need both front ends with one rule.
