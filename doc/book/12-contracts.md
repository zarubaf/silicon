# Contracts

A test shows what a module does on the vectors of the test. A contract states what a module does on each input, and a proof shows that the statement is true. This chapter takes the counter of chapter 1 from a contract to a certificate. A certificate is the file that the checker writes when the proof is correct.

The contract and the proof are Lean 4 texts. Lean is a programming language and a proof checker. You do not need to know it: the chapter explains each line of Lean that it shows.

The chapter goes in this order. It first says what a contract is. Then it attaches a contract to the counter, and it shows the package that holds the Lean files. The next sections give the binding schema, the contract, the actual module, and the proof. Then the command `certify` writes the certificate, and the chapter says what the certificate shows. The last sections give the errors of the checker and the limits.

The examples are in [`tests/source/book/ch12/`](../../tests/source/book/ch12). The link above an example names its file.

## What a contract is

The `STEP` lines of an example are a test. They show the outputs of a module for some cycles. They say nothing about the cycles that they do not hold.

A contract is a second machine. It has its own state, its own first state after a reset, a step, and an output for each cycle. It also says which inputs it allows. The contract is small, and its text states the intent, not the circuit.

A contract needs three parts before it helps you:

- **The contract** is the specification in Lean.
- **The proof companion** is a Lean proof. It shows that the design and the contract give equal outputs in each cycle after a reset.
- **The certificate** is the result of the check. The checker `silicon-check` writes it only if the Lean kernel accepts the proof.

The Lean kernel is a small program, and it is the only part of Lean that decides if a proof is correct. Each proof must pass it, also a proof that a tool wrote. The trust in a certificate comes from the kernel, not from the author of the proof. The section [What the certificate says](#what-the-certificate-says) gives the exact claim.

## The design

[`counter.si`](../../tests/source/book/ch12/counter.si) holds the counter of chapter 1 with a width parameter:

```si ch12/counter.si#counter
import counter_spec as spec;
module Counter(comptime W: Nat)
    conforms spec::Count(W) using spec::CountProof(W) {
    input enable: Bool;
    output value: UInt[W];
    reg count: UInt[W] = 0;
    count := if (enable) { count +% 1 } else { count };
    value := count;
}
```

The line after the parameters is new. It is the **attachment** of the module:

- `conforms spec::Count(W)` names the contract. `spec` is the import alias of the package `counter_spec`, and `Count` is a name in the Lean files of that package.
- `using spec::CountProof(W)` names the proof companion in the same way.
- The arguments in parentheses are static values. Here both get the width `W`.

The attachment stands after the parameters and the `domains` clause, and before the body. A module has at most one.

An attachment is a request, not a claim. The compiler does not look into the Lean files when it elaborates. The commands `elab`, `run`, and `build` work on this module as on each other module. The file has `STEP` lines, and the test of the book runs them:

```si ch12/counter.si#steps
// STEP in=(clock$0rst true enable false) out=(value 0)
// STEP in=(clock$0rst false enable true) out=(value 0)
// STEP in=(clock$0rst false enable true) out=(value 1)
// STEP in=(clock$0rst false enable false) out=(value 2)
```

Only the command `certify` checks the request.

An argument of an attachment has one of these types: `Bool`, `Int`, `Nat`, `String`, `UInt[W]`, `SInt[W]`, or `()`. An array, a struct value, and a tuple of two or more elements of these types are valid too. An argument can use the parameters of the module. It cannot use a name of the body, because the attachment stands before the body.

## The package of the contract

The root package has no Lean files. The contract and the proof of a design thus live in a dependency, also when one team writes all three. [Chapter 10](10-packages.md#the-dependency-map) gave the dependency map. [`counter.deps`](../../tests/source/book/ch12/counter.deps) is the map of this example:

```si ch12/counter.deps
(deps (root (aliases (counter_spec 0)))
(package 0 "counter_spec" "1.0.0" "path+counter_spec" 3c28b4bf0cdc706795706f95e3c3306b38351cf250102dc027d720b860e1dd53 "spec/lib.si" (aliases))
(lean 0 CounterSpec
  (module "CounterSpec.Contract" "spec/CounterSpec/Contract.lean" 5bae41551235e1b6eba42d76afbb150499d565b8f899079c188cf186e317ce4e)
  (module "CounterSpec.Kernel" "spec/CounterSpec/Kernel.lean" d5da0cc05ff0682e2d4fdc43bc897e0775c079db5d7fb6d18dfcb9d8057418ee)
  (module "CounterSpec.Proof" "spec/CounterSpec/Proof.lean" c92dc3619c96db47baaac27f0a42fd300145c06f1433cd73b0e5b5bb5cab86b6)))
```

The first two lines have the forms of chapter 10. They give the alias of the root, and the package with the digest and the path of its source file. The `lean` entry is new:

- `0` is the index of the package that owns the Lean files.
- `CounterSpec` is the Lean namespace of the package. A namespace is a prefix of each name that the files declare.
- Each `module` line gives one Lean file: its module name, its path, and the SHA-256 of its bytes.

The compiler checks each digest before it does other work. A changed Lean file with an old digest is an error of the map, with the code `S023`.

A package needs a Silicon file, also when the Lean files are its only content. [`spec/lib.si`](../../tests/source/book/ch12/spec/lib.si) holds one empty module:

```si ch12/spec/lib.si
// Chapter 12: the Silicon file of the package `counter_spec`. The Lean modules of the package
// hold the contract and the proof.
pub module Empty() domains() {
}
```

The map gives a path of an attachment its Lean name. `spec::Count` is the name `Count` in the namespace of the package of `spec`, so the Lean name is `CounterSpec.Count`. The command `contract` prints the attachment of the top with these names:

```sh
silicon contract tests/source/book/ch12/counter.si --top 'Counter(4)' --deps tests/source/book/ch12/counter.deps
```

```text
(attachment (contract (package "counter_spec" "1.0.0" "path+counter_spec" 3c28b4bf0cdc706795706f95e3c3306b38351cf250102dc027d720b860e1dd53) "CounterSpec.Count" ((int 4))) (proof (package "counter_spec" "1.0.0" "path+counter_spec" 3c28b4bf0cdc706795706f95e3c3306b38351cf250102dc027d720b860e1dd53) "CounterSpec.CountProof" ((int 4))))
```

The output is one line. It names the package, the Lean name, and the values of the arguments for the contract and for the proof. `W` is 4 in this top selection, so each argument list is `((int 4))`. The command prints no line for a top without an attachment.

The compiler does not look into a Lean file for this command. It thus cannot tell you that `CounterSpec.Count` does not exist. Only `certify` finds a wrong Lean name.

## The binding schema

A contract and a design can only be equal on a fixed set of signals. The **binding schema** is this set: each value that the top exchanges with its environment. The command `schema` prints it:

```sh
silicon schema tests/source/book/ch12/counter.si --top 'Counter(4)' --deps tests/source/book/ch12/counter.deps
```

```text
(schema 1
  (top "Counter$4")
  (domains "clock")
  (events)
  (timing before-edge)
  (input
    (reset "clock")
    (port "enable" bool (in "clock")))
  (output
    (port "value" (uint 4) (in "clock"))))
```

Read it line by line:

- `(schema 1` gives the version of the format.
- `top` is the emitted name of the top instantiation. [Chapter 4](04-hierarchy.md#the-form-of-an-emitted-name) gave the form of an emitted name.
- `domains` lists the clock domains of the top. This top has the one domain `clock`.
- `events` is empty for a top with one domain or none. Each step is then one clock edge in each domain. A top with two or more domains lists each domain here, and an input of the contract then selects the edges of a step.
- `timing before-edge` records that each output is the value before the clock edge of its cycle. This is the timing of `run`.
- `input` lists one `reset` for each domain, then each input port.
- `output` lists each output port.
- A port has its name, its type, and its domain. A port of a combinational top has `(comb)` in the place of the domain.

The schema is complete and exact. A contract cannot leave out a port, and it cannot add one. The ports come in the order of their names, as in a source vector. The clock is not in the schema, because one step of the contract is one clock cycle.

A schema type follows the source type. `Bool` is `bool`, and `UInt[1]` is `(uint 1)`, so the two stay different types. A struct is a `record` with its fields, and an enum is `(enum W P)` with the widths of its tag and its payload. The command works on each design. This is the schema of the enum port of chapter 7:

```sh
silicon schema tests/source/book/ch07/command.si --top 'Total()'
```

```text
(schema 1
  (top "Total")
  (domains "clock")
  (events)
  (timing before-edge)
  (input
    (reset "clock")
    (port "command" (enum 2 8) (in "clock")))
  (output
    (port "total" (sint 8) (in "clock"))))
```

## The contract in Lean

[`Contract.lean`](../../tests/source/book/ch12/spec/CounterSpec/Contract.lean) is the Lean module `CounterSpec.Contract`. It starts with the line `import Silicon.Contract`, which loads the contract library of the compiler. The file has three parts. The first part is the schema as a Lean value:

```lean ch12/spec/CounterSpec/Contract.lean#schema
def countSchema (w : Nat) : Schema :=
  ⟨1, 0, [⟨.bool, .domain 0⟩], [⟨.uint w, .domain 0⟩]⟩
```

- `def countSchema (w : Nat) : Schema :=` defines the function `countSchema`. It has one parameter `w` of the type `Nat`, a natural number. Its result has the type `Schema` of the library.
- The angle brackets `⟨` and `⟩` build a value from its parts, in order. A schema has four parts. The first two are the number of domains and the number of events. The last two are the list of the input ports and the list of the output ports.
- A name with a dot in front, such as `.bool` or `.domain 0`, is a short form. Lean finds the full name from the type that the place needs. Here `.bool` is the port type `Ty.bool`, and `.domain 0` is the place `Place.domain 0`.
- `[⟨.bool, .domain 0⟩]` is the list with the one input port `enable`: a `Bool` in the domain with the index 0.
- `[⟨.uint w, .domain 0⟩]` is the list with the one output port `value`: an unsigned integer of `w` bits in the same domain.

Compare it with the schema of the last section. The Lean schema has the same parts, but it holds no name: no port name, no domain name, and no emitted name. It holds only the shape. The reset is not in the list of the ports, because each domain has exactly one.

The second part has two definitions. They give names to the parts of an input:

```lean ch12/spec/CounterSpec/Contract.lean#inputs
def resetOf {w : Nat} (i : (countSchema w).Input) : Bool := i.1

def enableOf {w : Nat} (i : (countSchema w).Input) : Bool := i.2.1
```

- `(countSchema w).Input` is the Lean type of the inputs of one cycle. The library makes it from the schema. For this schema, it is a nested pair: the reset, then `enable`, then an empty end part.
- `i.1` is the first part of the pair `i`: the reset. `i.2.1` is the first part of the rest: `enable`.
- The braces in `{w : Nat}` tell Lean to find `w` from the type of `i`. A call is thus `resetOf i`, without the width.

The third part is the contract:

```lean ch12/spec/CounterSpec/Contract.lean#contract
def Count (w : Nat) : Spec (countSchema w) where
  State := BitVec w
  start := 0
  next c i := if resetOf i then 0 else if enableOf i then c + 1 else c
  output c _ := (c, ())
  allowed _ _ := true
```

`Spec (countSchema w)` is the type of a specification for the schema. A `Spec` has five fields, and the lines after `where` give them:

- `State := BitVec w` is the type of the state of the contract: a vector of `w` bits. This state is the count that the contract keeps. It is not the register of the design.
- `start := 0` is the state after a reset.
- `next c i := ...` is the step. From the state `c` and the input `i`, it gives the next state. A reset gives 0. Else an `enable` gives `c + 1`, and the addition of a `BitVec` wraps. Else the state stays.
- `output c _ := (c, ())` gives the outputs of a cycle from the state and the input. The `_` is a parameter that the line does not use. The result is a pair in the order of the schema: `value`, then the empty end part `()`.
- `allowed _ _ := true` allows each input in each state.

The field `allowed` is the assumption of the contract about its environment. A certificate covers only the cycles whose inputs the contract allows. A module that needs a legal protocol at its inputs states the protocol here. A contract with `allowed` always `false` promises nothing, and the checker still accepts it. Read `allowed` first when you review a contract.

The module does not import the design, and the checker enforces this with the import rule. A contract that imports the design, a proof, or the core semantics is an error with the code `C007`. A contract is thus a second, independent description, and not a copy that follows the design.

## The actual module

The proof needs the design as a Lean value. For each run of `certify`, the checker writes one Lean module with this value: the **actual module**. The command `schema --lean` prints its text:

```sh
silicon schema --lean tests/source/book/ch12/counter.si --top 'Counter(4)' --deps tests/source/book/ch12/counter.deps
```

```text
import Silicon.Contract.Actual.Proof.Kernel

namespace SiliconActual.«Counter$4»

def schema : Silicon.Contract.Schema :=
  ⟨1, 0, [
    ⟨.bool, (.domain 0)⟩], [
    ⟨(.uint 4), (.domain 0)⟩]⟩

def design : Silicon.Core.Design :=
  ⟨"Counter$4", [
    .module ⟨default, "Counter$4", [
      ⟨default, .input, "clock$0clk", .clock⟩,
      ⟨default, .input, "clock$0rst", (.bits 1)⟩,
      ⟨default, .input, "enable", (.bits 1)⟩,
      ⟨default, .output, "value", (.bits 4)⟩], [
      .reg default "count" 4 "clock$0clk" (some ⟨.sync, (.ref default "clock$0rst"), (.const default 4 0)⟩),
      .next default "count" (.mux default (.ref default "enable") (.bin default .add (.ref default "count") (.const default 4 1)) (.ref default "count")),
      .assign default "value" (.ref default "count")]⟩], default⟩

theorem checked : Silicon.Contract.Actual.accepts design schema = true :=
  Silicon.Contract.Actual.checkK_sound (by decide +kernel)

noncomputable def machine : Silicon.Contract.Machine schema :=
  Silicon.Contract.Actual.machine design schema checked

noncomputable def reg.«count» : machine.State → BitVec 4 :=
  Silicon.Contract.Actual.reg design schema checked "Counter$4" [] "count" 4

end SiliconActual.«Counter$4»
```

You do not write this file, and you do not edit it. Read it to see the names that a proof uses:

- `namespace SiliconActual.«Counter$4»` gives each name of the file this prefix. The marks `«` and `»` quote a name with a character that a Lean name cannot hold, here `$`. The emitted name of the top is a part of the prefix. Thus each top instantiation has its own actual module.
- `schema` is the Lean schema of the top. It is equal to `countSchema 4` of the contract.
- `design` is the core IR of the top, as a Lean value. Compare it with the output of `elab`: the lines `.reg`, `.next`, and `.assign` are the three statements of this design.
- `checked` is a proof that the Lean core checker accepts `design`, and that `schema` fits its ports. The kernel computes a check that gives this fact.
- `noncomputable` before a `def` tells Lean that it does not need to compile the definition to a program. The definition is for proofs only.
- `machine` is the **actual machine**: the step function of the core IR on `design`. The core semantics in Lean defines this function for each design.
- `reg.«count»` reads the register `count` from a state of `machine`. Each register and each memory of the design gets such a function.

The important point is what the file does not have. It has no second model of the counter. `design` is the core IR that the Lean reference elaborator makes from the source. A build compares the output of the Rust compiler with the same text. A proof about `machine` is thus a proof about the core IR of your design.

## The proof

A proof companion must show a **cycle refinement**. This is a relation `R` between a state of the actual machine and a state of the contract, with four obligations. The type `Cycle` of the library holds the relation and the proof of each obligation:

| Field          | Obligation                                                                                                  |
| -------------- | ----------------------------------------------------------------------------------------------------------- |
| `R`            | The relation. It says which state of the design goes with which state of the contract                       |
| `preserve`     | If `R` holds and the contract allows the input, `R` holds again after one step of both machines             |
| `output`       | If `R` holds and the contract allows the input, the outputs of the design equal the outputs of the contract |
| `reset_actual` | From each state of the design, a reset step gives a state that `R` relates to `start`                       |
| `reset_spec`   | From each state of the contract, a reset step gives `start`                                                 |

A reset step is a step whose input has the reset of each domain true. For a top with events, each event is true too. The schema fixes this meaning, so a contract cannot select a weaker reset.

The four obligations give the result by induction. After a reset step, `R` holds. Each allowed step keeps `R`, and `R` gives equal outputs. The library has this argument as a theorem with the name `Cycle.trace`, so you write only the four proofs.

[`Proof.lean`](../../tests/source/book/ch12/spec/CounterSpec/Proof.lean) is the Lean module `CounterSpec.Proof`. It imports four modules: the contract, the helper module `CounterSpec.Kernel`, the library module `Silicon.Contract.Proof.Eval`, and the actual module `SiliconActual.«Counter$4»`. The last import ties the file to one top instantiation. Then it opens the namespaces of the library and of the actual module, so that a short name such as `machine` is enough.

### Four facts about the design

The first part of the file states four facts about the actual machine:

```lean ch12/spec/CounterSpec/Proof.lean#steps
kernel_rfl step_reset : ∀ (a : machine.State) (e : Bool),
  reg.«count» (evalNext design schema checked a (true, e, ())) = 0
kernel_rfl step_hold : ∀ (a : machine.State),
  reg.«count» (evalNext design schema checked a (false, false, ())) = reg.«count» a
kernel_rfl step_count : ∀ (a : machine.State),
  reg.«count» (evalNext design schema checked a (false, true, ())) = reg.«count» a + 1
kernel_rfl outputs : ∀ (a : machine.State) (i : schema.Input),
  evalOutput design schema checked a i = (BitVec.ofNat 4 (reg.«count» a).toNat, ())
```

Each `kernel_rfl` command adds one theorem. The name comes first, then a `:`, then the statement. Read the first one:

- `∀ (a : machine.State) (e : Bool),` means "for each state `a` of the actual machine and for each `Bool` value `e`".
- `evalNext design schema checked a (true, e, ())` is the next state of the machine from the state `a`. The input is the triple at the end: the reset is `true`, `enable` is `e`, and `()` is the empty end part.
- `reg.«count» (...) = 0` says that the register `count` of this next state is 0.

`step_reset` thus says: a reset step puts 0 into `count`, from each state and for each `enable`. The other three have the same form:

- `step_hold`: without a reset and without `enable`, `count` keeps its value.
- `step_count`: without a reset and with `enable`, the new `count` is the old `count` plus 1.
- `outputs`: for each state `a` and each input `i`, the outputs are the pair of `count` and the empty end part. `BitVec.ofNat 4 (...).toNat` is the form in which the machine gives a port value: the number of the bits, as a vector of 4 bits again.

Nobody proves these facts by hand. The statement of each one is an equality, and the kernel computes both sides and compares them. The state `a` is a variable in this computation. The kernel thus runs the core step of the counter one time for all 16 values of the register.

`kernel_rfl` is not a part of Lean. The helper module [`Kernel.lean`](../../tests/source/book/ch12/spec/CounterSpec/Kernel.lean) defines it in about 30 lines of Lean. Copy the file into your package. It uses the parts of Lean that write new commands, and this chapter does not explain them.

### Three short lemmas

```lean ch12/spec/CounterSpec/Proof.lean#glue
theorem next_eq : machine.next = evalNext design schema checked :=
  machine_next design schema checked

theorem output_eq : machine.output = evalOutput design schema checked :=
  machine_output design schema checked

theorem view (x : BitVec 4) : (BitVec.ofNat 4 x.toNat, ()) = (x, ()) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
```

A `theorem` has a name, a statement after the `:`, and a proof after the `:=`.

- `next_eq` says that the step of `machine` is the function `evalNext` of the facts above. The proof is the library theorem `machine_next`. `evalNext` is a form of the step that the kernel can compute.
- `output_eq` says the same for the outputs.
- `view` says that the port form of a vector `x` is `x`. The word `by` starts a proof in steps. `rw [...]` rewrites the statement with the two library theorems in the brackets. After that, both sides are equal.

### The cycle refinement

```lean ch12/spec/CounterSpec/Proof.lean#proof
noncomputable def CountProof (_ : Nat) : Cycle (Count 4) machine where
  R a c := reg.«count» a = c
  preserve a c i h _ := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    subst h
    rw [next_eq]
    cases r <;> cases e
    · exact step_hold a
    · exact step_count a
    · exact step_reset a false
    · exact step_reset a true
  output a c i h _ := by
    subst h
    rw [output_eq]
    exact (outputs a i).trans (view _)
  reset_actual a i h := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    obtain ⟨rfl, -⟩ := h
    rw [next_eq]
    exact step_reset a e
  reset_spec c i h := by
    obtain ⟨r, e, ⟨⟩⟩ := i
    obtain ⟨rfl, -⟩ := h
    rfl
```

The first line defines `CountProof`, the name after `using` in the attachment. It has one parameter, and the `_` shows that the proof does not use it. Its type is `Cycle (Count 4) machine`: a cycle refinement between the contract `Count 4` and the actual machine of `Counter(4)`. The word `noncomputable` has the meaning that the actual module showed: Lean does not compile the definition.

`R a c := reg.«count» a = c` is the relation. The state `a` of the design goes with the state `c` of the contract when the register `count` holds `c`. This line is the idea of the proof. The other lines are the work.

`preserve` gets a design state `a`, a contract state `c`, an input `i`, and the fact `h` that `R a c` holds. The `_` is the fact that the contract allows the input, which this proof does not need. Each line after `by` changes what remains to show:

- `obtain ⟨r, e, ⟨⟩⟩ := i` splits the input `i` into the reset `r` and the `enable` value `e`. The `⟨⟩` at the end matches the empty end part of the input, which has no name.
- `subst h` uses `h`: it writes `reg.«count» a` in each place of `c`.
- `rw [next_eq]` rewrites the step of the machine to `evalNext`.
- `cases r <;> cases e` makes four cases: `r` is false or true, and in each case `e` is false or true.
- Each line with `·` closes one case. `exact` gives the theorem that is the statement of the case. The cases come in the order false and false, false and true, true and false, true and true. They thus use `step_hold`, `step_count`, and two times `step_reset`.

In each case, Lean computes the step of the contract itself. For example, with the reset false and `enable` true, `next` of `Count 4` gives `c + 1`. `step_count` gives the same value for the register.

`output` has two steps after `subst h`. `rw [output_eq]` rewrites the outputs of the machine to `evalOutput`. Then `.trans` joins two equalities: `outputs a i` gives the port form, and `view _` gives the pair of the contract.

`reset_actual` gets the fact `h` that the input is a reset step. The fact `h` has two parts: the reset `r` is `true`, and a second part that this proof does not need. `obtain ⟨rfl, -⟩ := h` splits `h`. The `rfl` uses the first part at once: it writes `true` in each place of `r`. The `-` drops the second part. `step_reset a e` then is the statement.

`reset_spec` is about the contract alone. After the same two steps, both sides compute to 0, and `rfl` closes such a statement.

The proof has the width 4 in its type and in its facts, and it ignores its argument. It is a proof about `Counter(4)` and about no other width. The check of `certify` makes this safe: the checker itself states the type that `CountProof(4)` must have. A proof of another contract or of another machine does not have that type.

## `certify`

The checker needs one more build before the first run. Chapter 1 built the program `silicon-check`, and that command builds only the Lean modules that the program imports. The checker also loads the compiled Lean library of the compiler from the build directory. The contract imports `Silicon.Contract` from it, and the proof imports `Silicon.Contract.Proof.Eval`. The program does not import the proof modules of the library, so they do not exist yet. Build the whole library one time:

```sh
lake -d lean build
```

Without this build, each `certify` stops with `C003`: the module `CounterSpec.Contract` does not build, because Lean does not find `Silicon.Contract`.

The command `certify` takes the source file, the top selection, the map, and the path of the artifacts without an extension:

```sh
silicon certify tests/source/book/ch12/counter.si --top 'Counter(4)' --deps tests/source/book/ch12/counter.deps out/counter
```

```text
ok
```

The run takes some seconds, because it builds Lean files. It does these steps, and the first failure stops it:

1. `silicon` elaborates the design and validates it, as `build` does. It writes `out/counter.sil` and `out/counter.names`.
2. `silicon` starts `silicon-check certify`. The checker elaborates the source again with the Lean reference elaborator.
3. The checker writes the actual module to `out/counter.lean/`. It copies the Lean files of the map there, and it builds each file with the Lean of its own install.
4. It checks each declaration of the built files again in the kernel. A file thus cannot add a theorem that the kernel did not see.
5. It applies `CounterSpec.Count` to the argument 4. The result must be a `Spec` of the schema of the top.
6. It applies `CounterSpec.CountProof` to the argument 4. The result must be a `Cycle` of that contract and of the actual machine.
7. It checks the import rule and the axioms. Then it writes `out/counter.cert` and prints `ok`.

The checker does not trust the Rust compiler in these steps. It makes the design, the schema, and the actual module itself.

The directory `out/counter.lean/` belongs to the checker. Each run removes its content first, so put no file of your own there. The checker removes the content only of a directory that an earlier run made. The file `silicon-certify.marker` in the directory shows this. If `out/counter.lean` is another directory with content, the command stops with a usage error and changes no file. Then remove that directory, or give another path. A directory from a checker that wrote no marker needs this one time.

The certificate is a text file. The test of the example pins its content with these lines, where each `{{...}}` stands for a digest or a version:

```si ch12/counter.si#certificate
// CERT: (certificate 1
// CERT-NEXT: (top "Counter$4")
// CERT-NEXT: (profile cycle)
// CERT-NEXT: (policy base)
// CERT-NEXT: (contract (package "counter_spec" "1.0.0" "path+counter_spec" {{[0-9a-f]+}}) "CounterSpec.Count" ((int 4)))
// CERT-NEXT: (proof (package "counter_spec" "1.0.0" "path+counter_spec" {{[0-9a-f]+}}) "CounterSpec.CountProof" ((int 4)))
// CERT-NEXT: (machine "SiliconActual.«Counter$4».machine")
// CERT-NEXT: (axioms "Classical.choice" "Quot.sound" "propext")
// CERT-NEXT: (toolchain "{{[0-9]+\.[0-9]+\.[0-9]+.*}}")
// CERT-NEXT: (digest checker {{[0-9a-f]+}})
// CERT-NEXT: (digest library {{[0-9a-f]+}})
// CERT-NEXT: (digest map {{[0-9a-f]+}})
// CERT-NEXT: (digest sil {{[0-9a-f]+}})
// CERT-NEXT: (digest schema {{[0-9a-f]+}})
// CERT-NEXT: (digest actual {{[0-9a-f]+}})
// CERT-NEXT: (digest file root {{[0-9a-f]+}})
// CERT-NEXT: (digest file "spec/lib.si" {{[0-9a-f]+}})
// CERT-NEXT: (digest lean "CounterSpec.Contract" {{[0-9a-f]+}})
// CERT-NEXT: (digest lean "CounterSpec.Kernel" {{[0-9a-f]+}})
// CERT-NEXT: (digest lean "CounterSpec.Proof" {{[0-9a-f]+}}))
```

The certificate names the claim and each input of the claim:

- `top`, `contract`, `proof`, and `machine` name the claim: this proof shows that this machine refines this contract.
- `profile cycle` is the kind of the refinement, one step for each clock cycle. `policy base` is the evidence policy.
- `axioms` lists the axioms that the proof uses. An axiom is a statement that Lean accepts without a proof. The base policy allows only the three standard axioms of this line.
- `toolchain` is the version of Lean. `digest checker` and `digest library` are the SHA-256 of the checker and of its library.
- The other digests are the SHA-256 of the map, the core IR, the schema, the actual module, each source file, and each Lean file.

The certificate has no time and no path of your machine. Two runs on equal inputs with one checker thus give equal bytes. A certificate is the result of one run. No later run accepts an old certificate in the place of a check, and a failed run deletes the certificate of an earlier run.

## What the certificate says

A certificate for `Counter(4)` with the contract `Count` states this claim:

> Take a state of the design, and apply one reset step. Then, on each list of inputs that the contract allows, the outputs of the design equal the outputs of the contract, cycle by cycle.

For the counter, the claim has a plain form. After a reset step, `value` in each cycle is the number of the earlier cycles with `enable` since the last reset, modulo 16. The claim holds for each input list of each length, not for the vectors of a test.

The claim is about the core IR of the design, and the Lean kernel checks its proof. [The trust boundary](../trust.md) thus gives a certificate the status Proven. It also lists what the status rests on. These limits are a part of each certificate:

- **Before the first reset, the claim says nothing.** The first state of a design is free, so the claim starts after a reset step.
- **The claim is only as strong as the contract.** A contract that allows no input gives an empty claim. A contract that copies the design by hand proves that the design equals itself. A human must review the contract. [Issue #545](https://github.com/zarubaf/silicon/issues/545) plans a tool that helps to find an empty contract.
- **The contract binds the shape of the ports, not their names.** The Lean schema holds no name, and the ports sort by their names. After a rename, two ports of one type can change their places. The contract then binds them in the new order, and the checker does not see it.
- **The claim does not cover the Rust compiler.** The checker does not use the output of the Rust front end. The validation of a build compares that output with Lean, and [chapter 13](13-trust.md#what-a-build-validates) shows it.
- **The claim does not cover the SystemVerilog.** The step from the core IR to SystemVerilog has its own checks on a corpus of designs. [Chapter 13](13-trust.md#from-the-core-ir-to-systemverilog) gives them.
- **The claim does not cover the circuit.** Synthesis, the physical reset, timing, and the crossing of a clock domain are outside. So is liveness: the claim says that each output is correct, and it does not say that an event occurs.
- **The checker rests on trusted parts.** These are the Lean kernel, the compiled checker with the Lean of its install, and the Lean reference elaborator. The generator of the actual module and the contract library belong to them too. So do two parts of Lean: the front end that reads each Lean file of the map, and the loader of the built files. One more link has no theorem yet. It is the order of the values in the schema against the order of the ports of the core IR ([issue #618](https://github.com/zarubaf/silicon/issues/618)).
- **The Lean files of the map run as programs.** The section [Limits](#limits) gives this point.

## When the checker says no

The checker has its own family of error codes, `C001` to `C008`. An error line has the form of each other error, and the exit code is 1. The position is in the source file: the attachment, or the `module` keyword for `C001`. A source error of an attachment keeps its `S` code, and it comes before each `C` code.

Each example of this section is a test of `certify`. The directive `DEPS` in an example names the dependency map of the test.

### A path without its package

[`bare_path.si`](../../tests/source/book/ch12/bare_path.si) names the contract without the import alias:

```si ch12/bare_path.si
// Chapter 12: a contract path has two parts, the import alias and the name.
// TOP Counter(4)
// DEPS counter.deps
import counter_spec as spec;
module Counter(comptime W: Nat)
    // expected-error S003 @+2
    // expected-message: `Count` is not a path `a::Name` with an import alias `a`; name the contract and the proof through the import of their package
    conforms Count(W) using spec::CountProof(W) {
    input enable: Bool;
    output value: UInt[W];
    reg count: UInt[W] = 0;
    count := if (enable) { count +% 1 } else { count };
    value := count;
}
```

A contract path and a proof path have exactly two parts. This is a source error, so `elab` reports it too. `S003` is the code of a name that does not resolve.

### A top without an attachment

[`no_contract.si`](../../tests/source/book/ch12/no_contract.si) is the counter without the attachment:

```si ch12/no_contract.si
// Chapter 12: a top without an attachment has nothing to certify.
// TOP Counter(4)
// expected-error C001 @+2
// expected-message: the module `Counter` has no contract; add a `conforms` attachment to `Counter`, or certify another module
module Counter(comptime W: Nat) {
    input enable: Bool;
    output value: UInt[W];
    reg count: UInt[W] = 0;
    count := if (enable) { count +% 1 } else { count };
    value := count;
}
```

The design has no error, and `elab` accepts it. Only `certify` gives `C001`. A certificate is for the top instantiation. The attachment of a child does not count: the checker does not look at it.

### A proof for another width

[`counter_wide.si`](../../tests/source/book/ch12/counter_wide.si) is `counter.si` with another top selection, `Counter(8)`:

```si ch12/counter_wide.si
// Chapter 12: the proof of the package is about `Counter(4)`. The top `Counter(8)` has no proof.
// TOP Counter(8)
// DEPS counter.deps
import counter_spec as spec;
module Counter(comptime W: Nat)
    // expected-error C006 @+2
    // expected-message: `CounterSpec.CountProof` is not a declaration of a built Lean module of the package `counter_spec`; the run skips `CounterSpec.Proof`, which holds the name `CountProof` and depends on the actual module of another top; write a proof about `SiliconActual.«Counter$8»`, certify the top of the skipped module, or fix the path
    conforms spec::Count(W) using spec::CountProof(W) {
    input enable: Bool;
    output value: UInt[W];
    reg count: UInt[W] = 0;
    count := if (enable) { count +% 1 } else { count };
    value := count;
}
```

The message names the cause: the checker found the name `CountProof` in the text of a file that it skips. The actual module of this run is `SiliconActual.«Counter$8»`. `Proof.lean` imports the actual module of `Counter$4`, which this run does not have. The checker skips a Lean file that imports the actual module of another top, and it does not read a skipped file. A package can thus hold the proofs of more than one top. For this run, the package then has no `CountProof`.

The contract passes: `Count 8` is a `Spec` of the schema with 8 bits. The contract is generic, and the proof is not. Each width that you certify needs its own proof module. The proof modules of a package can share lemmas that are general in the width.

### A contract with another schema

[`flagged.si`](../../tests/source/book/ch12/flagged.si) adds the output `full` to the counter and keeps the contract:

```si ch12/flagged.si
// Chapter 12: the contract `Count` has one output. A module with two outputs has another schema.
// TOP Flagged(4)
// DEPS counter.deps
// DETAIL: Silicon.Contract.Spec (CounterSpec.countSchema 4)
// DETAIL: Silicon.Contract.Spec SiliconActual.«Flagged$4».schema
import counter_spec as spec;
module Flagged(comptime W: Nat)
    // expected-error C005 @+2
    // expected-message: the contract `CounterSpec.Count` is not a `Spec` of the schema of `Flagged`; fix the contract or its arguments, see the Lean error below
    conforms spec::Count(W) using spec::CountProof(W) {
    input enable: Bool;
    output value: UInt[W];
    output full: Bool;
    reg count: UInt[W] = 0;
    count := if (enable) { count +% 1 } else { count };
    value := count;
    full := count == UInt[W]((1 << W) - 1);
}
```

```sh
silicon certify tests/source/book/ch12/flagged.si --top 'Flagged(4)' --deps tests/source/book/ch12/counter.deps out/flagged
```

```text
error[C005]: 10:14: the contract `CounterSpec.Count` is not a `Spec` of the schema of `Flagged`; fix the contract or its arguments, see the Lean error below
(kernel) declaration type mismatch, 'SiliconCertificate.spec' has type
  Silicon.Contract.Spec (CounterSpec.countSchema 4)
but it is expected to have type
  Silicon.Contract.Spec SiliconActual.«Flagged$4».schema
```

The lines after the first line are the detail from Lean. The contract is a `Spec` of `countSchema 4`, with one output. The schema of `Flagged(4)` has two outputs. The two schemas are not equal, so the kernel rejects the application. The `DETAIL` lines of the file make the test check for the two types in the output.

This error shows that the schema is exact. A new port changes the schema, and each contract of the module must then change with it.

### A design that changed

[`changed.si`](../../tests/source/book/ch12/changed.si) is the counter with one changed operator. It counts down:

```si ch12/changed.si
// Chapter 12: a change of the design breaks the proof. This counter counts down.
// TOP Counter(4)
// DEPS counter.deps
// DETAIL: 'CounterSpec.step_count' has type
import counter_spec as spec;
module Counter(comptime W: Nat)
    // expected-error C003 @+2
    // expected-message: the Lean module `CounterSpec.Proof` does not build; fix the first Lean error below
    conforms spec::Count(W) using spec::CountProof(W) {
    input enable: Bool;
    output value: UInt[W];
    reg count: UInt[W] = 0;
    count := if (enable) { count -% 1 } else { count };
    value := count;
}
```

```sh
silicon certify tests/source/book/ch12/changed.si --top 'Counter(4)' --deps tests/source/book/ch12/counter.deps out/changed
```

```text
error[C003]: 9:5: the Lean module `CounterSpec.Proof` does not build; fix the first Lean error below
out/changed.lean/CounterSpec/Proof.lean:17:0: error: (kernel) declaration type mismatch, 'CounterSpec.step_count' has type
  ∀ (a : SiliconActual.«Counter$4».machine.State),
    reg.count (evalNext design schema checked a (false, true, ())) =
      reg.count (evalNext design schema checked a (false, true, ()))
but it is expected to have type
  ∀ (a : SiliconActual.«Counter$4».machine.State),
    reg.count (evalNext design schema checked a (false, true, ())) = reg.count a + 1
```

The schema is the same, so the contract still fits. The proof does not: the fact `step_count` is false for this design. The kernel computed the step, and the result is not `reg.count a + 1`. The Lean error names the theorem and the statement that failed.

`C003` is the code for each Lean file that does not build. You see it most while you write a proof. The path in the detail is the copy of the file in `out/changed.lean/`. The line 17 of the copy is the line 17 of your file.

This is the property that makes a contract useful for a design that changes. A change that keeps the behavior of the contract needs at most a new proof. A change that breaks the behavior cannot get a certificate.

### A proof that is not done

Lean has the word `sorry` for a proof that the author did not write yet. Lean accepts the file and prints a warning. [`Sorry.lean`](../../tests/source/book/ch12/spec/CounterSpec/Sorry.lean) has such a proof companion:

```lean ch12/spec/CounterSpec/Sorry.lean#sorry
noncomputable def CountLater (_ : Nat) : Cycle (Count 4) machine :=
  sorry
```

[`unfinished.si`](../../tests/source/book/ch12/unfinished.si) uses it, with a map that lists `Sorry.lean`:

```si ch12/unfinished.si
// Chapter 12: a proof with `sorry` gets no certificate.
// TOP Counter(4)
// DEPS unfinished.deps
import counter_spec as spec;
module Counter(comptime W: Nat)
    // expected-error C008 @+2
    // expected-message: the proof `CounterSpec.CountLater` uses the axiom `sorryAx`, which the base policy does not allow; remove the axiom, `sorry`, or `native_decide`
    conforms spec::Count(W) using spec::CountLater(W) {
    input enable: Bool;
    output value: UInt[W];
    reg count: UInt[W] = 0;
    count := if (enable) { count +% 1 } else { count };
    value := count;
}
```

The file builds, and `CountLater` has the correct type. The last step of the checker stops it. A `sorry` is the axiom `sorryAx` for Lean, and the axiom audit allows only the three axioms of the base policy. The audit also rejects an axiom that your package declares, and the tactic `native_decide`, which trusts compiled code.

### The eight codes

| Code   | The checker stops when                                                                                           |
| ------ | ---------------------------------------------------------------------------------------------------------------- |
| `C001` | The top module has no attachment                                                                                 |
| `C002` | The design of the top reaches an `extern module`                                                                 |
| `C003` | A Lean file of the map does not build, declares a reserved name, or fails the second check of the kernel         |
| `C004` | The actual module does not have the values of the validated design                                               |
| `C005` | The contract is not in the Lean files of its package, or it is not a `Spec` of the schema of the top             |
| `C006` | The proof is not in the Lean files of its package, or it is not a `Cycle` of the contract and the actual machine |
| `C007` | The contract module imports the actual module, a proof, or the core semantics                                    |
| `C008` | The proof uses an axiom outside the evidence policy                                                              |

The table has the order of the steps of the checker, and the first failure stops the run. [The contracts spec](../design/2026-12-19-contracts.md), section 8.6, gives each message.

## Limits

The compiler has a part of the contracts of the v0.1 proposal. These limits apply today.

**A proof needs a flat design without a memory.** The four facts of the proof need a step that the kernel can compute. The library gives this form only for a design without an instance and without a memory. The checker accepts each design without an extern, but the kernel cannot compute the facts for a hierarchy or for a memory yet. [Issue #613](https://github.com/zarubaf/silicon/issues/613) tracks this limit. The same issue moves `kernel_rfl` into the library.

**An extern has no contract.** [`extern_contract.si`](../../tests/source/book/ch12/extern_contract.si) attaches one:

```si ch12/extern_contract.si
// Chapter 12: an extern module takes no contract.
// TOP Top()
// DEPS counter.deps
import counter_spec as spec;
extern module Macro() domains()
    // expected-error S004 @+2
    // expected-message: an extern module takes no contract, because a design with an extern gets no certificate; remove the attachment
    conforms spec::Count(4) using spec::CountProof(4) = "vendor::macro" {
    input a: Bool;
    output y: Bool;
}
module Top() domains() {
    input a: Bool;
    output y: Bool;
    instance u = Macro();
    u.a := a;
    y := u.y;
}
```

An extern has no body, so the core semantics has no step for it. For the same reason, a design that reaches an extern gets no certificate. `certify` stops with `C002` on such a design. A design with a crossing of two clock domains needs an extern, as [chapter 11](11-clock-domains.md#a-crossing-at-an-extern) showed, so it has this limit too.

**Certificates do not compose.** A certificate covers one top with each child unfolded. The proof of a parent cannot use the certificate of a child. With the limit of the flat design, a proof of the kind of this chapter covers one module.

**A proof is about one top instantiation.** The section [A proof for another width](#a-proof-for-another-width) shows this limit.

**The Lean files of the map run on your machine.** Lean lets a file define new commands and tactics, and such code runs when the checker builds the file. `Kernel.lean` is an example. This code runs without a sandbox, with your rights. Certify only a package that you trust to run. The limit also touches the claim: a certificate is sound only if no such code of the map is hostile. A hostile file can change a file of the Lean install during the build ([issue #544](https://github.com/zarubaf/silicon/issues/544)). It can also write the memory of the checker, or change a source file after its digest check ([issue #543](https://github.com/zarubaf/silicon/issues/543)).

**The checker has no step limit.** A crafted contract can make `certify` run without an end. The checker then writes no certificate, so the defect is a lost run and not a false claim. [Issue #593](https://github.com/zarubaf/silicon/issues/593) adds a limit.

**One name check has a gap.** The second check of the kernel rejects a declaration whose name exists already. It does not list the helper names that the kernel adds for one kind of type. Only a built file that a hostile program wrote by hand reaches this gap, so it is inside the limit of the hostile package. [Issue #610](https://github.com/zarubaf/silicon/issues/610) tracks it.

**One evidence policy exists.** The base policy is the only policy. A proof that needs another axiom gets no certificate.

A top with two or more clock domains can have a contract. Its schema lists the events, and one step of the contract is one step with a subset of the clock edges. This chapter does not show such a proof.

## The errors of this chapter

| Code   | Rule                                                  | Example              |
| ------ | ----------------------------------------------------- | -------------------- |
| `S003` | A contract path has an import alias and a name        | `bare_path.si`       |
| `S004` | An `extern module` takes no attachment                | `extern_contract.si` |
| `C001` | The top of `certify` has an attachment                | `no_contract.si`     |
| `C003` | Each Lean file of the map builds                      | `changed.si`         |
| `C005` | The contract is a `Spec` of the schema of the top     | `flagged.si`         |
| `C006` | The package has a proof for the top instantiation     | `counter_wide.si`    |
| `C008` | The proof uses only the axioms of the evidence policy | `unfinished.si`      |

[Chapter 13](13-trust.md) looks at the other messages of the compiler: the records of `diagnostic`, the form of an error line, and the checks behind the word `validated`.
