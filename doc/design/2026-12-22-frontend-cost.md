# Front-end cost

- Status: accepted
- Date: 2026-12-22

## C1. Purpose and scope

This spec holds the cost rules of the front end: the budgets, the cost model, the size limit, and the resource bounds.
[The front-end spec](2026-10-09-frontend.md) defines the language.
Section C2 holds the cost rules of section 5.4 of that spec.
Section C3 holds its section 5.5.

One rule decides where a text belongs.
A paragraph, a table, or a list item with its sub-items is a unit.
A unit belongs to this spec when each of its sentences states one of these items, or the reason for one:

- A charge, or the position of a charge before or after a step that the front-end spec defines.
- A size that a charge reads.
- A budget or a limit, or the check of one.
- A bound of the work or of the memory.

A reason can name a rule of the front-end spec with its code.
It cites that rule, and the front-end spec defines it.

A unit stays in the front-end spec in each of these cases:

- It states a type rule, a value, an output, or a check with a code that is not a budget code.
- It defines a term that a rule of the front-end spec uses.
- It gives an order of two or more steps that are not charges.
  A step is an evaluation, a check, or a change of a value.
  This case wins over the position of a charge: the order stays whole, with its charge steps.

The budget codes are `S015`, and `S001` with the text "Bracket depth" or "Expression height".
Thus the front-end spec alone defines the result of each run that no budget stops, except the output of `cost`.

These rules apply to the text of sections C2 and C3:

- A section number without the prefix `C` names a section of the front-end spec.
  Its sections 5.4 and 5.5 point to this spec.
- A rule that this spec names in bold and does not hold is in section 5.4 of the front-end spec.

## C2. Budgets and the cost model

One elaboration has two budgets.
All parts of the elaboration share them, in the normative evaluation order: the top selection, each instantiation, and each constant.
An `eval` command is its own elaboration.
The defaults are normative.
The budget values are build inputs, and the build record names them.

| Budget | Unit | Default | Flag |
| -- | -- | -- | -- |
| Fuel | Cost units | 100000000 | `--fuel` |
| Nesting depth | Active calls, typed uses of module arguments, instantiations in progress, and constants in progress | 1000 | `--depth` |

From slice 2 on, the nesting depth also counts the struct specializations in progress (section 5.6).
It also bounds the depth of each value and each type (section C3).
It needs no budget of its own.

The parse stage has one budget of its own: the **syntax depth** N.
It bounds the depth of brackets and the height of an expression or a type (section 6.2).
Its default is 4096, and the flag `--syntax-depth` sets it to a value from 1 to 65536.
Another value is a usage error with exit code 2.
Like the other budgets, it is a build input, and the build record names it.
Compilation and validation use the same value.
The default is far above the depth of written or generated code, so it is not a limit of the language.

The syntax depth bounds the native stack of each front end:

- The lexer rejects a bracket above the depth N, so the recursion of a parser stays bounded for any input.
- A parser builds a chain of binary operators, unary operators, fields, calls, or the links of an `else if` chain (F88) in a loop.
  It reads the patterns of a list of a `match` arm (F89) in a loop too.
- After the parse, each recursive pass over the AST goes at most about 2N deep: N for the blocks and N for an expression.
- The Rust front end runs on a thread with a stack for the depth N.
  When the machine cannot give this stack, the command fails with exit code 2 before it parses.
- Each front end has a test at the default limit, a test at the depth 65536, and a test with 1,000,000 open brackets.
  Each gives the expected result and no stack overflow.

The cost model:

- Elaboration charges one cost unit before it evaluates an expression node.
- It charges one cost unit before it executes a statement.
  A block is a statement.
- A `comptime for` charges its statement once, and the sum of the sizes of its two bounds for the range.
  Each iteration then charges the size of its loop value before it binds it, and its body block charges once.
- An array comprehension (F90) charges as a `comptime for` with the same header.
  Each pass charges 1 for its element in the place of the body block, and the join charges as the join of an array literal.
- A hole of a reset value (F92) charges 1 for its node, then the zero size of the type of its part.
  This is the charge of the zero `T()` after its node.
- A call charges its expression node.
  The body block of the callee charges as a statement.
- A type expression charges as an expression.
- An operation that makes a value charges a bound on the recursive size of that value, known before the operation runs.
  The bound holds up to a constant factor: `2^32 * 2^32` charges one word and makes two.
  A unary operation charges the size of its operand.
  An addition, a subtraction, and a bitwise operation charge the sum of the operand sizes.
  A conversion charges the operand size plus the result size.
  An operation that reads a value in full, for example a comparison or a serialization, charges its recursive size.
- An operation that only refers to a value charges no size: a name, a field selection, a static index, and `len`.
  A string is the exception (slice 2, below).
- A static condition, a static `&&` or `||`, and a static `if` that selects a value charge only their node.
  An `if` or a name that selects an existing value passes the reference on, so a later binding of it is a copy.
- A call of a builtin or of a constructor `T(x)` charges the sizes of its arguments as copies, before the type check and the conversion.
  The builtins are `resize`, `reinterpret`, `static_assert`, and `error`, and from slice 2 on `str` and `list`.
  From ADR 0050 on, `u` and `s` are builtins too (F84).
  `len` only refers to its argument, so it charges no copy.
- An explicit block `{ ... }` is one statement and charges once.
  The body of a call, each `comptime if` branch, and each loop iteration charge once each.
  The root name of an assignment target charges nothing.
  Each step of the target charges 1 (section 5.2).
- A copy charges the recursive size of the value.
  These are copies: a binding of an existing value, an argument, a return, a `mut` write-back, a `push`, and a `pop`.
  A binding of a value that its expression just made is not a copy.
- A serialization charges its length in bytes, and the decimal form of an integer charges the square of its size.
  The emitted name of an instantiation charges its length in bytes too.
- A multiplication, a division, and a remainder of static integers charge the product of the operand sizes.
  A left shift charges the size of its result.
  A right shift charges the size of its operand, because it reads the operand in full.
- An `instance` statement charges the recursive size of each converted argument right after its typed use, before the next parameter type evaluates.
  This charge also occurs when the `InstantiationId` is done.
  Each `instance` statement charges its parameter types and its typed uses again.
- A hardware operation makes one node and charges 1 plus the number of its operands.
  Its operand trees are shared, not copied.
  `&&`, `||`, and `if` on hardware values are hardware operations.
- The `cost` command attributes each charge to one instantiation.
  The parent pays for an `instance` statement and the typed uses of its arguments, with each parameter type (section 5.3).
  It also pays for the serialization and the emitted name of a new child.
  The child pays nothing for its parameters.
  The units of an instantiation do not include those of its children.
  The charges of the top selection belong to no instantiation, so `total` can exceed the sum of the lines.

The recursive size of a value counts each node and each payload, over all nested values:

- An integer has the size 1 for each 64-bit word of its magnitude, and at least 1.
  A finite value of type `UInt[w]` or `SInt[w]` has the size 1 for each 64-bit word of its width `w`, and at least 1.
  A Boolean, a handle, and a named function have the size 1.
  From ADR 0050 on, a select of integers has the size 1 plus the sizes of its arms (F84).
- A string has the size 1 plus its number of characters.
- An array, a list, a tuple, and a record have the size 1 plus the recursive sizes of their elements.
- A type has the number of nodes of its normalized term, plus the size of each integer in it: `UInt[8]` has the size 2.
  A hardware value has the number of nodes of its tree without names.
- A hardware value that refers to a core name has the size of a finite value of its type.
  Such a value is a reference to a port, a register, a wire, a named binding, or a child output.
  A reference aggregate (section 5.1) thus has the zero size of its type, and the type metadata gives this size.
- A mark of a shared operand (below) has the size of a finite value of its type.
  Its operand does not count, because the mark paid for it once.
- Slice 2 gives the terms of the new types.
  The unit value `()` and the types `Unit`, `String`, and `Type` have the size 1.
  `[T; N]` is a node with `T` and the integer `N`.
  `List[T]` is a node with `T`.
- A tuple type is a node with each element type.
  A function type is a node with each parameter type and the result type, and each `mut` mark is one more node.
- A struct type is a node with its static arguments as values.
  Its field types do not count, because its identity is nominal.
  Thus `P[8]` has the size 2.

An implementation can share immutable parts of a value.
The charge is the recursive size all the same, so acceptance does not depend on the sharing.

- The lowering charges one cost unit for each core node that it emits.
  A core node is a design, a module, a port, a statement, a reset, a connection, or an expression node.
- The lowering runs in this order, which fixes the position of an `S015`: the instantiations in the order in which they finish.
  In a module, the order is the module, the domain ports, the ports, and the registers.
  Then come the memories (slice 2), the named `let` values, each `:=` binding with its connections, and the instances.
  The ports and the memories lower in declaration order.
  Section 7.6 gives the order in the block of one memory.
- The lowering units of a module count toward its instantiation.
  The design node and the name of the top count toward no instantiation.
- The design node and the name of the top charge last, at the position of the top selection.
  The top selection is a text of its own, so this position is line 1, column 1.
  Thus a fuel one unit below the total of `cost` gives `S015` at `1:1`.
- The lowering charges one cost unit for each core node that it emits.
  Each field of a core name charges its length in bytes, at least 1.
  A made field that holds an integer charges the square of the size of the integer, at least 1.

Slice 2 adds these charges.
Each charge is known before its work, by the principle above:

- **Construction.**
  An array literal, a tuple literal, and a record constructor charge the recursive size of the result.
  The charge comes after the elements evaluate and before the construction.
  An element that refers to an existing value thus pays its copy here and nowhere else.
  `T(x)` of a scalar type keeps the rule of slice 1.
- **Zero.**
  `T()` charges its node and the recursive size of the result, before it builds the result.
  The type metadata of section 5.4 gives this size, so no walk measures it.
  Thus `[[UInt[8]; 1048576]; 1048576]()` fails with `S015` before any work.
- **`data_bits`.**
  `data_bits(T)` charges its node and the size of the width that it gives, because it copies the width.
  The type metadata of section 5.4 gives the width, so the size of `T` does not count.
- **Types.**
  A type constructor charges the recursive size of the type that it makes: `[T; N]`, a tuple type, `List[T]`, and a function type.
  A struct specialization has its own rule in section 5.4.
  A type equality charges the sum of the two sizes.
- **Selection.**
  A static index, a field selection, and `len` of an array or a list only refer to a value.
  They charge no size.
- **Strings.**
  `len(s)` and `s[i]` charge the size of `s` before the scan, because a UTF-8 string needs a scan.
  `s[i]` charges it after the checks 1 to 3 of section 5.2 and before the range check.
  `+` charges the sum of the two sizes before it joins the strings.
  `str(n)` charges the copy of `n`, then the square of the size of `n` before the conversion, then the size of the result before the string value exists.
  A string that an operation just made binds without a copy, so a step `s = s + t` charges only its nodes and the sum.
- **`push` depth.**
  `push` reads only the depth of the element.
  The root of the place is in the nesting depth, so only the path to the new element can go above it.
  The check thus counts the steps of the place, plus 1, plus the depth of the element.
  A depth above the nesting depth is `S015` at the call, before the list changes.
- **Receiver calls.**
  A receiver call charges as the call that it binds to.
  Its node charges first.
  Its function name then charges 1, as the callee name of a call does.
  The function name is a name or a path (F80).
  A path charges 1 for its node, as the callee path of a call does.
  Thus a path after the dot adds no charge, and the resolver walks no new structure.
  The receiver and the explicit arguments then evaluate in their order (section 5.6).
  After all arguments run, the copies charge in the binding order of the parameters.
  Thus `x.m(a)` and `m(x, a)` charge the same units when the receiver binds to the first parameter.
- **Waiting results.**
  A node evaluates its operands in order.
  The result of an earlier operand waits while the later operands evaluate.
  The left operand of a binary operator other than `&&` and `||` waits, and so does the first arm of a hardware `if`.
  Each argument of a call, of an instance, of a type family, and of a struct use waits.
  The callee of a call that evaluates its callee waits too (section 5.6).
  Each element of a literal, the base of an index, and the lower bound of a `comptime for` wait too.
  So do the lower bound and the value of each pass of an array comprehension (F90).
  The place of a `mut` actual or of an assignment target does not wait, because `S008` keeps its root unchanged in its window.
- **Held roots.**
  A waiting result **holds** a local when it refers to a static value in that local.
  Such a result is a name of the local, or an index, a selector, a field, or a static `if` that selects a part of it.
  A local is a **held root** while at least one waiting result holds it.
  A call runs in a new frame, so a waiting result of the caller holds no local of the callee.
- **Mutation of a held root.**
  The mutations are an assignment, a `push`, a `pop`, and a `mut` write-back.
  A mutation of a held root charges the recursive size of the root before the change.
  This charge comes after all other checks and charges of the mutation, immediately before the change.
  A mutation charges it once, also when more than one waiting result holds the root.
  A mutation of a root that is not held has no such charge.
  The charge pays for a copy of each waiting result that refers to the root.
  Thus an implementation can keep the value that each waiting result read.
  For example, `let y = xs[xs.pop()];` charges the size of `xs` at the `pop`, because the base `xs` waits while the index evaluates.
- **List part of a hardware aggregate.**
  A `push` or a `pop` can change a static list part of an aggregate root.
  The change then refreshes the stored size and depth of each aggregate node on the path of the place.
  Thus the mutation charges the number of parts of each such node, before the change.
  This charge comes after the charge of the element and immediately before the charge of a held root.
  A static root has no such charge.
  A root of a type with the handle flag is not static (section 5.1), so it has the charge.
  For example, `x.1.push(5);` on an aggregate root `x` of the type `(UInt[8], List[UInt[8]])` charges 2 for the root node.
  Thus a loop that pushes `n` elements into a list part of a tuple of width `w` charges `n * w` for the refresh.
  The refresh of a node reads no other part of the node.
  The element changes the size of the node by its own size.
  A `push` can only make the node deeper, by the depth of the element.
  A `pop` can make the list less deep only when its element is deeper than the element type of the list.
  Only then does the refresh find the depth of each node on the path again from its parts.
  Thus such a `pop` also charges the recursive size of the root, immediately after the part counts.
  For example, a `pop` of the type `[[UInt[8]; 1]; 1]` from a list part of the type `List[Type]` charges the size of its root.
  A `pop` from a list part of the type `List[UInt[8]]` does not.
- **List of handles.**
  `list(T)` of a type `T` with the handle flag gives an empty list node (section 5.1).
  A `push` and a `pop` on a list node charge as on a static list (**Lists**, section 5.4).
  A `push` then refreshes the stored numbers of the list node by the size and the depth of the element, in `O(1)`.
  It reads no other element.
  The nodes above the list node on the path charge their part counts, as above.
  A `pop` follows the rule above.
  Thus a `pop` of an element that is deeper than the element type charges the recursive size of the root.
  An element of `List[(Reg[UInt[8]], Type)]` can be such an element.
  An index and `len` of a list node only refer, with no charge.
- **Shared lists.**
  An implementation can share a list with another binding.
  It then copies the list at the first change.
  The earlier copy of that binding paid for this work.
- **Static equality.**
  Equality of two containers, two strings, or two types reads both operands in full.
  It charges the sum of the two recursive sizes.
  The conversion of a static integer to the finite type of its pair charges nothing more.
  This rule applies to a static pair of a hardware equality too.
  A leaf pair of a hardware equality keeps the rule of slice 1 (section 5.4).
- **Rebind.**
  A place update with a step can give a new root with a hardware leaf, or of a type with the handle flag.
  Then it has the rebind charge, one charge at step 4 of the **Place update order**.
  [ADR 0044](../adr/0044-place-update-binds-only-the-new-part.md) gives the reasons.
  Step 3 already charged the copy of the new part `x`, and each step of the place already charged one unit.
  The stored sizes and leaf counts give the rebind charge with one walk over the path, and with no walk over the leaves.
  Thus both front ends compute one number at one position.
  Section 7.3 gives the core `let` statements of the update.
  Only the hardware leaves of `x` bind, at the next version of the root.
  The type of a place is its declared type, else the type of its part (section 5.6, **`mut` formals**).
  It has two cases:
  - Normal case: the place has a hardware data type, and the root type has no handle flag.
    The charge is the recursive size of `x`, plus the path charge (**Path charge**, below).
  - Each other case: the charge is the recursive size of the new root.
    This size is the old size of the root, minus the size of the replaced part, plus the size of `x`.
    Examples are a place of a list type, of `Type`, or of a handle type.
    A root of a type with the handle flag is another example.
    A place without a type is in this case too.
    A root of a type with the handle flag builds its node again from its parts.
    This charge pays for that copy of the path.
    This includes a list node of handles.
- **Path charge.**
  The path of a place is its root and each container above its part.
  A part count is the number of elements or fields of a node or a type.
  After the update, a node has its old leaves, minus the leaves of the old part, plus the leaves of `x`.
  A reference that expands and then becomes a static value pays only once, by the first term below.
  The stored numbers before the change give each term.
  The path charge adds these terms:
  - Each reference on the path, because it expands: the part count of its type.
    It adds the zero size of each empty part that the expansion makes, by the rule of **Empty parts of a reference**.
  - Each static container on the path that opens, because `x` has a hardware leaf: its part count.
  - Each container node on the path below the root that had a hardware leaf before the update and has none after it: its part count.
    This node becomes a static value.
- **Refresh of the path.**
  A node on the path that keeps its form refreshes its stored size and leaf count by the delta of the part.
  Its depth does not change, because each value of a hardware data type has the depth of its type (section C3).
  Thus the refresh of such a node is in `O(1)`, and the charge of 1 for its step pays for it.
  The Rust front end refreshes each such node by this delta.
  It changes a node in place when no waiting result holds the root.
  The Lean reference can build each node on the path again from its parts, because only the charge is normative.
- **Examples of the rebind charge.**
  The examples of section 7.3 charge these, in update order:
  - Example (a): `3 + 3`, then 3, then 3.
    The value `x == i` has the size 3, and the static root of 3 elements opens at the first update.
    For `N` elements, the first update charges `3 + N`, and each later update charges 3.
  - Example (b): `1 + 6`, then 1, then 7, then 1.
    The first update expands three references with 2 parts each, and they make no empty part.
    The third update charges the size 7 of the array literal, with no path term.
  - Example (c): `3 + 2`, then `1 + 2`.
    The first update opens the static array `t.1`, and the second makes it a static value again.
- **Programs that keep their fuel.**
  ADR 0044 changes the core IR and the fuel only of a program with a rebind charge.
  Thus a program keeps both when no place update of it has a rebind charge.
  Only a new root with a hardware leaf or of a type with the handle flag gives a rebind charge.
  In each other case of the rebind charge, the charge does not change, but the core `let` statements follow section 7.3.
  The units of the lowering can thus change, for example by a `let` that the update does not make.
- **Charge of a shared mark.**
  Each mark charges the recursive size of its operand once, when elaboration makes the mark.
  The mark of an `if` charges at the `if`, after the join and before the walk.
  The mark of an unpack `reinterpret(D, b)` charges at the call, after the pair check, the depth check, and the size limit.
  It charges before the result exists.
  In a value that holds the mark, the mark has the size of a finite value of its type.
  A reference to a core name has this size too, and the operand does not count again.
  The lowering binds the mark to a temporary (section 7.4), so the mark is a core name in the output.
  The size of a mark and its charge depend only on its operand and its type, so they are the same in each front end.
  Without this rule, a value counts the operand once for each use of the mark.
  Then `k` nested round trips `reinterpret(E, reinterpret(UInt[W + P], ...))` charge about `2^k` times the size of the innermost operand.
  But their nodes and their work grow only linearly in `k`.
  With this rule, the charge also grows linearly in `k`.
- **Serialization.**
  A serialization of a container charges 1 for each container node, for the walk that measures it.
  It then charges its length in bytes, as in slice 1.
  A scalar keeps the rule of slice 1, so the costs of slice 1 do not change.
  From slice 3 on, an enum value is one container node, so it charges 1.
  An integer in a type, for example a width or the length `N` of `[T; N]`, gets no charge for its decimal form.
- **Serialization parts.**
  The byte length of the text is the charge.
  An implementation measures this length first, charges it, and then makes the text.
  The earlier charges do not bound the work of the text.
  The text holds the element type of each array value and each list value.
  The recursive size of the value does not count this type.
  The Lean reference can make the text first, because only the charge is normative.
- **Calls through a function value.**
  They charge as a named call: the call node, the copies of the arguments, and the body block.
  The callee charges as an expression, and no function name charges.
- **`diagnostic` rendering.**
  The rendering of a record has no charge, because the charges of **`diagnostic`** (section 5.4) pay for it.
  It never calls the charged normalization.
  The charge does not depend on the display.
- **Aliases.**
  A `type` item and a `type` statement copy nothing.
  The type expression makes the type, and a use of the alias refers to it.
  A use of a done `type` item charges only its node, as a constant does.
- **Big metadata.**
  The four numbers of **Type metadata** (section 5.4) are integers of any size.
  A chain of structs that doubles at each step thus has an exponential width as a value.
  The charge-before-work rule then rejects each operation whose charge is too large, for example `T()`.
- **Struct values.**
  Each operation that reads a struct value in full charges its recursive size, as for each value: a copy, an equality, and a serialization.
- **Lowering.**
  Each emitted core node charges one unit, so an aggregate pays for each of its leaves.
  The lowering of a port charges each leaf before it makes that leaf: 1 for the port node, plus the bytes of the leaf name.
  The lowering makes no list of the leaves before their charges.
  A leaf of a register with a reset value charges 1 for each path of a hole of its register, before its reset node (F92).
- **`mem` statement.**
  The statement charges 1, and its type expression and its depth expression charge as expressions.
  Nothing else charges.
  The statement makes no `[T; N]` type, so the metadata products of `[T; N]` do not charge.
  The width of the word comes from the type metadata, with no walk.
  Section 6.2 gives the order of the checks.
- **Read response.**
  The use of `ReadResponse[T]` charges as a struct use.
  The response then charges the zero size of `ReadResponse[T]`, from the type metadata, before it exists.
  Its `data` part is a reference and its `valid` part refers to a core name (section 7.6), so this is its only charge.
  A binding of the response is not a copy.
- **Second port call.**
  A second call of `read_port` or `write_port` on one memory runs all the steps and charges of the first call.
  Thus its charge is the same as the charge of a first call.
  The one exception is `ReadResponse[T]`: only the first use pays its specialization.
  For `UInt[8]`, the first read charges 32 units, and a second read charges 15.
- **Memory block.**
  The lowering of a memory charges each core node before the node exists, in pre-order: the node first, then its operands.
  Each field of a core name charges its bytes.
  The write data charges each leaf and each `concat` node before it makes the node (section 7.6).

Slice 3 adds these charges.
Each charge is known before its work, by the principle above:

- **Second tag value.**
  The tag check of each variant (section 5.6) has no charge.
  It inserts the tag into the tag map of the enum, with `O(log v)` compares for `v` variants.
  This log factor is a stated exception to the principle above.
- **Enum terms.**
  An enum type is a node without arguments, so its size is 1.
  A static enum value has the size of a record with the parts `tag` and `payload` (section 5.1).
  A hardware enum node has the size of a record node with its two parts.
  An empty payload part adds nothing.
- **Enum metadata.**
  The payload types of each variant give the metadata of the tuple of these types.
  This tuple type is not made, so its size does not charge.
  Its sums charge as the sums of a tuple type (**Type metadata**, section 5.4), after their size-limit check.
  `P` is the largest width of these tuples.
  After the check of `P` (section 5.6), the metadata of the enum charges as the sums of the record of `UInt[W]` and `UInt[P]`.
  When `P` is 0, this record has only the part `UInt[W]`.
- **`reinterpret` of an enum.**
  An enum is a data type, so `reinterpret` of an enum charges by the rule **`reinterpret` of hardware data** (below).
- **Coverage share.**
  Each pattern that is not `_` charges its share of the coverage check: `1 + floor(log2 n) + s`.
  Here `n` is the number of patterns that are not `_`, counted from the syntax over the lists of all arms (ADR 0054).
  A source with no list has one pattern in each arm, so `n` is the number of arms whose pattern is not `_`.
  `s` is the size of the value of the pattern in its pattern charge: the value of a literal, or the tag value of a variant.
  The share comes after the fit check of its pattern and before check 3 (section 5.6).
  The sum of the shares is `n * (1 + floor(log2 n))` plus the sum of the sizes.
  A `_` arm has no share, so a `match` with `n` equal to 0 charges no share.
- **Log factor of the coverage.**
  The share pays for one insert into the ordered map of section 5.6.
  The insert makes at most `1 + floor(log2 n)` compares, and each compare reads at most `s` words.
  Thus the work of the insert is up to a factor `log n` above its share.
  This log factor is a stated exception to the principle above.
- **Select of a list.**
  The select of an arm with a list of `p` patterns is the `or` chain of its `p` compares (ADR 0054).
  Each compare charges the size of its key constant, as the select of an arm with one pattern does.
  From the second compare on, each `or` node charges 3, as a hardware operation with two operands.
  A compare of the chain gets no mark.
  The lowering charges each core node of the chain ([the front-end spec](2026-10-09-frontend.md), section 7.4).
- **Coverage check.**
  After the last arm, the checks of a `_` without values and of an uncovered value have no charge.
  A `_` without values compares the number of keys with `2^W`, by `W` and the bit length of the number.
  The smallest uncovered value comes from one pass over the ordered keys.
  An uncovered tag gets its variant from the tag map of the enum.
  The count `2^W` is a number, not a loop, so no check walks the values of a type.
- **Binders.**
  Each binder runs these steps in order:
  1. The check of the size limit of a value that a type makes, at its zero size (`S015`, below).
  2. The charge of the zero size of the binder type, from the type metadata.
     This holds for a static and for a hardware scrutinee.
  3. When the `payload` leaf is hardware, each `extract` node of the binder charges 2, as a hardware operation with one operand.
- **Depth of a binder.**
  A binder has no depth check of its own.
  The node that made the enum value checked its depth (section C3).
  Its depth counts its enum type and thus each payload type.
  So the depth of the value bounds the depth of each binder value.
- **Payer of a helper.**
  The instantiation of the caller pays each charge of a helper, as for each call (the `cost` rule above).
  This includes an `instance` statement in a helper, and the serialization and the emitted name of a new child.
  The new child pays for its body.
- **Mode and guard of a call.**
  A call sets the mode and the function of the guard in constant time, with no charge (section 9.4).
  No check walks the call chain.
  The name of a function goes into a message only when the error occurs.

Slice 4 adds these charges.
Each charge is known before its work, by the principle above.
The phase of each feature fixes the exact order of its charges in Lean ([the history of the front end](2026-12-23-frontend-history.md), section H14.4):

- **Size of a type term.**
  Each type also carries the recursive size of its term as a fifth metadata number.
  A type constructor computes it from the numbers of its parts with no charge, because the size charge of the constructor reads the same numbers.
  Thus no query of the Rust front end walks a type to measure it.
- **Fifth number in Lean and in Rust.**
  Both front ends give the same fifth number: the Rust table of types and Lean `Ty.size` measure one term.
  The Rust table stores the number with each type, so a read costs `O(1)`.
  Lean does not store it.
  `Ty.size` computes it with a recursive walk of the term.
  The Lean run time thus has no bound, but its charges are the same, as for the bit offsets of a memory (section C3).
  Each read of the fifth number goes into a charge.
  In Rust, the number stops at the largest `u64`, and this value is above each budget.
  Thus such a charge gives the same `S015` in Lean and in Rust.
- **Generated record term.**
  A generated record type is a node with one name and one field type for each field.
  A name has the size of a string.
  Thus the size is 1 plus, for each field, the size of its name and the size of its field type.
  The generated record type with the one field `a` of type `UInt[8]` has the size 5.
  Its field types count, because its identity is structural.
  Its depth is 1 plus the largest depth of a field type, and 1 without fields.
- **`@typeInfo`.**
  The node charges 1, and the argument evaluates.
  The argument is a type, so it charges no copy.
  The use of `TypeInfo` then charges as a struct use.
  Then the call charges 1 for each field and for each variant of the type.
  The type stores these two counts, so this charge reads no part.
  Then the call adds the payload counts of the variants, and it charges 1 for each payload type.
  These charges pay for the walk that measures the result.
  Then the depth of the result gets its check, and the recursive size of the result charges, before the record exists.
  The fifth metadata number of each field type and of each payload type gives its size, and a name has the size of a string.
  The walk never goes into a field type or a payload type.
  Section 6.2 gives the order (**`@typeInfo` order**).
- **Log factor of the names.**
  An insert into the member map makes at most `1 + floor(log2 n)` compares of symbols for `n` names.
  Its name charge paid for one compare.
  This log factor is a stated exception to the principle above, as for the coverage of a `match`.
- **Builtin in a type position.**
  The type node charges 1.
  Then the builtin charges as the same builtin in an expression, with no other charge.
  Thus `let y: @TypeOf(x.f) = ...;` charges 1 more than the expression `@TypeOf(x.f)`, and the steps of the operand charge once.
- **`@ports`.**
  The node and the steps of the operand charge as for `@TypeOf`.
  The walk builds no type, and the handle charges no copy.
  The use of `PortInfo` then charges as a struct use.
  Then the call charges 1 for each port of the child, from the count that the interface stores.
  This charge pays for the walk that measures the result.
  Then the depth of the result gets its check, and the recursive size of the result charges, before the list exists.
  The fifth metadata number of each port type gives its size, and a name and a domain have the size of a string.
  Each name and each domain is ASCII (section 5.6), so its number of characters is its length in bytes, with no scan.
  Section 6.2 gives the order (**`@ports` order**).
- **Sort of the port order.**
  The port layout of section 7.5 sorts the ports of an instantiation once, when the instantiation is done, with no charge.
  `@ports` reads this order, so a call sorts nothing.
  The lowering sorts with the same comparator, also with no charge.
  In Lean, the comparator is `Eval.portBefore`, and `Layout.arrange` uses it.
  In Rust, `layout::arrange` sorts with the same order.
  A sort of `P` ports makes `O(P log P)` compares.
  A compare of two different symbols reads the text of two names.
  A compare of one symbol reads two keys below 2^32, in `O(1)` (section 7.5).
  The text of a binder is source text, and the public name of an `as` key paid its size charge (**Public names**, below).
  This log factor is a stated exception to the principle above.
  A charge for the sort changes the fuel of each design with ports, and thus each fuel pin of slices 1 to 4.
- **Keys of a port.**
  A family key and an `as` key evaluate as expressions, and each node of a key charges as an expression node.
  A family key charges nothing else.
  It is below 2^32 (section 5.6), so it has the size 1, and each check reads it once with no copy.
- **Entries.**
  The declaration of a family entry charges 1 for its statement, and its type charges as the type of a scalar port.
  A selection `req[k]` charges 1 for the index node and 1 for the name node.
  A selection `u.req[k]` charges 1 for the index node and 1 for the field node, and its base evaluates once.
  A selection refers to the port, so it charges no size, as a static index does.
  An index step of a `:=` target keeps its charge of 1 (section 5.2).
- **Log factor of the entries.**
  The check of a second key and the look-up of a key have no charge.
  Each is one operation on an ordered map of the entries, with `O(log n)` compares for `n` entries.
  This log factor is a stated exception to the principle above, as for the names of `@Struct`.
- **Names of the entries.**
  The lowering charges the field `<k>f` of a core name as a made field that holds an integer (above).
  Its charge is the square of the size of `k`, at least 1.
  A check stores the binder, the key, and the positions of an error.
  It makes the text only once, for the error that the run reports.
- **Public names.**
  An `as` key charges its expression nodes (above).
  Then the public name charges its size as a string: 1 plus its number of characters, as for each string (above).
  This charge comes before the scan of the name rule and before the look-up of the name in the table of symbols.
  The look-up and the insert of a new name make `O(log n)` compares for `n` names, and the size charge pays for each compare.
  This log factor is a stated exception, as for the names of `@Struct`.
- **Checks of a public name.**
  The check of the index of a `PortKey` reads its bit length, with no charge.
  The check of a second public name and the reservation of the core name have no charge.
  Each is one operation on an ordered map, with the log factor of the entries.
  A keyed port copies no name: a new name goes into the table of symbols once, and its size charge pays for this copy.
  A check stores symbols, keys, and positions, and the text of an error renders once.
  The lowering charges the bytes of the name as a user field (section C3).

Slice 5 adds these charges.
They follow the principle above, and they add no new kind of charge ([ADR 0035](../adr/0035-grammar-of-emitted-module-names.md)):

- **Package token.**
  The serialization of a type, a value, or an `InstantiationId` of a dependency holds the full `PackageId` (section 7.1).
  A serialization charges its length in bytes, so the token charges its bytes by this rule.
  The root keeps the token `root`, so the costs of slices 1 to 4 stay.
- **Package prefix.**
  The emitted name of an instantiation charges its length in bytes.
  The prefix of a dependency charges its bytes by this rule.
  The digest of the prefix comes from the serialization of the `PackageId`, which the token paid for.
  The front ends compute it once for each package, so no walk repeats it.
  The lowering charges the version field `<M>_<m>_<p>r` of a core name by its length in bytes, as a user field.
  The square rule of an integer field does not apply to it, because pass 0 bounds its three integers below `2^64`.
- **Passes 0 to 4.**
  Pass 0 charges no fuel, as passes 1 to 4 do not.
  Section C3 gives its bound.
- **Paths.**
  A path `a::x` charges 1 for its node, as a variant path does.
  The look-up of each part has no charge.
  It is one operation on an ordered map, with `O(log n)` compares.
- **Extern modules.**
  The lowering of an extern charges 1 and the bytes of the name for each port, as a port does.
  It charges 1 for each input of each `deps` entry.
  The read of these entries by the tag check of a parent has its own charge (section 7.5).
  The check of the names of the `deps` entries inserts into an ordered set, so it costs `O(a log p)` for `a` names and `p` ports.
  This log factor is a stated exception, as for the names of `@Struct`.
- **Port dependencies of the tag check.**
  The tag check computes the port dependencies of a child without a domain (section 7.5).
  The work of the search from one output is the size of its cone.
  The result can hold a pair for each output and each input.
  Thus the charge pays each cone and each read of the result, not only the core nodes of the child.
  Two shapes need this: `N` outputs that read one chain of `N` values, and `N` outputs that each read the sum of `N` inputs.
  With the charge of section 7.5, the work for each unit stays below a constant.
  The sort of the inputs of each output adds a log factor.
- **Name map.**
  The text of the name map comes after the elaboration, from the serializations that the fuel paid for.
  The sort by name has no charge, as the sort of the port order.
  The output is thus in `O(F log F)`.

ADR 0042 adds these charges ([the front-end spec](2026-10-09-frontend.md), section 5.6).
A **pack** converts a value of a data type `D` to its bits type `UInt[n]`, with `n = data_bits(D)`.
An **unpack** converts a value of `UInt[n]` to `D`.

- **`reinterpret` of hardware data.**
  Section 5.6 gives the one order of the checks and the charges of `reinterpret`, in steps 1 to 9.
  These are the sizes of its charges:

  - Step 2: each argument charges its recursive size as a copy, as for each builtin (section 5.4).
  - Step 5: the pair check has no charge, because it reads only the type metadata.
  - Step 8, a static pack: the size of its result, a finite value of `UInt[n]`.
  - Step 8, a static unpack: the zero size of `D`, from the type metadata.
    The charge comes before the conversion reads the bits.
  - Step 8, a hardware unpack with two or more leaves: the mark of `b` charges the size of `b` once (**Charge of a shared mark**, slice 2).
    A core name or a constant gets no mark, as the condition of a hardware `if` does.
    The result of a pack or an unpack with one leaf of such an operand is that operand, so it gets no mark.
  - Step 8, a hardware unpack to a type that is not an enum: then the zero size of `D`, for the parts of its result.
    This charge holds for each such type, also for `Bool` and for a type with one leaf.
    An enum result has at most two leaves and no other part, so its unpack keeps the charges of slice 3.
  - A hardware pack has no charge at elaboration.
    Its walk visits the leaves of `x`, and the copy of `x` paid for them.
  - The lowering charges 1 for each core node (front-end spec, section 7.4).
    These are each `extract` node of an unpack, each `concat` node of a pack, and the nodes of each leaf.
    A reserved range of a layout record is one `const` node of the pack, so it charges 1 (ADR 0057).
    A pack or an unpack with one leaf makes no core node, so the lowering charges nothing for it.
    Its result has the size of its operand, because the retype adds no size.

  A conversion between `UInt` and `SInt` keeps the charges of slice 1.
  A static conversion charges the operand size plus the result size.
  A hardware conversion is a hardware operation with one operand, and it lowers to no core node.

- **Fuel of the enum forms.**
  These rules do not change the fuel of a program that converts only an enum, a `UInt`, or an `SInt`.
  For an enum, each charge above is the charge of slice 3, and the zero size of step 8 does not apply.
  The size limit of step 7 cannot fail for an enum, because its zero size is at most 2049.

`Source.Eval` and `Source.Flatten` give the exact charges of these rules, as for each rule of this section.
`Proof/Fuel` covers them for `eval_cost`.

ADR 0050 adds these charges ([the front-end spec](2026-10-09-frontend.md), sections 5.1, 5.4, and 5.6):

- **Select of integers.**
  The `if` or the `match` of a select of integers charges at its evaluation, as a hardware `if` or `match` with static arms does.
  Each compare of two static integer arms charges as a static equality.
  The select then waits for its type with no charge.
  At its typed use at `UInt[W]` or `SInt[W]`, each arm charges its conversion in arm order, as a static integer at that type does.
  Then an `if` charges 1 plus 3 for its `mux` node, as each hardware `if` on scalars does.
  A `match` with `m` arms charges `1 + 2m` for its `onehot` node.
  The arms of a nested select charge before the node of their own select.
- **Width calls.**
  A call of `u` or `s` charges as a call of a builtin: its node, its function name, its arguments, and their copies.
  Then the conversion charges the size of the receiver plus the size of the result, as `T(x)` of a scalar type does.
  The charge comes before the fit check.
  The conversion is an operation that gives a finite value, so the size limit below has no check for it.

ADR 0043 adds this charge ([the front-end spec](2026-10-09-frontend.md), section 5.6):

- **Walk of a short call.**
  A call in the short form charges in this order, by the steps of the **Order of a call**:

  1. Step 1: the node of the call and its callee name, 1 each.
  2. Step 2: the selection of the form has no charge.
  3. Step 3: each argument, as it evaluates, and each step of a `mut` actual (section 5.2).
  4. Step 5: the walk charges 1 for each deducible position that it visits, before the visit.
     It reads only the parts and the type metadata, so it has no other charge.
  5. Step 7: each parameter in order charges its type, then the copy and the typed use of its argument.
     An inferred parameter charges the copy of its value there, as a written static argument does.
     Then the body block, the result, and the write-backs charge.

  A call in the full form has no walk, so it charges exactly the units of a call without an inferable parameter.
  Take the call `b::select(table, index)` and the signature `select(comptime T, comptime W, items: [T; 1 << W], index: UInt[W])`.
  The walk visits `[T; 1 << W]`, `T`, and `1 << W` of `items`, then `UInt[W]` and `W` of `index`, so it charges 5.

ADR 0049 adds these charges ([the front-end spec](2026-10-09-frontend.md), sections 5.1, 5.2, and 7.4):

- **Bit range and bit index.**
  The node of a bit range `x[hi:lo]` or of a bit index `x[i]` of a `UInt` charges 1.
  Then its base and its bounds charge as expressions in source order.
  The other charges come after check 4 of section 5.2.
  On a hardware `UInt`, the `extract` node charges 2, as a hardware operation with one operand.
  This is the charge of each `extract` node of a binder (slice 3, **Binders**).
  On a static `UInt`, either form makes a new value, so it charges the size of its result.
  Thus neither form only refers to a value, as an index of a container does.
  The lowering charges 1 for the one `extract` node, as for each core node.
- **Concatenation.**
  The node of `a ## b` charges 1.
  Then `a` and `b` charge as expressions in source order.
  The width check of section 5.2 comes before the other charges.
  Two static operands make a new value, so the node charges the size of its result, a finite value of `A + B` bits.
  With a hardware operand, the `concat` node charges 3, as a hardware operation with two operands.
  A static operand there becomes a constant node with no charge of its own.
  The lowering charges 1 for the `concat` node and 1 for each constant, as for each core node.

ADR 0052 adds these charges ([the front-end spec](2026-10-09-frontend.md), sections 5.2 and 5.6):

- **Record literal.**
  A record literal charges as the positional constructor with the same values in the written order.
  Its node charges 1, and its head charges as the callee of a constructor.
  The entry values and the base charge as expressions, in this order.
  Then the copies of the entry values and of the base charge, as the arguments of a constructor do.
  The construction charges the recursive size of the result, after the checks of the entries (**Construction**, above).
  The name of a field costs nothing, because the struct type maps it to the index of its field.
  The base charges its copy one time, at the step of the copies.
  Each field without an entry is then the field of the base, as the selection `b.f` gives it.
  A selection only refers to a value, so such a field has no charge of its own.
  A field without a hardware leaf of a reference is different: it charges its zero size (section 5.1).
  Thus the twin `P(x, b.b, b.c)` of `P { a: x, ..b }` has another charge.
  The twin evaluates three more nodes: a second name `b` and a field node for `b.b` and for `b.c`.
  It also copies the two fields, where the literal copies the base `b` one time.
  For an input `b` of a struct of three `UInt[8]` fields, `cost` gives 128 for the literal and 129 for the twin.
  The budget files `cost_record_base.si` and `cost_record_base_twin.si` pin the two totals.
- **Part binding.**
  A whole binding charges as before, so the fuel of each program without a part binding does not change.
  Each step of a part binding charges as a step of a target does (front-end spec, section 5.2).
  The binding then charges the leaf count of its part, for the marks of its leaves.
  This charge comes after the value of the `:=` and before the overlap check.
  The type metadata gives the leaf count, so no walk measures it.
  The cover check at the end of the body has no charge.
  It compares the count of the marked leaves of a resource with its leaf count.
  Only the text of a free part walks the type, and the printing of an error message is outside the work bound (section C3).

A static value has a **size limit** (issue #255).
The fuel is a 64-bit number, so a large fuel can pay for a value that no machine can hold.
The limit stops such a value before its charge.
The **bit length** of an integer `n` is the number of bits of its magnitude `|n|`.
The bit length of 0 is 0.
These are the limits:

- A static `Int` or `Nat` has a bit length of at most 2^32.
- A string has at most 2^32 bytes in UTF-8.
  This includes a string literal.
- A list has at most 2^32 elements.
- The width, the leaf count, and the zero size of the type metadata each have a bit length of at most 2^32.
  Thus `data_bits(T)` always gives a static `Int` in the limit.
- A value that a type makes has a zero size of at most 2^32.
  There are five such values.
  The first is the zero `T()`.
  The second is an empty part of a reference that becomes a static value (**Empty parts of a reference**, section 5.4).
  The third is the parts that a reference on the path of a place update makes when it expands.
  The fourth is a binder of a `match` (**Binders**, above).
  The fifth is the result of an unpack of `reinterpret` (**`reinterpret` of hardware data**, above).
  The zero size of a type is the recursive size of such a value.
  Thus the limit also bounds the length of each array in it.
- A `diagnostic` record renders each reference part from its type.
  Thus the recorded value has a recursive size of at most 2^32.

A finite width is 1 to 65536 (`S012`), so a finite value has no check of its own.
Each check reads only numbers that a front end knows in constant time: bit lengths, byte lengths, and list lengths.
It comes before the charge of the operation that makes the value, after the type checks of the operation.
A value above its limit is `S015` at the node of that charge.
For an integer operation, the check uses a bound `B` on the bit length of the result, from the bit lengths `a` and `b` of the operands.
A bound above 2^32 is `S015`, also when the result is shorter:

- `x + y`, `x - y`, `x & y`, `x | y`, and `x ^ y` on static integers: `B = max(a, b) + 1`.
- `x * y`: `B = a + b`.
- `x << k`: `B = a + k`, and `B = 0` when `x` is 0.
  This bound is the bit length of the result.
  A count `k` above 2^32 with `x` not 0 fails before the addition.
- `~x`: `B = a + 1`.
- `-x`, `x / y`, `x % y`, and `x >> k` make no result longer than an operand.
  They have no check.
- `[T; N]`: each product of the metadata gets the bound of `*`: the bit length of `N` plus the bit length of the number of `T`.
  The zero size `1 + N * z` gets 1 more.
  The check comes after the depth check and before the charges of `[T; N]`.
- A tuple type and a struct specialization: each sum of the metadata gets a bound from the parts before the sum runs.
  The bound is the largest bit length of that number in a part, plus the bit length of the number of parts.
  The zero size `1 + z_1 + ... + z_n` gets 1 more.
  The check comes first, before the depth check and the charges of the new type.
- `s + t` on strings: the sum of the two byte lengths.
- A string literal: its byte length, before the charge of its value.
- `T()`: the zero size of the type, after the depth check and before the charge of the zero size.
- An empty part of a reference: the zero size of its type, before the charge of the zero size.
- A binder of a `match`: the zero size of its type, before the charge of the zero size.
- An unpack of `reinterpret`: the zero size of its result type, after the depth check and before each charge of the unpack.
- A place update with a step: the zero size of the type of the first reference on the path, when one exists.
  The check comes before step 4 of the **Place update order**, so it comes before each charge of the expansion.
- `diagnostic`: the recursive size of the value, after the checks of section 6.2 and before the measure charge.
  A reference part has the zero size of its type.
- `push`: the length of the list plus 1.
  The check comes after the depth check of step 5 of the **`push` and `pop` order** (section 5.4) and before the charge of the element.

The other operations need no check.
A number literal is below 2^65536 (`S001`).
`str(n)` of an integer in the limit has fewer than 2^31 characters.
`s[i]` gives one scalar.
Some operations give a finite value or a value that is not longer than an existing value.
These are a conversion, `len`, an index, a selection, `data_bits`, and the loop value of a `comptime for`.
From ADR 0049 on, a bit range and a bit index of a `UInt` are such operations too, and so is a concatenation `##`.
A concatenation gives a finite value of at most 65536 bits (`S012`).
A literal of an array, a tuple, or a record has one element for each element in the source.
An array type has no limit of its own.
A type `[T; N]` with a large `N` stays valid, and a reference of that type stays valid while it does not expand.
Each array value with more elements than the source gives is a value that a type makes, so the zero limit bounds it.
The limits are far above a value that a design uses, so they are not a limit of the language in practice.

This section and section 5.4 give the principles of the cost model.
`Source.Eval`, `Source.Elab`, and `Source.Flatten` are its normative definition: the exact charge of each operation, the order of the charges, and the position of each `S015`.
The Rust elaborator matches them through `cost` and the corpus, not through this prose.
The charge of an operation is known from the sizes of its operands, before the operation runs.
When the fuel cannot pay a charge, elaboration fails with `S015` at the node of that charge.
The operation then does not run.

When the nesting depth goes above its limit, elaboration fails with `S015` at the call, the `instance` statement, or the constant use that goes above it.
From slice 2 on, it can also fail at the use of a struct specialization that goes above it.
The typed use of the module arguments nests one level at each `instance` statement and at the top selection.
This holds also for a done `InstantiationId` and for a module without parameters.
A new instantiation nests one level after the typed use ends, so the two levels do not add.
The nesting depth bounds the native stack of the Rust elaborator.
Totality does not need it.

The Lean evaluator `Eval` is total by the fuel alone.
Each step charges at least one cost unit, and the fuel never grows.
Proofs can thus use `Eval` directly.

## C3. Resource bounds

This section lists the paths by which a source could use resources.
For each path, it states the bound.
`F` is the fuel.

- **Evaluation work and memory.**
  Each operation charges the recursive size of each value that it makes, copies, or reads in full.
  An implementation without sharing thus allocates memory in `O(F)`.
  Sharing only lowers the memory.
  The work is in `O((F + s) log (F + s))`, where `s` is the size of the source.
  The reason is that the elaborators look up names and nodes in ordered maps, and a lookup costs the logarithm of the map size.
  This work bound is a claim about the Rust front end.
  The Lean reference defines the meaning and the fuel, but it compares types by structure, so its run time can be higher.
  Issue #196 tracks a type table for Lean.
  The theorem `eval_cost` is about the result for each fuel, not about the run time.
  The `eval` command pays for the printing of its result (section 8).
  The printing of an error message is outside this bound.
  An error message prints at most 256 bits of an integer, 64 characters of a string, and 1024 bytes of the text of a type.
  From slice 4 on, a public port name has the limit of a string too (section 6.2).
  A key of `@field` and the name in "Not a builtin" have it too.
  A type shares its parts, so its text can be exponentially longer than its size.
  Thus two different types can still print the same text after the cut.
- **Nested aggregates.**
  A value that holds another value twice has at least twice its recursive size.
  A chain of such values thus doubles its charge at each step.
  The nested doubling of section 11.3 shows it: `let a_k = [a_(k-1), a_(k-1)];` charges `2^(k + 2) - 1` for its value.
  The join of its two element types visits `k` pairs of arrays and charges `k` more.
  A mark of a shared operand is different (section C2).
  It pays for its operand once, and a value that holds it counts only the size of a finite value of its type.
  Thus nested round trips through `reinterpret` charge linearly in their number.
- **Nested values and types (slice 2).**
  A value and a type have a nesting depth.
  It is 1 for a part that is not a container.
  For a container, it is 1 plus the largest depth of an element.
  The depth of an array value and of a list value also counts its element type.
  It is 1 plus the largest depth of its element type and its elements.
  Thus the depth bounds each walk over an array or a list, also over an empty one.
  The depth of a record also counts its struct type in the same way.
  The depth of an enum value counts its enum type in the same way, and its `tag` and `payload` have the depth 1.
  A type as a value has the depth of the type.
  The parts of a type are those of its term in section C2.
  The parts of a struct type are its field types and its static arguments.
  Thus the depth of a struct type is 1 plus the largest depth of a field type or an argument.
  The type metadata stores it, so no walk computes it again.
  The serialization, the equality, and the destruction of a type term thus stay within the depth budget.
  `()`, `Unit`, and a scalar type have the depth 1.
  A struct specialization whose depth goes above the budget fails with `S015` at the use that completes it, which is its first use.
  The depth of a new value or type is known before it exists.
  A depth above the nesting depth budget fails with `S015` at the node that makes the value or the type.
  Without this bound, a loop such as `t = [t; 1];` makes a type of any depth.
  Each recursive walk over it can then overflow the native stack: the size, the serialization, the equality, and the destruction.
- **Depth of a hardware value (slice 2).**
  Each value of a hardware data type `T` has the depth of `T()`, so its type alone gives its depth.
  Each of these nodes checks the depth of its value before the value exists and before its charge.
  The nodes are `T()`, a constructor, a container literal, a typed use that converts, a variant constructor, an unpack of `reinterpret`, and the response of `read_port`.
  From ADR 0052 on, a record literal is such a node too.
  A read of a port, a register, a wire, or a child output makes a reference to its name.
  The read checks the depth of the reference before the charge of an empty part.
  A read of an input port reports `S015` at its name.
  An implicit read of a register, a wire, or an own output reports it at its use in a `data` context (section 9.2).
  A read of a child output reports it at its field selection.
  A declaration that no read uses makes no value, so it makes no check.
  The binder of a `match` arm makes a value from the payload bits.
  It checks its depth at the binder, before the size limit of its type.
  The other nodes make no check, because their result is never deeper than an operand that a node checked.
  A selection of a part of a value has a smaller depth.
  A binding keeps the value and its depth.
  A hardware `if` and a hardware `match` give a value of the joined type of their arms.
  Thus a hardware `if` of two port reads fails at the first read.
- **Destruction (slice 2).**
  The work to destroy a value is at most the work that made it, because each node paid when it was made or copied.
  The depth of the value bounds the recursion of a destruction.
  An arena, as the Rust `elab` uses for hardware values, needs no recursion.
- **Walks over a hardware aggregate (slice 2).**
  Equality, `if`, a typed use, a binding, and the lowering walk an aggregate.
  Each walk visits a pair or a leaf only after its charge.
  The depth of the value bounds the recursion of a Lean walk, which recurses on the structure of the value.
  A Rust walk uses an explicit stack, so it does not recurse on the depth of the value.
  A reference part does not expand, so its typed use and its selection have no walk over its leaves.
  The chain of `and` nodes of `==` is as long as the number of hardware pairs.
  The lowering builds the left spine of a chain of binary nodes in a loop.
  Thus this chain does not grow the native stack.
- **Static integer arithmetic.**
  A product grows the size additively, and its work is in the charge.
  A shift charges its result, so `1 << k` with a large `k` fails before it runs.
  The size limit of section C2 bounds each static integer, string, and list, also for a fuel near 2^64.
  Thus `1 << k` with `k` of 2^32 or more is `S015` before its charge, and no front end makes a value above the limit.
- **Collections and strings.**
  A copy, a join of two strings, a comparison, and a serialization charge the recursive sizes.
  A `push` and a `pop` charge the recursive size of the element.
  `len` and an index of a string charge the size of the string, and `str(n)` charges as section C2 gives.
- **Types.**
  A struct specialization pays for its size and its field types once (section 5.6).
  The first use of a layout record also pays for its word type and its bounds, and its checks charge nothing (ADR 0057).
  Each use pays for the sizes of its arguments, so the lookup in the table is linear in the charge.
  A generated record type (slice 4) has the recursive size of its normalized term, so nested `@Struct` calls pay like nested aggregates.
  The look-up of its field list in the table of generated record types costs `O(F + log n)` for `F` fields and `n` entries.
  The size charge of the new type pays for it.
- **Memory (slice 2).**
  The lowering of a memory emits a fixed number of core nodes, plus one node for each leaf of its word type.
  The fit rule bounds the depth and the word width (section 7.6).
  The `data` part of a response is a reference to the word, so a selection of a part of it is one step.
  The Rust front end stores the bit offsets of the parts of each tuple type and each struct type in its type table.
  Thus each step costs `O(1)`.
  The Lean reference adds the widths of the earlier parts from the type metadata.
  Its run time has no bound, but its charges are the same.
  The write data builds in a loop after its charges.
  A Lean walk over a word type recurses on its structure, and the depth bounds it.
  A Rust walk uses an explicit stack.
- **Instantiations.**
  A new `InstantiationId` elaborates once and charges its body.
  A repeat charges only its `instance` statement, its arguments, their parameter types and typed uses, and the serialization.
  The typed use of a container argument checks the types and the signs of its elements before its charge.
  The size that the argument paid when it was made bounds this walk, and a charge or an error comes next.
  A tree of distinct instantiations thus costs at least one unit for each node.
  A shared hierarchy costs one elaboration for each distinct `InstantiationId`.
- **Output size.**
  Each emitted core node charges one unit, and each user field of a core name charges its length in bytes.
  A made field that holds an integer has at most 20 bytes for each unit of its charge.
  Each `$` separator belongs to a paid field.
  The output thus has at most `F` nodes and `O(F)` bytes of names.
  The temporaries of section 7.4 keep it also linear in the source.
- **Stack.**
  The nesting depth bounds it.
  From slice 2 on, it bounds the depth of each value and each type too.
- **Pass 0 (slice 5).**
  Pass 0 is linear in the bytes of the map and of the files.
  It makes one parse of the map, one SHA-256 of each file, and one walk of the alias graph (section 6.2).
  The walk is iterative with its own stack, so a long chain of packages uses no call stack.
  It visits each package and each alias once.
  Each check of an alias or an index is one operation on an ordered map.
  The map has no size limit of its own: its bytes bound the walk.
- **Front-end passes before elaboration.**
  The lexer and the parser are linear in the source.
  The resolver and the generic pre-check are linear up to a factor `log n` for name lookups in ordered maps, which keep the result deterministic.
  `S008` is the exception.
  A simple check of `S008` is quadratic in the size of one call.
  A counter for each root makes it linear.
- **After elaboration.**
  `canonicalize` sorts, in `O(n log n)` for `n` core statements.
  The Lean core checker is near-linear since issue #23 closed.
  The Rust parse and check of the core IR are linear in the statement count, except the inference of the port dependencies.
  That inference costs `O(N + E * min(I, O) + sum of d log d)`.
  Here `N` is the number of nodes and `E` the number of edges of the combinational graph.
  `I` is the number of inputs, `O` the number of outputs, and `d` the size of one result.
  The graph build and the table setup are linear.
  The work can grow faster than the output: `N` outputs that share a chain of `N` nodes to one input need `N^2` steps for `N` dependencies.
  The Lean walk of each output has the same order.

The oracle of the cost model is the command `cost` (section 8).
Both implementations print the same total and the same units for each instantiation.
