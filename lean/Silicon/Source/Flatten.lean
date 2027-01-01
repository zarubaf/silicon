-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Check
import Silicon.Source.Layout
import Silicon.Source.Tags

/-!
The lowering of section 7 of the front-end spec. `flatten` maps the hardware descriptions of
`Source.Elab` to a `Core.Design`. `checkDesign` then runs `Core.check` on it, as pass 6.

Each instantiation gives one core module with its emitted name. Each name of a description is
its structural path, encoded by `Source.Names`. The expressions follow the table of section 7.4,
and the statements, the ports, and the domain follow section 7.5.

The lowering charges the fuel that elaboration leaves (section 5.4). A core node is one form of
the text: the design, a module, a port, a statement, a reset, a connection, or an expression
node. Each core node charges 1 unit. Each field of a core name charges its length in bytes, at
each place where it occurs. A charge comes before the node or the name that it pays. Above the
fuel, the result is `S015` at the source position of the node.

These rules settle the open points of the spec:

- A made field that holds an integer charges the square of the size of the integer, at least 1.
  A call site, a version, and a temporary are such fields. Their bytes are at most 20 times
  this charge.
- The fields of an emitted module name charge as those of each other core name.
- The height of a hardware value counts its nodes: a leaf has the height 1. A reference to a
  named binding is a leaf. The value of a statement never binds for its height.
- Each core node takes the position of the source node that made it. A statement of a `:=`
  binding takes the position of the binding. A temporary takes the position of its operand. A
  port takes its declaration, and a domain port takes the module.
- An operand that a rule uses twice is bound to a temporary unless it lowers to a name, a child
  output, or a constant. Such a leaf is copied, and the copy charges as a new node.
- The temporaries of one node bind after its operands lower, in operand order. Inner nodes thus
  bind first. Each binding with `:=` is its own statement, also a connection of a child input.
- A shared operand (`Op.share`) binds to a temporary at its first lowering in the module. That
  statement gives it its next number, after the temporaries of the operand itself. Each later
  use, also in another statement, refers to it, as a use of a temporary does.
- The lowering runs the instantiations in the order they finish. In one module, it lowers the
  module, the domain ports, and the ports in declaration order. Then it lowers the registers,
  the memories, the named bindings, the `:=` bindings, and the instances. A connection lowers
  with its `:=` binding.
- Each memory lowers as one block in the order of section 7.6, at the position of its `mem`
  statement. A leaf of its word (`Op.word`) is an `extract` of `m$0rdata` with the height 2.
  A rule that uses it twice binds it to a temporary. The write data is a `concat` chain
  that a loop over the leaves builds, so the recursion does not follow the leaf count.
- A port, a register, and a `:=` binding lower one leaf at a time, in packing order
  (`Layout.foldLeaves`). Each leaf charges its node and its name before it exists, so no list
  of leaves comes before its charges. An empty one lowers to nothing. A leaf statement of a `:=`
  binding has the leaf name as its target, so its temporaries count from 0.
- A static leaf of a bound value lowers to a constant. A leaf of a reference refers to its core
  name, or to its child output, at the position of the statement.
- The left spine of a chain of binary nodes lowers in a loop, in the order of the recursion. The
  chain of `==` on an aggregate is as long as its leaf count. The recursion only enters the
  operands of the chain, so its depth does not grow with the chain.
- A hardware `match` lowers to the AND-OR form of section 7.4 (`lowerMatch`). A `onehot` node
  lowers its selects, then its values, then charges and builds its `replicate`, `and`, and `or`
  nodes. Its `or` chain and the `or` chain of `rest` build in a loop and bind at the height 64.
- The charges of a module belong to the units of its instantiation. The design node and the name
  of the top belong to no instantiation.
- A core `E008` becomes `S020` at its position. `Core.check` reports the cycle node with the
  lowest position over all modules. `cpos` keeps the file index, so the order compares files
  first. Thus an `S020` in a module of a package names the file of that package. Each other core
  error is a defect of this elaborator.
-/
namespace Silicon.Source.Flatten

open Names Eval Elab

/-! The failure of a lowering: a source error, or a defect of the reference elaborator. -/
inductive Failure where
  | source (e : Error)
  | defect (msg : String)

/-!
The fuel, the temporaries of the current module, and the number of the next temporary of the
current statement. `shares` holds the temporary of each shared operand (`Op.share`) of the
current module that a statement already bound. `mems` holds the request values of each memory of
the current module, for the tag check (`Source.Tags`).
-/
structure St where
  fuel : Nat
  temps : Array Core.Stmt := #[]
  count : Nat := 0
  shares : Std.HashMap Nat Path := {}
  mems : Array Tags.Memory := #[]

abbrev FM := StateT St (Except Failure)

def charge (pos : Pos) (units : Nat) : FM Unit := do
  let s ← get
  if units ≤ s.fuel then set { s with fuel := s.fuel - units }
  else throw (.source ⟨.S015, pos, s!"the fuel cannot pay {intText units} unit(s) of the " ++
    s!"lowering; {intText s.fuel} remain; raise --fuel"⟩)

def defect (msg : String) : FM α := throw (.defect msg)

def cpos (p : Pos) : Core.Pos := ⟨p.file, p.line, p.col, []⟩

/-!
The charge of a field: its length in bytes, at least 1. A made field that holds an integer
charges the square of the size of the integer instead, at least 1, before its decimal form. The
version field of a package prefix charges its length in bytes, because its integers are below
`2^64` (section 5.4).
-/
def fieldUnits : Field → Nat
  | .user x => max 1 x.utf8ByteSize
  | .int v => (Value.int v).measureCharge
  | .call k | .version k | .temp k | .elem k | .family k => (Value.int k).measureCharge
  | .bool _ => 2
  | .digest h => 2 + h.utf8ByteSize
  | .role r => r.text.utf8ByteSize
  | f@(.release ..) => f.encode.utf8ByteSize

/-! The charge of a name: the charge of each field of `encode p`, with the field `0k`. -/
def nameUnits (p : Name) : Nat :=
  let head := fieldUnits (.user p.head)
  if keyword p then head + 2 else p.rest.foldl (fun n f => n + fieldUnits f) head

/-! The charge of the name of a path, from its fields in any order. -/
def pathUnits (p : Path) : Nat :=
  if p.inner.isEmpty then nameUnits ⟨p.outer, []⟩
  else p.inner.foldl (fun n f => n + fieldUnits f) (fieldUnits (.user p.outer))

/-! The core name of a path. It charges the fields first. -/
def pathText (pos : Pos) (p : Path) : FM String := do
  charge pos (pathUnits p)
  return encode p.name

def nameText (pos : Pos) (p : Name) : FM String := do
  charge pos (nameUnits p)
  return encode p

/-! The width of a hardware type. -/
def width : Ty → Nat
  | .uint w | .sint w => w
  | _ => 1

/-!
The constant of a static value at a hardware use: its value modulo `2^w`. Elaboration gives
only a Boolean or a finite value there, so another value is a defect.
-/
def constOf (p : Core.Pos) : Value → FM Core.Expr
  | .bool b => pure (.const p 1 (if b then 1 else 0))
  | .uint w x | .sint w x => pure (.const p w x.toNat)
  | v => defect s!"a hardware constant of {v.text}"

/-!
A lowered expression and its effective height. A leaf and a reference to a temporary have the
height 1 and the charge of a copy of them.
-/
structure Low where
  expr : Core.Expr
  copy : Option Nat
  height : Nat

/-! Binds `e` of width `w` to the next temporary `<target>$<k>t` at `opPos`. -/
def bindTemp (pos : Pos) (target : Path) (w : Nat) (opPos : Pos) (e : Core.Expr) : FM Path := do
  let path := target.push (.temp (← get).count)
  modify fun s => { s with count := s.count + 1 }
  charge pos 1
  let name ← pathText pos path
  modify fun s => { s with temps := s.temps.push (.let_ (cpos opPos) name w e) }
  return path

/-! A reference to the temporary `path`. -/
def tempRef (pos : Pos) (path : Path) : FM Core.Expr := do
  charge pos 1
  return .ref (cpos pos) (← pathText pos path)

/-!
The operand `lo` of width `w` for a rule that uses it twice, and its effective height. A leaf is
copied. Another operand is bound to a temporary at the position `opPos`, both uses refer to it,
and its effective height is 1.
-/
def twice (pos : Pos) (target : Path) (w : Nat) (opPos : Pos) (lo : Low) :
    FM (Core.Expr × Core.Expr × Nat) := do
  match lo.copy with
  | some u =>
    charge pos u
    return (lo.expr, lo.expr, lo.height)
  | none =>
    let path ← bindTemp pos target w opPos lo.expr
    return (← tempRef pos path, ← tempRef pos path, 1)

/-!
A node whose effective height reaches 64 binds to a temporary, unless it is the value of the
statement. Its operands have effective heights below 64. Each inline expression is thus at most
64 nodes high, and a core expression nests at most 256 levels.
-/
def deep (pos : Pos) (target : Path) (w : Nat) (root : Bool) (lo : Low) : FM Low := do
  if root || lo.height < 64 then return lo
  let path ← bindTemp pos target w pos lo.expr
  return ⟨← tempRef pos path, some (1 + pathUnits path), 1⟩

/-! The core operation of a binary node that is not a shift, or its predicate. -/
def binOp (op : BinOp) (signed : Bool) : Option (Core.BinOp ⊕ Core.Pred) :=
  match op with
  | .addw => some (.inl .add) | .subw => some (.inl .sub) | .mulw => some (.inl .mul)
  | .and | .land => some (.inl .and) | .or | .lor => some (.inl .or)
  | .xor => some (.inl .xor) | .concat => some (.inl .concat)
  | .eq => some (.inr .eq) | .ne => some (.inr .ne)
  | .lt | .le | .gt | .ge => some (.inr (pred op signed))
  | _ => none

def signed : Ty → Bool
  | .sint _ => true
  | _ => false

/-! The core node of a binary operation or of a predicate. -/
def binExpr (c : Core.Pos) : Core.BinOp ⊕ Core.Pred → Core.Expr → Core.Expr → Core.Expr
  | .inl k, a, b => .bin c k a b
  | .inr k, a, b => .icmp c k a b

/-!
A link of the left spine of a chain of binary nodes below a node of the measure `b`. It holds the
position and the type of the node, its core operation, and its right operand.
-/
structure Link (b : Nat) where
  pos : Pos
  ty : Ty
  op : Core.BinOp ⊕ Core.Pred
  right : { x : Hw // sizeOf x < b }

/-!
The hardware pack and unpack of each data type (section 7.4). `low` lowers an operand of `xs`,
and `wd` gives its width.

- `extract off w` of one operand is `(extract a off w)`.
- `pack w` of the leaves `l_0` to `l_(n-1)` with `q` bits is `(concat l_(n-1) (concat ... l_0))`,
  inside `(concat (const (w - q) 0) ..)` when `q < w`. One leaf is that leaf. The high bits
  charge their two nodes first. Then the chain builds in a loop from `l_0`, as the write data of
  a memory does: each step charges its `concat` node, then lowers its leaf. Before that, the chain
  so far binds to a temporary of `target` when its effective height reaches 64. Thus the
  recursion does not follow the leaf count.
-/
def lowerPack (pos : Pos) (target : Path) (op : Op) (xs : List α) (wd : α → Nat)
    (low : α → FM Low) : FM Low := do
  let c := cpos pos
  match op, xs with
  | .extract off w, [a] =>
    charge pos 1
    let a ← low a
    return ⟨.extract c a.expr off w, none, a.height + 1⟩
  | .pack w, xs =>
    let q := (xs.map wd).sum
    if q < w then charge pos 2
    let mut acc : Option (Low × Nat) := none
    for x in xs do
      match acc with
      | none => acc := some (← low x, wd x)
      | some (lo, n) =>
        let lo ← deep pos target n false lo
        charge pos 1
        let r ← low x
        acc := some (⟨.bin c .concat r.expr lo.expr, none, max r.height lo.height + 1⟩, n + wd x)
    let some (lo, n) := acc | defect s!"a pack into UInt[{w}] has no leaf"
    if n < w then
      let lo ← deep pos target n false lo
      return ⟨.bin c .concat (.const c (w - n) 0) lo.expr, none, lo.height + 1⟩
    return lo
  | _, _ => defect "a hardware node has the wrong number of operands"

/-!
The AND-OR lowering of a hardware `match` (section 7.4). `low` lowers an operand of `xs`, and `w`
is the width of the node. Each chain builds its left spine in a loop. Before each `or` node and
before the `xor` node, the chain so far binds to a temporary of `target` when its effective
height reaches 64. Thus the recursion does not follow the arm count.

- `onehot` of the selects `s_0` to `s_(m-1)` and the values `v_0` to `v_(m-1)` is
  `(or (... (or a_0 a_1) ...) a_(m-1))` with `a_j = (and (replicate s_j w) v_j)`. The operands
  lower first, in order: the selects, then the values. Thus the temporary numbers of the selects
  do not depend on the temporaries of the values. Then the loop over the arms runs. Arm `j`
  charges and builds its `replicate` node, then its `and` node. Each of them binds right after it
  is built when its effective height reaches 64. From arm 1 on, the chain so far then binds by the
  rule above, and the `or` node charges and builds. Thus the `and` node of an arm binds before
  the chain that it joins.
- `rest` of the selects `s_0` to `s_(n-1)` is `(xor (or (... (or s_0 s_1) ...) s_(n-1))
  (const 1 1))`. The `xor` node and its constant charge first. Then the chain builds from `s_0`:
  each step binds the chain so far, charges its `or` node, then lowers its select. At the end, the
  chain binds before the `xor` node. One select gives `(xor s_0 (const 1
  1))`.
-/
def lowerMatch (pos : Pos) (target : Path) (w : Nat) (op : Op) (xs : List α)
    (low : α → FM Low) : FM Low := do
  let c := cpos pos
  match op with
  | .onehot =>
    let m := xs.length / 2
    if xs.length != 2 * m then
      defect "a `onehot` node has the wrong number of operands"
    let mut ls : Array Low := #[]
    for x in xs do
      ls := ls.push (← low x)
    let mut acc : Option Low := none
    for (s, v) in (ls.toList.take m).zip (ls.toList.drop m) do
      charge pos 1
      let r ← deep pos target w false ⟨.replicate c s.expr w, none, s.height + 1⟩
      charge pos 1
      let a ← deep pos target w false
        ⟨.bin c .and r.expr v.expr, none, max r.height v.height + 1⟩
      match acc with
      | none => acc := some a
      | some lo =>
        let lo ← deep pos target w false lo
        charge pos 1
        acc := some ⟨.bin c .or lo.expr a.expr, none, max lo.height a.height + 1⟩
    let some lo := acc | defect "a `onehot` node has no arm"
    return lo
  | .rest =>
    charge pos 2
    let mut acc : Option Low := none
    for x in xs do
      match acc with
      | none => acc := some (← low x)
      | some lo =>
        let lo ← deep pos target 1 false lo
        charge pos 1
        let r ← low x
        acc := some ⟨.bin c .or lo.expr r.expr, none, max lo.height r.height + 1⟩
    let some lo := acc | defect "a `rest` node has no select"
    let lo ← deep pos target 1 false lo
    return ⟨.bin c .xor lo.expr (.const c 1 1), none, lo.height + 1⟩
  | _ => defect "a hardware node is not a node of a `match`"

/-! The operands `xs` of a node of the measure `b`, each with its bound. -/
def bounded (xs : List Hw) (b : Nat) (h : sizeOf xs < b) : List { x : Hw // sizeOf x < b } :=
  xs.attach.map fun x => ⟨x.1, by have := List.sizeOf_lt_of_mem x.2; omega⟩

/-!
The lowering of a hardware value for the statement of `target`. Each case charges its own core
nodes, then lowers its operands from left to right. `root` marks the value of the statement.

The left spine of a chain of binary nodes lowers in a loop, in the order of the recursion. Each
node charges before its left operand, and each node binds after its right operand. The chain of
`==` on an aggregate is as long as its leaf count, so the recursion never follows the spine.
-/
def lower (target : Path) (root : Bool) : Hw → FM Low
  | .node p t sz op args => do
    let c := cpos p
    let up (h : Nat) := h + 1
    let lo ← match op, args with
    | .ref path, [] =>
      let u := 1 + pathUnits path
      charge p 1
      pure ⟨.ref c (← pathText p path), some u, 1⟩
    | .out inst q, [] =>
      let u := 1 + pathUnits inst + nameUnits q
      charge p 1
      let i ← pathText p inst
      pure ⟨.port c i (← nameText p q), some u, 1⟩
    | .word m off, [] =>
      charge p 2
      let x ← pathText p (m.push (.role .rdata))
      pure ⟨.extract c (.ref c x) off (width t), none, 2⟩
    | .lit v, [] =>
      charge p 1
      pure ⟨← constOf c v, some 1, 1⟩
    | .un .not, [a] =>
      charge p 2
      let a ← lower target false a
      pure ⟨.bin c .xor a.expr (.const c 1 1), none, up a.height⟩
    | .un .inv, [a] =>
      charge p 1
      let a ← lower target false a
      pure ⟨.un c .not a.expr, none, up a.height⟩
    | .un .neg, [a] =>
      charge p 2
      let a ← lower target false a
      pure ⟨.bin c .sub (.const c (width t) 0) a.expr, none, up a.height⟩
    | .bin op, [a, n] =>
      if op == .shl || op == .shr then
        let w := width t
        let k : Core.BinOp := if op == .shl then .shl else if signed t then .shrs else .shru
        match _hn : n with
        | .node _ _ _ (.lit (.int v)) [] =>
          charge p 2
          let a ← lower target false a
          pure ⟨.bin c k a.expr (.const c w (min v.toNat w)), none, up a.height⟩
        | _ =>
          let wc := width n.ty
          if wc == w then
            charge p 1
            let a ← lower target false a
            let n ← lower target false n
            pure ⟨.bin c k a.expr n.expr, none, up (max a.height n.height)⟩
          else if wc < w then
            charge p 3
            let a ← lower target false a
            let n ← lower target false n
            let e := Core.Expr.bin c k a.expr (.bin c .concat (.const c (w - wc) 0) n.expr)
            pure ⟨e, none, up (max a.height n.height)⟩
          else
            charge p (if k == .shrs then 7 else 6)
            let la ← lower target false a
            let ln ← lower target false n
            let (a1, a2, ha) ← if k == .shrs then twice p target w a.pos la
              else pure (la.expr, la.expr, la.height)
            let (n1, n2, hn) ← twice p target wc n.pos ln
            let fill := if k == .shrs then .bin c .shrs a1 (.const c w (w - 1))
              else .const c w 0
            let over := Core.Expr.icmp c .uge n1 (.const c wc w)
            let e := Core.Expr.mux c over fill (.bin c k a2 (.extract c n2 0 w))
            pure ⟨e, none, up (max ha hn)⟩
      else
        match binOp op (signed a.ty) with
        | some k =>
          charge p 1
          let b := sizeOf (Hw.node p t sz (.bin op) [a, n])
          let mut links : List (Link b) := []
          let mut cur : { x : Hw // sizeOf x < b } := ⟨a, by
            simp only [b, Hw.node.sizeOf_spec, List.cons.sizeOf_spec]; omega⟩
          for _ in [0:sz] do
            match cur with
            | ⟨.node q u _ (.bin o) [l, r], hc⟩ =>
              match binOp o (signed l.ty) with
              | some j =>
                charge q 1
                links := ⟨q, u, j, ⟨r, by
                  simp only [Hw.node.sizeOf_spec, List.cons.sizeOf_spec] at hc; omega⟩⟩ :: links
                cur := ⟨l, by simp only [Hw.node.sizeOf_spec, List.cons.sizeOf_spec] at hc; omega⟩
              | none => break
            | _ => break
          let mut lo ← lower target false cur.1
          for l in links do
            let r ← lower target false l.right.1
            let e := binExpr (cpos l.pos) l.op lo.expr r.expr
            lo ← deep l.pos target (width l.ty) false ⟨e, none, up (max lo.height r.height)⟩
          let r ← lower target false n
          pure ⟨binExpr c k lo.expr r.expr, none, up (max lo.height r.height)⟩
        | none => defect s!"no hardware node for `{op.text}`"
    | .mux, [s, a, b] =>
      charge p 1
      let s ← lower target false s
      let a ← lower target false a
      let b ← lower target false b
      pure ⟨.mux c s.expr a.expr b.expr, none, up (max s.height (max a.height b.height))⟩
    | .resize, [a] =>
      let n := width t
      let w := width a.ty
      if n == w then
        let a ← lower target false a
        pure { a with height := up a.height }
      else if n < w then
        charge p 1
        let a ← lower target false a
        pure ⟨.extract c a.expr 0 n, none, up a.height⟩
      else if signed t then
        charge p 3
        let la ← lower target false a
        let (a1, a2, ha) ← twice p target w a.pos la
        let e := Core.Expr.bin c .concat (.replicate c (.extract c a1 (w - 1) 1) (n - w)) a2
        pure ⟨e, none, up ha⟩
      else
        charge p 2
        let a ← lower target false a
        pure ⟨.bin c .concat (.const c (n - w) 0) a.expr, none, up a.height⟩
    | .reinterpret, [a] =>
      let a ← lower target false a
      pure { a with height := up a.height }
    | .retype, [a] => lower target root a
    | .share k, [a] =>
      let path ← match (← get).shares[k]? with
        | some path => pure path
        | none =>
          let la ← lower target false a
          let path ← bindTemp p target (width a.ty) a.pos la.expr
          modify fun s => { s with shares := s.shares.insert k path }
          pure path
      pure ⟨← tempRef p path, some (1 + pathUnits path), 1⟩
    | .pack w, xs =>
      let ls := bounded xs (sizeOf (Hw.node p t sz (.pack w) xs)) (by simp; omega)
      lowerPack p target (.pack w) ls (fun x => width x.1.ty) (fun x => lower target false x.1)
    | .extract off w, xs =>
      let ls := bounded xs (sizeOf (Hw.node p t sz (.extract off w) xs)) (by simp; omega)
      lowerPack p target (.extract off w) ls (fun x => width x.1.ty)
        (fun x => lower target false x.1)
    | .onehot, xs =>
      let ls := bounded xs (sizeOf (Hw.node p t sz .onehot xs)) (by simp)
      lowerMatch p target (width t) .onehot ls (fun x => lower target false x.1)
    | .rest, xs =>
      let ls := bounded xs (sizeOf (Hw.node p t sz .rest xs)) (by simp)
      lowerMatch p target (width t) .rest ls (fun x => lower target false x.1)
    | _, _ => defect "a hardware node has the wrong number of operands"
    deep p target (width t) root lo
termination_by h => sizeOf h
decreasing_by
  all_goals first
    | exact Subtype.property (p := fun x => sizeOf x < b) _
    | exact Subtype.property (p := fun x => sizeOf x < sizeOf (Hw.node _ _ _ _ _)) _
    | (simp_all only [Hw.node.sizeOf_spec, List.cons.sizeOf_spec]; omega)

/-! The value of one statement with the target `target`. Its temporaries count from 0. -/
def value (target : Path) (h : Hw) : FM Core.Expr := do
  modify fun s => { s with count := 0 }
  return (← lower target true h).expr

/-!
The source of the element `k` of the type `t` with the leaf field `f`, for the statement at `pos`
(`Agg.child`). Elaboration gives each bound value the type of its sink, so a missing part is a
defect at its leaf. `fs` gives the parts with a leaf of a struct or an enum type, for a word
part.
-/
def sub (fs : Layout.Fields) (pos : Pos) (a : Option Agg) (f : Field) (k : Nat) (t : Ty) :
    Option Agg :=
  a.bind (Agg.child (fun u => (fs u).map (·.map fun (k, _, v) => (k, v))) pos k f t)

/-!
The hardware value of a leaf of the type `t` with the source `a`. A static leaf is a constant,
and a leaf of a reference refers to its name or to its child output.
-/
def leafHw (pos : Pos) (t : Ty) : Option Agg → FM Hw
  | some (.hw h) => pure h
  | some (.static v) => pure (.mk pos t (.lit v) [])
  | _ => defect s!"a bound value has no leaf of {t.text}"

/-! The reset constant of a leaf of a register with the source `a`. -/
def leafConst (p : Core.Pos) : Option Agg → FM Core.Expr
  | some (.static v) => constOf p v
  | _ => defect "a register value has no constant leaf"

/-! A struct or an enum type without its parts in the design. -/
def noFields (_ : β) (t : Ty) : FM β := defect s!"{t.text} has no parts in the design"

/-! The domain ports `d$0clk` and `d$0rst`. -/
def clockName (d : String) : Name := ⟨d, [.role .clk]⟩
def resetName (d : String) : Name := ⟨d, [.role .rst]⟩

/-! A reference to a domain port of the domain `d`. -/
def domainRef (pos : Pos) (n : Name) : FM Core.Expr := do
  charge pos 1
  return .ref (cpos pos) (← nameText pos n)

/-!
The connections of the domains of a child with the formals `cs` that get the parent domains `ps`
(section 7.5). Each formal in clause order gives its clock, then its reset.
-/
def domainConns (pos : Pos) (cs ps : List String) : FM (List (String × Core.Expr)) := do
  unless cs.length == ps.length do defect "a map without a domain for each formal"
  let mut acc : Array (String × Core.Expr) := #[]
  for (c, d) in cs.zip ps do
    charge pos 1
    let clk ← nameText pos (clockName c)
    let x ← domainRef pos (clockName d)
    charge pos 1
    let rst ← nameText pos (resetName c)
    let y ← domainRef pos (resetName d)
    acc := acc.push (clk, x) |>.push (rst, y)
  return acc.toList

/-!
The connections of the domains of a child extern with the entry `x` whose formals get the parent
domains `ps`, in clause order (section 7.5). Each field of the entry gives its clock port, then its
reset port, if it has one. Each name charges 1 and its bytes. A field without a clock belongs to an
extern without a domain, so it gives no connection.
-/
def externConns (pos : Pos) (x : Package.Extern) (ps : List String) :
    FM (List (String × Core.Expr)) := do
  let mut acc : Array (String × Core.Expr) := #[]
  for ((c, r), k) in x.fields.zipIdx do
    if let some (c, _) := c then
      let some d := ps[k]? | defect "a clocked child in a combinational module"
      charge pos (1 + c.utf8ByteSize)
      let y ← domainRef pos (clockName d)
      acc := acc.push (c, y)
      if let some (r, _) := r then
        charge pos (1 + r.utf8ByteSize)
        let z ← domainRef pos (resetName d)
        acc := acc.push (r, z)
  return acc.toList

/-! A reference to the core name `path` at `pos`: one node and the bytes of the name. -/
def nameRef (pos : Pos) (path : Path) : FM Core.Expr := do
  charge pos 1
  return .ref (cpos pos) (← pathText pos path)

/-! A response register of a memory at `pos`, of the width `w`, with the reset value 0. -/
def memReg (pos : Pos) (d : String) (path : Path) (w : Nat) : FM Core.Stmt := do
  charge pos 2
  let y ← pathText pos path
  let clk ← nameText pos (clockName d)
  let sig ← domainRef pos (resetName d)
  charge pos 1
  return .reg (cpos pos) y w clk (some ⟨.sync, sig, .const (cpos pos) w 0⟩)

/-! A request `let` of a memory at `pos`: the value of the scalar `a` of the type `t`. -/
def memLet (pos : Pos) (path : Path) (t : Ty) (a : Agg) : FM Core.Stmt := do
  charge pos 1
  let x ← pathText pos path
  return .let_ (cpos pos) x (width t) (← value path (← leafHw pos t (some a)))

/-!
The write data of a memory at `pos`: `(concat l_(n-1) (concat ... l_0))` over the parts of the
pack of the word `a` of the type `t` (section 7.6, `Agg.packLeaves`). The parts are the leaves in
packing order, and the constant 0 of each reserved part of a layout record (ADR 0057). `ps`
gives the named parts of each type. The loop starts at `l_0`. Each step charges its `concat`
node, then lowers its part. Before that, the chain so far binds to a temporary of the target `m`
when its effective height reaches 64. A word of one part is that part. The chain is the value of
the statement, so its top never binds. The result also has the lowered value of each part in
packing order, the request values of the tag check.
-/
def memData (ps : Ty → Option (Array (String × Ty))) (pos : Pos) (m : Path) (t : Ty) (a : Agg) :
    FM (Core.Expr × Array Core.Expr) := do
  let some ls := Agg.packLeaves ps pos t.depth t a #[]
    | defect s!"the memory word {t.text} has no parts in the design"
  let one := ls.size == 1
  let mut acc : Option (Low × Nat) := none
  let mut leaves : Array Core.Expr := #[]
  for h in ls do
    match acc with
    | none =>
      let r ← lower m one h
      acc := some (r, width h.ty)
      leaves := leaves.push r.expr
    | some (lo, w) =>
      let lo ← deep pos m w false lo
      charge pos 1
      let r ← lower m false h
      let e := Core.Expr.bin (cpos pos) .concat r.expr lo.expr
      acc := some (⟨e, none, max r.height lo.height + 1⟩, w + width h.ty)
      leaves := leaves.push r.expr
  let some (lo, _) := acc | defect s!"the memory word {t.text} has no leaf"
  return (lo.expr, leaves)

/-!
The block of the memory `m` of the domain `d` (section 7.6): the core memory, the response
registers, the request `let` values, the two `next` statements, and the `write`. Each core node
charges before it exists, at the position of the `mem` statement. The `write` has the target
`m`, so its temporaries count from 0 over the address, the data, and the enable. The request
values go to `St.mems` for the tag check. They are the address and the enable of the read, at the
first `read_port` call. Then come the address, each data leaf, and the enable of the write, at the
first `write_port` call.
-/
def lowerMem (ps : Ty → Option (Array (String × Ty))) (d : String) (body : Array Core.Stmt)
    (m : Mem) : FM (Array Core.Stmt) := do
  let p := m.pos
  let c := cpos p
  let some (raddr, ren) := m.read | defect s!"the memory `{m.name}` has no read request"
  let some (waddr, wdata, wen) := m.write | defect s!"the memory `{m.name}` has no write request"
  let w := m.word.info.width
  let aw := addrWidth m.depth
  let rdata := m.path.push (.role .rdata)
  let rvalid := m.path.push (.role .rvalid)
  let enPath := m.path.push (.role .ren)
  let addrPath := m.path.push (.role .raddr)
  charge p 1
  let x ← pathText p m.path
  let clk ← nameText p (clockName d)
  let mut body := body.push (.mem c x w m.depth clk)
  body := body.push (← memReg p d rdata w)
  body := body.push (← memReg p d rvalid 1)
  let enLet ← memLet p enPath .bool ren
  let addrLet ← memLet p addrPath (.uint aw) raddr
  body := body.push enLet |>.push addrLet
  charge p 3
  let y ← pathText p rdata
  let en ← nameRef p enPath
  let mx ← pathText p m.path
  let ra ← nameRef p addrPath
  let old ← nameRef p rdata
  body := body.push (.next c y (.mux c en (.read c mx ra) old))
  charge p 2
  let y ← pathText p rvalid
  let en ← nameRef p enPath
  let ok ← if m.depth == 2 ^ aw then do charge p 1; pure (Core.Expr.const c 1 1)
    else do
      charge p 1
      let ra ← nameRef p addrPath
      charge p 1
      pure (.icmp c .ult ra (.const c aw m.depth))
  body := body.push (.next c y (.bin c .and en ok))
  charge p 1
  let mx ← pathText p m.path
  modify fun s => { s with count := 0 }
  let a ← lower m.path true (← leafHw p (.uint aw) (some waddr))
  let (dt, leaves) ← memData ps p m.path m.word wdata
  charge p 1
  let e ← lower m.path false (← leafHw p .bool (some wen))
  charge p 1
  let rst ← domainRef p (resetName d)
  charge p 1
  let en := Core.Expr.bin c .and e.expr (.bin c .xor rst (.const c 1 1))
  let rp := (m.readAt.map (·.1)).getD p
  let wp := (m.writeAt.map (·.1)).getD p
  let value : Core.Stmt → Core.Expr
    | .let_ _ _ _ v => v
    | _ => .const c 1 0
  let reqs : List Tags.Request := [⟨rp, value addrLet⟩, ⟨rp, value enLet⟩, ⟨wp, a.expr⟩] ++
    leaves.toList.map (⟨wp, ·⟩) ++ [⟨wp, e.expr⟩]
  let block := [rdata, rvalid, enPath, addrPath].map (encode ·.name)
  modify fun s => { s with mems := s.mems.push ⟨x, block, reqs⟩ }
  return body.push (.write c mx 0 a.expr dt en)

/-!
The core module of one instantiation. `fs` names the parts of each struct and enum type. Each port,
register, and `:=` binding lowers one leaf at a time in packing order, and each leaf charges
before it exists. An empty one lowers to nothing.
-/
def lowerInst (fs : Layout.Fields) (ps : Ty → Option (Array (String × Ty))) (i : Inst) :
    FM (Core.Module × Tags.Info × Tags.Child) := do
  let b := i.body
  let mp := cpos i.pos
  charge i.pos 1
  let name ← nameText i.pos i.iface.name
  modify fun s => { s with temps := #[], shares := {}, mems := #[] }
  -- The domain ports come for each formal of the domain table, the clock and then the reset.
  let mut domain : Array Core.Port := #[]
  let mut info : Tags.Info := { domains := b.domains }
  -- The item for the check of a parent: the declared domains and the clock and reset inputs.
  let mut child : Tags.Child := { ports := [] }
  -- The declared domain of each wire with one, by its path.
  let wires : Std.HashMap Path Nat :=
    b.wires.foldl (fun t w => match w.domain with | some d => t.insert w.path d | none => t) {}
  for (d, k) in b.domains.zipIdx do
    charge i.pos 1
    let clk ← nameText i.pos (clockName d)
    charge i.pos 1
    let rst ← nameText i.pos (resetName d)
    domain := domain.push ⟨mp, .input, clk, .clock⟩ |>.push ⟨mp, .input, rst, .bits 1⟩
    info := { info with clocks := info.clocks.push (clk, k), ports := info.ports.push (rst, k) }
    child := { child with control := child.control.insert clk () |>.insert rst () }
  let mut ports : Array (PortDecl × Array Core.Port) := #[]
  for q in b.ports do
    let dir : Core.PortDir := if q.input then .input else .output
    let leaves ← Layout.foldPort fs q #[] (fun acc l => do
      charge q.pos 1
      let x ← nameText q.pos l.name
      pure (acc.push ⟨cpos q.pos, dir, x, .bits (width l.ty)⟩)) noFields
    ports := ports.push (q, leaves)
    if let some k := q.domain then
      info := { info with ports := leaves.foldl (fun ps l => ps.push (l.name, k)) info.ports }
      child := { child with domains := leaves.foldl (fun t l => t.insert l.name k) child.domains }
  let layout := Layout.arrange domain.toList ports
  let mut body : Array Core.Stmt := #[]
  -- A register and a memory use the clock and the reset of their declared domain.
  -- A register without a reset value has no reset node and no reset constant (section 7.5).
  -- Nor has a leaf below a hole of the reset value: each pair of the leaf and a hole charges 1.
  for r in b.regs do
    let some d := b.domains[r.domain]? | defect "a register without its domain"
    body ← Layout.foldLeaves fs (sub fs r.pos) (fun body l x => do
      charge r.pos 2
      let y ← pathText r.pos l.path
      let clk ← nameText r.pos (clockName d)
      if r.init.isNone then return body.push (.reg (cpos r.pos) y (width l.ty) clk none)
      let mut free := false
      for q in r.free do
        charge r.pos 1
        free := free || l.path.within q
      if free then return body.push (.reg (cpos r.pos) y (width l.ty) clk none)
      let sig ← domainRef r.pos (resetName d)
      charge r.pos 1
      let reset : Core.Reset := ⟨.sync, sig, ← leafConst (cpos r.pos) x⟩
      return body.push (.reg (cpos r.pos) y (width l.ty) clk (some reset)))
      noFields r.ty.depth r.path r.ty (r.init.map .static) body
  for m in b.mems do
    let some d := b.domains[m.domain]? | defect "a memory without its domain"
    body ← lowerMem ps d body m
  for l in b.lets do
    charge l.pos 1
    let x ← pathText l.pos l.path
    body := body.push (.let_ (cpos l.pos) x (width l.value.ty) (← value l.path l.value))
  let mut conns : Array (Array (String × Core.Expr × Pos)) :=
    Array.replicate b.children.size #[]
  for bd in b.binds do
    let p := cpos bd.pos
    match bd.sink with
    | .own k t path root =>
      let start := body.size
      body ← Layout.foldLeaves fs (sub fs bd.pos) (fun body l x => do
        charge bd.pos 1
        let y ← pathText bd.pos l.path
        let e ← value l.path (← leafHw bd.pos l.ty x)
        return body.push <| match k with
          | .reg => .next p y e
          | .wire => .let_ p y (width l.ty) e
          | .output => .assign p y e)
        noFields t.depth path t (some bd.value) body
      -- A wire with a declared domain is a target of the tag check, also by a part.
      if k == .wire then
        if let some d := wires[root]? then
          for s in body.extract start body.size do
            if let .let_ _ y .. := s then
              info := { info with wires := info.wires.push (y, d) }
    | .child k inst q t =>
      -- The leaf `l` names the port with its leaf fields. Its target is the instance, then it.
      conns ← Layout.foldLeaves fs (sub fs bd.pos) (fun conns l x => do
        charge bd.pos 1
        let y ← nameText bd.pos l.name
        let target : Path := ⟨inst.outer, l.path.inner ++ .user q.head :: inst.inner⟩
        let e ← value target (← leafHw bd.pos l.ty x)
        return conns.modify k (·.push (y, e, bd.pos)))
        noFields t.depth ⟨q.head, q.rest.reverse⟩ t (some bd.value) conns
  for (c, k) in b.children.zipIdx do
    charge c.pos 1
    let x ← pathText c.pos c.path
    let m ← nameText c.pos c.iface.name
    -- The map gives each formal of the child a domain of the parent (section 5.6).
    let mut ps : Array String := #[]
    for j in c.domains do
      let some d := b.domains[j]? | defect "a map to no domain of the parent"
      ps := ps.push d
    let ds ← match c.iface.ext with
      | some e => externConns c.pos e ps.toList
      | none => domainConns c.pos c.iface.domains ps.toList
    let cs := conns.getD k #[]
    body := body.push (.inst (cpos c.pos) x m (ds ++ (cs.map fun (y, e, _) => (y, e)).toList))
    let link : Tags.Link := ⟨x, c.domains.toArray, cs.foldl (fun t (y, _, p) => t.insert y p) {}⟩
    info := { info with links := info.links.push link }
  let temps := (← get).temps
  info := { info with mems := (← get).mems }
  let cports := layout.inputs ++ layout.outputs
  return (⟨mp, name, cports, (body ++ temps).toList⟩, info, { child with ports := cports })

/-! The `inst` statements of a body in canonical order. -/
def instsInOrder (body : List Core.Stmt) : List Core.Stmt :=
  (body.filter fun s => s matches .inst ..).mergeSort Tags.before

/-!
The port dependencies of the item `n` (section 7.5, "Computation of the dependencies"). A module
item computes them at most once in a run. The items of its own `inst` statements come first, in
canonical order. Then it charges at `pos`. It pays one unit for each core node of its module. Then
it pays the read of the dependencies of each `inst` in canonical order. Last, it pays the cone of
each output in port order, and each unit of a cone charges on its own. The core IR then infers the
dependencies (core IR spec, section 5.3). An extern has them from its lowering, with no charge.
Each item comes before its parents, so the fuel of the number of items bounds the depth.
-/
def childDeps (pos : Pos) : Nat → Std.HashMap String Tags.Child → String →
    FM (Std.HashMap String Tags.Child)
  | 0, _, n => defect s!"the dependencies of `{n}` are deeper than the items"
  | fuel + 1, items, n => do
    let some c := items[n]? | return items
    if c.deps.isSome then return items
    let some m := c.module | return items
    let mut items := items
    for s in instsInOrder m.body do
      if let .inst _ _ cm _ := s then
        items ← childDeps pos fuel items cm
    charge pos (Tags.nodeCount m)
    let known := fun k => (items[k]?).bind (·.deps)
    for s in instsInOrder m.body do
      if let .inst _ _ cm _ := s then
        charge pos (Tags.readUnits ((known cm).getD []))
    let g := Tags.chargeGraph m known
    for p in m.ports do
      if p.dir == .output then
        for _ in [0:Tags.coneUnits g p.name] do
          charge pos 1
    let deps := Core.Deps.infer m known
    return items.insert n { c with deps := some deps }

/-!
The tag check of section 7.5 on the lowered module `m` of the instantiation `i`, with the tables
`info`. `items` holds each item lowered before it, by its name. It runs only for two or more
domains. It charges at `pos`, the position of the top selection (`1:1`). The first charge is one
unit for each core node. Then each child without a domain in canonical order gets its dependencies
(`childDeps`), and the check pays their read.
The result keeps the dependencies that it computed.
-/
def tagCheck (pos : Pos) (items : Std.HashMap String Tags.Child) (i : Inst) (m : Core.Module)
    (info : Tags.Info) : FM (Std.HashMap String Tags.Child) := do
  if i.body.domains.length < 2 then return items
  charge pos (Tags.nodeCount m)
  let mapped : Std.HashMap String Unit :=
    info.links.foldl (fun t l => if l.map.isEmpty then t else t.insert l.name ()) {}
  let mut items := items
  for s in instsInOrder m.body do
    if let .inst _ u cm _ := s then
      unless mapped.contains u do
        items ← childDeps pos (items.size + 1) items cm
        charge pos (Tags.readUnits (((items[cm]?).bind (·.deps)).getD []))
  match Tags.check info items m with
  | .ok () => return items
  | .error (.source e) => throw (.source e)
  | .error (.defect msg) => defect msg

/-!
The core extern of the done extern `i` with the entry `x` (section 7.5). The clock port and the
reset port of each field of the entry come first, in entry order, if the extern has a domain.
The scalar ports follow in the order of the port layout, and an empty port gives none. Each port
charges 1 and the bytes of its name. Each output gets one `deps` entry: the inputs of its entry,
else each input of the declaration. Each input of an entry charges 1. For the tag check of a
parent, a crossing input has the domain `FROM` of its `crossing` field (slice 6b).
-/
def lowerExtern (i : Inst) (x : Package.Extern) : FM (Core.Extern × Tags.Child) := do
  let mp := cpos i.pos
  charge i.pos (1 + x.name.utf8ByteSize)
  let mut ports : Array Core.Port := #[]
  -- The item for the check of a parent: the declared domains and the clock and reset inputs.
  let mut child : Tags.Child := { ports := [] }
  if !i.body.domains.isEmpty then
    for (c, r) in x.fields do
      if let some (c, _) := c then
        charge i.pos (1 + c.utf8ByteSize)
        ports := ports.push ⟨mp, .input, c, .clock⟩
        child := { child with control := child.control.insert c () }
      if let some (r, _) := r then
        charge i.pos (1 + r.utf8ByteSize)
        ports := ports.push ⟨mp, .input, r, .bits 1⟩
        child := { child with control := child.control.insert r () }
  -- The domain `FROM` of each crossing input, by its public name.
  let froms : Std.TreeMap String Nat compare := x.crossings.foldl (fun t c =>
    match i.body.domains.findIdx? (· == c.src) with
    | some k => t.insert c.input k
    | none => t) {}
  let mut ins : Array String := #[]
  for q in i.iface.schema do
    unless width q.ty == 0 do
      charge q.pos 1
      let y ← nameText q.pos q.core
      ports := ports.push ⟨cpos q.pos, if q.input then .input else .output, y, .bits (width q.ty)⟩
      if q.input then ins := ins.push y
      if let some k := (froms.get? q.name).orElse fun _ => q.domain then
        child := { child with domains := child.domains.insert y k }
  let byOut : Std.TreeMap String Package.Dep compare :=
    x.deps.foldl (fun t d => t.insert d.output d) {}
  let live : Std.TreeMap String Unit compare := ins.foldl (fun t y => t.insert y ()) {}
  let mut deps : Array Core.Dep := #[]
  for q in i.iface.schema do
    unless q.input || width q.ty == 0 do
      let inputs := match byOut.get? q.name with
        | some d => (d.inputs.map Prod.fst).filter live.contains
        | none => ins
      charge q.pos inputs.size
      deps := deps.push ⟨cpos q.pos, q.name, inputs.toList⟩
  let known : Core.Deps := deps.toList.map fun d => (d.output, d.inputs)
  return (⟨mp, x.name, ports.toList, deps.toList⟩,
    { child with ports := ports.toList, deps := some known })

/-! The value of `act` and the fuel that it uses. -/
def measure (act : FM α) : FM (α × Nat) := do
  let start := (← get).fuel
  let a ← act
  return (a, start - (← get).fuel)

/-! The result of a lowering: the core design and the units of each instantiation. -/
structure Lowered where
  design : Core.Design
  units : Array Nat

/-!
The lowering of the design `d` with the top selection at `pos` and the fuel `fuel`. The result
has the fuel that remains.
-/
def lowerDesign (pos : Pos) (d : Elab.Design) : FM Lowered := do
  let mut items : Array Core.Item := #[]
  let mut units : Array Nat := #[]
  -- Each item lowered so far, by its name, for the tag check of a parent.
  let mut children : Std.HashMap String Tags.Child := {}
  for i in d.insts do
    match i.iface.ext with
    | some x =>
      let ((e, c), u) ← measure (lowerExtern i x)
      items := items.push (.extern e)
      children := children.insert e.name c
      units := units.push (i.units + u)
    | none =>
      let ((m, c, known), u) ← measure do
        let (m, info, c) ← lowerInst d.fields d.parts i
        let known ← tagCheck pos children i m info
        return (m, { c with module := some m }, known)
      items := items.push (.module m)
      children := known.insert m.name c
      units := units.push (i.units + u)
  charge pos 1
  let some t := d.insts[d.top]? | defect "the top is not a done instantiation"
  let top ← nameText pos t.iface.name
  return ⟨⟨top, items.toList, cpos pos⟩, units⟩

/-!
The check of pass 6. The result is the typed design with its proof. A core `E008` is `S020`, and
each other core error is a defect.
-/
def checkDesign (d : Core.Design) : Except Failure { t // Core.check d = .ok t } :=
  go (Core.check d) rfl
where
  go : (r : Except Core.Error Core.Typed.Design) → Core.check d = r →
      Except Failure { t // Core.check d = .ok t }
  | .ok t, h => .ok ⟨t, h⟩
  | .error e, _ =>
    if e.code == .E008 then
      let msg := "the design has a combinational cycle through this statement, so its value " ++
        "depends on itself in one cycle; break the cycle with a register"
      .error (.source ⟨.S020, ⟨e.pos.file, e.pos.line, e.pos.col⟩, msg⟩)
    else .error (.defect s!"error[{e.code}]: {e.pos.line}:{e.pos.col}: {e.msg}")

/-! Lowers `d` with the fuel `fuel`. The result has the used fuel. -/
def flatten (fuel : Nat) (pos : Pos) (d : Elab.Design) : Except Failure (Lowered × Nat) := do
  let (l, s) ← (lowerDesign pos d).run { fuel }
  return (l, fuel - s.fuel)

end Silicon.Source.Flatten
