-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Check
import Silicon.Source.Eval.Inst
import Silicon.Source.Eval.Reflect
import Silicon.Source.Eval.Field

/-!
The static operators of the evaluator (section 5.4 of the front-end spec). They are `binary`,
`resize`, `reinterpret`, the type families, and the check of `==` on a function or an enum. The
Rust front end holds them in `ops.rs` and `eval.rs`.

These rules settle open points of the front-end spec:

- A string is a static sequence of Unicode scalars. `+` joins two strings and charges the sum
  of their sizes. `==` and `!=` compare two strings, and no ordering takes them. Types compare
  the same way.
- `List[T]` charges its size after its depth check.
- `==` and `!=` with an operand whose type holds a function type are `S010` at the operator.
  The check reads the function flag of the type after both operands, before each join and each
  charge.
- `resize` keeps the signedness.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The bits of an operand of the concatenation `##` (F86): a `UInt[w]` gives its `w` bits, and a
`Bool` gives 1 bit. Each other value has none.
-/
def catBits : Value → Option ((w : Nat) × BitVec w)
  | .uint w x => some ⟨w, x⟩
  | .bool b => some ⟨1, BitVec.ofBool b⟩
  | _ => none

/-!
The static concatenation `a ## b` (F86): the bits of `a` above the bits of `b`, by the function of
the core `concat`. It makes a new finite value, so it charges the size of its result.
-/
def concatOf (a b : Value) : Except Fault Step :=
  match catBits a, catBits b with
  | some ⟨wa, x⟩, some ⟨wb, y⟩ =>
    .ok ⟨widthSize (wa + wb), fun _ => .ok (.uint (wa + wb) (Core.Semantics.evalConcat x y))⟩
  | _, _ => typeError s!"`##` needs a UInt or a Bool, not {a.text} and {b.text}"

/-! A binary operator other than `&&` and `||`, after its operands and the typed uses. -/
def binary (op : BinOp) (a b : Value) : Except Fault Step :=
  let sum := a.size + b.size
  let product := a.size * b.size
  match op with
  | .add | .sub | .mul | .div | .rem =>
    match a, b with
    | .int x, .int y =>
      capped (intBound op (bitLength x) (bitLength y))
        ⟨if op == .add || op == .sub then sum else product, fun _ => intArith op x y⟩
    | .str x, .str y =>
      if op == .add then
        if over (x.utf8ByteSize + y.utf8ByteSize) then .error (.S015, strLimitText)
        else .ok ⟨sum, fun _ => .ok (.str (x ++ y))⟩
      else typeError s!"`{op.text}` does not accept strings; `+` joins them"
    | _, _ => typeError s!"`{op.text}` accepts only Int and Nat, not {a.text} and {b.text}"
  | .addw | .subw | .mulw | .and | .or | .xor =>
    let c := (coreOp op).getD .add
    match a, b, finitePair a b with
    | _, _, some (s, ⟨w, x, y⟩) =>
      .ok ⟨if op == .mulw then product else sum, fun _ => .ok (finiteOp c s w x y)⟩
    | .int x, .int y, _ =>
      let f := match op with | .and => intAnd | .or => intOr | _ => intXor
      if op == .and || op == .or || op == .xor then
        capped (intBound op (bitLength x) (bitLength y)) ⟨sum, fun _ => .ok (.int (f x y))⟩
      else typeError s!"`{op.text}` needs a finite operand"
    | _, _, _ => typeError s!"`{op.text}` needs integers of one type, not {a.text} and {b.text}"
  | .eq | .ne => do
    let r ← equal a b
    .ok ⟨sum, fun u => .ok (.bool (if op == .eq then r u else !r u))⟩
  | .lt | .le | .gt | .ge => do
    let r ← order op a b
    .ok ⟨sum, fun u => .ok (.bool (r u))⟩
  | .shl | .shr => shift op a b
  | .concat => concatOf a b
  | .land | .lor => typeError s!"`{op.text}` selects; it has no step"

/-!
`==` and `!=` at `pos` take no operand whose type holds a function type or an enum type (section
5.1), else `S010`. The check reads the function flag of the types, then their enum flag, before
each join and each charge. The text of an enum names the type of the first operand with the
flag, and it is normative (section 6.2).
-/
def comparable (pos : Pos) (op : BinOp) (a b : Val) : M Unit := do
  let funcs (v : Val) : Bool := (v.ty?.map (·.info.funcs)).getD false
  let enums (v : Val) : Option Ty := v.ty?.filter (·.info.enums)
  if op == .eq || op == .ne then
    if funcs a || funcs b then
      fail .S010 pos s!"`{op.text}` takes no function, here {a.text} and {b.text}"
    if let some t := enums a <|> enums b then
      fail .S010 pos
        s!"`{t.text}` has no `==`; compare with `match (x) \{ E::V => true, _ => false }`"

/-! The operators at which a static integer takes the finite type of the other operand. -/
def unifies : BinOp → Bool
  | .addw | .subw | .mulw | .and | .or | .xor | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

def resize (t : Ty) (v : Value) : Except Fault Step :=
  match t, v with
  | .uint w, .uint _ x => .ok ⟨v.size + widthSize w, fun _ => .ok (.uint w (x.setWidth w))⟩
  | .sint w, .sint _ x => .ok ⟨v.size + widthSize w, fun _ => .ok (.sint w (x.signExtend w))⟩
  | _, _ => typeError s!"`resize` needs finite types of one signedness, not {v.text}"

/-!
The `S010` text of a conversion `f` of a hardware value of the type `u` to the type `t` that
does not exist (section 6.2). `resize` between `UInt` and `SInt` and `reinterpret` between two
widths name the other conversion.
-/
def convertText (f : PrimFn) (t u : Ty) : String :=
  match f, t, u with
  | .resize, .uint _, .sint _ | .resize, .sint _, .uint _ =>
    s!"`resize` changes only the width, so it does not convert {u.text} to {t.text}; change " ++
      "the signedness with `reinterpret`, at an equal width"
  | .reinterpret, .uint _, .uint _ | .reinterpret, .uint _, .sint _
  | .reinterpret, .sint _, .uint _ | .reinterpret, .sint _, .sint _ =>
    s!"`reinterpret` gives a type of the same width, so it does not convert {u.text} to " ++
      s!"{t.text}; change the width with `resize`"
  | _, _, _ => s!"no conversion of {u.text} to {t.text} here"

/-!
A data type of `reinterpret` (section 5.6): hardware data that is not a `UInt` and not an `SInt`.
It has a bits type `UInt[data_bits(t)]` when its width is 1 to 65536 (`hasBits`).
-/
def dataType (t : Ty) : Bool := t.info.data && !t.finite

def hasBits (t : Ty) : Bool := 1 ≤ t.info.width && t.info.width ≤ 65536

/-!
The row of the pair check of `reinterpret` to `t` of a value of the type `u` (step 5 of section
5.6). It is the first row of section 6.2 that applies, or 0 for a valid pair. A valid pair
is a `UInt` or an `SInt` of one width on both sides, or a data type and its bits type. The check
reads only the kind and the metadata of the types.
-/
def pairRow (t u : Ty) : Nat :=
  if t.finite && u.finite then if t.info.width == u.info.width then 0 else 1
  else if !t.info.data || !u.info.data then 2
  else if (dataType t && !hasBits t) || (dataType u && !hasBits u) then 3
  else if dataType t && dataType u then 4
  else if dataType t then if u.same (.uint t.info.width) then 0 else 5
  else if t.same (.uint u.info.width) then 0 else 6

/-!
The `S010` text of the row `pairRow t u` of `reinterpret` (section 6.2). `{X}` is the first of `t`
and `u` that the row names. Each text names the types in their source form.
-/
def pairText (t u : Ty) : String :=
  let n := t.info.width
  let m := u.info.width
  match pairRow t u with
  | 2 =>
    let x := if t.info.data then u else t
    s!"`reinterpret` converts only hardware data, not {x.text}; use hardware data, for " ++
      "example a `UInt`, on both sides"
  | 3 =>
    let x := if dataType t && !hasBits t then t else u
    s!"`reinterpret` has no bits type for {x.text}, because {x.text} has " ++
      s!"{intText x.info.width} bits, and a `UInt` has 1 to 65536 bits; convert its parts one " ++
      "at a time, or remove the conversion"
  | 4 =>
    s!"`reinterpret` converts {u.text} to {t.text} only through UInt[{m}]; convert the value " ++
      s!"to UInt[{m}] first"
  | 5 =>
    s!"`reinterpret` makes {t.text} only from UInt[{n}], not {u.text}; convert the value to " ++
      s!"UInt[{n}] first"
  | 6 =>
    s!"`reinterpret` gives the bits of {u.text} only as UInt[{m}], not {t.text}; convert to " ++
      s!"UInt[{m}], then convert that value to {t.text}"
  | _ => convertText .reinterpret t u

/-!
`reinterpret` of a static finite value to the finite type `t` of the same width. Another pair is
`S010` with the text of its row (`pairText`).
-/
def reinterpret (t : Ty) (v : Value) : Except Fault Step :=
  let flip (s : Bool) (w : Nat) (x : BitVec w) : Except Fault Step :=
    .ok ⟨v.size + widthSize w, fun _ => .ok (finite s w x)⟩
  match t, v with
  | .uint w, .uint u x | .uint w, .sint u x =>
    if h : u = w then flip false w (h ▸ x) else typeError (pairText t v.ty)
  | .sint w, .uint u x | .sint w, .sint u x =>
    if h : u = w then flip true w (h ▸ x) else typeError (pairText t v.ty)
  | _, _ => typeError (pairText t v.ty)

/-!
`UInt[w]`, `SInt[w]`, or `List[T]`. The width is 1 to 65536. The charge is the size of the type.
-/
def family (t : PrimType) (args : List Value) : Except Fault Ty := do
  match t, args with
  | .list, [.type e] => .ok (.list e)
  | .list, [v] => typeError s!"the element of a list is a type, not {v.text}"
  | .uint, [.int w] | .sint, [.int w] =>
    unless 1 ≤ w && w ≤ 65536 do .error (.S012, s!"the width {intText w} is not 1 to 65536")
    .ok (if t == .uint then .uint w.toNat else .sint w.toNat)
  | .uint, [v] | .sint, [v] => typeError s!"a width is a static Int, not {v.text}"
  | _, _ => .error (.S007, "a type family takes one index argument")

def prim (pos : Pos) (x : String) : PrimType → M Ty
  | .bool => pure .bool
  | .nat => pure .nat
  | .int => pure .int
  | .uint => fail .S007 pos s!"`{x}` takes 1 argument(s), but it has 0; write `UInt[W]`"
  | .sint => fail .S007 pos s!"`{x}` takes 1 argument(s), but it has 0; write `SInt[W]`"
  | .list => fail .S007 pos s!"`{x}` takes 1 argument(s), but it has 0; write `List[T]`"
  | .reg => fail .S007 pos s!"`{x}` takes 1 argument(s), but it has 0; write `Reg[T]`"
  | .wire => fail .S007 pos s!"`{x}` takes 1 argument(s), but it has 0; write `Wire[T]`"
  | .input => fail .S007 pos s!"`{x}` takes 1 argument(s), but it has 0; write `Input[T]`"
  | .mem => fail .S007 pos s!"`{x}` takes 2 argument(s), but it has 0; write `Mem[T, N]`"
  | .instance =>
    fail .S007 pos s!"`{x}` takes 1 argument(s), but it has 0; write `Instance[M, args]`"
  | .unit => pure .unit
  | .type => pure .type
  | .string => pure .string
  | .domain => pure .domain

/-!
A string, an own output, and a domain have no `Ty`, so an assignment to a local without a type
keeps their form. A handle with a handle type gets the typed use at it instead (`heldUse`).
-/
def sameForm : Val → Val → Bool
  | .static (.str _), .static (.str _) => true
  | .handle (.res k _ t _), .handle (.res k' _ t' _) => k == k' && t.same t'
  | _, _ => false

end Silicon.Source.Eval
