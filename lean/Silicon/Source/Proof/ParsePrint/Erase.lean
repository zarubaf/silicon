-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Print
import Silicon.Source.Lex
import Silicon.Source.Parse

/-!
The position erasure and the precondition of `parse_print` (section 10.3 of the front-end
spec).

The erasure sets each source position to line 0 and column 0. It also erases the position in
each `Ident` and each `Param`. Two ASTs are equal up to positions if their erasures are equal.

`Printable` is the precondition of the spec, as a `Bool` check. Each clause of the spec maps to
a check here:

- A name, a field, or a binder is a source identifier that is not a keyword: `validName`. A
  binder of a pattern is also not `_`, because the parser reads `_` as no binder: `binderOk`.
  The enum name and the variant name of a variant pattern are not `_`: `Pattern.printable`.
- Each arm has at least one pattern. In a list of two or more patterns, no pattern is `_` and
  no pattern has a binder: `Arm.printable` and `Pattern.listed`. The parser gives `S001` for
  each of them (ADR 0054).
- No index is empty: `Expr.printable` and `TypeExpr.printable` at `index`. A call has any number
  of arguments, in an expression and in a type (`TypeExpr.printable` at `call`).
- No tuple is empty: `Expr.printable` and `TypeExpr.printable` at `tuple`. The printer writes an
  empty tuple as `()`, which is the unit value or the unit type.
- Each module parameter and each struct parameter has `comptime`: `Param.printable true`.
- A `domains` declaration has any number of names. A `,` separates two names (slice 6b).
- The domain annotation `in d` of a declaration names a domain: `Stmt.domainPrintable` (slice
  6b). The first clause covers this name.
- Each path of an attachment has at most three parts, each a name: `Attachment.printable`. The
  arguments of an attachment are expressions.
- Each assignment and connection target is a place: `Expr.place`.
- The key of an indexed port and an `as` key are expressions, so `PortForm.printable` applies
  `Expr.printable` to them. The height bound `N` holds for a key as for each expression, because
  `N` is at least the length of the printed text. A port has one name form (`PortForm`), so no
  AST has an indexed port with an `as` key, and the precondition needs no clause for it.
- The operand of `@TypeOf` and of `@ports` is a place: `BuiltinArgs.ok`. A builtin has the number
  of operands of its name by its type (`BuiltinArgs`).
- Each body has only the statement kinds that the parser accepts in that body. The parser
  accepts each statement kind in each body, so this clause holds for each AST.
- No string has a control character other than LF, CR, and tab: `printableChar`.
- Each number is below 2^65536: `Expr.printable` at `num` and at `select`, and
  `Pattern.printable` at `int`.

The function of a receiver call is a name, or a path whose parts are names, in the sense of the
first clause: `Callee.printable` (F80).

The proof covers the container forms of slice 2. These are the unit value, the unit type, a
tuple, an array, an array type `[T; N]` in a type and in an expression, and a selector `.N`. It
also covers the type forms of phase 3: a `struct` item, and a `type` item or statement. It
covers the forms of phase 4: a `mut` parameter of a function, and a receiver call `x.m(args)`.
It covers the function types of phase 5, in a type and in an expression. It covers the enums,
the variant paths, and the `match` expressions with their patterns of slice 3. The first name of
a variant pattern is not `_`, because `_` starts the pattern `_`. It covers the builtins
of slice 4 in an expression and in a type position, also an `@field` selection of a place as a
target. It covers the forms of slice 5: an `import`, a `pub` item, and a path of two or three
parts. Such a path is in an expression, a pattern, a type, or the module of an `instance`. A
`pub` item is no import and no `pub` item: `Item.plain`. Each part of a pattern path is no `_`:
`partOk`. The module of an `instance` has at most three parts: `Stmt.printable` at `inst`. It
covers the calls in a type position of slice 6a, with the parentheses of a function type callee,
and the attachment `conforms c(xs) using p(ys)` of a module. It covers the domain map
`with { c = p, ... }` of an `instance` of slice 6b: each entry is two names (`Stmt.mapPrintable`).
It covers the bit range `x[hi:lo]` of ADR 0049, also as a place (F82). It covers the record
literal `P { f: e, g }` of ADR 0052 (F85). Its head is a name, a path, or an index of a head
(`Expr.isHead`), and the name of each entry is a name. A bound of a `comptime for` with a record
literal on its spine prints in parentheses (`Expr.boundLevel`). It covers the array
comprehension `[comptime for i in lo..hi { e }]` of ADR 0055 (F90). Its binder is a name, and its
bounds print as the bounds of a `comptime for` (`Expr.boundLevel`).
-/
namespace Silicon.Source

/-! The erased position. -/
def Pos.zero : Pos := ⟨0, 0, 0⟩

def Ident.erase (i : Ident) : Ident := ⟨Pos.zero, i.name⟩

def DomainBinding.erase (b : DomainBinding) : DomainBinding := ⟨b.formal.erase, b.actual.erase⟩

def Pattern.erase : Pattern → Pattern
  | .wild _ => .wild Pos.zero
  | .int _ neg v => .int Pos.zero neg v
  | .bool _ v => .bool Pos.zero v
  | .variant _ h t v bs =>
    .variant Pos.zero (h.map Ident.erase) t.erase v.erase (bs.map (·.map Ident.erase))

def Callee.erase : Callee → Callee
  | .name m => .name m.erase
  | .path _ h t v => .path Pos.zero (h.map Ident.erase) t.erase v.erase

mutual
def Expr.erase : Expr → Expr
  | .num _ v => .num Pos.zero v
  | .bool _ v => .bool Pos.zero v
  | .str _ v => .str Pos.zero v
  | .name _ n => .name Pos.zero n
  | .unary _ op a => .unary Pos.zero op a.erase
  | .binary _ op l r => .binary Pos.zero op l.erase r.erase
  | .cond _ c y n => .cond Pos.zero c.erase y.erase n.erase
  | .call _ f xs => .call Pos.zero f.erase (xs.map Expr.erase)
  | .index _ b xs => .index Pos.zero b.erase (xs.map Expr.erase)
  | .field _ b f => .field Pos.zero b.erase f.erase
  | .unit _ => .unit Pos.zero
  | .tuple _ xs => .tuple Pos.zero (xs.map Expr.erase)
  | .array _ xs => .array Pos.zero (xs.map Expr.erase)
  | .select _ b _ i => .select Pos.zero b.erase Pos.zero i
  | .arrayType _ t n => .arrayType Pos.zero t.erase n.erase
  | .method _ r m xs => .method Pos.zero r.erase m.erase (xs.map Expr.erase)
  | .fnType _ ps r => .fnType Pos.zero (ps.map FnParam.erase) r.erase
  | .path _ h t v => .path Pos.zero (h.map Ident.erase) t.erase v.erase
  | .«match» _ s arms => .«match» Pos.zero s.erase (arms.map Arm.erase)
  | .builtin _ a => .builtin Pos.zero a.erase
  | .range _ b h l => .range Pos.zero b.erase h.erase l.erase
  | .record _ h fs b => .record Pos.zero h.erase (fs.map RecordEntry.erase) (Expr.eraseBase b)
  | .compr _ i lo hi b => .compr Pos.zero i.erase lo.erase hi.erase b.erase

def TypeExpr.erase : TypeExpr → TypeExpr
  | .name _ n => .name Pos.zero n
  | .index _ b xs => .index Pos.zero b.erase (xs.map Expr.erase)
  | .unit _ => .unit Pos.zero
  | .tuple _ ts => .tuple Pos.zero (ts.map TypeExpr.erase)
  | .array _ t n => .array Pos.zero t.erase n.erase
  | .fn _ ps r => .fn Pos.zero (ps.map FnParam.erase) r.erase
  | .builtin _ a => .builtin Pos.zero a.erase
  | .path _ h q n => .path Pos.zero (h.map Ident.erase) q.erase n.erase
  | .call _ b xs => .call Pos.zero b.erase (xs.map Expr.erase)

def FnParam.erase : FnParam → FnParam
  | .mk m t => .mk m t.erase

def Arm.erase : Arm → Arm
  | .mk ps v => .mk (ps.map Pattern.erase) v.erase

def BuiltinArgs.erase : BuiltinArgs → BuiltinArgs
  | .typeOf x => .typeOf x.erase
  | .typeInfo x => .typeInfo x.erase
  | .struct x => .struct x.erase
  | .field b k => .field b.erase k.erase
  | .ports x => .ports x.erase

def RecordEntry.erase : RecordEntry → RecordEntry
  | .mk f v => .mk f.erase v.erase

/-- The erasure of the base of a record literal, which the recursion needs as its own function. -/
def Expr.eraseBase : Option Expr → Option Expr
  | none => none
  | some b => some b.erase
end

def Stmt.erase : Stmt → Stmt
  | .local _ m n ty v => .local Pos.zero m n.erase (ty.map TypeExpr.erase) v.erase
  | .assign _ t v => .assign Pos.zero t.erase v.erase
  | .connect _ t v => .connect Pos.zero t.erase v.erase
  | .reg _ n ty dm i => .reg Pos.zero n.erase ty.erase (dm.map Ident.erase) (i.map Expr.erase)
  | .wire _ n ty dm => .wire Pos.zero n.erase ty.erase (dm.map Ident.erase)
  | .mem _ n ty d dm => .mem Pos.zero n.erase ty.erase d.erase (dm.map Ident.erase)
  | .input _ n k ty dm => .input Pos.zero n.erase (k.map Expr.erase) ty.erase (dm.map Ident.erase)
  | .output _ n k ty dm =>
    .output Pos.zero n.erase (k.map Expr.erase) ty.erase (dm.map Ident.erase)
  | .inst _ n qs m xs map =>
    .inst Pos.zero n.erase (qs.map Ident.erase) m.erase (xs.map Expr.erase)
      (map.map (·.map DomainBinding.erase))
  | .ret _ v => .ret Pos.zero (v.map Expr.erase)
  | .ctIf _ c y none => .ctIf Pos.zero c.erase (y.map Stmt.erase) none
  | .ctIf _ c y (some n) => .ctIf Pos.zero c.erase (y.map Stmt.erase) (some (n.map Stmt.erase))
  | .ctFor _ i lo hi b => .ctFor Pos.zero i.erase lo.erase hi.erase (b.map Stmt.erase)
  | .block _ b => .block Pos.zero (b.map Stmt.erase)
  | .expr _ v => .expr Pos.zero v.erase
  | .alias _ n ty => .alias Pos.zero n.erase ty.erase

def Param.erase (p : Param) : Param := ⟨Pos.zero, p.mode, p.name.erase, p.ty.erase⟩

def BitRange.erase (r : BitRange) : BitRange := ⟨r.hi.erase, r.lo.map Expr.erase⟩

def StructField.erase (f : StructField) : StructField :=
  ⟨f.name.erase, f.range.map BitRange.erase, f.ty.erase⟩

def Member.erase : Member → Member
  | .field f => .field f.erase
  | .reserved _ r => .reserved Pos.zero r.erase

def Variant.erase (v : Variant) : Variant :=
  ⟨v.name.erase, v.payload.map TypeExpr.erase, v.tag.erase⟩

def Attachment.erase (a : Attachment) : Attachment :=
  ⟨Pos.zero, a.contractQuals.map Ident.erase, a.contract.erase, a.contractArgs.map Expr.erase,
    a.proofQuals.map Ident.erase, a.proof.erase, a.proofArgs.map Expr.erase⟩

def Item.erase : Item → Item
  | .const _ n ty v => .const Pos.zero n.erase ty.erase v.erase
  | .fn _ c n ps r b =>
    .fn Pos.zero c n.erase (ps.map Param.erase) r.erase (b.map Stmt.erase)
  | .module _ n ps ds a b =>
    .module Pos.zero n.erase (ps.map Param.erase) (ds.map (·.map Ident.erase))
      (a.map Attachment.erase) (b.map Stmt.erase)
  | .extern _ n ds _ k b =>
    .extern Pos.zero n.erase (ds.map (·.map Ident.erase)) Pos.zero k (b.map Stmt.erase)
  | .struct _ n ps w ms =>
    .struct Pos.zero n.erase (ps.map Param.erase) (w.map TypeExpr.erase) (ms.map Member.erase)
  | .alias _ n ty => .alias Pos.zero n.erase ty.erase
  | .enum _ n ty vs => .enum Pos.zero n.erase ty.erase (vs.map Variant.erase)
  | .«import» _ d n => .«import» Pos.zero d.erase n.erase
  | .pub _ i => .pub Pos.zero i.erase

namespace ParsePrint

/-! A source identifier that is not a keyword. -/
def validName (s : String) : Bool :=
  match s.toList with
  | c :: cs => Lex.identStart c && cs.all Lex.identChar && !Lex.keywords.contains s
  | [] => false

/-!
A number literal is below this bound. It is irreducible, so that no elaboration step
computes the power.
-/
@[irreducible]
def numberBound : Nat := 2 ^ 65536

/-! A character that a string can hold: no control character except LF, CR, and tab. -/
def printableChar (c : Char) : Bool :=
  !Lex.control c || c == '\n' || c == '\r' || c == '\t'

end ParsePrint

open ParsePrint

/-!
A binder of a pattern: a name that is not `_`. The parser reads `_` as no binder, so a binder
`_` has the AST `none`.
-/
def binderOk : Option Ident → Bool
  | none => true
  | some i => validName i.name && i.name != "_"

/-! The function of a receiver call: a name, or a path whose parts are names (F80). -/
def Callee.printable : Callee → Bool
  | .name m => validName m.name
  | .path _ h t v => h.all (validName ·.name) && validName t.name && validName v.name

/-! A part of a path: a name that is not `_`. -/
def partOk (i : Ident) : Bool := validName i.name && i.name != "_"

/-!
A pattern. A literal is below 2^65536. The first name of a variant pattern is not `_`, because
`_` starts the pattern `_`. A name after a `::` is not `_`, because `E::_` is `S001`.
-/
def Pattern.printable : Pattern → Bool
  | .wild _ | .bool .. => true
  | .int _ _ v => v < numberBound
  | .variant _ h t v bs =>
    h.all partOk && validName t.name && t.name != "_" && validName v.name && v.name != "_" &&
      bs.all binderOk

/-!
A pattern that a list of two or more patterns can hold (ADR 0054): not `_`, and a variant pattern
with no binder.
-/
def Pattern.listed : Pattern → Bool
  | .wild _ => false
  | .variant _ _ _ _ bs => bs.all Option.isNone
  | _ => true

mutual
  def Expr.printable : Expr → Bool
    | .num _ v => v < numberBound
    | .bool .. => true
    | .str _ s => s.toList.all printableChar
    | .name _ n => validName n
    | .unary _ _ a => a.printable
    | .binary _ _ l r => l.printable && r.printable
    | .cond _ c y n => c.printable && y.printable && n.printable
    | .call _ f xs => f.printable && Expr.printableAll xs
    | .index _ b xs => b.printable && !xs.isEmpty && Expr.printableAll xs
    | .field _ b f => b.printable && validName f.name
    | .unit _ => true
    | .tuple _ xs => !xs.isEmpty && Expr.printableAll xs
    | .array _ xs => Expr.printableAll xs
    | .select _ b _ i => b.printable && i < numberBound
    | .arrayType _ t n => t.printable && n.printable
    | .method _ r m xs => r.printable && m.printable && Expr.printableAll xs
    | .fnType _ ps r => FnParam.printableAll ps && r.printable
    | .path _ h t v => h.all (validName ·.name) && validName t.name && validName v.name
    | .«match» _ s arms => s.printable && Arm.printableAll arms
    | .builtin _ a => a.ok && a.printable
    | .range _ b h l => b.printable && h.printable && l.printable
    | .record _ h fs b =>
      h.isHead && h.printable && RecordEntry.printableAll fs && Expr.printableBase b
    | .compr _ i lo hi b => validName i.name && lo.printable && hi.printable && b.printable

  def BuiltinArgs.printable : BuiltinArgs → Bool
    | .typeOf x | .typeInfo x | .struct x | .ports x => x.printable
    | .field b k => b.printable && k.printable

  def Expr.printableAll : List Expr → Bool
    | [] => true
    | x :: xs => x.printable && Expr.printableAll xs

  def TypeExpr.printable : TypeExpr → Bool
    | .name _ n => validName n
    | .index _ b xs => b.printable && !xs.isEmpty && Expr.printableAll xs
    | .unit _ => true
    | .tuple _ ts => !ts.isEmpty && TypeExpr.printableAll ts
    | .array _ t n => t.printable && n.printable
    | .fn _ ps r => FnParam.printableAll ps && r.printable
    | .builtin _ a => a.ok && a.printable
    | .path _ h q n => h.all (validName ·.name) && validName q.name && validName n.name
    | .call _ b xs => b.printable && Expr.printableAll xs

  def TypeExpr.printableAll : List TypeExpr → Bool
    | [] => true
    | t :: ts => t.printable && TypeExpr.printableAll ts

  def FnParam.printable : FnParam → Bool
    | .mk _ t => t.printable

  def FnParam.printableAll : List FnParam → Bool
    | [] => true
    | p :: ps => p.printable && FnParam.printableAll ps

  def Arm.printable : Arm → Bool
    | .mk ps v =>
      !ps.isEmpty && ps.all Pattern.printable && (ps.length == 1 || ps.all Pattern.listed) &&
        v.printable

  def Arm.printableAll : List Arm → Bool
    | [] => true
    | a :: as => a.printable && Arm.printableAll as

  def RecordEntry.printable : RecordEntry → Bool
    | .mk f v => validName f.name && v.printable

  def RecordEntry.printableAll : List RecordEntry → Bool
    | [] => true
    | a :: as => a.printable && RecordEntry.printableAll as

  /-- The base of a record literal, if any, is printable. -/
  def Expr.printableBase : Option Expr → Bool
    | none => true
    | some b => b.printable
end

/-! The form of a port: a scalar name, or a family key or an `as` key that is printable. -/
def PortForm.printable : PortForm Expr → Bool
  | .scalar => true
  | .indexed k | .keyed k => k.printable

/-! An entry of a domain map: both of its names are names. -/
def DomainBinding.printable (b : DomainBinding) : Bool :=
  validName b.formal.name && validName b.actual.name

/-! A domain annotation, or no annotation: its name is a name. -/
def Stmt.domainPrintable : Option Ident → Bool
  | none => true
  | some d => validName d.name

/-! A domain map, or no map. -/
def Stmt.mapPrintable : Option (List DomainBinding) → Bool
  | none => true
  | some bs => bs.all DomainBinding.printable

mutual
  /-- A statement in a body. -/
  def Stmt.printable : Stmt → Bool
    | .local _ _ n ty v => validName n.name && ty.all TypeExpr.printable && v.printable
    | .assign _ t v => t.place && t.printable && v.printable
    | .connect _ t v => t.place && t.printable && v.printable
    | .reg _ n ty dm i =>
      (validName n.name && ty.printable && i.all Expr.printable) && Stmt.domainPrintable dm
    | .wire _ n ty dm => (validName n.name && ty.printable) && Stmt.domainPrintable dm
    | .mem _ n ty d dm =>
      (validName n.name && ty.printable && d.printable) && Stmt.domainPrintable dm
    | .input _ n k ty dm =>
      (validName n.name && k.printable && ty.printable) && Stmt.domainPrintable dm
    | .output _ n k ty dm =>
      (validName n.name && k.printable && ty.printable) && Stmt.domainPrintable dm
    | .inst _ n qs m xs map =>
      validName n.name && qs.length ≤ 2 && qs.all (validName ·.name) && validName m.name &&
        Expr.printableAll xs && Stmt.mapPrintable map
    | .ret _ v => v.all Expr.printable
    | .ctIf _ c y none => c.printable && Stmt.printableAll y
    | .ctIf _ c y (some n) =>
      c.printable && Stmt.printableAll y && Stmt.printableAll n
    | .ctFor _ i lo hi b =>
      validName i.name && lo.printable && hi.printable && Stmt.printableAll b
    | .block _ b => Stmt.printableAll b
    | .expr _ v => v.printable
    | .alias _ n ty => validName n.name && ty.printable

  def Stmt.printableAll : List Stmt → Bool
    | [] => true
    | s :: ss => s.printable && Stmt.printableAll ss
end

/-!
A parameter mode. A module parameter or a struct parameter (`static`) has `comptime`. A function
parameter has at most one mark, `comptime` or `mut`.
-/
def ParamMode.printable (static : Bool) : ParamMode → Bool
  | .none => !static
  | .comptime => true
  | .mut => !static

def Param.printable (static : Bool) (p : Param) : Bool :=
  p.mode.printable static && validName p.name.name && p.ty.printable

def Variant.printable (v : Variant) : Bool :=
  validName v.name.name && v.payload.all TypeExpr.printable && v.tag.printable

/-! An item that can follow `pub`: each item but an import and a `pub` item. -/
def Item.plain : Item → Bool
  | .«import» .. | .pub .. => false
  | _ => true

/-! A path of an attachment has at most three parts, as the module of an `instance` does. -/
def Attachment.printable (a : Attachment) : Bool :=
  a.contractQuals.length ≤ 2 && a.contractQuals.all (validName ·.name) &&
    validName a.contract.name && Expr.printableAll a.contractArgs &&
    a.proofQuals.length ≤ 2 && a.proofQuals.all (validName ·.name) && validName a.proof.name &&
    Expr.printableAll a.proofArgs

/-! A bit range with printable bounds. -/
def BitRange.printable (r : BitRange) : Bool := r.hi.printable && r.lo.all Expr.printable

/-!
A member that the parser can give in a struct with a word type (`layout`) or without one (ADR
0057). In a layout record each member states its bits, and a field is not named `_`, because the
parser reads `_[` as reserved bits. Without a word type, no member states bits.
-/
def Member.printable (layout : Bool) : Member → Bool
  | .field f => validName f.name.name && f.ty.printable &&
    match f.range with
    | none => !layout
    | some r => layout && f.name.name != "_" && r.printable
  | .reserved _ r => layout && r.printable

def Item.printable : Item → Bool
  | .const _ n ty v => validName n.name && ty.printable && v.printable
  | .fn _ _ n ps r b => validName n.name && ps.all (Param.printable false) && r.printable
      && Stmt.printableAll b
  | .module _ n ps ds a b => validName n.name && ps.all (Param.printable true)
      && ds.all (fun ds => ds.all (validName ·.name))
      && Stmt.printableAll b && a.all Attachment.printable
  | .extern _ n ds _ k b => validName n.name
      && ds.all (fun ds => ds.all (validName ·.name))
      && k.toList.all printableChar && Stmt.printableAll b && (Parse.externPorts b).isNone
  | .struct _ n ps w ms => validName n.name && ps.all (Param.printable true)
      && w.all TypeExpr.printable && ms.all (Member.printable w.isSome)
  | .alias _ n ty => validName n.name && ty.printable
  | .enum _ n ty vs => validName n.name && ty.printable && vs.all Variant.printable
  | .«import» _ d n => validName d.name && validName n.name
  | .pub _ i => i.plain && i.printable

namespace ParsePrint

/-! The precondition of `parse_print`: an AST that the parser can give. -/
def Printable (items : List Item) : Prop := items.all Item.printable = true

instance (items : List Item) : Decidable (Printable items) :=
  inferInstanceAs (Decidable (_ = true))

end ParsePrint

/-!
These two induction principles follow the cases of `Expr.erase` and `TypeExpr.erase`. The
principle for an expression has no hypothesis for a type expression in it. The principle for a
type expression has no hypothesis for an expression in it. A proof that needs both hypotheses
uses `Expr.erase.mutual_induct`, or an induction on the number of tokens.
-/

theorem Expr.ind (motive : Expr → Prop)
    (case1 : ∀ pos v, motive (.num pos v))
    (case2 : ∀ pos v, motive (.bool pos v))
    (case3 : ∀ pos v, motive (.str pos v))
    (case4 : ∀ pos n, motive (.name pos n))
    (case5 : ∀ pos op a, motive a → motive (.unary pos op a))
    (case6 : ∀ pos op l r, motive l → motive r → motive (.binary pos op l r))
    (case7 : ∀ pos c y n, motive c → motive y → motive n → motive (.cond pos c y n))
    (case8 : ∀ pos f xs, motive f → (∀ x ∈ xs, motive x) → motive (.call pos f xs))
    (case9 : ∀ pos b xs, motive b → (∀ x ∈ xs, motive x) → motive (.index pos b xs))
    (case10 : ∀ pos b f, motive b → motive (.field pos b f))
    (case11 : ∀ pos, motive (.unit pos))
    (case12 : ∀ pos xs, (∀ x ∈ xs, motive x) → motive (.tuple pos xs))
    (case13 : ∀ pos xs, (∀ x ∈ xs, motive x) → motive (.array pos xs))
    (case14 : ∀ pos b litPos i, motive b → motive (.select pos b litPos i))
    (case15 : ∀ pos t n, motive n → motive (.arrayType pos t n))
    (case16 : ∀ pos r m xs, motive r → (∀ x ∈ xs, motive x) → motive (.method pos r m xs))
    (case17 : ∀ pos ps r, motive (.fnType pos ps r))
    (case18 : ∀ pos h t v, motive (.path pos h t v))
    (case19 : ∀ pos s arms, motive s → (∀ q v, Arm.mk q v ∈ arms → motive v) →
      motive (.match pos s arms))
    (case20 : ∀ pos a, (∀ x ∈ a.list, motive x) → motive (.builtin pos a))
    (case21 : ∀ pos b h l, motive b → motive h → motive l → motive (.range pos b h l))
    (case22 : ∀ pos h fs b, motive h → (∀ f v, RecordEntry.mk f v ∈ fs → motive v) →
      (∀ x, b = some x → motive x) → motive (.record pos h fs b))
    (case23 : ∀ pos i lo hi b, motive lo → motive hi → motive b → motive (.compr pos i lo hi b))
    (e : Expr) : motive e :=
  Expr.erase.induct motive (fun o => ∀ x, o = some x → motive x)
    (fun r => ∀ f v, r = .mk f v → motive v)
    (fun a => ∀ x ∈ a.list, motive x)
    (fun a => ∀ q v, a = .mk q v → motive v) (fun _ => True)
    (fun _ => True) case1 case2 case3 case4 case5 case6
    case7 case8 case9 case10 case11 case12 case13 case14 (fun p t n _ ih => case15 p t n ih)
    case16 (fun p ps r _ _ => case17 p ps r) case18
    (fun p s arms ihs ih => case19 p s arms ihs fun q v h => ih _ h q v rfl) case20 case21
    (fun p h fs b ihh ih ihb => case22 p h fs b ihh (fun f v hm => ih _ hm f v rfl) ihb) case23
    (fun _ h => by cases h) (fun _ ih _ h => by cases h; exact ih)
    (fun _ _ ih _ _ h => by cases h; exact ih)
    (fun _ ih _ h => by simp only [BuiltinArgs.list, List.mem_singleton] at h; exact h ▸ ih)
    (fun _ ih _ h => by simp only [BuiltinArgs.list, List.mem_singleton] at h; exact h ▸ ih)
    (fun _ ih _ h => by simp only [BuiltinArgs.list, List.mem_singleton] at h; exact h ▸ ih)
    (fun _ _ ihb ihk _ h => by
      simp only [BuiltinArgs.list, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption)
    (fun _ ih _ h => by simp only [BuiltinArgs.list, List.mem_singleton] at h; exact h ▸ ih)
    (fun _ _ ih _ _ h => by cases h; exact ih) (fun _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) e

theorem TypeExpr.ind (motive : TypeExpr → Prop)
    (case1 : ∀ pos n, motive (.name pos n))
    (case2 : ∀ pos b xs, motive b → motive (.index pos b xs))
    (case3 : ∀ pos, motive (.unit pos))
    (case4 : ∀ pos ts, (∀ x ∈ ts, motive x) → motive (.tuple pos ts))
    (case5 : ∀ pos t n, motive t → motive (.array pos t n))
    (case6 : ∀ pos ps r, (∀ m t, FnParam.mk m t ∈ ps → motive t) → motive r →
      motive (.fn pos ps r))
    (case7 : ∀ pos a, motive (.builtin pos a))
    (case8 : ∀ pos h q n, motive (.path pos h q n))
    (case9 : ∀ pos b xs, motive b → motive (.call pos b xs)) (t : TypeExpr) : motive t :=
  TypeExpr.erase.induct (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
    (fun _ => True)
    (fun p => ∀ m t, p = .mk m t → motive t) motive
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) trivial (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ ih _ _ h => by cases h; exact ih) case1 (fun p b xs ih _ => case2 p b xs ih) case3
    case4 (fun p t n ih _ => case5 p t n ih)
    (fun p ps r ih ihr => case6 p ps r (fun m t h => ih _ h m t rfl) ihr)
    (fun p a _ => case7 p a) case8 (fun p b xs ih _ => case9 p b xs ih) t

@[simp] theorem PortForm.map_map (f : α → β) (g : β → γ) (k : PortForm α) :
    (k.map f).map g = k.map (g ∘ f) := by
  cases k <;> rfl

@[simp] theorem PortForm.index?_map (f : α → β) (k : PortForm α) :
    (k.map f).index? = k.index?.map f := by
  cases k <;> rfl

/-! The erasure is idempotent. -/

@[simp] theorem Ident.erase_name (i : Ident) : i.erase.name = i.name := rfl
@[simp] theorem Ident.erase_erase (i : Ident) : i.erase.erase = i.erase := rfl

@[simp] theorem Ident.map_erase_erase (h : Option Ident) :
    (h.map Ident.erase).map Ident.erase = h.map Ident.erase := by
  cases h <;> rfl

@[simp] theorem Ident.erase_comp_erase : (Ident.erase ∘ Ident.erase) = Ident.erase := rfl

@[simp] theorem Callee.erase_erase (m : Callee) : m.erase.erase = m.erase := by
  cases m <;> simp [Callee.erase]

@[simp] theorem Callee.print_erase (m : Callee) : m.erase.print = m.print := by
  cases m with
  | name => rfl
  | path p h t v => cases h <;> rfl

@[simp] theorem Callee.printable_erase (m : Callee) : m.erase.printable = m.printable := by
  cases m with
  | name => rfl
  | path p h t v => cases h <;> rfl

@[simp] theorem Pattern.erase_erase (q : Pattern) : q.erase.erase = q.erase := by
  cases q <;> simp [Pattern.erase, List.map_map, Function.comp_def, Option.map_map]

private theorem erase_erase_all :
    (∀ e : Expr, e.erase.erase = e.erase) ∧
      (∀ o : Option Expr, Expr.eraseBase (Expr.eraseBase o) = Expr.eraseBase o) ∧
      (∀ r : RecordEntry, r.erase.erase = r.erase) ∧
      (∀ a : BuiltinArgs, a.erase.erase = a.erase) ∧
      (∀ a : Arm, a.erase.erase = a.erase) ∧ (∀ p : FnParam, p.erase.erase = p.erase) ∧
      ∀ t : TypeExpr, t.erase.erase = t.erase := by
  apply Expr.erase.mutual_induct <;> intros <;>
    simp_all [Expr.erase, BuiltinArgs.erase, TypeExpr.erase, FnParam.erase, Arm.erase,
      RecordEntry.erase, Expr.eraseBase, List.map_map]

@[simp] theorem Expr.erase_erase (e : Expr) : e.erase.erase = e.erase := erase_erase_all.1 e

@[simp] theorem TypeExpr.erase_erase (t : TypeExpr) : t.erase.erase = t.erase :=
  erase_erase_all.2.2.2.2.2.2 t

/-! The erasure of the base of a record literal erases the expression in it. -/
@[simp] theorem Expr.eraseBase_eq (b : Option Expr) : Expr.eraseBase b = b.map Expr.erase := by
  cases b <;> simp [Expr.eraseBase]

@[simp] theorem BuiltinArgs.builtin_erase (a : BuiltinArgs) : a.erase.builtin = a.builtin := by
  cases a <;> simp [BuiltinArgs.erase, BuiltinArgs.builtin]

@[simp] theorem BuiltinArgs.list_erase (a : BuiltinArgs) :
    a.erase.list = a.list.map Expr.erase := by
  cases a <;> simp [BuiltinArgs.erase, BuiltinArgs.list]

@[simp] theorem DomainBinding.erase_erase (b : DomainBinding) : b.erase.erase = b.erase := rfl

@[simp] theorem Stmt.erase_erase (s : Stmt) : s.erase.erase = s.erase := by
  induction s using Stmt.erase.induct <;>
    simp_all [Stmt.erase, List.map_map, Option.map_map, Function.comp_def]

@[simp] theorem Param.erase_erase (p : Param) : p.erase.erase = p.erase := by
  simp [Param.erase]

@[simp] theorem BitRange.erase_erase (r : BitRange) : r.erase.erase = r.erase := by
  simp [BitRange.erase, Option.map_map, Function.comp_def]

@[simp] theorem StructField.erase_erase (f : StructField) : f.erase.erase = f.erase := by
  simp [StructField.erase, Option.map_map, Function.comp_def]

@[simp] theorem Member.erase_erase (m : Member) : m.erase.erase = m.erase := by
  cases m <;> simp [Member.erase]

@[simp] theorem Variant.erase_erase (v : Variant) : v.erase.erase = v.erase := by
  simp [Variant.erase, List.map_map, Function.comp_def]

@[simp] theorem Attachment.erase_erase (a : Attachment) : a.erase.erase = a.erase := by
  simp [Attachment.erase, List.map_map, Function.comp_def]

@[simp] theorem Item.erase_erase (i : Item) : i.erase.erase = i.erase := by
  induction i <;> simp_all [Item.erase, List.map_map, Option.map_map, Function.comp_def]

/-! The printer ignores positions, so the text of an AST is the text of its erasure. -/

@[simp] theorem Expr.level_erase (e : Expr) : e.erase.level = e.level := by
  cases e <;> simp [Expr.erase, Expr.level]

theorem Pattern.binderText_erase (o : Option Ident) :
    Pattern.binderText (o.map Ident.erase) = Pattern.binderText o := by
  cases o <;> rfl

@[simp] theorem Print.headText_erase (h : Option Ident) :
    Print.headText (h.map Ident.erase) = Print.headText h := by
  cases h <;> rfl

theorem Pattern.print_erase (q : Pattern) : q.erase.print = q.print := by
  cases q <;> simp [Pattern.erase, Pattern.print, List.map_map, Function.comp_def,
    Pattern.binderText_erase]

theorem Expr.numLead_erase (e : Expr) : e.erase.numLead = e.numLead := by
  induction e using Expr.ind with
  | case8 p f xs ihf _ => cases f <;> simp_all [Expr.erase, Expr.numLead]
  | _ => simp_all [Expr.erase, Expr.numLead]

/-! The erasure keeps the context of the operand of a unary operator. -/
@[simp] theorem UnOp.argLevel_erase (op : UnOp) (a : Expr) :
    op.argLevel a.erase = op.argLevel a := by
  unfold UnOp.argLevel
  rw [Expr.numLead_erase]
  cases a <;> simp [Expr.erase]

@[simp] theorem Expr.isHead_erase (e : Expr) : e.erase.isHead = e.isHead := by
  induction e using Expr.ind with
  | case9 p b xs ihb _ => simp [Expr.erase, Expr.isHead, ihb]
  | _ => simp [Expr.erase, Expr.isHead]

@[simp] theorem Expr.short_erase (f : String) (e : Expr) : e.erase.short f = e.short f := by
  cases e <;> simp [Expr.erase, Expr.short]

@[simp] theorem Expr.bare_erase (e : Expr) : e.erase.bare = e.bare := by
  induction e using Expr.ind with
  | _ => simp_all [Expr.erase, Expr.bare]

@[simp] theorem Expr.boundLevel_erase (e : Expr) : e.erase.boundLevel = e.boundLevel := by
  simp [Expr.boundLevel]

private theorem print_erase_all :
    (∀ e : Expr, ∀ c, e.erase.print c = e.print c) ∧
      (∀ o : Option Expr, ∀ x, o = some x → ∀ c, x.erase.print c = x.print c) ∧
      (∀ r : RecordEntry, r.erase.print = r.print) ∧
      (∀ a : BuiltinArgs, a.erase.print = a.print) ∧ (∀ a : Arm, a.erase.print = a.print) ∧
      (∀ p : FnParam, p.erase.print = p.print) ∧ ∀ t : TypeExpr, t.erase.print = t.print := by
  apply Expr.erase.mutual_induct
  case case22 =>
    intro p h fs b ihh ih ihb c
    have hm : List.map (fun x => x.erase.print) fs = List.map RecordEntry.print fs :=
      List.map_congr_left fun x hx => ih x hx
    simp only [Expr.erase]
    conv => lhs; rw [Expr.print.eq_def]
    conv => rhs; rw [Expr.print.eq_def]
    cases b with
    | none =>
      simp only [Expr.eraseBase, Expr.level, ihh, List.map_map, Function.comp_def, hm] <;> rfl
    | some b =>
      simp only [Expr.eraseBase, Expr.level, ihh, List.map_map, Function.comp_def, hm,
        ihb b rfl 0] <;> rfl
  case case24 => intro x h; cases h
  case case25 => intro b ih x h c; cases h; exact ih c
  case case26 =>
    intro f v ih
    simp only [RecordEntry.erase, RecordEntry.print, ih, Ident.erase_name, Expr.short_erase]
  case case19 =>
    intro p s arms ihs ih c
    have hm : List.map (fun x => x.erase.print) arms = List.map Arm.print arms :=
      List.map_congr_left fun x hx => ih x hx
    simp only [Expr.erase]
    conv => lhs; rw [Expr.print.eq_def]
    conv => rhs; rw [Expr.print.eq_def]
    simp only [Expr.level, ihs, List.map_map, Function.comp_def, hm] <;> rfl
  case case32 =>
    intro q v ih
    simp [Arm.erase, Arm.print, ih, Pattern.print_erase, List.map_map, Function.comp_def]
  case case8 =>
    intro p f xs ihf ih c
    have hm : List.map (fun x => Expr.print 0 x.erase) xs = List.map (Expr.print 0) xs :=
      List.map_congr_left fun x hx => ih x hx 0
    simp only [Expr.erase]
    conv => lhs; rw [Expr.print.eq_def]
    conv => rhs; rw [Expr.print.eq_def]
    simp only [Expr.level, ihf, List.map_map, Function.comp_def, hm]
    cases f <;> simp only [Expr.erase] <;> rfl
  case case9 =>
    intro p f xs ihf ih c
    have hm : List.map (fun x => Expr.print 0 x.erase) xs = List.map (Expr.print 0) xs :=
      List.map_congr_left fun x hx => ih x hx 0
    simp only [Expr.erase]
    conv => lhs; rw [Expr.print.eq_def]
    conv => rhs; rw [Expr.print.eq_def]
    simp only [Expr.level, ihf, List.map_map, Function.comp_def, hm] <;> rfl
  case case16 =>
    intro p r m xs ihr ih c
    have hm : List.map (fun x => Expr.print 0 x.erase) xs = List.map (Expr.print 0) xs :=
      List.map_congr_left fun x hx => ih x hx 0
    simp only [Expr.erase]
    conv => lhs; rw [Expr.print.eq_def]
    conv => rhs; rw [Expr.print.eq_def]
    simp only [Expr.level, ihr, List.map_map, Function.comp_def, hm, Callee.print_erase] <;> rfl
  case case12 | case13 =>
    intro p xs ih c
    have hm : List.map (fun x => Expr.print 0 x.erase) xs = List.map (Expr.print 0) xs :=
      List.map_congr_left fun x hx => ih x hx 0
    simp only [Expr.erase]
    conv => lhs; rw [Expr.print.eq_def]
    conv => rhs; rw [Expr.print.eq_def]
    simp only [Expr.level, List.map_map, Function.comp_def, hm, List.length_map] <;> rfl
  case case20 =>
    intro p a ih c
    simp only [Expr.erase]
    conv => lhs; rw [Expr.print.eq_def]
    conv => rhs; rw [Expr.print.eq_def]
    simp only [Expr.level, BuiltinArgs.builtin_erase, ih] <;> rfl
  case case27 | case28 | case29 | case30 | case31 =>
    intros
    simp_all [BuiltinArgs.erase, BuiltinArgs.print]
  case case17 =>
    intro p ps r ih ihr c
    have hm : List.map (fun x => x.erase.print) ps = List.map FnParam.print ps :=
      List.map_congr_left fun x hx => ih x hx
    simp only [Expr.erase]
    conv => lhs; rw [Expr.print.eq_def]
    conv => rhs; rw [Expr.print.eq_def]
    simp only [Expr.level, ihr, List.map_map, Function.comp_def, hm] <;> rfl
  case case33 =>
    intro m t ih
    simp [FnParam.erase, FnParam.print, ih]
  case case35 | case42 =>
    intro p b xs ihb ih
    have hm : List.map (fun x => Expr.print 0 x.erase) xs = List.map (Expr.print 0) xs :=
      List.map_congr_left fun x hx => ih x hx 0
    simp only [TypeExpr.erase]
    conv => lhs; rw [TypeExpr.print.eq_def]
    conv => rhs; rw [TypeExpr.print.eq_def]
    simp only [List.map_map, Function.comp_def, hm, ihb]
    cases b <;> simp only [TypeExpr.erase] <;> rfl
  case case37 =>
    intro p ts ih
    have hm : List.map (fun t => t.erase.print) ts = List.map TypeExpr.print ts :=
      List.map_congr_left fun t ht => ih t ht
    simp [TypeExpr.erase, TypeExpr.print, List.map_map, Function.comp_def, hm]
  case case39 =>
    intro p ps r ih ihr
    have hm : List.map (fun x => x.erase.print) ps = List.map FnParam.print ps :=
      List.map_congr_left fun x hx => ih x hx
    simp [TypeExpr.erase, TypeExpr.print, List.map_map, Function.comp_def, hm, ihr]
  case case34 | case36 | case38 =>
    intros
    simp_all [TypeExpr.erase, TypeExpr.print]
  case case40 =>
    intro p a ih
    simp [TypeExpr.erase, TypeExpr.print, ih]
  case case41 =>
    intros
    simp [TypeExpr.erase, TypeExpr.print]
  all_goals
    intros
    simp only [Expr.erase]
    conv => lhs; rw [Expr.print.eq_def]
    conv => rhs; rw [Expr.print.eq_def]
    simp_all [Expr.level, UnOp.argLevel_erase] <;> rfl

theorem Expr.print_erase (e : Expr) : ∀ c, e.erase.print c = e.print c :=
  print_erase_all.1 e

theorem TypeExpr.print_erase (t : TypeExpr) : t.erase.print = t.print :=
  print_erase_all.2.2.2.2.2.2 t

theorem Stmt.lines_erase (l : List Stmt) (h : ∀ s ∈ l, ∀ d, s.erase.print d = s.print d) :
    ∀ d, Stmt.lines d (l.map Stmt.erase) = Stmt.lines d l := by
  induction l with
  | nil => intro d; rfl
  | cons s ss ih =>
    intro d
    simp only [List.map, Stmt.lines]
    rw [h s (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem Stmt.body_erase (l : List Stmt) (h : ∀ s ∈ l, ∀ d, s.erase.print d = s.print d) :
    ∀ d, Stmt.body d (l.map Stmt.erase) = Stmt.body d l := by
  intro d
  cases l with
  | nil => rfl
  | cons s ss =>
    simp only [List.map, Stmt.body]
    rw [← List.map_cons, Stmt.lines_erase _ h]

@[simp] theorem Print.portText_erase (k : PortForm Expr) (ty : String) :
    Print.portText (k.map Expr.erase) ty = Print.portText k ty := by
  cases k <;> simp [Print.portText, PortForm.map, Expr.print_erase]

@[simp] theorem Print.domainText_erase (d : Option Ident) :
    Print.domainText (d.map Ident.erase) = Print.domainText d := by
  cases d <;> rfl

@[simp] theorem Print.mapText_erase (map : Option (List DomainBinding)) :
    Print.mapText (map.map (·.map DomainBinding.erase)) = Print.mapText map := by
  rcases map with _ | _ | ⟨b, bs⟩ <;>
    simp [Print.mapText, DomainBinding.erase, Ident.erase, List.map_map, Function.comp_def]

@[simp] theorem Expr.isWild_erase (e : Expr) : e.erase.isWild = e.isWild := by
  cases e <;> simp [Expr.erase, Expr.isWild]

@[simp] theorem Print.resetText_erase (i : Option Expr) :
    Print.resetText (i.map Expr.erase) = Print.resetText i := by
  cases i <;> simp [Print.resetText, Expr.print_erase]

theorem Stmt.print_erase (s : Stmt) : ∀ d, s.erase.print d = s.print d := by
  induction s using Stmt.erase.induct with
  | case10 _ v => intro d; cases v <;> simp [Stmt.erase, Stmt.print, Expr.print_erase]
  | _ => intro d; simp_all [Stmt.erase, Stmt.print, Expr.print_erase, TypeExpr.print_erase,
      List.map_map, Function.comp_def, Stmt.body_erase, Print.portWith]

theorem Param.print_erase (p : Param) : p.erase.print = p.print := by
  simp only [Param.erase, Param.print, TypeExpr.print_erase, Ident.erase_name]

theorem BitRange.print_erase (r : BitRange) : r.erase.print = r.print := by
  obtain ⟨h, l⟩ := r
  cases l <;> simp [BitRange.erase, BitRange.print, Expr.print_erase]

theorem StructField.print_erase (f : StructField) : f.erase.print = f.print := by
  obtain ⟨n, r, t⟩ := f
  cases r <;> simp [StructField.erase, StructField.print, TypeExpr.print_erase, Ident.erase_name,
    BitRange.print_erase]

theorem Member.print_erase (m : Member) : m.erase.print = m.print := by
  cases m <;> simp [Member.erase, Member.print, StructField.print_erase, BitRange.print_erase]

theorem Variant.print_erase (v : Variant) : v.erase.print = v.print := by
  simp [Variant.erase, Variant.print, Expr.print_erase, TypeExpr.print_erase, List.map_map,
    Function.comp_def]

theorem Attachment.print_erase (a : Attachment) : a.erase.print = a.print := by
  simp [Attachment.erase, Attachment.print, Print.pathText, Expr.print_erase, List.map_map,
    Function.comp_def]

theorem Item.print_erase (i : Item) : i.erase.print = i.print := by
  induction i with
  | module _ _ _ ds a _ =>
    cases ds <;> cases a <;> simp [Item.erase, Item.print, Param.print_erase, List.map_map,
      Function.comp_def, Stmt.body_erase, Stmt.print_erase, Attachment.print_erase]
  | extern _ _ ds _ _ _ =>
    cases ds <;> simp [Item.erase, Item.print, List.map_map, Function.comp_def, Stmt.body_erase,
      Stmt.print_erase]
  | pub _ i ih => simp [Item.erase, Item.print, ih]
  | struct _ _ _ w _ =>
    cases w <;> simp [Item.erase, Item.print, TypeExpr.print_erase, Param.print_erase,
      Member.print_erase, List.map_map, Function.comp_def]
  | _ =>
    simp [Item.erase, Item.print, Expr.print_erase, TypeExpr.print_erase,
      Param.print_erase, Variant.print_erase, List.map_map,
      Function.comp_def, Stmt.body_erase, Stmt.print_erase]

theorem Print.print_erase (items : List Item) :
    Print.print (items.map Item.erase) = Print.print items := by
  simp [Print.print, List.map_map, Function.comp_def, Item.print_erase]

/-! `Printable` ignores positions. -/

@[simp] theorem Expr.place_erase (e : Expr) : e.erase.place = e.place := by
  induction e using Expr.ind with
  | case20 p a ih =>
    cases a <;> simp_all [Expr.erase, BuiltinArgs.erase, BuiltinArgs.list, Expr.place]
  | _ => simp_all [Expr.erase, Expr.place]

@[simp] theorem BuiltinArgs.ok_erase (a : BuiltinArgs) : a.erase.ok = a.ok := by
  cases a <;> simp [BuiltinArgs.erase, BuiltinArgs.ok]

private theorem all_congr_mem {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l <;> simp_all

theorem Expr.printableAll_eq (xs : List Expr) :
    Expr.printableAll xs = xs.all Expr.printable := by
  induction xs <;> simp_all [Expr.printableAll]

theorem TypeExpr.printableAll_eq (ts : List TypeExpr) :
    TypeExpr.printableAll ts = ts.all TypeExpr.printable := by
  induction ts <;> simp_all [TypeExpr.printableAll]

theorem FnParam.printableAll_eq (ps : List FnParam) :
    FnParam.printableAll ps = ps.all FnParam.printable := by
  induction ps <;> simp_all [FnParam.printableAll]

theorem Arm.printableAll_eq (as : List Arm) :
    Arm.printableAll as = as.all Arm.printable := by
  induction as <;> simp_all [Arm.printableAll]

/-! The base of a record literal is printable when it is none or a printable expression. -/
theorem Expr.printableBase_eq (b : Option Expr) : Expr.printableBase b = b.all Expr.printable := by
  cases b <;> simp [Expr.printableBase]

theorem RecordEntry.printableAll_eq (fs : List RecordEntry) :
    RecordEntry.printableAll fs = fs.all RecordEntry.printable := by
  induction fs <;> simp_all [RecordEntry.printableAll]

@[simp] theorem Pattern.listed_erase (q : Pattern) : q.erase.listed = q.listed := by
  cases q <;> simp [Pattern.erase, Pattern.listed, List.all_map, Function.comp_def]

@[simp] theorem Pattern.printable_erase (q : Pattern) : q.erase.printable = q.printable := by
  cases q with
  | variant _ h t v bs =>
    have : ∀ o : Option Ident, binderOk (o.map Ident.erase) = binderOk o := by
      intro o; cases o <;> rfl
    cases h <;> simp [Pattern.erase, Pattern.printable, List.all_map, Function.comp_def, this,
      partOk]
  | _ => rfl

@[simp] theorem PortForm.map_ofIndex (f : α → β) (k : Option α) :
    (PortForm.ofIndex k).map f = .ofIndex (k.map f) := by
  cases k <;> rfl

theorem Stmt.printableAll_eq (ss : List Stmt) :
    Stmt.printableAll ss = ss.all Stmt.printable := by
  induction ss <;> simp_all [Stmt.printableAll]

private theorem printable_erase_all :
    (∀ e : Expr, e.erase.printable = e.printable) ∧
      ∀ t : TypeExpr, t.erase.printable = t.printable := by
  suffices h : (∀ e : Expr, e.erase.printable = e.printable) ∧
      (∀ o : Option Expr, Expr.printableBase (Expr.eraseBase o) = Expr.printableBase o) ∧
      (∀ r : RecordEntry, r.erase.printable = r.printable) ∧
      (∀ a : BuiltinArgs, a.erase.printable = a.printable) ∧
      (∀ a : Arm, a.erase.printable = a.printable) ∧
      (∀ p : FnParam, p.erase.printable = p.printable) ∧
      ∀ t : TypeExpr, t.erase.printable = t.printable from ⟨h.1, h.2.2.2.2.2.2⟩
  apply Expr.erase.mutual_induct
  case case22 =>
    intro p h fs b ihh ih ihb
    simp only [Expr.erase, Expr.printable, ihh, ihb, RecordEntry.printableAll_eq, List.all_map,
      Function.comp_def, Expr.isHead_erase]
    rw [all_congr_mem ih]
  case case24 => simp only [Expr.eraseBase, Expr.printableBase]
  case case25 => intro b ih; simp only [Expr.eraseBase, Expr.printableBase, ih]
  case case26 =>
    intro f v ih
    simp only [RecordEntry.erase, RecordEntry.printable, ih, Ident.erase_name]
  case case19 =>
    intro p s arms ihs ih
    simp only [Expr.erase, Expr.printable, ihs, Arm.printableAll_eq, List.all_map,
      Function.comp_def]
    rw [all_congr_mem ih]
  case case32 =>
    intro q v ih
    simp only [Arm.erase, Arm.printable, ih, Pattern.printable_erase, Pattern.listed_erase,
      List.length_map, List.isEmpty_map, List.all_map, Function.comp_def]
  case case17 =>
    intro p ps r ih ihr
    simp only [Expr.erase, Expr.printable, ihr, FnParam.printableAll_eq, List.all_map,
      Function.comp_def]
    rw [all_congr_mem ih]
  case case33 =>
    intro m t ih
    simp only [FnParam.erase, FnParam.printable, ih]
  case case39 =>
    intro p ps r ih ihr
    simp only [TypeExpr.erase, TypeExpr.printable, ihr, FnParam.printableAll_eq, List.all_map,
      Function.comp_def]
    rw [all_congr_mem ih]
  case case8 | case9 =>
    intro p f xs ihf ih
    simp only [Expr.erase, Expr.printable, ihf, Expr.printableAll_eq, List.all_map,
      Function.comp_def, List.isEmpty_map]
    rw [all_congr_mem ih]
  case case16 =>
    intro p r m xs ihr ih
    simp only [Expr.erase, Expr.printable, ihr, Expr.printableAll_eq, List.all_map,
      Function.comp_def, Callee.printable_erase]
    rw [all_congr_mem ih]
  case case12 | case13 =>
    intro p xs ih
    simp only [Expr.erase, Expr.printable, Expr.printableAll_eq, List.all_map,
      Function.comp_def, List.isEmpty_map]
    rw [all_congr_mem ih]
  case case20 =>
    intro p a ih
    simp only [Expr.erase, Expr.printable, BuiltinArgs.ok_erase, ih]
  case case27 | case28 | case29 | case30 | case31 =>
    intros
    simp_all [BuiltinArgs.erase, BuiltinArgs.printable]
  case case35 | case42 =>
    intro p b xs ihb ih
    simp only [TypeExpr.erase, TypeExpr.printable, ihb, Expr.printableAll_eq, List.all_map,
      Function.comp_def, List.isEmpty_map]
    rw [all_congr_mem ih]
  case case37 =>
    intro p ts ih
    simp only [TypeExpr.erase, TypeExpr.printable, TypeExpr.printableAll_eq, List.all_map,
      Function.comp_def, List.isEmpty_map]
    rw [all_congr_mem ih]
  case case40 =>
    intro p a ih
    simp only [TypeExpr.erase, TypeExpr.printable, BuiltinArgs.ok_erase, ih]
  case case41 =>
    intro p h q n
    cases h <;> simp [TypeExpr.erase, TypeExpr.printable]
  case case18 =>
    intro p h t v
    cases h <;> simp [Expr.erase, Expr.printable]
  all_goals intros; simp_all [Expr.erase, Expr.printable, TypeExpr.erase, TypeExpr.printable]

@[simp] theorem Expr.printable_erase (e : Expr) : e.erase.printable = e.printable :=
  printable_erase_all.1 e

@[simp] theorem TypeExpr.printable_erase (t : TypeExpr) : t.erase.printable = t.printable :=
  printable_erase_all.2 t

@[simp] theorem BuiltinArgs.print_eq (a : BuiltinArgs) : a.print = a.list.map (Expr.print 0) := by
  cases a <;> simp [BuiltinArgs.print, BuiltinArgs.list]

@[simp] theorem BuiltinArgs.printable_eq (a : BuiltinArgs) :
    a.printable = a.list.all Expr.printable := by
  cases a <;> simp [BuiltinArgs.printable, BuiltinArgs.list]

@[simp] theorem DomainBinding.printable_erase (b : DomainBinding) :
    b.erase.printable = b.printable := rfl

@[simp] theorem Stmt.domainPrintable_erase (d : Option Ident) :
    Stmt.domainPrintable (d.map Ident.erase) = Stmt.domainPrintable d := by
  cases d <;> rfl

@[simp] theorem Stmt.mapPrintable_erase (map : Option (List DomainBinding)) :
    Stmt.mapPrintable (map.map (·.map DomainBinding.erase)) = Stmt.mapPrintable map := by
  rcases map with _ | bs
  · rfl
  · simp [Stmt.mapPrintable, List.all_map, Function.comp_def]

@[simp] theorem Stmt.printable_erase (s : Stmt) :
    s.erase.printable = s.printable := by
  induction s using Stmt.erase.induct with
  | case11 _ c y ih =>
    simp only [Stmt.erase, Stmt.printable, Expr.printable_erase, Stmt.printableAll_eq,
      List.all_map, Function.comp_def]
    rw [all_congr_mem ih]
  | case12 _ c y n ihy ihn =>
    simp only [Stmt.erase, Stmt.printable, Expr.printable_erase, Stmt.printableAll_eq,
      List.all_map, Function.comp_def]
    rw [all_congr_mem ihy, all_congr_mem ihn]
  | case13 _ i lo hi b ih =>
    simp only [Stmt.erase, Stmt.printable, Expr.printable_erase, Stmt.printableAll_eq,
      List.all_map, Function.comp_def, Ident.erase_name]
    rw [all_congr_mem ih]
  | case14 _ b ih =>
    simp only [Stmt.erase, Stmt.printable, Stmt.printableAll_eq, List.all_map,
      Function.comp_def]
    rw [all_congr_mem ih]
  | case1 _ _ _ ty _ => cases ty <;> simp [Stmt.erase, Stmt.printable]
  | case10 _ v => cases v <;> simp [Stmt.erase, Stmt.printable]
  | case4 _ _ _ _ i => cases i <;> simp [Stmt.erase, Stmt.printable]
  | case7 _ _ k _ _ | case8 _ _ k _ _ =>
    cases k <;> simp [Stmt.erase, Stmt.printable, PortForm.map, PortForm.printable]
  | _ => simp [Stmt.erase, Stmt.printable, Expr.printableAll_eq, List.all_map,
      Function.comp_def]

@[simp] theorem Param.printable_erase (static : Bool) (p : Param) :
    p.erase.printable static = p.printable static := by
  simp [Param.erase, Param.printable]

@[simp] theorem Variant.printable_erase (v : Variant) : v.erase.printable = v.printable := by
  simp [Variant.erase, Variant.printable, List.all_map, Function.comp_def]

@[simp] theorem Item.plain_erase (i : Item) : i.erase.plain = i.plain := by
  cases i <;> rfl

/-!
The check of the extern ports gives no position for an erased body exactly when it gives none.
-/
mutual
  theorem Stmt.externPort_erase : (s : Stmt) →
      (Parse.externPort s.erase).isNone = (Parse.externPort s).isNone
    | .local .. | .assign .. | .connect .. | .reg .. | .wire .. | .mem .. | .inst ..
    | .ret .. | .expr .. | .alias .. => by simp [Stmt.erase, Parse.externPort]
    | .input _ _ k t _ | .output _ _ k t _ => by
      cases k <;> cases t <;>
        simp [Stmt.erase, Parse.externPort, Parse.externPortOk, PortForm.map, TypeExpr.erase]
    | .ctIf _ _ y none => by
      simp only [Stmt.erase, Parse.externPort]
      exact Stmt.externPorts_erase y
    | .ctIf _ _ y (some n) => by
      simp only [Stmt.erase, Parse.externPort]
      have h1 := Stmt.externPorts_erase y
      have h2 := Stmt.externPorts_erase n
      cases hy : Parse.externPorts y <;> cases hy' : Parse.externPorts (y.map Stmt.erase) <;>
        simp_all
    | .ctFor _ _ _ _ b => by
      simp only [Stmt.erase, Parse.externPort]
      exact Stmt.externPorts_erase b
    | .block _ b => by
      simp only [Stmt.erase, Parse.externPort]
      exact Stmt.externPorts_erase b

  theorem Stmt.externPorts_erase : (ss : List Stmt) →
      (Parse.externPorts (ss.map Stmt.erase)).isNone = (Parse.externPorts ss).isNone
    | [] => by simp [Parse.externPorts]
    | s :: ss => by
      simp only [List.map_cons, Parse.externPorts]
      have h1 := Stmt.externPort_erase s
      have h2 := Stmt.externPorts_erase ss
      cases hs : Parse.externPort s <;> cases hs' : Parse.externPort s.erase <;> simp_all
end

@[simp] theorem BitRange.printable_erase (r : BitRange) : r.erase.printable = r.printable := by
  obtain ⟨h, l⟩ := r
  cases l <;> simp [BitRange.erase, BitRange.printable]

@[simp] theorem Member.printable_erase (b : Bool) (m : Member) :
    m.erase.printable b = m.printable b := by
  cases m with
  | field f =>
    obtain ⟨n, r, t⟩ := f
    cases r <;> simp [Member.erase, Member.printable, StructField.erase]
  | reserved => simp [Member.erase, Member.printable]

@[simp] theorem Item.printable_erase (i : Item) : i.erase.printable = i.printable := by
  induction i with
  | module _ _ _ ds a _ =>
    cases ds <;> cases a <;> simp [Item.erase, Item.printable, Stmt.printableAll_eq, List.all_map,
      Function.comp_def, Attachment.erase, Attachment.printable, Expr.printableAll_eq]
  | extern _ _ ds _ _ b =>
    cases ds <;> simp [Item.erase, Item.printable, Stmt.printableAll_eq, List.all_map,
      Function.comp_def, Stmt.externPorts_erase b]
  | pub _ i ih => simp [Item.erase, Item.printable, ih]
  | struct _ _ _ w _ =>
    cases w <;> simp [Item.erase, Item.printable, List.all_map, Function.comp_def]
  | _ =>
    simp [Item.erase, Item.printable, Stmt.printableAll_eq, List.all_map, Function.comp_def]

theorem ParsePrint.printable_erase (items : List Item) :
    ParsePrint.Printable (items.map Item.erase) ↔ ParsePrint.Printable items := by
  simp [ParsePrint.Printable, Function.comp_def]

end Silicon.Source
