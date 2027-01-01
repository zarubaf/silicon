-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Basic

/-!
The scan of the items before the evaluation, and the symbols of the names that the scan finds.
The Rust front end holds them in `scan.rs`.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The scan of an item holds the names that elaboration looks up. These are the binders with their
local numbers, and the field names with their positions.
-/
structure Scan where
  binders : List (Nat × String) := []
  fields : List (Pos × String) := []
  families : List (Nat × Bool × Pos) := []

abbrev ScanM := StateM Scan

def scanBinder (b : Binder) : ScanM Unit :=
  modify fun s => { s with binders := (b.id, b.name.name) :: s.binders }

mutual
  def scanExpr : Resolve.Expr → ScanM Unit
    | .call _ f xs _ => do
      scanExpr f
      for x in xs do scanExpr x
    | .method _ r _ _ _ xs _ => do
      scanExpr r
      for x in xs do scanExpr x
    | .field _ a f => do
      modify fun s => { s with fields := (f.pos, f.name) :: s.fields }
      scanExpr a
    | .unary _ _ a => scanExpr a
    | .binary _ _ l r => do scanExpr l; scanExpr r
    | .cond _ c y n => do scanExpr c; scanExpr y; scanExpr n
    | .index _ b xs => do
      scanExpr b
      for x in xs do scanExpr x
    | .select _ a .. => scanExpr a
    | .tuple _ xs | .array _ xs => for x in xs do scanExpr x
    | .arrayType _ t n => do scanType t; scanExpr n
    | .fnType _ ps r => do
      for q in ps do scanParam q
      scanType r
    | .variant _ _ _ _ _ xs _ => for x in xs do scanExpr x
    | .«match» _ x as => do
      scanExpr x
      for a in as do scanArm a
    | .builtin f => scanForm f
    | .range _ b h l => do scanExpr b; scanExpr h; scanExpr l
    | .record _ h fs b => do
      scanExpr h
      for f in fs do scanEntry f
      if let some b := b then scanExpr b
    | .compr _ i lo hi b => do scanExpr lo; scanExpr hi; scanBinder i; scanExpr b
    | .num .. | .bool .. | .str .. | .name .. | .unit _ | .hole _ => pure ()

  /-- An entry of a record literal: the name of its field, then its value (F85). -/
  def scanEntry : Resolve.RecordEntry → ScanM Unit
    | .mk f v => do
      modify fun s => { s with fields := (f.pos, f.name) :: s.fields }
      scanExpr v

  def scanArm : Resolve.Arm → ScanM Unit
    | .mk qs v => do
      for q in qs do
        if let .variant _ _ _ _ _ bs := q then
          for b in bs do if let some b := b then scanBinder b
      scanExpr v

  def scanType : Resolve.TypeExpr → ScanM Unit
    | .name .. | .unit _ => pure ()
    | .index _ b xs => do
      scanType b
      for x in xs do scanExpr x
    | .tuple _ ts => for t in ts do scanType t
    | .array _ t n => do scanType t; scanExpr n
    | .fn _ ps r => do
      for q in ps do scanParam q
      scanType r
    | .builtin f => scanForm f
    | .call _ _ e => scanExpr e

  def scanForm : Resolve.BuiltinForm → ScanM Unit
    | .typeOf _ x | .typeInfo _ x | .atStruct _ x | .ports _ x => scanExpr x
    | .atField _ b k => do scanExpr b; scanExpr k

  def scanParam : Resolve.FnParam → ScanM Unit
    | .mk _ t => scanType t
end

mutual
  def scanStmt : Resolve.Stmt → ScanM Unit
    | .local _ _ b ty v => do
      if let some t := ty then scanType t
      scanExpr v
      scanBinder b
    | .assign _ t v | .connect _ t v => do scanExpr t; scanExpr v
    | .reg _ b ty _ i => do scanType ty; i.forM scanExpr; scanBinder b
    | .wire _ b ty _ => do scanType ty; scanBinder b
    | .input p b k ty _ => scanPort p b k ty true
    | .output p b k ty _ => scanPort p b k ty false
    | .mem _ b w d _ => do scanType w; scanExpr d; scanBinder b
    | .inst _ b _ _ xs _ => do
      for x in xs do scanExpr x
      scanBinder b
    | .ret _ v => v.forM scanExpr
    | .ctIf _ c y n => do
      scanExpr c
      scanStmts y
      if let some n := n then scanStmts n
    | .ctFor _ i lo hi b => do scanExpr lo; scanExpr hi; scanBinder i; scanStmts b
    | .block _ b => scanStmts b
    | .expr _ v => scanExpr v
    | .alias _ b ty => do scanType ty; scanBinder b

  /--
  An indexed port at `p` has its family binder, with its direction and its position (section
  5.6).
  -/
  def scanPort (p : Pos) (b : Binder) (k : PortForm Resolve.Expr) (ty : Resolve.TypeExpr)
      (input : Bool) : ScanM Unit := do
    if let .indexed e := k then scanExpr e
    scanType ty
    if let .keyed e := k then scanExpr e
    scanBinder b
    if k matches .indexed _ then
      modify fun t => { t with families := (b.id, input, p) :: t.families }

  def scanStmts (ss : List Resolve.Stmt) : ScanM Unit := do
    for s in ss do scanStmt s
end

/-! The scan of an item. The parameters of a struct bind in its specializations. -/
def scanItem (it : Resolve.Item) : Scan :=
  let go : ScanM Unit := match it with
    | .fn _ _ _ ps _ b => do
      scanStmts b
      for q in ps do
        scanBinder q.name
        scanType q.ty
    | .module _ _ ps ds b _ a => do
      scanStmts b
      for q in ps do
        scanBinder q.name
        scanType q.ty
      for d in ds do scanBinder d
      if let some a := a then
        for x in a.contract.args ++ a.proof.args do scanExpr x
    | .struct _ _ ps fs l _ => do
      for q in ps do
        scanBinder q.name
        scanType q.ty
      if let some l := l then
        scanType l.word
        for q in l.parts do
          let r := match q with | .field r _ | .reserved _ r => r
          scanExpr r.hi
          if let some lo := r.lo then scanExpr lo
      for f in fs do scanType f.ty
    | .const .. | .alias .. | .enum .. | .«import» .. => pure ()
  (go.run {}).2

/-!
The rest of the scan of an item. It scans the type and the value of a constant, the type of
an alias, and the result type of a function. It also scans the tag type, the payload types, and
the tag values of an enum. Their names take symbols after those of `scanItem`. Thus the symbols
of `scanItem` keep their order.
-/
def scanRest (it : Resolve.Item) : Scan :=
  let go : ScanM Unit := match it with
    | .const _ _ ty v => do scanType ty; scanExpr v
    | .alias _ _ ty => scanType ty
    | .fn _ _ _ _ r _ => scanType r
    | .enum _ _ t vs => do
      scanType t
      for v in vs do
        for q in v.payload do scanType q
        scanExpr v.tag
    | .module .. | .struct .. | .«import» .. => pure ()
  (go.run {}).2

/-! The scan of a top expression. -/
def scanTop (e : Resolve.Expr) : Scan := ((scanExpr e).run {}).2

/-!
The symbols of the items. `scans` holds the scan of each item and then that of the top
expression, and `rests` the rest of the scan of each item. The text table runs once for each
elaboration, in time linear in the source up to a logarithmic factor, before the fuel counts.
-/
def symbols (items : Array Resolve.Item) (scans rests : Array Scan) : Syms := Id.run do
  let mut table : Std.HashMap String Nat := {}
  let intern := fun (t : Std.HashMap String Nat) (x : String) =>
    match t[x]? with
    | some k => (t, k)
    | none => (t.insert x t.size, t.size)
  let mut names := #[]
  for it in items do
    let (t, k) := intern table (itemName it)
    table := t
    names := names.push k
  let mut binders := #[]
  let mut fields := #[]
  let mut families := #[]
  for sc in scans do
    let size := sc.binders.foldl (fun m (id, _) => max m (id + 1)) 0
    let mut arr := Array.replicate size 0
    for (id, x) in sc.binders do
      let (t, k) := intern table x
      table := t
      arr := arr.set! id k
    let mut fm : Std.TreeMap Pos Nat Pos.compare := {}
    for (p, x) in sc.fields do
      let (t, k) := intern table x
      table := t
      fm := fm.insert p k
    binders := binders.push arr
    fields := fields.push fm
    -- The list is in reverse source order, so the first declaration of a family inserts last.
    families := families.push <|
      sc.families.foldl (fun m (id, f) => m.insert (arr.getD id 0) f) {}
  for (sc, i) in rests.zipIdx do
    for (p, x) in sc.fields do
      let (t, k) := intern table x
      table := t
      fields := fields.modify i (·.insert p k)
  let mut members := #[]
  for it in items do
    let mut ms : Std.TreeMap Nat Nat compare := {}
    if let .struct _ _ _ fs _ _ := it then
      for (f, j) in fs.zipIdx do
        let (t, k) := intern table f.name.name
        table := t
        unless ms.contains k do ms := ms.insert k j
    members := members.push ms
  return ⟨table, binders, fields, names, members, families⟩

end Silicon.Source.Eval
