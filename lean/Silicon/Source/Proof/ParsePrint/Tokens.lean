-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Print
import Silicon.Source.Lex

/-!
The token kinds of the printed text of each AST node, for `parse_print`. Each function follows
the printer of `Source.Print` part by part. Whitespace gives no token. An identifier gives an
`ident` token, a fixed word gives a `keyword` token. The lexer lemma shows that the lexer gives
these kinds for the printed text of a `Printable` AST.
-/
namespace Silicon.Source

open Lex Print

/-! The kinds of a list of arguments, with a `,` between two arguments. -/
def Print.argToks (xs : List (List Kind)) : List Kind := List.intercalate [.symbol ","] xs

/-! The kinds of the first part of a path of three parts and its `::`, or nothing. -/
def Print.headToks : Option Ident → List Kind
  | none => []
  | some h => [.ident h.name, .symbol "::"]

/-! The kinds of `m.print`: a name, or the parts of a path with `::` between them. -/
def Callee.toks : Callee → List Kind
  | .name m => [.ident m.name]
  | .path _ h t v => headToks h ++ [.ident t.name, .symbol "::", .ident v.name]

/-! The kinds of the parts before the module of an `inst`, each with its `::`. -/
def Print.qualToks (qs : List Ident) : List Kind :=
  qs.flatMap fun q => [.ident q.name, .symbol "::"]

/-! The kinds of an entry `c = p` of a domain map. -/
def DomainBinding.toks (b : DomainBinding) : List Kind :=
  [.ident b.formal.name, .symbol "=", .ident b.actual.name]

/-! The kinds of `Print.domainText`: `in` and the name of the domain, or nothing. -/
def Print.domainToks : Option Ident → List Kind
  | none => []
  | some d => [.keyword "in", .ident d.name]

/-! The kinds of `Print.mapText`: `with`, `{`, the entries with a `,` between two, and `}`. -/
def Print.mapToks : Option (List DomainBinding) → List Kind
  | none => []
  | some bs => [.keyword "with", .symbol "{"] ++ argToks (bs.map DomainBinding.toks) ++
    [.symbol "}"]

def Pattern.binderToks : Option Ident → List Kind
  | none => [.ident "_"]
  | some i => [.ident i.name]

/-! The kinds of `q.print`. A negative literal is `-` and a number. -/
def Pattern.toks : Pattern → List Kind
  | .wild _ => [.ident "_"]
  | .int _ neg v => (if neg then [.symbol "-"] else []) ++ [.number v]
  | .bool _ v => [.keyword (boolean v)]
  | .variant _ h t v bs =>
    headToks h ++ [.ident t.name, .symbol "::", .ident v.name] ++
      (if bs.isEmpty then [] else .symbol "(" :: argToks (bs.map Pattern.binderToks) ++
        [.symbol ")"])

/-! The kinds of the patterns after the first pattern of an arm, each after its `|`. -/
def Pattern.barToks : List Pattern → List Kind
  | [] => []
  | q :: qs => .symbol "|" :: q.toks ++ Pattern.barToks qs

/-! The kinds of the patterns of an arm, with a `|` between two (ADR 0054). -/
def Pattern.listToks : List Pattern → List Kind
  | [] => []
  | q :: qs => q.toks ++ Pattern.barToks qs

mutual
  /-- The kinds of `e.print ctx`. -/
  def Expr.toks (ctx : Nat) (e : Expr) : List Kind :=
    let body := match e with
      | .num _ v => [.number v]
      | .bool _ v => [.keyword (boolean v)]
      | .str _ v => [.string v]
      | .name _ n => [.ident n]
      | .unary _ op a => .symbol op.text :: a.toks (op.argLevel a)
      | .binary _ op l r =>
        let lhs := if op.associative then op.level else op.level + 1
        l.toks lhs ++ .symbol op.text :: r.toks (op.level + 1)
      | .cond _ c y n =>
        [.keyword "if", .symbol "("] ++ c.toks 0 ++ [.symbol ")", .symbol "{"] ++ y.toks 0
          ++ [.symbol "}", .keyword "else", .symbol "{"] ++ n.toks 0 ++ [.symbol "}"]
      | .call _ f xs =>
        let callee :=
          if f matches .field .. then .symbol "(" :: f.toks 0 ++ [.symbol ")"]
          else f.toks postfixLevel
        callee ++ .symbol "(" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"]
      | .index _ b xs =>
        b.toks postfixLevel ++ .symbol "[" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol "]"]
      | .field _ b f => b.toks postfixLevel ++ [.symbol ".", .ident f.name]
      | .unit _ => [.symbol "(", .symbol ")"]
      | .tuple _ xs =>
        .symbol "(" :: argToks (xs.map (Expr.toks 0))
          ++ (if xs.length == 1 then [.symbol ",", .symbol ")"] else [.symbol ")"])
      | .array _ xs => .symbol "[" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol "]"]
      | .select _ b _ i => b.toks postfixLevel ++ [.symbol ".", .number i]
      | .arrayType _ t n => .symbol "[" :: t.toks ++ .symbol ";" :: n.toks 0 ++ [.symbol "]"]
      | .method _ r m xs =>
        r.toks postfixLevel ++ .symbol "." :: m.toks ++ .symbol "("
          :: argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"]
      | .fnType _ ps r =>
        [.keyword "fn", .symbol "("] ++ argToks (ps.map FnParam.toks)
          ++ [.symbol ")", .symbol "->"] ++ r.toks
      | .path _ h t v => headToks h ++ [.ident t.name, .symbol "::", .ident v.name]
      | .«match» _ s arms =>
        [.keyword "match", .symbol "("] ++ s.toks 0 ++ [.symbol ")", .symbol "{"]
          ++ (arms.map Arm.toks).flatten ++ [.symbol "}"]
      | .builtin _ a =>
        [.symbol "@", .ident a.builtin.name, .symbol "("] ++ argToks a.toks ++ [.symbol ")"]
      | .range _ b h l =>
        b.toks postfixLevel ++ .symbol "[" :: h.toks 0 ++ .symbol ":" :: l.toks 0 ++ [.symbol "]"]
      | .record _ h fs b =>
        let base := match b with
          | none => []
          | some b => [.symbol ".." :: b.toks 0]
        h.toks postfixLevel ++ .symbol "{" :: argToks (fs.map RecordEntry.toks ++ base) ++
          [.symbol "}"]
      | .compr _ i lo hi b =>
        [.symbol "[", .keyword "comptime", .keyword "for", .ident i.name, .keyword "in"]
          ++ lo.toks lo.boundLevel ++ .symbol ".." :: hi.toks hi.boundLevel ++ .symbol "{"
          :: b.toks 0 ++ [.symbol "}", .symbol "]"]
    if e.level < ctx then .symbol "(" :: body ++ [.symbol ")"] else body

  /-- The kinds of each operand of a builtin, in source order. -/
  def BuiltinArgs.toks : BuiltinArgs → List (List Kind)
    | .typeOf x | .typeInfo x | .struct x | .ports x => [x.toks 0]
    | .field b k => [b.toks 0, k.toks 0]

  def TypeExpr.toks : TypeExpr → List Kind
    | .name _ n => [.ident n]
    | .index _ b xs =>
      let base := if b matches .fn .. then .symbol "(" :: b.toks ++ [.symbol ")"] else b.toks
      base ++ .symbol "[" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol "]"]
    | .unit _ => [.symbol "(", .symbol ")"]
    | .tuple _ ts =>
      .symbol "(" :: argToks (ts.map TypeExpr.toks)
        ++ (if ts.length == 1 then [.symbol ",", .symbol ")"] else [.symbol ")"])
    | .array _ t n => .symbol "[" :: t.toks ++ .symbol ";" :: n.toks 0 ++ [.symbol "]"]
    | .fn _ ps r =>
      [.keyword "fn", .symbol "("] ++ argToks (ps.map FnParam.toks) ++ [.symbol ")", .symbol "->"]
        ++ r.toks
    | .builtin _ a =>
      [.symbol "@", .ident a.builtin.name, .symbol "("] ++ argToks a.toks ++ [.symbol ")"]
    | .path _ h q n => headToks h ++ [.ident q.name, .symbol "::", .ident n.name]
    | .call _ b xs =>
      let base := if b matches .fn .. then .symbol "(" :: b.toks ++ [.symbol ")"] else b.toks
      base ++ .symbol "(" :: argToks (xs.map (Expr.toks 0)) ++ [.symbol ")"]

  def FnParam.toks : FnParam → List Kind
    | .mk m t => (if m then [.keyword "mut"] else []) ++ t.toks

  /-- The kinds of an arm with the `,` after it. -/
  def Arm.toks : Arm → List Kind
    | .mk qs v => Pattern.listToks qs ++ .symbol "=>" :: v.toks 0 ++ [.symbol ","]

  /-- The kinds of an entry of a record literal: its name, then `:` and its value if not short. -/
  def RecordEntry.toks : RecordEntry → List Kind
    | .mk f v =>
      if v.short f.name then [.ident f.name] else .ident f.name :: .symbol ":" :: v.toks 0
end

@[simp] theorem BuiltinArgs.toks_eq (a : BuiltinArgs) : a.toks = a.list.map (Expr.toks 0) := by
  cases a <;> simp [BuiltinArgs.toks, BuiltinArgs.list]

/-! The kinds of the `as` key of a port: `as` and the key, or nothing. -/
def PortForm.asToks : PortForm Expr → List Kind
  | .keyed e => .keyword "as" :: e.toks 0
  | _ => []

/-!
The kinds of `Print.resetText i`, the reset value of a `reg` after its `=`. The name `_` prints in
parentheses, as `(` and the kinds of the name and `)`.
-/
def Print.resetToks : Option Expr → List Kind
  | none => [.ident "_"]
  | some v => if v.isWild then .symbol "(" :: (v.toks 0 ++ [.symbol ")"]) else v.toks 0

mutual
  /-- The kinds of `s.print d`, for each depth `d`. -/
  def Stmt.toks : Stmt → List Kind
    | .local _ m n ty v =>
      [.keyword "let"] ++ (if m then [.keyword "mut"] else []) ++ [.ident n.name]
        ++ ((ty.map fun t => .symbol ":" :: t.toks).getD []) ++ .symbol "=" :: v.toks 0
        ++ [.symbol ";"]
    | .assign _ t v => t.toks 0 ++ .symbol "=" :: v.toks 0 ++ [.symbol ";"]
    | .connect _ t v => t.toks 0 ++ .symbol ":=" :: v.toks 0 ++ [.symbol ";"]
    | .reg _ n ty dm i =>
      [.keyword "reg", .ident n.name, .symbol ":"] ++ ty.toks ++ domainToks dm
        ++ .symbol "=" :: resetToks i ++ [.symbol ";"]
    | .wire _ n ty dm =>
      [.keyword "wire", .ident n.name, .symbol ":"] ++ ty.toks ++ domainToks dm ++ [.symbol ";"]
    | .mem _ n ty d dm =>
      [.keyword "mem", .ident n.name, .symbol ":", .symbol "["] ++ ty.toks
        ++ .symbol ";" :: d.toks 0 ++ .symbol "]" :: domainToks dm ++ [.symbol ";"]
    | .input _ n k ty dm =>
      [.keyword "input", .ident n.name] ++ ((k.index?.map fun e => .symbol "[" :: e.toks 0
        ++ [.symbol "]"]).getD []) ++ .symbol ":" :: ty.toks ++ domainToks dm ++ k.asToks
        ++ [.symbol ";"]
    | .output _ n k ty dm =>
      [.keyword "output", .ident n.name] ++ ((k.index?.map fun e => .symbol "[" :: e.toks 0
        ++ [.symbol "]"]).getD []) ++ .symbol ":" :: ty.toks ++ domainToks dm ++ k.asToks
        ++ [.symbol ";"]
    | .inst _ n qs m xs map =>
      [.keyword "instance", .ident n.name, .symbol "="] ++ qualToks qs ++ .ident m.name ::
        .symbol "(" :: argToks (xs.map (Expr.toks 0)) ++ .symbol ")" :: mapToks map ++
        [.symbol ";"]
    | .ret _ none => [.keyword "return", .symbol ";"]
    | .ret _ (some v) => .keyword "return" :: v.toks 0 ++ [.symbol ";"]
    | .ctIf _ c y none =>
      [.keyword "comptime", .keyword "if", .symbol "("] ++ c.toks 0
        ++ .symbol ")" :: Stmt.bodyToks y
    | .ctIf _ c y (some n) =>
      [.keyword "comptime", .keyword "if", .symbol "("] ++ c.toks 0
        ++ .symbol ")" :: Stmt.bodyToks y ++ .keyword "else" :: Stmt.bodyToks n
    | .ctFor _ i lo hi b =>
      [.keyword "comptime", .keyword "for", .ident i.name, .keyword "in"] ++ lo.toks lo.boundLevel
        ++ .symbol ".." :: hi.toks hi.boundLevel ++ Stmt.bodyToks b
    | .block _ b => Stmt.bodyToks b
    | .expr _ v => v.toks 0 ++ [.symbol ";"]
    | .alias _ n ty => [.keyword "type", .ident n.name, .symbol "="] ++ ty.toks ++ [.symbol ";"]

  /-- The kinds of `Stmt.body d b`. An empty body prints as `{}`, which is two tokens. -/
  def Stmt.bodyToks (b : List Stmt) : List Kind :=
    .symbol "{" :: Stmt.linesToks b ++ [.symbol "}"]

  def Stmt.linesToks : List Stmt → List Kind
    | [] => []
    | s :: ss => s.toks ++ Stmt.linesToks ss
end

def ParamMode.toks : ParamMode → List Kind
  | .none => [] | .comptime => [.keyword "comptime"] | .mut => [.keyword "mut"]

def Param.toks (p : Param) : List Kind :=
  p.mode.toks ++ [.ident p.name.name, .symbol ":"] ++ p.ty.toks

/-! The kinds of `r.print`: `[hi:lo]`, or `[i]`. -/
def BitRange.toks (r : BitRange) : List Kind :=
  .symbol "[" :: r.hi.toks 0 ++ ((r.lo.map fun l => .symbol ":" :: l.toks 0).getD []) ++
    [.symbol "]"]

def StructField.toks (f : StructField) : List Kind :=
  .ident f.name.name :: ((f.range.map BitRange.toks).getD []) ++ .symbol ":" :: f.ty.toks ++
    [.symbol ","]

/-! The kinds of a member on its own line, with the `,` at its end. -/
def Member.toks : Member → List Kind
  | .field f => f.toks
  | .reserved _ r => .ident "_" :: r.toks ++ [.symbol ","]

/-! The kinds of the payload types of a variant. A variant without them has no parentheses. -/
def Variant.payloadToks (ps : List TypeExpr) : List Kind :=
  if ps.isEmpty then [] else .symbol "(" :: argToks (ps.map TypeExpr.toks) ++ [.symbol ")"]

def Variant.toks (v : Variant) : List Kind :=
  .ident v.name.name :: Variant.payloadToks v.payload ++ .symbol "=" :: v.tag.toks 0 ++
    [.symbol ","]

/-!
The kinds of `a.print`: `conforms`, the contract path and its arguments, `using`, and the proof
path and its arguments.
-/
def Attachment.toks (a : Attachment) : List Kind :=
  .keyword "conforms" :: qualToks a.contractQuals ++ .ident a.contract.name :: .symbol "(" ::
    argToks (a.contractArgs.map (Expr.toks 0)) ++ .symbol ")" :: .keyword "using" ::
    qualToks a.proofQuals ++ .ident a.proof.name :: .symbol "(" ::
    argToks (a.proofArgs.map (Expr.toks 0)) ++ [.symbol ")"]

def Item.toks : Item → List Kind
  | .«import» _ d n => [.keyword "import", .ident d.name, .keyword "as", .ident n.name, .symbol ";"]
  | .pub _ i => .keyword "pub" :: i.toks
  | .const _ n ty v =>
    [.keyword "const", .ident n.name, .symbol ":"] ++ ty.toks ++ .symbol "=" :: v.toks 0
      ++ [.symbol ";"]
  | .fn _ c n ps r b =>
    (if c then [.keyword "comptime"] else []) ++ [.keyword "fn", .ident n.name, .symbol "("]
      ++ argToks (ps.map Param.toks) ++ [.symbol ")", .symbol "->"] ++ r.toks ++ Stmt.bodyToks b
  | .module _ n ps ds a b =>
    let domains := match ds with
      | none => []
      | some ds =>
        [.keyword "domains", .symbol "("] ++ argToks (ds.map fun d => [.ident d.name])
          ++ [.symbol ")"]
    [.keyword "module", .ident n.name, .symbol "("] ++ argToks (ps.map Param.toks)
      ++ .symbol ")" :: domains ++ (a.map Attachment.toks).getD [] ++ Stmt.bodyToks b
  | .extern _ n ds _ k b =>
    let domains := match ds with
      | none => []
      | some ds =>
        [.keyword "domains", .symbol "("] ++ argToks (ds.map fun d => [.ident d.name])
          ++ [.symbol ")"]
    [.keyword "extern", .keyword "module", .ident n.name, .symbol "(", .symbol ")"] ++ domains
      ++ .symbol "=" :: .string k :: Stmt.bodyToks b
  | .struct _ n ps w ms =>
    let params :=
      if ps.isEmpty then [] else .symbol "(" :: argToks (ps.map Param.toks) ++ [.symbol ")"]
    let word := (w.map fun w => .symbol ":" :: w.toks).getD []
    [.keyword "struct", .ident n.name] ++ params ++ word ++ .symbol "{" ::
      ms.flatMap Member.toks ++ [.symbol "}"]
  | .alias _ n ty => [.keyword "type", .ident n.name, .symbol "="] ++ ty.toks ++ [.symbol ";"]
  | .enum _ n ty vs =>
    [.keyword "enum", .ident n.name, .symbol ":"] ++ ty.toks ++ .symbol "{" ::
      vs.flatMap Variant.toks ++ [.symbol "}"]

/-! The kinds of `Print.print items`: the lexer gives these, then `eof`. -/
def Print.toks (items : List Item) : List Kind := items.flatMap Item.toks

end Silicon.Source
