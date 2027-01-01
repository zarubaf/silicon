-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Proof.ParsePrint.Parse.Stmt

/-!
The parser lemma of `parse_print` for items and files.

`Runs.items` reads the kinds `Print.toks items` of a printable file back to its items, up to
positions. It stops at `eof`. The fuel is four times the number of kinds, plus six. The
fuel of `parse` is 32 times the number of tokens, plus 32, so it is sufficient.
`Runs.enumItem` reads an enum: `Runs.variant` reads each variant, and `Runs.payload` reads its
payload types.
-/
namespace Silicon.Source.ParsePrint

open Lex Parse Print

/-! ## Monad steps -/

theorem Runs.seqRight {α β : Type} {a : P α} {b : P β} {ctx : Ctx} {i j l : Nat}
    {Q : α → Prop} {R : β → Prop} (ha : Runs a ctx i j Q) (hb : Runs b ctx j l R) :
    Runs (a *> b) ctx i l R := by
  rw [seqRight_eq_bind]
  exact Runs.bind ha fun _ _ => hb

theorem Runs.kw {ctx : Ctx} {i : Nat} {s : String}
    (hs : (tokenAt ctx.input i).kind = .keyword s) : Runs (Parse.kw s) ctx i (i + 1)
      (fun _ => True) := by
  have := Runs.kw_bind (k := fun _ => (Pure.pure () : P Unit)) (R := fun _ => True) hs
    (Runs.pure trivial)
  simpa using this

theorem Runs.sym {ctx : Ctx} {i : Nat} {s : String}
    (hs : (tokenAt ctx.input i).kind = .symbol s) : Runs (Parse.sym s) ctx i (i + 1)
      (fun _ => True) := by
  unfold Parse.sym
  refine Runs.peek_bind ?_
  simp only [isSym, hs, beq_self_eq_true, ite_true]
  exact Runs.bump

theorem Runs.map {α β : Type} {m : P α} {g : α → β} {ctx : Ctx} {i j : Nat} {Q : α → Prop}
    (hm : Runs m ctx i j Q) : Runs (g <$> m) ctx i j (fun b => ∃ a, Q a ∧ b = g a) := by
  have := Runs.map_bind (k := fun b => (Pure.pure b : P β)) (g := g)
    (R := fun b => ∃ a, Q a ∧ b = g a) hm fun a ha => Runs.pure ⟨a, ha, rfl⟩
  simpa using this

/-! ## Parameters -/

theorem Runs.paramMode {static : Bool} {c : ParamMode} (hc : c.printable static = true)
    {ctx : Ctx} {i : Nat} {n : String} {R : List Kind}
    (hw : Win ctx.input i (c.toks ++ .ident n :: R)) :
    Runs (paramMode static) ctx i (i + c.toks.length) (· = c) := by
  cases c with
  | «mut» =>
    simp only [ParamMode.toks, List.cons_append, List.nil_append, List.length_singleton] at hw ⊢
    cases static with
    | true => simp [ParamMode.printable] at hc
    | false =>
      rw [Parse.paramMode]
      refine Runs.bind (Runs.acceptKw_false (by rw [hw.head]; simp)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.acceptKw_true hw.head) fun b hb => ?_
      subst b
      reduce_checks
      exact Runs.pure rfl
  | comptime =>
    simp only [ParamMode.toks, List.cons_append, List.nil_append, List.length_singleton] at hw ⊢
    cases static with
    | true =>
      rw [Parse.paramMode]
      exact Runs.seqRight (Runs.kw hw.head) (Runs.pure rfl)
    | false =>
      rw [Parse.paramMode]
      refine Runs.bind (Runs.acceptKw_true hw.head) fun b hb => ?_
      subst b
      reduce_checks
      exact Runs.pure rfl
  | none =>
    simp only [ParamMode.toks, List.nil_append, List.length_nil, Nat.add_zero] at hw ⊢
    cases static with
    | true => simp [ParamMode.printable] at hc
    | false =>
      rw [Parse.paramMode]
      refine Runs.bind (Runs.acceptKw_false (by rw [hw.head]; simp)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.acceptKw_false (by rw [hw.head]; simp)) fun b hb => ?_
      subst b
      reduce_checks
      exact Runs.pure rfl

theorem Runs.param (q : Param) (static : Bool) (hp : q.printable static = true) (ctx : Ctx)
    (i f : Nat) (u : Kind) (R : List Kind) (hw : Win ctx.input i (q.toks ++ u :: R))
    (hu : TAfter u) (hf : 4 * q.ty.toks.length ≤ f)
    (hd : q.ty.toks.length ≤ ctx.depth) :
    Runs (param f static) ctx i (i + q.toks.length) (fun r => r.erase = q.erase) := by
  obtain ⟨pos, c, n, ty⟩ := q
  simp only [Param.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨hc, hn⟩, hty⟩ := hp
  simp only at hf hd
  have e : (Param.toks ⟨pos, c, n, ty⟩) ++ u :: R =
      c.toks ++ .ident n.name :: .symbol ":" :: (ty.toks ++ u :: R) := by
    simp [Param.toks]
  have hT : (Param.toks ⟨pos, c, n, ty⟩).length = c.toks.length + 2 + ty.toks.length := by
    simp [Param.toks]; omega
  rw [e] at hw
  rw [hT]
  unfold Parse.param
  refine Runs.peek_bind ?_
  refine Runs.bind (Runs.paramMode hc hw) fun m hm => ?_
  subst hm
  have w := hw.drop
  refine Runs.bind (Runs.ident w.head) fun id hid => ?_
  refine Runs.bind (Runs.typeAnnotation ty hty ctx _ f _ _ w.tail hu hf hd)
    fun ty' hty' => Runs.idx (by omega) (Runs.pure ?_)
  simp [Param.erase, Ident.erase_of_name (b := n) hid, hty']

theorem Param.headKind (q : Param) : ∃ k ks, q.toks = k :: ks ∧ k ≠ .symbol ")" ∧
    k ≠ .symbol "," := by
  obtain ⟨pos, c, n, ty⟩ := q
  cases c
  · exact ⟨.ident n.name, .symbol ":" :: ty.toks, by simp [Param.toks, ParamMode.toks], by simp,
      by simp⟩
  · exact ⟨.keyword "comptime", .ident n.name :: .symbol ":" :: ty.toks,
      by simp [Param.toks, ParamMode.toks], by decide, by decide⟩
  · exact ⟨.keyword "mut", .ident n.name :: .symbol ":" :: ty.toks,
      by simp [Param.toks, ParamMode.toks], by decide, by decide⟩

theorem Runs.params (static : Bool) (ps : List Param) : ∀ (ctx : Ctx) (i f : Nat)
    (R : List Kind) (acc : List Param), ps.all (Param.printable static) = true →
    Win ctx.input i (argToks (ps.map Param.toks) ++ .symbol ")" :: R) →
    4 * (argToks (ps.map Param.toks)).length + 5 ≤ f →
    (argToks (ps.map Param.toks)).length ≤ ctx.depth →
    Runs (params f static acc) ctx i (i + (argToks (ps.map Param.toks)).length + 1)
      (fun r => ∃ ms, r = acc.reverse ++ ms ∧ ms.map Param.erase = ps.map Param.erase) := by
  induction ps with
  | nil =>
    intro ctx i f R acc _ hw hf _
    simp only [List.map_nil, Print.argToks, List.intercalate_nil, List.nil_append,
      List.length_nil] at hw hf ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.params]
    refine Runs.bind (Runs.acceptSym_true hw.head) fun b hb => ?_
    subst b
    exact Runs.pure ⟨[], by simp, rfl⟩
  | cons q qs ih =>
    intro ctx i f R acc hp hw hf hd
    simp only [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨k, ks, hks, hk1, hk2⟩ := Param.headKind q
    have hty : q.ty.toks.length + 2 ≤ q.toks.length := by
      obtain ⟨pos, c, n, ty⟩ := q
      cases c <;> simp [Param.toks, ParamMode.toks]
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.params]
    cases qs with
    | nil =>
      simp only [List.map_cons, List.map_nil, argToks_single] at hw hf hd ⊢
      refine Runs.bind (Runs.acceptSym_false (by rw [hw.head' (k := k) (by simp [hks])]; exact hk1))
        fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.param q static hp.1 ctx i f _ R hw (by decide) (by omega)
        (by omega)) fun q' hq' => ?_
      refine Runs.bind (Runs.acceptSym_true hw.drop.head) fun b hb => ?_
      subst b
      reduce_checks
      exact Runs.pure ⟨[q'], by simp, by simp [hq']⟩
    | cons q2 qs2 =>
      simp only [List.map_cons, argToks_cons_cons, List.append_assoc, List.cons_append,
        List.length_append, List.length_cons] at hw hf hd ⊢
      have hw' : Win ctx.input i (q.toks ++ .symbol "," ::
          (argToks ((q2 :: qs2).map Param.toks) ++ .symbol ")" :: R)) := by
        simpa using hw
      refine Runs.bind (Runs.acceptSym_false (by
        rw [hw'.head' (k := k) (by simp [hks])]; exact hk1)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.param q static hp.1 ctx i f _ _ hw' (by decide) (by omega)
        (by omega)) fun q' hq' => ?_
      have w := hw'.drop
      refine Runs.bind (Runs.acceptSym_false (by rw [w.head]; decide)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.listComma_bind w.head ?_
      have := ih ctx _ f R (q' :: acc) hp.2 w.tail (by simp; omega) (by simp; omega)
      refine Runs.idx (by simp; omega) (Runs.mono this ?_)
      rintro r ⟨ms, rfl, hms⟩
      exact ⟨q' :: ms, by simp, by simp [hq', hms]⟩

/-! ## Items -/

theorem Runs.fnRest (p : Pos) (c : Bool) (n : Ident) (ps : List Param) (r : TypeExpr)
    (b : List Stmt) (hps : ps.all (Param.printable false) = true) (hr : r.printable = true)
    (hb : Stmt.printableAll b = true) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (start : Pos)
    (hw : Win ctx.input i (.keyword "fn" :: .ident n.name :: .symbol "(" ::
      (argToks (ps.map Param.toks) ++ .symbol ")" :: .symbol "->" ::
      (r.toks ++ (Stmt.bodyToks b ++ R)))))
    (hf : 4 * ((argToks (ps.map Param.toks)).length + r.toks.length +
      (Stmt.bodyToks b).length) + 5 ≤ f)
    (hd : (argToks (ps.map Param.toks)).length + r.toks.length + (Stmt.bodyToks b).length ≤
      ctx.depth) :
    Runs (fnRest f start c) ctx i (i + ((argToks (ps.map Param.toks)).length + r.toks.length +
      (Stmt.bodyToks b).length + 5)) (fun it => it.erase = (Item.fn p c n ps r b).erase) := by
  unfold Parse.fnRest
  refine Runs.kw_bind hw.head ?_
  refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
  refine Runs.sym_bind hw.tail.tail.head ?_
  have w := hw.tail.tail.tail
  refine Runs.bind (Runs.params false ps ctx _ f _ [] hps w (by omega) (by omega))
    fun ps' hps' => ?_
  obtain ⟨ms, rfl, hms⟩ := hps'
  have w2 := w.drop.tail
  refine Runs.sym_bind w2.head ?_
  have eb : Stmt.bodyToks b ++ R = .symbol "{" :: (Stmt.linesToks b ++ .symbol "}" :: R) := by
    simp [Stmt.bodyToks]
  have w3 := w2.tail
  rw [eb] at w3
  refine Runs.bind (Runs.typeTop r hr ctx _ f _ _ w3 (by decide) (by omega) (by omega))
    fun r' hr' => ?_
  have w4 := w3.drop
  rw [← eb] at w4
  refine Runs.bind (Runs.block_print b ctx _ f R hb w4 (by omega) (by omega)) fun b' hb' => ?_
  refine Runs.idx (by omega) (Runs.pure ?_)
  simp [Item.erase, Ident.erase_of_name (b := n) hid, hms, hr', hb']

/-! The kinds of the `domains` clause of a module. -/
def domToks : Option (List Ident) → List Kind
  | none => []
  | some ds => [.keyword "domains", .symbol "("] ++ argToks (ds.map fun d => [.ident d.name]) ++
    [.symbol ")"]

/-! The kinds of the attachment of a module, or no kinds. -/
abbrev attToks (a : Option Attachment) : List Kind := (a.map Attachment.toks).getD []

theorem Item.toks_module (p : Pos) (n : Ident) (ps : List Param) (ds : Option (List Ident))
    (a : Option Attachment) (b : List Stmt) :
    (Item.module p n ps ds a b).toks = .keyword "module" :: .ident n.name ::
      .symbol "(" :: (argToks (ps.map Param.toks) ++ .symbol ")" :: (domToks ds ++
      (attToks a ++ Stmt.bodyToks b))) := by
  cases ds <;> simp [Item.toks, domToks, attToks]

/-! A kind that starts the attachment of a module: `conforms`. -/
def attachStart (k : Kind) : Bool := k == .keyword "conforms"

/-! `attachment` gives no attachment at a kind that starts none. -/
theorem Runs.attachment_none {ctx : Ctx} {i f : Nat}
    (h : attachStart (tokenAt ctx.input i).kind = false) :
    Runs (attachment f) ctx i i (· = none) := by
  unfold Parse.attachment
  refine Runs.peek_bind ?_
  have h' : isKw "conforms" (tokenAt ctx.input i) = false := h
  simp only [h', Bool.not_false, ↓reduceIte]
  exact Runs.pure rfl

/-! A contract or a proof: its path as the module of an `instance`, then its arguments. -/
theorem Runs.application {qs : List Ident} {m : Ident} {xs : List Expr} (hq : qs.length ≤ 2)
    (hxs : ∀ x ∈ xs, x.printable = true) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (hw : Win ctx.input i (qualToks qs ++ .ident m.name :: .symbol "(" ::
      (argToks (xs.map (Expr.toks 0)) ++ .symbol ")" :: R)))
    (hf : 4 * (argToks (xs.map (Expr.toks 0))).length + 3 ≤ f)
    (hd : (argToks (xs.map (Expr.toks 0))).length ≤ ctx.depth) :
    Runs (Parse.application f) ctx i
      (i + (qualToks qs).length + (argToks (xs.map (Expr.toks 0))).length + 3)
      (fun r => r.1.map Ident.erase = qs.map Ident.erase ∧ r.2.1.erase = m.erase ∧
        r.2.2.map Expr.erase = xs.map Expr.erase) := by
  unfold Parse.application
  refine Runs.bind (Runs.instModule hq hw) fun r hr => ?_
  obtain ⟨qs', m'⟩ := r
  dsimp only at hr
  have w := hw.drop
  refine Runs.sym_bind w.tail.head ?_
  have hE : ∀ x ∈ xs, EGoal x ∧ x.printable = true := fun x hx => ⟨Runs.expr_print x, hxs x hx⟩
  refine Runs.bind (Runs.args (Or.inl rfl) (allowEmpty := true) (top := true) hE (fun _ => rfl)
    ctx _ f _ w.tail.tail (by omega) (fun _ => by omega)) fun ns hns => ?_
  refine Runs.idx (by omega) (Runs.pure ⟨hr.1, Ident.erase_of_name (b := m) hr.2, ?_⟩)
  simp [List.map_map, Function.comp_def, hns.1]

/-!
`attachment` reads the kinds of a printable attachment back to it, up to positions. Without an
attachment, it reads nothing at a kind `t` that starts none.
-/
theorem Runs.attachment_print (a : Option Attachment) (ha : a.all Attachment.printable = true)
    (ctx : Ctx) (i f : Nat) (t : Kind) (R : List Kind) (ht : attachStart t = false)
    (hw : Win ctx.input i (attToks a ++ t :: R)) (hf : 4 * (attToks a).length + 3 ≤ f)
    (hd : (attToks a).length ≤ ctx.depth) :
    Runs (Parse.attachment f) ctx i (i + (attToks a).length)
      (fun r => r.map Attachment.erase = a.map Attachment.erase) := by
  cases a with
  | none =>
    simp only [attToks, Option.map_none, Option.getD_none, List.nil_append, List.length_nil,
      Nat.add_zero] at hw ⊢
    exact Runs.mono (Runs.attachment_none (by rw [hw.head]; exact ht)) fun r hr => by simp [hr]
  | some a =>
    simp only [Option.all_some, Attachment.printable, Bool.and_eq_true, decide_eq_true_eq,
      Expr.printableAll_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨hcq, -⟩, -⟩, hcs⟩, hpq⟩, -⟩, -⟩, hps⟩ := ha
    have e : a.toks ++ t :: R = .keyword "conforms" :: (qualToks a.contractQuals ++
        .ident a.contract.name :: .symbol "(" :: (argToks (a.contractArgs.map (Expr.toks 0)) ++
        .symbol ")" :: .keyword "using" :: (qualToks a.proofQuals ++ .ident a.proof.name ::
        .symbol "(" :: (argToks (a.proofArgs.map (Expr.toks 0)) ++ .symbol ")" :: t :: R)))) := by
      simp [Attachment.toks]
    have hT : a.toks.length = (qualToks a.contractQuals).length +
        (argToks (a.contractArgs.map (Expr.toks 0))).length + (qualToks a.proofQuals).length +
        (argToks (a.proofArgs.map (Expr.toks 0))).length + 8 := by
      simp [Attachment.toks]
      omega
    simp only [attToks, Option.map_some, Option.getD_some] at hw hf hd ⊢
    rw [e] at hw
    rw [hT] at hf hd ⊢
    unfold Parse.attachment
    refine Runs.peek_bind ?_
    simp only [isKw_of hw.head]
    reduce_checks
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.application hcq hcs ctx _ f _ hw.tail (by omega) (by omega)) ?_
    rintro ⟨cq, c, cs⟩ ⟨hcq', hc', hcs'⟩
    have w := hw.tail.drop.tail.tail.drop.tail
    refine Runs.start (by omega) (Runs.kw_bind w.head ?_)
    refine Runs.bind (Runs.application hpq hps ctx _ f _ w.tail (by omega) (by omega)) ?_
    rintro ⟨pq, p, ps⟩ ⟨hpq', hp', hps'⟩
    refine Runs.idx (by omega) (Runs.pure ?_)
    simp only [Option.map_some, Attachment.erase, Option.some.injEq, Attachment.mk.injEq]
    exact ⟨trivial, hcq', hc', hcs', hpq', hp', hps'⟩

/-! The kind after the `domains` clause of a module is `conforms` or `{`, never `domains`. -/
theorem attToks_head {inp : Input} {i : Nat} {a : Option Attachment} {R : List Kind}
    (h : Win inp i (attToks a ++ .symbol "{" :: R)) :
    (tokenAt inp i).kind ≠ .keyword "domains" := by
  cases a with
  | none =>
    simp only [attToks, Option.map_none, Option.getD_none, List.nil_append] at h
    rw [h.head]; decide
  | some a =>
    simp only [attToks, Option.map_some, Option.getD_some, Attachment.toks, List.cons_append] at h
    rw [h.head]; decide

/-! An extern module reads no attachment at a kind that starts none. -/
theorem Runs.noAttachment {ctx : Ctx} {i f : Nat}
    (h : attachStart (tokenAt ctx.input i).kind = false) :
    Runs (Parse.noAttachment f) ctx i i (fun _ => True) := by
  unfold Parse.noAttachment
  exact Runs.bind (Runs.attachment_none h) fun x hx => by subst hx; exact Runs.pure trivial

/-!
`domainNames` reads the names of a `domains` clause after its `(`, up to its `)` (slice 6b). A `,`
separates two names, the separator of `Runs.listComma_bind`.
-/
theorem Runs.domainNames (ds : List Ident) : ∀ (ctx : Ctx) (i f : Nat) (R : List Kind)
    (acc : List Ident),
    Win ctx.input i (argToks (ds.map fun d => [Kind.ident d.name]) ++ .symbol ")" :: R) →
    (argToks (ds.map fun d => [Kind.ident d.name])).length + 1 ≤ f →
    Runs (domainNames f acc) ctx i
      (i + (argToks (ds.map fun d => [Kind.ident d.name])).length + 1)
      (fun r => ∃ ms, r = acc.reverse ++ ms ∧ ms.map Ident.erase = ds.map Ident.erase) := by
  induction ds with
  | nil =>
    intro ctx i f R acc hw hf
    simp only [List.map_nil, Print.argToks, List.intercalate_nil, List.nil_append,
      List.length_nil] at hw hf ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.domainNames]
    refine Runs.bind (Runs.acceptSym_true hw.head) fun b hb => ?_
    subst b
    exact Runs.pure ⟨[], by simp, rfl⟩
  | cons d ds ih =>
    intro ctx i f R acc hw hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.domainNames]
    cases ds with
    | nil =>
      simp only [List.map_cons, List.map_nil, argToks_single, List.length_singleton,
        List.cons_append, List.nil_append] at hw hf ⊢
      refine Runs.bind (Runs.acceptSym_false (by rw [hw.head]; simp)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.ident hw.head) fun d' hd' => ?_
      refine Runs.bind (Runs.acceptSym_true hw.tail.head) fun b hb => ?_
      subst b
      reduce_checks
      exact Runs.idx (by omega)
        (Runs.pure ⟨[d'], by simp, by simp [Ident.erase_of_name (b := d) hd']⟩)
    | cons d2 ds2 =>
      simp only [List.map_cons, argToks_cons_cons, List.cons_append, List.nil_append,
        List.length_cons] at hw hf ⊢
      refine Runs.bind (Runs.acceptSym_false (by rw [hw.head]; simp)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.ident hw.head) fun d' hd' => ?_
      refine Runs.bind (Runs.acceptSym_false (by rw [hw.tail.head]; simp)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.listComma_bind hw.tail.head ?_
      have := ih ctx _ f R (d' :: acc) (by simpa using hw.tail.tail) (by simp; omega)
      refine Runs.idx (by simp; omega) (Runs.mono this ?_)
      rintro r ⟨ms, rfl, hms⟩
      exact ⟨d' :: ms, by simp, by simp [Ident.erase_of_name (b := d) hd', hms]⟩

theorem Runs.moduleItem (p : Pos) (n : Ident) (ps : List Param) (ds : Option (List Ident))
    (a : Option Attachment) (b : List Stmt) (hp : (Item.module p n ps ds a b).printable = true)
    (ctx : Ctx) (i f : Nat) (R : List Kind) (start : Pos)
    (hw : Win ctx.input i ((Item.module p n ps ds a b).toks ++ R))
    (hf : 4 * (Item.module p n ps ds a b).toks.length + 5 ≤ f)
    (hd : (Item.module p n ps ds a b).toks.length ≤ ctx.depth) :
    Runs (moduleItem f start) ctx i (i + (Item.module p n ps ds a b).toks.length)
      (fun it => it.erase = (Item.module p n ps ds a b).erase) := by
  simp only [Item.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨hn, hps⟩, hds⟩, hb⟩, ha⟩ := hp
  have eb : Stmt.bodyToks b ++ R = .symbol "{" :: (Stmt.linesToks b ++ .symbol "}" :: R) := by
    simp [Stmt.bodyToks]
  rw [Item.toks_module] at hw hf hd ⊢
  simp only [List.cons_append, List.append_assoc, List.length_cons, List.length_append]
    at hw hf hd ⊢
  unfold Parse.moduleItem
  refine Runs.kw_bind hw.head ?_
  refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
  refine Runs.sym_bind hw.tail.tail.head ?_
  have w := hw.tail.tail.tail
  refine Runs.bind (Runs.params true ps ctx _ f _ [] hps w (by omega) (by omega))
    fun ps' hps' => ?_
  obtain ⟨ms, rfl, hms⟩ := hps'
  have w2 := w.drop.tail
  cases ds with
  | none =>
    simp only [domToks, List.nil_append, List.length_nil] at w2 hf hd ⊢
    rw [eb] at w2
    refine Runs.bind (Runs.acceptKw_false (attToks_head w2)) fun x hx => ?_
    subst x
    reduce_checks
    refine Runs.bind (Runs.pure (Q := (· = none)) rfl) fun o ho => ?_
    subst o
    refine Runs.bind (Runs.attachment_print a ha ctx _ f _ _ (by decide) w2 (by omega)
      (by omega)) fun x hx => ?_
    have w2' := w2.drop
    rw [← eb] at w2'
    refine Runs.bind (Runs.block_print b ctx _ f R hb w2' (by omega) (by omega)) fun b' hb' => ?_
    refine Runs.idx (by omega) (Runs.pure ?_)
    simp [Item.erase, Ident.erase_of_name (b := n) hid, hms, hb', hx]
  | some ds =>
    simp only [domToks, List.cons_append, List.append_assoc, List.nil_append, List.length_cons,
      List.length_append, List.length_nil] at w2 hf hd ⊢
    refine Runs.bind (Runs.acceptKw_true w2.head) fun x hx => ?_
    subst x
    reduce_checks
    have w3 := w2.tail
    have hdn : Runs (Parse.domainNames f []) ctx
        (i + 1 + 1 + 1 + (argToks (ps.map Param.toks)).length + 1 + 1 + 1)
        (i + 1 + 1 + 1 + (argToks (ps.map Param.toks)).length + 1 + 1 + 1 +
        (argToks (ds.map fun d => [Kind.ident d.name])).length + 1)
        (fun r => r.map Ident.erase = ds.map Ident.erase) :=
      Runs.mono (Runs.domainNames ds ctx _ f _ [] w3.tail (by omega)) (by
        rintro _ ⟨ms, rfl, hms⟩
        simpa using hms)
    have w5 := w3.tail.drop.tail
    refine Runs.bind (Runs.seqRight (Runs.sym w3.head) (Runs.map (g := some) hdn)) ?_
    rintro _ ⟨ds', hds', rfl⟩
    rw [eb] at w5
    refine Runs.bind (Runs.attachment_print a ha ctx _ f _ _ (by decide) w5 (by omega)
      (by omega)) fun x hx => ?_
    have w5' := w5.drop
    rw [← eb] at w5'
    refine Runs.bind (Runs.block_print b ctx _ f R hb w5' (by omega) (by omega)) fun b' hb' => ?_
    refine Runs.idx (by omega) (Runs.pure ?_)
    simp [Item.erase, Ident.erase_of_name (b := n) hid, hms, hb', hds', hx]

theorem Item.toks_extern (p : Pos) (n : Ident) (ds : Option (List Ident)) (kp : Pos) (k : String)
    (b : List Stmt) : (Item.extern p n ds kp k b).toks = .keyword "extern" :: .keyword "module" ::
      .ident n.name :: .symbol "(" :: .symbol ")" :: (domToks ds ++ .symbol "=" :: .string k ::
      Stmt.bodyToks b) := by
  cases ds <;> simp [Item.toks, domToks]

/-! The `=`, the key, the body, and the port check of an extern, after its `domains` clause. -/
theorem Runs.externTail (p : Pos) (n : Ident) (ds : Option (List Ident)) (kp : Pos) (k : String)
    (b : List Stmt) (hb : Stmt.printableAll b = true) (hx : (Parse.externPorts b).isNone = true)
    (ctx : Ctx) (j f : Nat) (R : List Kind) (start : Pos) (id : Ident) (hid : id.name = n.name)
    (ds' : Option (List Ident)) (hds : ds'.map (·.map Ident.erase) = ds.map (·.map Ident.erase))
    (hw : Win ctx.input j (.symbol "=" :: .string k :: (Stmt.bodyToks b ++ R)))
    (hf : 4 * (Stmt.bodyToks b).length ≤ f)
    (hd : j + 2 + (Stmt.bodyToks b).length ≤ ctx.depth + j) :
    Runs (Parse.externRest f start id ds') ctx j (j + 2 + (Stmt.bodyToks b).length)
      (fun it => it.erase = (Item.extern p n ds kp k b).erase) := by
  unfold Parse.externRest
  refine Runs.sym_bind hw.head ?_
  refine Runs.peek_bind ?_
  simp only [hw.tail.head]
  refine Runs.bind (Runs.seqRight Runs.bump (Runs.pure (Q := (· = k)) rfl)) fun key hkey => ?_
  subst hkey
  refine Runs.bind (Runs.block_print b ctx _ f R hb hw.tail.tail (by omega) (by omega))
    fun b' hb' => ?_
  have hn : Parse.externPorts b' = none := by
    have e1 := Stmt.externPorts_erase b'
    have e2 := Stmt.externPorts_erase b
    rw [hb'] at e1
    rw [← Option.isNone_iff_eq_none, ← e1, e2, hx]
  simp only [hn]
  refine Runs.idx (by omega) (Runs.pure ?_)
  simp [Item.erase, Ident.erase_of_name (b := n) hid, hds, hb']

/-! `externItem` reads a printable extern module back to it, up to positions. -/
theorem Runs.externItem (p : Pos) (n : Ident) (ds : Option (List Ident)) (kp : Pos) (k : String)
    (b : List Stmt) (hp : (Item.extern p n ds kp k b).printable = true) (ctx : Ctx) (i f : Nat)
    (R : List Kind) (start : Pos)
    (hw : Win ctx.input i ((Item.extern p n ds kp k b).toks ++ R))
    (hf : 4 * (Item.extern p n ds kp k b).toks.length + 5 ≤ f)
    (hd : (Item.extern p n ds kp k b).toks.length ≤ ctx.depth) :
    Runs (externItem f start) ctx i (i + (Item.extern p n ds kp k b).toks.length)
      (fun it => it.erase = (Item.extern p n ds kp k b).erase) := by
  simp only [Item.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨hn, hds⟩, -⟩, hb⟩, hx⟩ := hp
  rw [Item.toks_extern] at hw hf hd ⊢
  simp only [List.cons_append, List.append_assoc, List.length_cons, List.length_append]
    at hw hf hd ⊢
  unfold Parse.externItem
  refine Runs.kw_bind hw.head ?_
  refine Runs.peek_bind ?_
  simp only [isKw_of hw.tail.head]
  reduce_checks
  refine Runs.kw_bind hw.tail.head ?_
  refine Runs.bind (Runs.ident hw.tail.tail.head) fun id hid => ?_
  refine Runs.peek_bind ?_
  refine Runs.sym_bind hw.tail.tail.tail.head ?_
  refine Runs.bind (Runs.acceptSym_true hw.tail.tail.tail.tail.head) fun x hx' => ?_
  subst x
  reduce_checks
  have w2 := hw.tail.tail.tail.tail.tail
  cases ds with
  | none =>
    simp only [domToks, List.nil_append, List.length_nil] at w2 hf hd ⊢
    refine Runs.bind (Runs.acceptKw_false (by rw [w2.head]; decide)) fun x hx' => ?_
    subst x
    reduce_checks
    refine Runs.bind (Runs.pure (Q := (· = none)) rfl) fun o ho => ?_
    subst o
    refine Runs.bind (Runs.noAttachment (f := f) (by rw [w2.head]; decide)) fun _ _ => ?_
    exact Runs.idx (by omega) (Runs.externTail p n none kp k b hb hx ctx _ f R start id hid none
      rfl w2 (by omega) (by omega))
  | some ds =>
    simp only [domToks, List.cons_append, List.append_assoc, List.nil_append, List.length_cons,
      List.length_append, List.length_nil] at w2 hf hd ⊢
    refine Runs.bind (Runs.acceptKw_true w2.head) fun x hx' => ?_
    subst x
    reduce_checks
    have w3 := w2.tail
    have hdn : Runs (Parse.domainNames f []) ctx (i + 1 + 1 + 1 + 1 + 1 + 1 + 1)
        (i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (argToks (ds.map fun d => [Kind.ident d.name])).length
          + 1)
        (fun r => r.map Ident.erase = ds.map Ident.erase) :=
      Runs.mono (Runs.domainNames ds ctx _ f _ [] w3.tail (by omega)) (by
        rintro _ ⟨ms, rfl, hms⟩
        simpa using hms)
    have w5 := w3.tail.drop.tail
    refine Runs.bind (Runs.seqRight (Runs.sym w3.head) (Runs.map (g := some) hdn)) ?_
    rintro _ ⟨ds', hds', rfl⟩
    refine Runs.bind (Runs.noAttachment (f := f) (by rw [w5.head]; decide)) fun _ _ => ?_
    exact Runs.idx (by omega) (Runs.externTail p n (some ds) kp k b hb hx ctx _ f R start id hid
      (some ds') (by simp [hds']) w5 (by omega) (by omega))

/-! `bitRange` reads the bounds of a bit range after its `[`, up to its `]` (ADR 0057). -/
theorem Runs.bitRange (r : BitRange) (hp : r.printable = true) (ctx : Ctx) (i f : Nat)
    (R : List Kind)
    (hw : Win ctx.input i (r.hi.toks 0 ++
      (((r.lo.map fun l => .symbol ":" :: l.toks 0).getD []) ++ .symbol "]" :: R)))
    (hf : 4 * r.toks.length + 1 ≤ f) (hd : r.toks.length ≤ ctx.depth) :
    Runs (Parse.bitRange f) ctx i (i + r.toks.length - 1) (fun q => q.erase = r.erase) := by
  obtain ⟨hi, lo⟩ := r
  simp only [BitRange.printable, Bool.and_eq_true] at hp
  obtain ⟨hh, hl⟩ := hp
  unfold Parse.bitRange
  cases lo with
  | none =>
    simp only [Option.map_none, Option.getD_none, List.nil_append] at hw
    have hT : (BitRange.mk hi none).toks.length = (hi.toks 0).length + 2 := by
      simp [BitRange.toks]
    rw [hT] at hf hd ⊢
    refine Runs.bind (Runs.value hi hh ctx i f _ R hw (After.close (Or.inr rfl)) (by omega)
      (by omega)) fun h' hh' => ?_
    have w := hw.drop
    refine Runs.peek_bind ?_
    have h1 : isSym ":" (tokenAt ctx.input (i + (hi.toks 0).length)) = false := by
      unfold isSym; rw [w.head]; decide
    have h2 : isSym "]" (tokenAt ctx.input (i + (hi.toks 0).length)) = true := by
      unfold isSym; rw [w.head]; decide
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bump_bind (Runs.idx (by omega) (Runs.pure ?_))
    simp [BitRange.erase, hh']
  | some l =>
    have hl' : l.printable = true := by simpa using hl
    simp only [Option.map_some, Option.getD_some, List.cons_append] at hw
    have hT : (BitRange.mk hi (some l)).toks.length =
        (hi.toks 0).length + (l.toks 0).length + 3 := by
      simp [BitRange.toks] <;> omega
    rw [hT] at hf hd ⊢
    refine Runs.bind (Runs.value hi hh ctx i f _ _ hw After.colon (by omega) (by omega))
      fun h' hh' => ?_
    have w := hw.drop
    refine Runs.peek_bind ?_
    have h1 : isSym ":" (tokenAt ctx.input (i + (hi.toks 0).length)) = true := by
      unfold isSym; rw [w.head]; decide
    simp only [h1, ↓reduceIte]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.value l hl' ctx _ f _ R w.tail (After.close (Or.inr rfl)) (by omega)
      (by omega)) fun l' hl'' => ?_
    have w2 := w.tail.drop
    refine Runs.sym_bind w2.head (Runs.idx (by omega) (Runs.pure ?_))
    simp [BitRange.erase, hh', hl'']

/-!
`member` reads a member of a struct with the word type `w`, up to the `,` at its end (ADR 0057).
-/
theorem Runs.member (s : Ident) (w : Option TypeExpr) (m : Member)
    (hp : m.printable w.isSome = true) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (hw : Win ctx.input i (m.toks ++ R)) (hf : 4 * m.toks.length ≤ f)
    (hd : m.toks.length ≤ ctx.depth) :
    Runs (Parse.member s w f) ctx i (i + m.toks.length - 1) (fun q => q.erase = m.erase) := by
  unfold Parse.member
  cases m with
  | reserved p r =>
    simp only [Member.printable, Bool.and_eq_true] at hp
    obtain ⟨hw0, hr⟩ := hp
    cases w with
    | none => simp at hw0
    | some w =>
    have e : (Member.reserved p r).toks ++ R = .ident "_" :: .symbol "[" :: (r.hi.toks 0 ++
        (((r.lo.map fun l => .symbol ":" :: l.toks 0).getD []) ++ .symbol "]" ::
          .symbol "," :: R)) := by
      simp [Member.toks, BitRange.toks]
    have hT : (Member.reserved p r).toks.length = r.toks.length + 2 := by
      simp [Member.toks]
    rw [e] at hw
    rw [hT] at hf hd ⊢
    refine Runs.bind (Runs.ident hw.head) fun id hid => ?_
    refine Runs.peek_bind ?_
    have h1 : isSym "[" (tokenAt ctx.input (i + 1)) = true := by
      unfold isSym; rw [hw.tail.head]; decide
    simp only [h1, ↓reduceIte]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.bitRange r hr ctx _ f _ hw.tail.tail (by omega) (by omega))
      fun r' hr' => ?_
    simp only [hid, beq_self_eq_true, ↓reduceIte]
    refine Runs.idx (by omega) (Runs.pure ?_)
    simp [Member.erase, hr']
  | field g =>
    obtain ⟨n, r, t⟩ := g
    simp only [Member.printable, Bool.and_eq_true] at hp
    obtain ⟨⟨hn, ht⟩, hr⟩ := hp
    cases r with
    | none =>
      cases w with
      | some w => simp at hr
      | none =>
      have e : (Member.field ⟨n, none, t⟩).toks ++ R = .ident n.name :: .symbol ":" ::
          (t.toks ++ .symbol "," :: R) := by
        simp [Member.toks, StructField.toks]
      have hT : (Member.field ⟨n, none, t⟩).toks.length = t.toks.length + 3 := by
        simp [Member.toks, StructField.toks] <;> omega
      rw [e] at hw
      rw [hT] at hf hd ⊢
      refine Runs.bind (Runs.ident hw.head) fun id hid => ?_
      refine Runs.peek_bind ?_
      have h1 : isSym "[" (tokenAt ctx.input (i + 1)) = false := by
        unfold isSym; rw [hw.tail.head]; decide
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.typeAnnotation t ht ctx _ f _ _ hw.tail (by decide) (by omega)
        (by omega)) fun ty' hty' => Runs.idx (by omega) (Runs.pure ?_)
      simp [Member.erase, StructField.erase, Ident.erase_of_name (b := n) hid, hty']
    | some r =>
      cases w with
      | none => simp at hr
      | some w =>
      simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq] at hr
      obtain ⟨hu, hr⟩ := hr
      have e : (Member.field ⟨n, some r, t⟩).toks ++ R = .ident n.name :: .symbol "[" ::
          (r.hi.toks 0 ++ (((r.lo.map fun l => .symbol ":" :: l.toks 0).getD []) ++
            .symbol "]" :: .symbol ":" :: (t.toks ++ .symbol "," :: R))) := by
        simp [Member.toks, StructField.toks, BitRange.toks]
      have hT : (Member.field ⟨n, some r, t⟩).toks.length =
          r.toks.length + t.toks.length + 3 := by
        simp [Member.toks, StructField.toks] <;> omega
      rw [e] at hw
      rw [hT] at hf hd ⊢
      refine Runs.bind (Runs.ident hw.head) fun id hid => ?_
      refine Runs.peek_bind ?_
      have h1 : isSym "[" (tokenAt ctx.input (i + 1)) = true := by
        unfold isSym; rw [hw.tail.head]; decide
      simp only [h1, ↓reduceIte]
      refine Runs.bump_bind ?_
      have hr' := Runs.bitRange r hr ctx (i + 1 + 1) f _ hw.tail.tail (by omega) (by omega)
      refine Runs.bind hr' fun r' hr'' => ?_
      have hne : (id.name == "_") = false := by simp [hid, hu]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have w2 : Win ctx.input (i + 1 + 1 + r.toks.length - 1)
          (.symbol ":" :: (t.toks ++ .symbol "," :: R)) := by
        have hwr : Win ctx.input (i + 1 + 1) ((r.hi.toks 0 ++
            (((r.lo.map fun l => .symbol ":" :: l.toks 0).getD []) ++ [.symbol "]"])) ++
            (.symbol ":" :: (t.toks ++ .symbol "," :: R))) := by
          simpa using hw.tail.tail
        have := hwr.drop
        have hl : (r.hi.toks 0 ++ (((r.lo.map fun l => Kind.symbol ":" :: l.toks 0).getD []) ++
            [Kind.symbol "]"])).length = r.toks.length - 1 := by
          simp [BitRange.toks]
        rw [hl] at this
        have he : i + 1 + 1 + (r.toks.length - 1) = i + 1 + 1 + r.toks.length - 1 := by
          have : 1 ≤ r.toks.length := by simp [BitRange.toks]
          omega
        rw [← he]
        exact this
      refine Runs.bind (Runs.typeAnnotation t ht ctx _ f _ _ w2 (by decide) (by omega)
        (by omega)) fun ty' hty' => Runs.idx (by omega) (Runs.pure ?_)
      simp [Member.erase, StructField.erase, Ident.erase_of_name (b := n) hid, hty', hr'']

/-! `members` reads the members of a struct after its `{`, up to its `}`. -/
theorem Runs.members (s : Ident) (w : Option TypeExpr) (ms : List Member)
    (hp : ms.all (Member.printable w.isSome) = true) :
    ∀ (ctx : Ctx) (i f : Nat) (R : List Kind) (acc : List Member),
    Win ctx.input i (ms.flatMap Member.toks ++ .symbol "}" :: R) →
    4 * (ms.flatMap Member.toks).length + 1 ≤ f →
    (ms.flatMap Member.toks).length ≤ ctx.depth →
    Runs (members s w f acc) ctx i (i + (ms.flatMap Member.toks).length + 1)
      (fun r => ∃ ns, r = acc.reverse ++ ns ∧ ns.map Member.erase = ms.map Member.erase) := by
  induction ms with
  | nil =>
    intro ctx i f R acc hw hf _
    simp only [List.flatMap_nil, List.nil_append, List.length_nil] at hw hf ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.members]
    refine Runs.bind (Runs.acceptSym_true hw.head) fun b hb => ?_
    subst b
    exact Runs.pure ⟨[], by simp, rfl⟩
  | cons x xs ih =>
    intro ctx i f R acc hw hf hd
    simp only [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨hx, hxs⟩ := hp
    obtain ⟨n0, ks, hks⟩ : ∃ n0 ks, x.toks = .ident n0 :: ks ++ [.symbol ","] := by
      cases x with
      | reserved p r => exact ⟨"_", r.toks, by simp [Member.toks]⟩
      | field g =>
        exact ⟨g.name.name, (g.range.map BitRange.toks).getD [] ++ .symbol ":" :: g.ty.toks,
          by simp [Member.toks, StructField.toks]⟩
    have e : (x :: xs).flatMap Member.toks ++ .symbol "}" :: R =
        x.toks ++ (xs.flatMap Member.toks ++ .symbol "}" :: R) := by simp
    have hT : ((x :: xs).flatMap Member.toks).length =
        x.toks.length + (xs.flatMap Member.toks).length := by simp
    rw [e] at hw
    rw [hT] at hf hd ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.members]
    have hx0 : (tokenAt ctx.input i).kind ≠ .symbol "}" := by
      rw [hw.head' (k := .ident n0) (by rw [hks]; simp)]; simp
    refine Runs.bind (Runs.acceptSym_false hx0) fun b hb => ?_
    subst b
    reduce_checks
    refine Runs.bind (Runs.member s w x hx ctx i f _ hw (by omega) (by omega)) fun y hy => ?_
    have hlen : 1 ≤ x.toks.length := by rw [hks]; simp
    have w1 : Win ctx.input (i + x.toks.length - 1)
        (.symbol "," :: (xs.flatMap Member.toks ++ .symbol "}" :: R)) := by
      have hwr : Win ctx.input i ((Kind.ident n0 :: ks) ++
          (Kind.symbol "," :: (xs.flatMap Member.toks ++ Kind.symbol "}" :: R))) := by
        rw [hks] at hw; simpa using hw
      have := hwr.drop
      have he : i + (Kind.ident n0 :: ks).length = i + x.toks.length - 1 := by
        rw [hks]; simp
      rw [he] at this
      exact this
    refine Runs.bind (Runs.acceptSym_false (by rw [w1.head]; decide)) fun b hb => ?_
    subst b
    reduce_checks
    refine Runs.listComma_bind w1.head ?_
    refine Runs.idx (by omega) (Runs.mono (ih hxs ctx _ f R (y :: acc) w1.tail
      (by omega) (by omega)) ?_)
    rintro r ⟨ns, rfl, hns⟩
    refine ⟨y :: ns, by simp, ?_⟩
    simp [hns, hy]

/-! The kinds of the word type of a struct, with its `:`, or none. -/
def wordToks (w : Option TypeExpr) : List Kind := (w.map fun w => .symbol ":" :: w.toks).getD []

theorem Runs.structItem (p : Pos) (n : Ident) (ps : List Param) (w : Option TypeExpr)
    (ms : List Member)
    (hp : (Item.struct p n ps w ms).printable = true) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (start : Pos) (hw : Win ctx.input i ((Item.struct p n ps w ms).toks ++ R))
    (hf : 4 * (Item.struct p n ps w ms).toks.length + 5 ≤ f)
    (hd : (Item.struct p n ps w ms).toks.length ≤ ctx.depth) :
    Runs (structItem f start) ctx i (i + (Item.struct p n ps w ms).toks.length)
      (fun it => it.erase = (Item.struct p n ps w ms).erase) := by
  simp only [Item.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hn, hps⟩, hw0⟩, hms⟩ := hp
  unfold Parse.structItem
  have body : ∀ (j : Nat) (qs : List Param), qs.map Param.erase = ps.map Param.erase →
      Win ctx.input j (wordToks w ++ .symbol "{" :: (ms.flatMap Member.toks ++ .symbol "}" :: R)) →
      i ≤ j →
      j + (wordToks w).length + (ms.flatMap Member.toks).length + 2 =
        i + (Item.struct p n ps w ms).toks.length →
      ∀ id : Ident, id.name = n.name →
      Runs ((do
          let w' ← if ← Parse.acceptSym ":" then some <$> Parse.typeTop f else Pure.pure none
          Parse.sym "{"
          return Item.struct start id qs w' (← Parse.members id w' f [])) : P Item) ctx j
        (i + (Item.struct p n ps w ms).toks.length)
        (fun it => it.erase = (Item.struct p n ps w ms).erase) := by
    intro j qs hqs hwj hij hj id hid
    have tail : ∀ (j' : Nat) (w' : Option TypeExpr), w'.map TypeExpr.erase = w.map TypeExpr.erase →
        Win ctx.input j' (.symbol "{" :: (ms.flatMap Member.toks ++ .symbol "}" :: R)) →
        j' + (ms.flatMap Member.toks).length + 2 = i + (Item.struct p n ps w ms).toks.length →
        j ≤ j' →
        Runs ((do
            Parse.sym "{"
            return Item.struct start id qs w' (← Parse.members id w' f [])) : P Item) ctx j'
          (i + (Item.struct p n ps w ms).toks.length)
          (fun it => it.erase = (Item.struct p n ps w ms).erase) := by
      intro j' w' hw' wj hj' hjj
      have hsome : w'.isSome = w.isSome := by
        cases w <;> cases w' <;> simp_all
      refine Runs.sym_bind wj.head ?_
      refine Runs.bind (Runs.members id w' ms (by rw [hsome]; exact hms) ctx _ f R [] wj.tail
        (by omega) (by omega)) fun ms' hms' => ?_
      obtain ⟨ns, rfl, hns⟩ := hms'
      refine Runs.idx (by omega) (Runs.pure ?_)
      simp [Item.erase, Ident.erase_of_name (b := n) hid, hqs, hns, hw']
    cases w with
    | none =>
      simp only [wordToks, Option.map_none, Option.getD_none, List.nil_append] at hwj
      refine Runs.bind (Runs.acceptSym_false (by rw [hwj.head]; decide)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.pure (Q := (· = none)) rfl) fun w' hw' => ?_
      subst w'
      exact tail j none rfl hwj (by simpa [wordToks] using hj) (Nat.le_refl _)
    | some w =>
      simp only [wordToks, Option.map_some, Option.getD_some, List.cons_append,
        List.length_cons] at hwj hj
      simp only [Option.all_some] at hw0
      refine Runs.bind (Runs.acceptSym_true hwj.head) fun b hb => ?_
      subst b
      reduce_checks
      have hlt : w.toks.length ≤ (Item.struct p n ps (some w) ms).toks.length := by
        simp [Item.toks] <;> omega
      refine Runs.bind (Runs.map (g := some) (Runs.typeTop w hw0 ctx (j + 1) f _ _ hwj.tail
        (by decide) (by omega) (by omega))) fun w' hw' => ?_
      obtain ⟨w'', hw'', rfl⟩ := hw'
      exact tail _ (some w'') (by simp [hw'']) hwj.tail.drop (by omega) (by omega)
  cases ps with
  | nil =>
    have e : (Item.struct p n [] w ms).toks ++ R = .keyword "struct" :: .ident n.name ::
        (wordToks w ++ .symbol "{" :: (ms.flatMap Member.toks ++ .symbol "}" :: R)) := by
      simp [Item.toks, wordToks]
    have hT : (Item.struct p n [] w ms).toks.length =
        (wordToks w).length + (ms.flatMap Member.toks).length + 4 := by
      simp [Item.toks, wordToks] <;> omega
    rw [e] at hw
    refine Runs.kw_bind hw.head ?_
    refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
    have w1 := hw.tail.tail
    have hne : (tokenAt ctx.input (i + 1 + 1)).kind ≠ .symbol "(" := by
      cases w with
      | none =>
        simp only [wordToks, Option.map_none, Option.getD_none, List.nil_append] at w1
        rw [w1.head]; decide
      | some w =>
        simp only [wordToks, Option.map_some, Option.getD_some, List.cons_append] at w1
        rw [w1.head]; decide
    refine Runs.bind (Runs.acceptSym_false hne) fun b hb => ?_
    subst b
    reduce_checks
    refine Runs.bind (Runs.pure (Q := (· = [])) rfl) fun qs hqs => ?_
    subst qs
    exact body _ [] rfl w1 (by omega) (by rw [hT]; omega) id hid
  | cons q qs =>
    have e : (Item.struct p n (q :: qs) w ms).toks ++ R = .keyword "struct" :: .ident n.name ::
        .symbol "(" :: (argToks ((q :: qs).map Param.toks) ++ .symbol ")" ::
        (wordToks w ++ .symbol "{" :: (ms.flatMap Member.toks ++ .symbol "}" :: R))) := by
      simp [Item.toks, wordToks]
    have hT : (Item.struct p n (q :: qs) w ms).toks.length =
        (argToks ((q :: qs).map Param.toks)).length + (wordToks w).length +
          (ms.flatMap Member.toks).length + 6 := by
      simp [Item.toks, wordToks] <;> omega
    rw [e] at hw
    rw [hT] at hf hd
    refine Runs.kw_bind hw.head ?_
    refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
    have w1 := hw.tail.tail
    refine Runs.bind (Runs.acceptSym_true w1.head) fun b hb => ?_
    subst b
    reduce_checks
    refine Runs.bind (Runs.params true (q :: qs) ctx _ f _ [] hps w1.tail (by omega) (by omega))
      fun ps' hps' => ?_
    obtain ⟨rs, rfl, hrs⟩ := hps'
    exact body _ _ (by simpa using hrs) w1.tail.drop.tail (by omega) (by rw [hT]; omega) id hid

/-! `payload` reads the payload types of a variant after its `(`, up to its `)`. -/
theorem Runs.payload (ts : List TypeExpr) : ∀ (ctx : Ctx) (i f : Nat) (R : List Kind)
    (acc : List TypeExpr), ts.all TypeExpr.printable = true →
    Win ctx.input i (argToks (ts.map TypeExpr.toks) ++ .symbol ")" :: R) →
    4 * (argToks (ts.map TypeExpr.toks)).length + 2 ≤ f →
    (argToks (ts.map TypeExpr.toks)).length ≤ ctx.depth →
    Runs (payload f acc) ctx i (i + (argToks (ts.map TypeExpr.toks)).length + 1)
      (fun r => ∃ ms, r = acc.reverse ++ ms ∧ ms.map TypeExpr.erase = ts.map TypeExpr.erase) := by
  induction ts with
  | nil =>
    intro ctx i f R acc _ hw hf _
    simp only [List.map_nil, Print.argToks, List.intercalate_nil, List.nil_append,
      List.length_nil] at hw hf ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.payload]
    refine Runs.bind (Runs.acceptSym_true hw.head) fun b hb => ?_
    subst b
    exact Runs.pure ⟨[], by simp, rfl⟩
  | cons q qs ih =>
    intro ctx i f R acc hp hw hf hd
    simp only [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨k, ks, hks, hk⟩ := TypeExpr.toks_head q
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.payload]
    cases qs with
    | nil =>
      simp only [List.map_cons, List.map_nil, argToks_single] at hw hf hd ⊢
      refine Runs.bind (Runs.acceptSym_false (by
        rw [hw.head' (k := k) (by simp [hks])]; exact hk.1)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.typeTop q hp.1 ctx i f _ R hw (by decide) (by omega) (by omega))
        fun q' hq' => ?_
      refine Runs.bind (Runs.acceptSym_true hw.drop.head) fun b hb => ?_
      subst b
      reduce_checks
      exact Runs.pure ⟨[q'], by simp, by simp [hq']⟩
    | cons q2 qs2 =>
      simp only [List.map_cons, argToks_cons_cons, List.append_assoc, List.cons_append,
        List.length_append, List.length_cons] at hw hf hd ⊢
      have hw' : Win ctx.input i (q.toks ++ .symbol "," ::
          (argToks ((q2 :: qs2).map TypeExpr.toks) ++ .symbol ")" :: R)) := by
        simpa using hw
      refine Runs.bind (Runs.acceptSym_false (by
        rw [hw'.head' (k := k) (by simp [hks])]; exact hk.1)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.bind (Runs.typeTop q hp.1 ctx i f _ _ hw' (by decide) (by omega) (by omega))
        fun q' hq' => ?_
      have w := hw'.drop
      refine Runs.bind (Runs.acceptSym_false (by rw [w.head]; decide)) fun b hb => ?_
      subst b
      reduce_checks
      refine Runs.listComma_bind w.head ?_
      have := ih ctx _ f R (q' :: acc) hp.2 w.tail (by simp; omega) (by simp; omega)
      refine Runs.idx (by simp; omega) (Runs.mono this ?_)
      rintro r ⟨ms, rfl, hms⟩
      exact ⟨q' :: ms, by simp, by simp [hq', hms]⟩

/-! The kinds of a variant: its name, its payload, `=`, its tag value, and `,`. -/
theorem Variant.toks_eq (v : Variant) : v.toks = .ident v.name.name ::
    (Variant.payloadToks v.payload ++ .symbol "=" :: (v.tag.toks 0 ++ [.symbol ","])) := by
  simp [Variant.toks]

/-! `variant` reads a variant up to its `,`. -/
theorem Runs.variant (n : Ident) (ps : List TypeExpr) (tag : Expr)
    (hp : (Variant.mk n ps tag).printable = true) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (hw : Win ctx.input i (.ident n.name :: (Variant.payloadToks ps ++
      .symbol "=" :: (tag.toks 0 ++ .symbol "," :: R))))
    (hf : 4 * ((Variant.payloadToks ps).length + (tag.toks 0).length) + 5 ≤ f)
    (hd : (Variant.payloadToks ps).length + (tag.toks 0).length ≤ ctx.depth) :
    Runs (variant f) ctx i (i + 1 + (Variant.payloadToks ps).length + 1 + (tag.toks 0).length)
      (fun v => v.erase = (Variant.mk n ps tag).erase) := by
  simp only [Variant.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨hn, hps⟩, htag⟩ := hp
  unfold Parse.variant
  refine Runs.bind (Runs.ident hw.head) fun id hid => ?_
  cases ps with
  | nil =>
    have e : Variant.payloadToks [] = [] := rfl
    rw [e] at hw hf hd ⊢
    simp only [List.nil_append, List.length_nil] at hw hf hd ⊢
    refine Runs.bind (Runs.acceptSym_false (by rw [hw.tail.head]; decide)) fun b hb => ?_
    subst b
    reduce_checks
    refine Runs.bind (Runs.pure (Q := (· = [])) rfl) fun ps' hps' => ?_
    subst ps'
    refine Runs.sym_bind hw.tail.head ?_
    refine Runs.bind (Runs.value tag htag ctx _ f _ _ hw.tail.tail After.comma (by omega)
      (by omega)) fun v' hv' => Runs.idx (by omega) (Runs.pure ?_)
    simp [Variant.erase, Ident.erase_of_name (b := n) hid, hv']
  | cons q qs =>
    have e : Variant.payloadToks (q :: qs) =
        .symbol "(" :: (argToks ((q :: qs).map TypeExpr.toks) ++ [.symbol ")"]) := rfl
    rw [e] at hw hf hd ⊢
    simp only [List.cons_append, List.append_assoc, List.length_cons, List.length_append,
      List.length_nil] at hw hf hd ⊢
    refine Runs.bind (Runs.acceptSym_true hw.tail.head) fun b hb => ?_
    subst b
    reduce_checks
    refine Runs.bind (Runs.payload (q :: qs) ctx _ f _ [] hps hw.tail.tail (by omega)
      (by omega)) fun ps' hps' => ?_
    obtain ⟨ms, rfl, hms⟩ := hps'
    have w := hw.tail.tail.drop.tail
    refine Runs.sym_bind w.head ?_
    refine Runs.bind (Runs.value tag htag ctx _ f _ _ w.tail After.comma (by omega)
      (by omega)) fun v' hv' => Runs.idx (by omega) (Runs.pure ?_)
    simp [Variant.erase, Ident.erase_of_name (b := n) hid, hv', hms]

/-! `variants` reads the variants of an enum after its `{`, up to its `}`. -/
theorem Runs.variants (vs : List Variant) (hp : vs.all Variant.printable = true) :
    ∀ (ctx : Ctx) (i f : Nat) (R : List Kind) (acc : List Variant),
    Win ctx.input i (vs.flatMap Variant.toks ++ .symbol "}" :: R) →
    4 * (vs.flatMap Variant.toks).length + 1 ≤ f →
    (vs.flatMap Variant.toks).length ≤ ctx.depth →
    Runs (variants f acc) ctx i (i + (vs.flatMap Variant.toks).length + 1)
      (fun r => ∃ ms, r = acc.reverse ++ ms ∧ ms.map Variant.erase = vs.map Variant.erase) := by
  induction vs with
  | nil =>
    intro ctx i f R acc hw hf _
    simp only [List.flatMap_nil, List.nil_append, List.length_nil] at hw hf ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.variants]
    refine Runs.bind (Runs.acceptSym_true hw.head) fun b hb => ?_
    subst b
    exact Runs.pure ⟨[], by simp, rfl⟩
  | cons x xs ih =>
    intro ctx i f R acc hw hf hd
    simp only [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨n, ps, tag⟩ := x
    simp only [List.flatMap_cons, List.length_append] at hw hf hd ⊢
    rw [List.append_assoc, Variant.toks_eq] at hw
    rw [Variant.toks_eq] at hf hd ⊢
    simp only [List.cons_append, List.append_assoc, List.length_cons, List.length_append,
      List.length_nil] at hw hf hd ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.variants]
    refine Runs.bind (Runs.acceptSym_false (by rw [hw.head]; simp)) fun b hb => ?_
    subst b
    reduce_checks
    refine Runs.bind (Runs.variant n ps tag hp.1 ctx i f _ hw (by omega) (by omega))
      fun v hv => ?_
    have w := hw.tail.drop.tail.drop
    refine Runs.bind (Runs.acceptSym_false (by rw [w.head]; decide)) fun b hb => ?_
    subst b
    reduce_checks
    refine Runs.listComma_bind w.head ?_
    refine Runs.idx (by omega) (Runs.mono (ih hp.2 ctx _ f R (v :: acc) w.tail
      (by omega) (by omega)) ?_)
    rintro r ⟨ms, rfl, hms⟩
    exact ⟨v :: ms, by simp, by simp [hms, hv]⟩

theorem Runs.enumItem (p : Pos) (n : Ident) (ty : TypeExpr) (vs : List Variant)
    (hp : (Item.enum p n ty vs).printable = true) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (start : Pos) (hw : Win ctx.input i ((Item.enum p n ty vs).toks ++ R))
    (hf : 4 * (Item.enum p n ty vs).toks.length + 5 ≤ f)
    (hd : (Item.enum p n ty vs).toks.length ≤ ctx.depth) :
    Runs (enumItem f start) ctx i (i + (Item.enum p n ty vs).toks.length)
      (fun it => it.erase = (Item.enum p n ty vs).erase) := by
  simp only [Item.printable, Bool.and_eq_true] at hp
  obtain ⟨⟨hn, hty⟩, hvs⟩ := hp
  have e : (Item.enum p n ty vs).toks ++ R = .keyword "enum" :: .ident n.name ::
      .symbol ":" :: (ty.toks ++ .symbol "{" :: (vs.flatMap Variant.toks ++ .symbol "}" :: R)) := by
    simp [Item.toks]
  have hT : (Item.enum p n ty vs).toks.length =
      ty.toks.length + (vs.flatMap Variant.toks).length + 5 := by
    simp [Item.toks]; omega
  rw [e] at hw
  rw [hT] at hf hd ⊢
  unfold Parse.enumItem
  refine Runs.kw_bind hw.head ?_
  refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
  refine Runs.peek_bind ?_
  simp only [show isSym "(" (tokenAt ctx.input (i + 1 + 1)) = false by
    simp [isSym, hw.tail.tail.head], Bool.false_eq_true, ite_false]
  refine Runs.bind (Runs.typeAnnotation ty hty ctx _ f _ _ hw.tail.tail (by decide) (by omega)
    (by omega)) fun ty' hty' => ?_
  have w := hw.tail.tail.tail.drop
  refine Runs.sym_bind w.head ?_
  refine Runs.bind (Runs.variants vs hvs ctx _ f R [] w.tail (by omega) (by omega))
    fun vs' hvs' => ?_
  obtain ⟨ms, rfl, hms⟩ := hvs'
  refine Runs.idx (by omega) (Runs.pure ?_)
  simp [Item.erase, Ident.erase_of_name (b := n) hid, hty', hms]

/-! `declItem` reads the kinds of a printable item but an import or `pub` back to it. -/
theorem Runs.declItem (it : Item) (hpl : it.plain = true) (hp : it.printable = true) (ctx : Ctx)
    (i f : Nat) (R : List Kind) (hw : Win ctx.input i (it.toks ++ R))
    (hf : 4 * it.toks.length + 5 ≤ f) (hd : it.toks.length ≤ ctx.depth) :
    Runs (declItem f) ctx i (i + it.toks.length) (fun r => r.erase = it.erase) := by
  unfold Parse.declItem
  cases it with
  | «import» | pub => simp [Item.plain] at hpl
  | enum p n ty vs =>
    have hk : (tokenAt ctx.input i).kind = .keyword "enum" := hw.head' (by simp [Item.toks])
    refine Runs.peek_bind ?_
    simp only [hk]
    exact Runs.enumItem p n ty vs hp ctx i f R _ hw hf hd
  | struct p n ps w ms =>
    have hk : (tokenAt ctx.input i).kind = .keyword "struct" := hw.head' (by simp [Item.toks])
    refine Runs.peek_bind ?_
    simp only [hk]
    exact Runs.structItem p n ps w ms hp ctx i f R _ hw hf hd
  | alias p n ty =>
    simp only [Item.printable, Bool.and_eq_true] at hp
    have e : (Item.alias p n ty).toks ++ R = .keyword "type" :: .ident n.name ::
        .symbol "=" :: (ty.toks ++ .symbol ";" :: R) := by
      simp [Item.toks]
    have hT : (Item.alias p n ty).toks.length = ty.toks.length + 4 := by
      simp [Item.toks]
    rw [e] at hw
    rw [hT] at hf hd ⊢
    refine Runs.peek_bind ?_
    simp only [hw.head]
    refine Runs.mono (Runs.aliasDecl n ty hp.2 ctx i f _ _ R hw (by omega) (by omega)) ?_
    rintro _ ⟨id, ty', hid, hty', rfl⟩
    simp [Item.erase, Ident.erase_of_name (b := n) hid, hty']
  | const p n ty v =>
    simp only [Item.printable, Bool.and_eq_true] at hp
    obtain ⟨⟨hn, hty⟩, hv⟩ := hp
    have e : (Item.const p n ty v).toks ++ R = .keyword "const" :: .ident n.name ::
        .symbol ":" :: (ty.toks ++ .symbol "=" :: (v.toks 0 ++ .symbol ";" :: R)) := by
      simp [Item.toks]
    have hT : (Item.const p n ty v).toks.length = ty.toks.length + (v.toks 0).length + 5 := by
      simp [Item.toks]; omega
    rw [e] at hw
    rw [hT] at hf hd ⊢
    refine Runs.peek_bind ?_
    simp only [hw.head]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.ident hw.tail.head) fun id hid => ?_
    have w := hw.tail.tail
    refine Runs.bind (Runs.typeAnnotation ty hty ctx _ f _ _ w (by decide) (by omega)
      (by omega)) fun ty' hty' => ?_
    have w2 := w.tail.drop
    refine Runs.sym_bind w2.head ?_
    refine Runs.bind (Runs.value v hv ctx _ f _ _ w2.tail After.semi (by omega) (by omega))
      fun v' hv' => ?_
    refine Runs.sym_bind w2.tail.drop.head (Runs.idx (by omega) (Runs.pure ?_))
    simp [Item.erase, Ident.erase_of_name (b := n) hid, hv', hty']
  | fn p c n ps r b =>
    simp only [Item.printable, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨hn, hps⟩, hr⟩, hb⟩ := hp
    have e : (Item.fn p c n ps r b).toks ++ R = (if c then [.keyword "comptime"] else []) ++
        .keyword "fn" :: .ident n.name :: .symbol "(" :: (argToks (ps.map Param.toks) ++
        .symbol ")" :: .symbol "->" :: (r.toks ++ (Stmt.bodyToks b ++ R))) := by
      simp [Item.toks]
    have hT : (Item.fn p c n ps r b).toks.length = (if c then 1 else 0) +
        ((argToks (ps.map Param.toks)).length + r.toks.length + (Stmt.bodyToks b).length + 5) := by
      cases c <;> simp [Item.toks] <;> omega
    rw [e] at hw
    rw [hT] at hf hd ⊢
    refine Runs.peek_bind ?_
    cases c with
    | true =>
      simp only [ite_true, List.cons_append, List.nil_append] at hw hf hd ⊢
      simp only [hw.head]
      refine Runs.bump_bind ?_
      exact Runs.idx (by omega) (Runs.fnRest p true n ps r b hps hr hb ctx _ f R _ hw.tail
        (by omega) (by omega))
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.nil_append] at hw hf hd ⊢
      simp only [hw.head]
      exact Runs.idx (by omega) (Runs.fnRest p false n ps r b hps hr hb ctx _ f R _ hw
        (by omega) (by omega))
  | module p n ps ds a b =>
    have hk : (tokenAt ctx.input i).kind = .keyword "module" :=
      hw.head' (by simp [Item.toks_module])
    refine Runs.peek_bind ?_
    simp only [hk]
    exact Runs.moduleItem p n ps ds a b hp ctx i f R _ hw hf hd
  | extern p n ds kp k b =>
    have hk : (tokenAt ctx.input i).kind = .keyword "extern" :=
      hw.head' (by simp [Item.toks_extern])
    refine Runs.peek_bind ?_
    simp only [hk]
    exact Runs.externItem p n ds kp k b hp ctx i f R _ hw hf hd

/-! The parts of an import path after its first part: none, before `as`. -/
theorem Runs.importParts_end {ctx : Ctx} {i f : Nat} {first : Option Pos}
    (hk : (tokenAt ctx.input i).kind = .keyword "as") :
    Runs (importParts (f + 1) first) ctx i i (· = first) := by
  rw [Parse.importParts]
  refine Runs.peek_bind ?_
  have h : (tokenAt ctx.input i).kind ≠ .symbol "::" := by rw [hk]; decide
  simp only [isSym, beq_iff_eq, h, ite_false]
  exact Runs.pure rfl

/-! `importItem` reads `import`, the dependency, `as`, the alias, and `;`. -/
theorem Runs.importItem {ctx : Ctx} {i f : Nat} {start : Pos} {d n : Ident} {R : List Kind}
    (hw : Win ctx.input i
      (.keyword "import" :: .ident d.name :: .keyword "as" :: .ident n.name :: .symbol ";" :: R)) :
    Runs (importItem (f + 1) start) ctx i (i + 5)
      (fun r => r.erase = (Item.«import» start d n).erase) := by
  unfold Parse.importItem
  refine Runs.kw_bind hw.head ?_
  refine Runs.bind (Runs.ident hw.tail.head) fun a ha => ?_
  refine Runs.bind (Runs.importParts_end hw.tail.tail.head) fun first hfirst => ?_
  subst hfirst
  refine Runs.kw_bind hw.tail.tail.head ?_
  refine Runs.bind (Runs.ident hw.tail.tail.tail.head) fun z hz => ?_
  try dsimp only
  refine Runs.sym_bind hw.tail.tail.tail.tail.head (Runs.idx (by omega) (Runs.pure ?_))
  simp [Item.erase, Ident.erase_of_name (b := d) ha, Ident.erase_of_name (b := n) hz]

/-! `item` reads the kinds of a printable item back to it, up to positions. -/
theorem Runs.item (it : Item) (hp : it.printable = true) (ctx : Ctx) (i f : Nat) (R : List Kind)
    (hw : Win ctx.input i (it.toks ++ R))
    (hf : 4 * it.toks.length + 5 ≤ f) (hd : it.toks.length ≤ ctx.depth) :
    Runs (item f) ctx i (i + it.toks.length) (fun r => r.erase = it.erase) := by
  unfold Parse.item
  cases it with
  | «import» p d n =>
    have e : (Item.«import» p d n).toks ++ R = .keyword "import" :: .ident d.name ::
        .keyword "as" :: .ident n.name :: .symbol ";" :: R := by
      simp [Item.toks]
    have hT : (Item.«import» p d n).toks.length = 5 := by simp [Item.toks]
    rw [e] at hw
    rw [hT] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine Runs.peek_bind ?_
    simp only [hw.head]
    refine Runs.mono (Runs.importItem hw) ?_
    intro r hr
    rw [hr]
    simp [Item.erase]
  | pub p it =>
    simp only [Item.printable, Bool.and_eq_true] at hp
    have e : (Item.pub p it).toks ++ R = .keyword "pub" :: (it.toks ++ R) := by
      simp [Item.toks]
    have hT : (Item.pub p it).toks.length = it.toks.length + 1 := by simp [Item.toks]
    rw [e] at hw
    rw [hT] at hf hd ⊢
    refine Runs.peek_bind ?_
    simp only [hw.head]
    refine Runs.bump_bind ?_
    refine Runs.bind (Runs.declItem it hp.1 hp.2 ctx (i + 1) f R hw.tail (by omega) (by omega))
      fun r hr => ?_
    exact Runs.idx (by omega) (Runs.pure (by simp [Item.erase, hr]))
  | enum p n ty vs =>
    have hk : (tokenAt ctx.input i).kind = .keyword "enum" := hw.head' (by simp [Item.toks])
    refine Runs.peek_bind ?_
    simp only [hk]
    exact Runs.declItem _ rfl hp ctx i f R hw hf hd
  | struct p n ps fs =>
    have hk : (tokenAt ctx.input i).kind = .keyword "struct" := hw.head' (by simp [Item.toks])
    refine Runs.peek_bind ?_
    simp only [hk]
    exact Runs.declItem _ rfl hp ctx i f R hw hf hd
  | alias p n ty =>
    have hk : (tokenAt ctx.input i).kind = .keyword "type" := hw.head' (by simp [Item.toks])
    refine Runs.peek_bind ?_
    simp only [hk]
    exact Runs.declItem _ rfl hp ctx i f R hw hf hd
  | const p n ty v =>
    have hk : (tokenAt ctx.input i).kind = .keyword "const" := hw.head' (by simp [Item.toks])
    refine Runs.peek_bind ?_
    simp only [hk]
    exact Runs.declItem _ rfl hp ctx i f R hw hf hd
  | fn p c n ps r b =>
    cases c with
    | true =>
      have hk : (tokenAt ctx.input i).kind = .keyword "comptime" :=
        hw.head' (by simp [Item.toks])
      refine Runs.peek_bind ?_
      simp only [hk]
      exact Runs.declItem _ rfl hp ctx i f R hw hf hd
    | false =>
      have hk : (tokenAt ctx.input i).kind = .keyword "fn" := hw.head' (by simp [Item.toks])
      refine Runs.peek_bind ?_
      simp only [hk]
      exact Runs.declItem _ rfl hp ctx i f R hw hf hd
  | module p n ps ds a b =>
    have hk : (tokenAt ctx.input i).kind = .keyword "module" :=
      hw.head' (by simp [Item.toks_module])
    refine Runs.peek_bind ?_
    simp only [hk]
    exact Runs.declItem _ rfl hp ctx i f R hw hf hd
  | extern p n ds kp k b =>
    have hk : (tokenAt ctx.input i).kind = .keyword "extern" :=
      hw.head' (by simp [Item.toks_extern])
    refine Runs.peek_bind ?_
    simp only [hk]
    exact Runs.declItem _ rfl hp ctx i f R hw hf hd

theorem Item.headKind (it : Item) : ∃ k ks, it.toks = k :: ks ∧ k ≠ .eof := by
  have : ∃ k, it.toks.head? = some k ∧ k ≠ .eof := by
    cases it with
    | fn p c => cases c <;> simp [Item.toks]
    | module => simp [Item.toks_module]
    | extern => simp [Item.toks_extern]
    | const | struct | alias | enum | «import» | pub => simp [Item.toks]
  obtain ⟨k, hk, hne⟩ := this
  obtain ⟨ks, hks⟩ := List.head?_eq_some_iff.1 hk
  exact ⟨k, ks, hks, hne⟩

theorem printToks_cons (it : Item) (L : List Item) :
    Print.toks (it :: L) = it.toks ++ Print.toks L := by
  simp [Print.toks]

/-! `items` reads the kinds of printable items back to them, up to positions, until `eof`. -/
theorem Runs.items (L : List Item) : ∀ (ctx : Ctx) (i f : Nat) (R : List Kind)
    (acc : List Item), L.all Item.printable = true →
    Win ctx.input i (Print.toks L ++ .eof :: R) → 4 * (Print.toks L).length + 6 ≤ f →
    (Print.toks L).length ≤ ctx.depth →
    Runs (items f acc) ctx i (i + (Print.toks L).length)
      (fun r => ∃ ms, r = acc.reverse ++ ms ∧ ms.map Item.erase = L.map Item.erase) := by
  induction L with
  | nil =>
    intro ctx i f R acc _ hw hf _
    simp only [Print.toks, List.flatMap_nil, List.nil_append, List.length_nil] at hw hf ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.items]
    refine Runs.peek_bind ?_
    simp only [hw.head, beq_self_eq_true, ite_true]
    exact Runs.pure ⟨[], by simp, rfl⟩
  | cons it L ih =>
    intro ctx i f R acc hp hw hf hd
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [printToks_cons, List.append_assoc] at hw
    simp only [printToks_cons, List.length_append] at hf hd ⊢
    obtain ⟨k, ks, hks, hk⟩ := Item.headKind it
    have h1 : 1 ≤ it.toks.length := by simp [hks]
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Parse.items]
    refine Runs.peek_bind ?_
    have hk0 := hw.head' (k := k) (by simp [hks])
    simp only [hk0, show (k == Kind.eof) = false from by rw [Kind.beq_eq]; exact decide_eq_false hk,
      Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.item it hp.1 ctx i f _ hw (by omega) (by omega)) fun it' hit' => ?_
    refine Runs.idx (by omega) (Runs.mono (ih ctx _ f R (it' :: acc) hp.2 hw.drop
      (by omega) (by omega)) ?_)
    rintro r ⟨ms, rfl, hms⟩
    exact ⟨it' :: ms, by simp, by simp [hit', hms]⟩

end Silicon.Source.ParsePrint
