-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval

/-!
The fuel of the evaluator: a part of the theorem `eval_cost` of section 10.3 of the front-end
spec. The result of `Eval` does not depend on spare fuel, and less fuel than a run uses gives
`S015`.

`Follows cap x y` relates two runs of `M`. Each time that `x` succeeds from the state `s` to
`s'`, it used `u = s.fuel - s'.fuel` units and did not add fuel. Then `y` from `s` with any
fuel `F ≤ cap` gives the value of `x` and the state `s'` with the fuel `F - u` if `u ≤ F`. If
`F < u`, it stops with `S015` and the records before it. The other fields of the state are
equal. Only `charge` reads the fuel in the evaluator, and nothing catches an error, so each
function of the evaluator follows itself. The cap holds the invariant "fuel ≤ bound" of the run
`y`. A run `y` within the cap never reaches the bound 0 when it has fuel for the work.

`Proof.Fuel.Inst` closes `follows_all`: it gives `Follows n' (f n a) (f n' a)` for `eval`,
`typeExpr`, `stmt`, and `block` at any two bounds `n` and `n'`. `Follows.shift` and
`Follows.short` read off the two directions for one run. `observe_budget` is the budget boundary
of `Eval.observeRun`, with the records: it needs only `∀ n n', Follows n' (act n) (act n')` of the
action. `run_budget` is its projection to the result. The elaborator and the lowering prove this
premise for their actions with the lemmas here (`Follows.bind` and the other lemmas of the monad,
and the tactic `follows`).
-/
namespace Silicon.Source.Eval.Fuel

open Resolve

/-- The fuel that a run from `s` to `s'` uses. -/
abbrev used (s s' : St) : Nat := s.fuel - s'.fuel

/-- The run of `y` with the fuel `F` agrees with the run of `x` that used `u` units. -/
@[reducible] def Follows.Res (a : α) (s' : St) (u F : Nat) (r : Except Stop (α × St)) :
    Prop :=
  (u ≤ F → r = .ok (a, { s' with fuel := F - u })) ∧
    (F < u → ∃ p m rs, r = .error ⟨⟨.S015, p, m⟩, rs⟩)

/--
`y` follows `x` with each fuel up to `cap`: a success of `x` that uses `u` units decides the
run of `y` with each such fuel (see the module doc).
-/
def Follows (cap : Nat) (x y : M α) : Prop :=
  ∀ c s a s', x c s = .ok (a, s') → s'.fuel ≤ s.fuel ∧ ∀ F, F ≤ cap →
    Follows.Res a s' (used s s') F (y c { s with fuel := F })

/-! The runs of the primitives of `M`. -/

theorem bind_apply (x : M α) (f : α → M β) (c : Ctx) (s : St) :
    (x >>= f) c s = match x c s with
      | .ok (a, s') => f a c s'
      | .error e => .error e := by
  show (x c s >>= fun p => f p.1 c p.2) = _
  cases x c s <;> rfl

theorem chargeWith_apply (p : Pos) (k : Nat) (cannot : Nat → String) (c : Ctx) (s : St) :
    chargeWith p k cannot c s = if k ≤ s.fuel then .ok ((), { s with fuel := s.fuel - k })
      else .error ⟨⟨.S015, p, cannot s.fuel⟩, s.records⟩ := by
  unfold chargeWith
  rw [bind_apply]
  show (if k ≤ s.fuel then _ else _ : M Unit) c s = _
  by_cases h : k ≤ s.fuel <;> simp only [h, ↓reduceIte] <;> rfl

theorem charge_apply (p : Pos) (k : Nat) (c : Ctx) (s : St) :
    charge p k c s = if k ≤ s.fuel then .ok ((), { s with fuel := s.fuel - k })
      else .error ⟨⟨.S015, p, payText k s.fuel⟩, s.records⟩ :=
  chargeWith_apply p k _ c s

theorem get_apply (c : Ctx) (s : St) : (get : M St) c s = .ok (s, s) := rfl

theorem set_apply (t : St) (c : Ctx) (s : St) : (set t : M PUnit) c s = .ok ((), t) := rfl

theorem read_apply (c : Ctx) (s : St) : (read : M Ctx) c s = .ok (c, s) := rfl

theorem pure_apply (a : α) (c : Ctx) (s : St) : (pure a : M α) c s = .ok (a, s) := rfl

/-- The run of `measure`: the value gets the difference of the fuel around the action. -/
theorem measure_apply (x : M α) (c : Ctx) (s : St) :
    measure x c s = match x c s with
      | .ok (a, s') => .ok ((a, s.fuel - s'.fuel), s')
      | .error e => .error e := by
  unfold measure
  simp only [bind_apply, get_apply, pure_apply]

namespace Follows

/-! The combinators of the monad. -/

theorem bind {x y : M α} {f g : α → M β} (hx : Follows cap x y)
    (hf : ∀ a, Follows cap (f a) (g a)) : Follows cap (x >>= f) (y >>= g) := by
  intro c s b s'' h
  rw [bind_apply] at h
  split at h
  next a s' hxs =>
    obtain ⟨m1, k1⟩ := hx c s a s' hxs
    obtain ⟨m2, k2⟩ := hf a c s' b s'' h
    refine ⟨Nat.le_trans m2 m1, fun F hF => ?_⟩
    have u : used s s'' = used s s' + used s' s'' := by simp only [used]; omega
    rw [bind_apply, u]
    by_cases h1 : used s s' ≤ F
    · rw [(k1 F hF).1 h1]
      have hF' : F - used s s' ≤ cap := by omega
      have e2 := k2 (F - used s s') hF'
      constructor
      · intro h2
        simp only []
        rw [e2.1 (by omega)]
        congr 3; omega
      · intro h2
        simp only []
        exact e2.2 (by omega)
    · obtain ⟨p, m, rs, he⟩ := (k1 F hF).2 (by omega)
      rw [he]
      exact ⟨fun _ => by omega, fun _ => ⟨p, m, rs, rfl⟩⟩
  next => cases h

/-- A computation that neither reads nor changes the fuel follows itself. -/
theorem of_frame {x : M α}
    (h : ∀ c s a s', x c s = .ok (a, s') →
      s'.fuel = s.fuel ∧ ∀ F, x c { s with fuel := F } = .ok (a, { s' with fuel := F })) :
    Follows cap x x := by
  intro c s a s' hx
  obtain ⟨e, k⟩ := h c s a s' hx
  refine ⟨Nat.le_of_eq e, fun F _ => ⟨fun _ => ?_, fun hF => by simp [used] at hF; omega⟩⟩
  rw [k F]; simp [used, e]

theorem pure (a : α) : Follows cap (Pure.pure a : M α) (Pure.pure a) :=
  of_frame fun _ _ _ _ h => by cases h; exact ⟨rfl, fun _ => rfl⟩

theorem fail (code : ErrorCode) (p : Pos) (m : String) :
    Follows cap (Eval.fail code p m : M α) (Eval.fail code p m) :=
  fun _ _ _ _ h => by cases h

theorem read : Follows cap (MonadReader.read : M Ctx) MonadReader.read :=
  of_frame fun _ _ _ _ h => by cases h; exact ⟨rfl, fun _ => rfl⟩

theorem chargeWith (p : Pos) (k : Nat) (cannot : Nat → String) :
    Follows cap (Eval.chargeWith p k cannot) (Eval.chargeWith p k cannot) := by
  intro c s a s' h
  rw [chargeWith_apply] at h
  split at h
  next hk =>
    cases h
    refine ⟨Nat.sub_le _ _, fun F _ => ⟨fun hF => ?_, fun hF => ?_⟩⟩
    · simp only [used] at hF ⊢
      rw [chargeWith_apply]
      simp only [show k ≤ F by omega, ↓reduceIte]
      congr 3; omega
    · simp only [used] at hF
      rw [chargeWith_apply]
      simp only [show ¬k ≤ F by omega, ↓reduceIte]
      exact ⟨_, _, _, rfl⟩
  · cases h

theorem charge (p : Pos) (k : Nat) : Follows cap (Eval.charge p k) (Eval.charge p k) :=
  chargeWith p k _

theorem get_bind {k k' : St → M α} (h : ∀ s, Follows cap (k s) (k' s))
    (hk : ∀ s F, k' { s with fuel := F } = k' s) : Follows cap (get >>= k) (get >>= k') := by
  intro c s a s' hx
  rw [bind_apply] at hx
  obtain ⟨m, k1⟩ := h s c s a s' hx
  refine ⟨m, fun F hF => ?_⟩
  rw [bind_apply]
  show Follows.Res _ _ _ _ ((k' { s with fuel := F }) c { s with fuel := F })
  rw [hk]
  exact k1 F hF

theorem modify (f : St → St) (hf : ∀ s F, f { s with fuel := F } = { f s with fuel := F })
    (hf' : ∀ s, (f s).fuel = s.fuel) : Follows cap (_root_.modify f : M PUnit) (_root_.modify f) :=
  of_frame fun c s a s' h => by
    cases h; exact ⟨hf' s, fun F => by show Except.ok ((), f { s with fuel := F }) = _; rw [hf]⟩

theorem withReader {x y : M α} (f : Ctx → Ctx) (h : Follows cap x y) :
    Follows cap (MonadWithReader.withReader f x) (MonadWithReader.withReader f y) :=
  fun c => h (f c)

theorem readThe : Follows cap (_root_.readThe Ctx : M Ctx) (_root_.readThe Ctx) :=
  of_frame fun _ _ _ _ h => by cases h; exact ⟨rfl, fun _ => rfl⟩

theorem withTheReader {x y : M α} (f : Ctx → Ctx) (h : Follows cap x y) :
    Follows cap (_root_.withTheReader Ctx f x) (_root_.withTheReader Ctx f y) :=
  fun c => h (f c)

theorem lift (p : Pos) (e : Except Fault α) : Follows cap (Eval.lift p e) (Eval.lift p e) := by
  cases e with
  | ok a => exact pure a
  | error f => exact fail _ _ _

theorem mapM {f g : β → M γ} (h : ∀ b, Follows cap (f b) (g b)) :
    ∀ xs : List β, Follows cap (xs.mapM f) (xs.mapM g)
  | [] => pure _
  | x :: xs => by
    rw [List.mapM_cons, List.mapM_cons]
    exact bind (h x) fun _ => bind (mapM h xs) fun _ => pure _

theorem optionMapM {f g : β → M γ} (h : ∀ b, Follows cap (f b) (g b)) :
    ∀ o : Option β, Follows cap (o.mapM f) (o.mapM g)
  | none => pure _
  | some b => bind (h b) fun _ => pure _

theorem forIn {f g : β → γ → M (ForInStep γ)} (h : ∀ b a, Follows cap (f b a) (g b a)) :
    ∀ (xs : List β) (init : γ), Follows cap (ForIn.forIn xs init f) (ForIn.forIn xs init g)
  | [], _ => pure _
  | x :: xs, init => by
    rw [List.forIn_cons, List.forIn_cons]
    refine bind (h x init) fun r => ?_
    cases r with
    | done a => exact pure a
    | yield a => exact forIn h xs a

theorem forInArray {f g : β → γ → M (ForInStep γ)} (h : ∀ b a, Follows cap (f b a) (g b a))
    (xs : Array β) (init : γ) :
    Follows cap (ForIn.forIn xs init f) (ForIn.forIn xs init g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact forIn h _ init

theorem forInRange {f g : Nat → γ → M (ForInStep γ)} (h : ∀ b a, Follows cap (f b a) (g b a))
    (r : Std.Legacy.Range) (init : γ) :
    Follows cap (ForIn.forIn r init f) (ForIn.forIn r init g) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn h _ init

/-- An entry function charges one unit, then runs its body one bound lower. -/
theorem charge_one (p : Pos) {f g : PUnit → M α} (h : ∀ u, Follows cap (f u) (g u)) :
    Follows (cap + 1) (Eval.charge p 1 >>= f) (Eval.charge p 1 >>= g) := by
  intro c s a s' hx
  rw [bind_apply, charge_apply] at hx
  by_cases h1 : 1 ≤ s.fuel
  · simp only [h1, ↓reduceIte] at hx
    obtain ⟨m, k⟩ := h () c _ a s' hx
    try simp only [] at m
    refine ⟨by omega, fun F hF => ?_⟩
    rw [bind_apply, charge_apply]
    by_cases hF0 : 1 ≤ F
    · simp only [hF0, ↓reduceIte]
      have r := k (F - 1) (by omega)
      simp only [used] at r ⊢
      refine ⟨fun hu => ?_, fun hu => ?_⟩
      · rw [r.1 (by omega)]; congr 3; omega
      · exact r.2 (by omega)
    · simp only [hF0, ↓reduceIte]
      exact ⟨fun hu => by simp only [used] at hu; omega, fun _ => ⟨_, _, _, rfl⟩⟩
  · simp [h1] at hx

/-- With no fuel, an entry function at the bound 0 fails as its charge does. -/
theorem exhaust (p q : Pos) {f : PUnit → M α} (h : ∀ u, Follows cap (f u) (f u)) :
    Follows 0 (Eval.charge p 1 >>= f) (exhausted q) := by
  intro c s a s' hx
  rw [bind_apply, charge_apply] at hx
  by_cases h1 : 1 ≤ s.fuel
  · simp only [h1, ↓reduceIte] at hx
    obtain ⟨m, _⟩ := h () c _ a s' hx
    try simp only [] at m
    refine ⟨by omega, fun F hF => ?_⟩
    have : F = 0 := by omega
    subst this
    unfold exhausted
    rw [bind_apply, charge_apply]
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte]
    exact ⟨fun hu => by simp only [used] at hu; omega, fun _ => ⟨_, _, _, rfl⟩⟩
  · simp [h1] at hx

/-- The bound 0 never succeeds. -/
theorem exhausted_left (p : Pos) (y : M α) : Follows cap (exhausted p) y := by
  intro c s a s' hx
  unfold exhausted at hx
  rw [bind_apply, charge_apply] at hx
  split at hx <;> cases hx

/--
The only read of the absolute fuel outside `charge`. It gives the difference of the fuel around
its action, and that difference is the same in each run that succeeds.
-/
theorem measure {x y : M α} (h : Follows cap x y) :
    Follows cap (Eval.measure x) (Eval.measure y) := by
  intro c s r s'' hx
  rw [measure_apply] at hx
  split at hx
  next a s' hxs =>
    cases hx
    obtain ⟨m, k⟩ := h c s _ _ hxs
    refine ⟨m, fun F hF => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · rw [measure_apply, (k F hF).1 hu]
      simp only [used] at hu ⊢
      rw [Nat.sub_sub_self hu]
    · obtain ⟨p, m, rs, he⟩ := (k F hF).2 hu
      exact ⟨p, m, rs, by rw [measure_apply, he]⟩
  next => cases hx

end Follows

attribute [irreducible] Follows

/--
Splits a goal `Follows cap x y` along the common structure of `x` and `y`. The local
hypotheses give the facts of the recursive calls.
-/
syntax "follows" (" [" term,* "]")? : tactic

/-- Applies the first of the given facts that fits the goal. -/
syntax "follows_by" " [" term,* "]" : tactic

macro_rules
  | `(tactic| follows_by []) => `(tactic| fail "no fact fits")
  | `(tactic| follows_by [$t:term]) => `(tactic| with_reducible apply $t)
  | `(tactic| follows_by [$t:term, $ts:term,*]) =>
    `(tactic| first | with_reducible apply $t | follows_by [$ts,*])

macro_rules | `(tactic| follows) => `(tactic| follows [])

macro_rules | `(tactic| follows [$ts,*]) => `(tactic| repeat' (first
  | intro _
  | with_reducible exact Follows.pure _
  | with_reducible exact Follows.charge _ _
  | with_reducible exact Follows.chargeWith _ _ _
  | with_reducible exact Follows.fail _ _ _
  | with_reducible exact Follows.read
  | with_reducible exact Follows.readThe
  | with_reducible apply Follows.withTheReader
  | with_reducible exact Follows.lift _ _
  | (with_reducible apply Follows.modify <;> intros <;> rfl)
  | (with_reducible apply Follows.get_bind; case hk => intros; rfl)
  | with_reducible apply Follows.withReader
  | with_reducible apply Follows.mapM
  | with_reducible apply Follows.optionMapM
  | with_reducible apply Follows.forIn
  | with_reducible apply Follows.forInRange
  | follows_by [$ts,*]
  | split
  | with_reducible apply Follows.bind
  | dsimp only))

/-! The helpers of the evaluator follow themselves. -/

section helpers
variable {cap : Nat}

theorem need_f (e : Resolve.Expr) (o : Option Out) : Follows cap (need e o) (need e o) := by
  unfold need; follows

theorem apply_f (p : Pos) (st : Except Fault Step) : Follows cap (apply p st) (apply p st) := by
  unfold apply; follows

theorem normal_f (p : Pos) (a : Agg) : Follows cap (Agg.normal p a) (Agg.normal p a) := by
  unfold Agg.normal; follows

theorem normalize_f (p : Pos) (a : Agg) : Follows cap (normalize p a) (normalize p a) := by
  unfold normalize; follows [normal_f]

theorem bounded_f (p : Pos) (d : Nat) : Follows cap (bounded p d) (bounded p d) := by
  unfold bounded; follows

theorem notHandle_f (p : Pos) (t : Ty) : Follows cap (notHandle p t) (notHandle p t) := by
  unfold notHandle; follows

theorem notInside_f (p : Pos) (t : Ty) (es : List Ty) :
    Follows cap (notInside p t es) (notInside p t es) := by
  unfold notInside; follows

theorem staticHandle_f (p : Pos) (s : String) (t : Ty) :
    Follows cap (staticHandle p s t) (staticHandle p s t) := by
  unfold staticHandle; follows

theorem staticValue_f (p : Pos) (s : String) (v : Val) :
    Follows cap (staticValue p s v) (staticValue p s v) := by
  unfold staticValue; follows

theorem memWord_f (p : Pos) (t : Ty) : Follows cap (memWord p t) (memWord p t) := by
  unfold memWord; follows [notHandle_f]

theorem noType_f (x : Part) : Follows cap (noType x) (noType x) := by
  unfold noType; follows

theorem waitFirst_f (v : Val) : Follows cap (waitFirst v) (waitFirst v) := by
  unfold waitFirst; follows [noType_f]

theorem staticWait_f (v : Val) : Follows cap (staticWait v) (staticWait v) := by
  unfold staticWait; follows [noType_f]

theorem untyped_f (q : Pos) (x : Part) : Follows cap (untyped q x : M α) (untyped q x) := by
  unfold untyped; follows [waitFirst_f]

theorem memDepth_f (p : Pos) (v : Val) : Follows cap (memDepth p v) (memDepth p v) := by
  unfold memDepth; follows [waitFirst_f]

theorem handleTy_f (p : Pos) (k : PrimType) (vs : List Val) :
    Follows cap (handleTy p k vs) (handleTy p k vs) := by
  unfold handleTy; follows [notHandle_f, memWord_f, memDepth_f, bounded_f]

theorem readAgg_f (p : Pos) (b : Base) (t : Ty) (k : Nat) :
    Follows cap (readAgg p b t k) (readAgg p b t k) := by
  unfold readAgg; follows [bounded_f, normal_f]

theorem readRef_f (p : Pos) (b : Base) (t : Ty) (k : Nat) :
    Follows cap (readRef p b t k) (readRef p b t k) := by
  unfold readRef; follows [readAgg_f]

theorem readHandle_f (p : Pos) (k : Nat) (h : Handle) :
    Follows cap (readHandle p k h) (readHandle p k h) := by
  unfold readHandle; follows [readAgg_f]

theorem baseData_f (p : Pos) (v : Val) : Follows cap (baseData p v) (baseData p v) := by
  unfold baseData; follows [readHandle_f, untyped_f]

mutual
  theorem readPart_f (p : Pos) :
      ∀ (k : Nat) (a : Agg), Follows cap (readPart p k a) (readPart p k a)
    | k, .array n ⟨xs⟩ => by
      rw [readPart.eq_def]; dsimp only; follows [readParts_f p (k + 1) xs]
    | k, .tuple n ⟨xs⟩ => by
      rw [readPart.eq_def]; dsimp only; follows [readParts_f p (k + 1) xs]
    | k, .static _ | k, .hw _ | k, .ref .. | k, .handle _ | k, .record .. | k, .list .. => by
      rw [readPart.eq_def]; dsimp only; follows [readHandle_f]

  theorem readParts_f (p : Pos) (k : Nat) :
      ∀ xs : List Agg, Follows cap (readParts p k xs) (readParts p k xs)
    | [] => by rw [readParts]; follows
    | x :: xs => by rw [readParts]; follows [readPart_f p k x, readParts_f p k xs]
end

theorem data_f (p : Pos) (v : Val) : Follows cap (data p v) (data p v) := by
  unfold data; follows [readPart_f, baseData_f]

theorem armData_f (p : Pos) (v : Val) : Follows cap (armData p v) (armData p v) := by
  unfold armData; follows [data_f]

theorem dataAt_f (p : Pos) (t : Ty) (v : Val) : Follows cap (dataAt p t v) (dataAt p t v) := by
  unfold dataAt; follows [data_f]

theorem conform_f (p : Pos) (t : Ty) (v : Value) :
    Follows cap (conform p t v) (conform p t v) := by
  unfold conform; follows [apply_f]

theorem copy_f (p : Pos) (o : Out) :
    Follows cap (copy p o) (copy p o) := by
  unfold copy; follows

theorem hold_f (o : Out) : Follows cap (hold o) (hold o) := by
  unfold hold waits; follows

theorem release_f (o : Out) : Follows cap (release o) (release o) := by
  unfold release waits; follows

theorem pend_f (p : Pos) (x : String) (i : Nat) : Follows cap (pend p x i) (pend p x i) := by
  unfold pend; follows

theorem shut_f (i : Nat) : Follows cap (shut i) (shut i) := by
  unfold shut; follows

theorem held_f (p : Pos) (i : Nat) : Follows cap (held p i) (held p i) := by
  unfold held; follows

theorem changesOf_f (o : Out) : Follows cap (changesOf o) (changesOf o) := by
  unfold changesOf; follows

theorem static_f (p : Pos) (v : Val) :
    Follows cap (static p v) (static p v) := by
  unfold static; follows [untyped_f]

theorem argHw_f (p : Pos) (v : Val) : Follows cap (argHw p v) (argHw p v) := by
  unfold argHw; follows

theorem test_f (p : Pos) (v : Val) :
    Follows cap (test p v) (test p v) := by
  unfold test; follows [untyped_f]

theorem place_f (e : Resolve.Expr) :
    Follows cap (place e) (place e) := by
  unfold place; follows

theorem int_f (p : Pos) (v : Val) :
    Follows cap (int p v) (int p v) := by
  unfold int; follows [untyped_f]

theorem unify_f (p : Pos) (op : BinOp) (a b : Value) :
    Follows cap (unify p op a b) (unify p op a b) := by
  unfold unify; follows [conform_f]

theorem range_f (p : Pos) (a z : Int) :
    Follows cap (range p a z) (range p a z) := by
  unfold range; follows

theorem hwNode_f (p : Pos) (t : Ty) (op : Op) (xs : List Hw) :
    Follows cap (hwNode p t op xs) (hwNode p t op xs) := by
  unfold hwNode; follows

theorem node_f (p : Pos) (t : Ty) (op : Op) (xs : List Hw) :
    Follows cap (node p t op xs) (node p t op xs) := by
  unfold node; follows [hwNode_f]

theorem lit_f (p : Pos) (v : Value) :
    Follows cap (lit p v) (lit p v) := by
  unfold lit; follows

theorem litAt_f (p : Pos) (t : Ty) (v : Value) :
    Follows cap (litAt p t v) (litAt p t v) := by
  unfold litAt; follows [lit_f, conform_f]

theorem hwPair_f (p : Pos) (a b : Val) :
    Follows cap (hwPair p a b) (hwPair p a b) := by
  unfold hwPair; follows [litAt_f]

theorem hwUnary_f (p : Pos) (op : UnOp) (a : Hw) :
    Follows cap (hwUnary p op a) (hwUnary p op a) := by
  unfold hwUnary; follows [node_f]

theorem hwShift_f (p : Pos) (op : BinOp) (a b : Val) :
    Follows cap (hwShift p op a b) (hwShift p op a b) := by
  unfold hwShift; follows [litAt_f, node_f]

theorem hwBinary_f (p : Pos) (op : BinOp) (a b : Val) :
    Follows cap (hwBinary p op a b) (hwBinary p op a b) := by
  unfold hwBinary; follows [hwShift_f, hwPair_f, node_f]

theorem catOperand_f (q : Pos) (v : Val) : Follows cap (catOperand q v) (catOperand q v) := by
  unfold catOperand; follows

theorem catOf_f (p lp rp : Pos) (a b : Val) :
    Follows cap (catOf p lp rp a b) (catOf p lp rp a b) := by
  unfold catOf; follows [catOperand_f, apply_f, hwPair_f, node_f]

theorem comparable_f (p : Pos) (op : BinOp) (a b : Val) :
    Follows cap (comparable p op a b) (comparable p op a b) := by
  unfold comparable; follows

theorem hwConvert_f (p : Pos) (f : PrimFn) (t : Ty) (x : Hw) :
    Follows cap (hwConvert p f t x) (hwConvert p f t x) := by
  unfold hwConvert; follows [node_f]

theorem known_f (v : Val) : Follows cap (known v) (known v) := by
  unfold known; follows [untyped_f]

theorem sums_f (p : Pos) (ps : List Meta) (m : Meta) : Follows cap (sums p ps m) (sums p ps m) := by
  unfold sums; follows

theorem walked_f (p : Pos) (w : Walk α) : Follows cap (walked p w) (walked p w) := by
  unfold walked; follows

theorem containerOp_f (p : Pos) (op : BinOp) (a b : Value) :
    Follows cap (containerOp p op a b) (containerOp p op a b) := by
  unfold containerOp; follows [walked_f, apply_f]

theorem staticPair_f (p : Pos) (x y : Value) (acc : Pairs) :
    Follows cap (staticPair p x y acc) (staticPair p x y acc) := by
  unfold staticPair; follows

theorem leafPair_f (p : Pos) (a b : Agg) (acc : Pairs) :
    Follows cap (leafPair p a b acc) (leafPair p a b acc) := by
  unfold leafPair; follows [staticPair_f, hwPair_f, hwNode_f]

theorem eqWalk_f (fs : Ty → Option (Array (String × Ty))) (p : Pos) :
    ∀ (d : Nat) (t : Ty) (a b : Agg) (acc : Pairs),
      Follows cap (eqWalk fs p d t a b acc) (eqWalk fs p d t a b acc)
  | 0, t, a, b, acc => by rw [eqWalk.eq_def]; follows
  | d + 1, t, a, b, acc => by
    rw [eqWalk.eq_def]; dsimp only
    follows [eqWalk_f fs p d, staticPair_f, leafPair_f]

theorem aggEq_f (p : Pos) (op : BinOp) (a b : Val) :
    Follows cap (aggEq p op a b) (aggEq p op a b) := by
  unfold aggEq; follows [walked_f, eqWalk_f, lit_f, hwNode_f, node_f]

theorem armsType_f (kw : String) (p : Pos) (ts : List String) (i : Nat) :
    Follows cap (armsType kw p ts i : M α) (armsType kw p ts i) := by
  unfold armsType; follows

theorem armStatic_f (kw : String) (p : Pos) (t : Ty) (x : Value) (ys : List Value) :
    Follows cap (armStatic kw p t x ys) (armStatic kw p t x ys) := by
  unfold armStatic; follows

theorem ifLeaf_f (p : Pos) (c : Hw) (t : Ty) (as : List Agg) :
    Follows cap (ifLeaf p c t as) (ifLeaf p c t as) := by
  unfold ifLeaf; follows [litAt_f, hwPair_f, hwNode_f, armsType_f]

theorem armPart_f (kw : String) (p : Pos) (leaf : Ty → List Agg → M Hw)
    (hl : ∀ t as, Follows cap (leaf t as) (leaf t as)) (t : Ty) (as : List Agg) :
    Follows cap (armPart kw p leaf t as) (armPart kw p leaf t as) := by
  unfold armPart; follows [armStatic_f, armsType_f, hl]

theorem armWalk_f (fs : Ty → Option (Array (String × Ty))) (kw : String) (p : Pos)
    (leaf : Ty → List Agg → M Hw) (hl : ∀ t as, Follows cap (leaf t as) (leaf t as)) :
    ∀ (d : Nat) (t : Ty) (as : List Agg),
      Follows cap (armWalk fs kw p leaf d t as) (armWalk fs kw p leaf d t as)
  | 0, t, as => by rw [armWalk.eq_def]; follows
  | d + 1, t, as => by
    rw [armWalk.eq_def]; dsimp only
    follows [armWalk_f fs kw p leaf hl d, armPart_f kw p leaf hl, armsType_f]

theorem shared_f (pos : Pos) (c : Hw) (n : Nat) :
    Follows cap (shared pos c n) (shared pos c n) := by
  unfold shared; follows

theorem packHw_f (p : Pos) (w : Nat) (ps : List (Ty × Agg)) :
    Follows cap (packHw p w ps) (packHw p w ps) := by
  unfold packHw; follows

theorem unpackHw_f (specs : Specs) (p : Pos) (leaf : Ty → Nat → M Hw)
    (h : ∀ t off, Follows cap (leaf t off) (leaf t off)) :
    ∀ (d : Nat) (t : Ty) (off : Nat),
      Follows cap (unpackHw specs p leaf d t off) (unpackHw specs p leaf d t off)
  | 0, t, off => by rw [unpackHw.eq_def]; follows
  | d + 1, t, off => by
    rw [unpackHw.eq_def]; dsimp only
    follows [unpackHw_f specs p leaf h d, h]

theorem packOf_f (p : Pos) (t u : Ty) (v : Val) :
    Follows cap (packOf p t u v) (packOf p t u v) := by
  unfold packOf; follows [packHw_f, apply_f, hwConvert_f]

theorem unpackOf_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (unpackOf p t v) (unpackOf p t v) := by
  unfold unpackOf; follows [bounded_f, shared_f, unpackHw_f]

theorem recast_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (recast p t v) (recast p t v) := by
  unfold recast; follows [packOf_f, unpackOf_f]

theorem typeOf_f (p : Pos) (x : String) (v : Val) :
    Follows cap (typeOf p x v) (typeOf p x v) := by
  unfold typeOf; follows

theorem tupleTy_f (p : Pos) (ts : List Ty) : Follows cap (tupleTy p ts) (tupleTy p ts) := by
  unfold tupleTy; follows [notInside_f, bounded_f, sums_f]

theorem fnTy_f (p : Pos) (ps : List TyParam) (r : Ty) :
    Follows cap (fnTy p ps r) (fnTy p ps r) := by
  unfold fnTy; follows [bounded_f]

theorem arrayTy_f (p q : Pos) (e : Ty) (v : Value) :
    Follows cap (arrayTy p q e v) (arrayTy p q e v) := by
  unfold arrayTy; follows [notInside_f, bounded_f]

theorem selectAt_f (p q : Pos) (i : Nat) (v : Val) :
    Follows cap (selectAt p q i v) (selectAt p q i v) := by
  unfold selectAt; follows

theorem noEnumField_f (p : Pos) (f : String) (t : Option Ty) :
    Follows cap (noEnumField p f t) (noEnumField p f t) := by
  unfold noEnumField; follows

theorem selectKey_f (p q : Pos) (i : Nat) (v : Val) :
    Follows cap (selectKey p q i v) (selectKey p q i v) := by
  unfold selectKey; follows [noEnumField_f, selectAt_f, normalize_f]

theorem select_f (p q : Pos) (i : Nat) (v : Val) :
    Follows cap (select p q i v) (select p q i v) := by
  unfold select; follows [selectKey_f]

theorem indexOf_f (q : Pos) (i : Value) : Follows cap (indexOf q i) (indexOf q i) := by
  unfold indexOf; follows

theorem noIndex_f (p : Pos) (v : Val) : Follows cap (noIndex (α := α) p v) (noIndex p v) := by
  unfold noIndex; follows

theorem pickAt_f (p q : Pos) (v : Val) (i : Value) :
    Follows cap (pickAt p q v i) (pickAt p q v i) := by
  unfold pickAt; follows [indexOf_f, noIndex_f]

theorem rangeKind_f (p : Pos) (shown : String) (t : Option Ty) (c y : Bool) :
    Follows cap (rangeKind (α := α) p shown t c y) (rangeKind p shown t c y) := by
  unfold rangeKind; follows

theorem rangeOperand_f (p : Pos) (v : Val) :
    Follows cap (rangeOperand p v) (rangeOperand p v) := by
  unfold rangeOperand; follows [rangeKind_f]

theorem bitIndex_f (q : Pos) (w : Nat) (i : Value) :
    Follows cap (bitIndex q w i) (bitIndex q w i) := by
  unfold bitIndex; follows [indexOf_f]

theorem rangeBounds_f (hp lp : Pos) (w : Nat) (hi lo : Value) :
    Follows cap (rangeBounds hp lp w hi lo) (rangeBounds hp lp w hi lo) := by
  unfold rangeBounds; follows [indexOf_f]

theorem selectBits_f (p : Pos) (v : Val) (lo w : Nat) (bit : Bool) :
    Follows cap (selectBits p v lo w bit) (selectBits p v lo w bit) := by
  unfold selectBits; follows [rangeKind_f]

theorem chargeScan_f (p : Pos) (v : Value) :
    Follows cap (chargeScan p v) (chargeScan p v) := by
  unfold chargeScan; follows

theorem strAt_f (p q : Pos) (s : String) (i : Value) :
    Follows cap (strAt p q s i) (strAt p q s i) := by
  unfold strAt; follows [indexOf_f, chargeScan_f]

theorem within_f (q : Pos) (n : Nat) (i : Value) :
    Follows cap (within q n i) (within q n i) := by
  unfold within; follows [indexOf_f]

theorem pickKey_f (p q : Pos) (v : Val) (i : Value) :
    Follows cap (pickKey p q v i) (pickKey p q v i) := by
  unfold pickKey; follows [pickAt_f, within_f, normalize_f]

theorem pick_f (p q : Pos) (v : Val) (i : Value) :
    Follows cap (pick p q v i) (pick p q v i) := by
  unfold pick; follows [pickKey_f]

theorem lenOf_f (p : Pos) (vs : List Val) : Follows cap (lenOf p vs) (lenOf p vs) := by
  unfold lenOf; follows [baseData_f, chargeScan_f]

theorem fieldBy_f (p : Pos) (y : Option Nat) (n : String) (t : Ty) (x : String) :
    Follows cap (fieldBy p y n t x) (fieldBy p y n t x) := by
  unfold fieldBy; follows

theorem fieldAtBy_f (p : Pos) (y : Option Nat) (n : String) (v : Val) :
    Follows cap (fieldAtBy p y n v) (fieldAtBy p y n v) := by
  unfold fieldAtBy; follows [fieldBy_f]

theorem fieldKeyBy_f (p q : Pos) (y : Option Nat) (n m : String) (v : Val) :
    Follows cap (fieldKeyBy p q y n m v) (fieldKeyBy p q y n m v) := by
  unfold fieldKeyBy; follows [noEnumField_f, fieldBy_f, fieldAtBy_f, normalize_f]

theorem fieldKey_f (p : Pos) (f : Ident) (v : Val) :
    Follows cap (fieldKey p f v) (fieldKey p f v) := by
  unfold fieldKey; follows [fieldKeyBy_f]

theorem field_f (p : Pos) (f : Ident) (v : Val) :
    Follows cap (field p f v) (field p f v) := by
  unfold field; follows [fieldKey_f]

theorem tyStepKey_f (t : Ty) (s : QueryStep) : Follows cap (tyStepKey t s) (tyStepKey t s) := by
  unfold tyStepKey
  follows [noEnumField_f, fieldBy_f, within_f, bitIndex_f, rangeBounds_f, rangeKind_f]

theorem tyStep_f (t : Ty) (s : QueryStep) : Follows cap (tyStep t s) (tyStep t s) := by
  unfold tyStep; follows [tyStepKey_f]

theorem valueStep_f (g : QueryOp) (v : Val) (s : QueryStep) :
    Follows cap (valueStep g v s) (valueStep g v s) := by
  unfold valueStep
  follows [noEnumField_f, fieldBy_f, within_f, pickKey_f, selectKey_f, fieldKeyBy_f,
    rangeKind_f]

theorem queryStep_f (g : QueryOp) (q : Query) (s : QueryStep) :
    Follows cap (queryStep g q s) (queryStep g q s) := by
  unfold queryStep; follows [tyStep_f, valueStep_f]

mutual
  theorem builtWalk_f (p : Pos) : ∀ v : Value, Follows cap (builtWalk p v) (builtWalk p v)
    | .tuple xs => by rw [builtWalk]; follows [builtAll_f p xs.toList]
    | .int _ | .bool _ | .str _ | .uint .. | .sint .. | .type _ | .unit | .array .. | .record ..
    | .list .. | .function .. | .enum .. => by rw [builtWalk.eq_def]; dsimp only; follows

  theorem builtAll_f (p : Pos) :
      ∀ xs : List Value, Follows cap (builtAll p xs) (builtAll p xs)
    | [] => by rw [builtAll]; follows
    | x :: xs => by rw [builtAll]; follows [builtWalk_f p x, builtAll_f p xs]
end

theorem builtTy_f (p : Pos) (v : Value) : Follows cap (builtTy p v) (builtTy p v) := by
  unfold builtTy; follows [builtWalk_f]

theorem queryTy_f (p : Pos) (q : Query) : Follows cap (queryTy p q) (queryTy p q) := by
  unfold queryTy; follows [builtTy_f]

theorem infoOf_f (p : Pos) (t : Ty) : Follows cap (infoOf p t) (infoOf p t) := by
  unfold infoOf; follows

theorem typeInfoArg_f (p : Pos) (v : Val) :
    Follows cap (typeInfoArg p v) (typeInfoArg p v) := by
  unfold typeInfoArg; follows [waitFirst_f]

theorem counts_f (p : Pos) (t : Ty) : Follows cap (counts p t) (counts p t) := by
  unfold counts; follows

theorem typeInfo_f (p : Pos) (ti : Ty) (fs : Array (String × Ty)) (t : Ty) :
    Follows cap (typeInfo p ti fs t) (typeInfo p ti fs t) := by
  unfold typeInfo; follows [counts_f, infoOf_f, bounded_f]

theorem portsArg_f (pos : Pos) (q : Query) : Follows cap (portsArg pos q) (portsArg pos q) := by
  unfold portsArg; follows

theorem portsOf_f (p : Pos) (pi : Ty) (fs : Array (String × Ty)) (c : Iface) :
    Follows cap (portsOf p pi fs c) (portsOf p pi fs c) := by
  unfold portsOf; follows [bounded_f]

theorem zero_f (p : Pos) (t : Ty) : Follows cap (zero p t) (zero p t) := by
  unfold zero; follows [bounded_f]

theorem typedAgg_f (p : Pos) (t : Ty) (a : Agg) :
    Follows cap (typedAgg p t a) (typedAgg p t a) := by
  unfold typedAgg; follows [bounded_f]

theorem conformAgg_f (p : Pos) (t : Ty) (a : Agg) :
    Follows cap (conformAgg p t a) (conformAgg p t a) := by
  unfold conformAgg; follows [conform_f, typedAgg_f]

theorem element_f (p : Pos) (v : Val) : Follows cap (element p v) (element p v) := by
  unfold element; follows [baseData_f]

theorem item_f (p : Pos) (v : Val) : Follows cap (item p v) (item p v) := by
  unfold item; follows [element_f, untyped_f]

theorem made_f (p : Pos) (a : Agg) : Follows cap (made p a) (made p a) := by
  unfold made; follows [bounded_f]

theorem tupleOf_f (p : Pos) (xs : List Agg) :
    Follows cap (tupleOf p xs) (tupleOf p xs) := by
  unfold tupleOf; follows [made_f]

theorem selectNode_f (q : Pos) (kw : String) (t : Ty) (cs vs : List Hw) :
    Follows cap (selectNode q kw t cs vs) (selectNode q kw t cs vs) := by
  unfold selectNode; follows

theorem selectArms_f (q : Pos) (t : Ty) :
    ∀ (ps : List Part) (as : List Pos), Follows cap (selectArms q t ps as) (selectArms q t ps as)
  | .select r kw cs qs bs :: ps, a :: as => by
    rw [selectArms.eq_def]; dsimp only
    follows [selectArms_f r t qs bs, selectArms_f q t ps as, selectNode_f, conform_f]
  | .value v :: ps, a :: as => by
    rw [selectArms.eq_def]; dsimp only; follows [selectArms_f q t ps as, conform_f]
    all_goals contradiction
  | .empty _ :: ps, a :: as | .array .. :: ps, a :: as | .tuple .. :: ps, a :: as => by
    rw [selectArms.eq_def]; dsimp only; follows [selectArms_f q t ps as]
    all_goals contradiction
  | [], _ => by rw [selectArms.eq_def]; dsimp only; follows
  | _ :: _, [] => by rw [selectArms.eq_def]; dsimp only; follows

theorem selectUse_f (p : Pos) (t : Ty) (q : Pos) (kw : String) (cs : List Hw) (ps : List Part)
    (as : List Pos) :
    Follows cap (selectUse p t q kw cs ps as) (selectUse p t q kw cs ps as) := by
  unfold selectUse; follows [selectNode_f, selectArms_f, untyped_f]

theorem arrayParts_f (p : Pos) (ps : List Part) :
    Follows cap (arrayParts p ps) (arrayParts p ps) := by
  unfold arrayParts; follows [walked_f, conformAgg_f, selectUse_f, untyped_f, made_f]

theorem arrayOf_f (p : Pos) (xs : List Agg) :
    Follows cap (arrayOf p xs) (arrayOf p xs) := by
  unfold arrayOf; follows [arrayParts_f]

theorem arrayJoin_f (p : Pos) (es : List (Part × Option Pos)) :
    Follows cap (arrayJoin p es) (arrayJoin p es) := by
  unfold arrayJoin; follows [arrayParts_f, arrayOf_f]

mutual
  theorem build_f (p : Pos) : ∀ (t : Ty) (x : Part), Follows cap (build p t x) (build p t x)
    | t, .value v => by rw [build.eq_def]; dsimp only; follows
    | t, .empty q => by rw [build.eq_def]; dsimp only; follows [bounded_f]
    | t, .array q ps => by rw [build.eq_def]; dsimp only; follows [buildAll_f p, arrayOf_f]
    | t, .tuple q ps => by rw [build.eq_def]; dsimp only; follows [buildZip_f p, tupleOf_f]
    | t, .select q kw cs ps as => by rw [build.eq_def]; dsimp only; follows [selectUse_f]

  theorem buildAll_f (p : Pos) (t : Ty) :
      ∀ xs : List Part, Follows cap (buildAll p t xs) (buildAll p t xs)
    | [] => by rw [buildAll]; follows
    | x :: xs => by rw [buildAll]; follows [build_f p t x, buildAll_f p t xs]

  theorem buildZip_f (p : Pos) :
      ∀ (ts : List Ty) (xs : List Part), Follows cap (buildZip p ts xs) (buildZip p ts xs)
    | t :: ts, x :: xs => by
      rw [buildZip.eq_def]; dsimp only; follows [build_f p t x, buildZip_f p ts xs]
    | [], _ => by rw [buildZip.eq_def]; dsimp only; follows
    | _ :: _, [] => by rw [buildZip.eq_def]; dsimp only; follows
end

theorem settle_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (settle p t v) (settle p t v) := by
  unfold settle; follows [build_f]

theorem staticAt_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (staticAt p t v) (staticAt p t v) := by
  unfold staticAt; follows [staticWait_f, conform_f, static_f, settle_f]

theorem selectCompares_f (p : Pos) (ps : List Part) :
    Follows cap (selectCompares p ps) (selectCompares p ps) := by
  unfold selectCompares; follows

theorem mux_f (p : Pos) (c : Hw) (a b : Val) (spots : List Pos) :
    Follows cap (mux p c a b spots) (mux p c a b spots) := by
  unfold mux; follows [selectCompares_f, settle_f, walked_f, armPart_f _ _ _ (ifLeaf_f _ _),
    shared_f, armWalk_f _ _ _ _ (ifLeaf_f _ _)]

theorem selectPair_f (p : Pos) (op : BinOp) (a b : Val) :
    Follows cap (selectPair p op a b) (selectPair p op a b) := by
  unfold selectPair; follows [settle_f, untyped_f]

theorem handleWrong_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (handleWrong (α := α) p t v) (handleWrong p t v) := by
  unfold handleWrong; follows

theorem conformVal_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (conformVal p t v) (conformVal p t v) := by
  unfold conformVal
  follows [settle_f, dataAt_f, argHw_f, conform_f, typedAgg_f, handleWrong_f]

theorem readUse_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (readUse p t v) (readUse p t v) := by
  unfold readUse; follows [settle_f, dataAt_f, argHw_f, conformVal_f]

theorem handleUse_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (handleUse p t v) (handleUse p t v) := by
  unfold handleUse; follows [handleWrong_f]

theorem valueUse_f (p : Pos) (t : Ty) (c : Bool) (v : Val) :
    Follows cap (valueUse p t c v) (valueUse p t c v) := by
  unfold valueUse; follows [handleUse_f, readUse_f, conformVal_f]

theorem siteUse_f (p : Pos) (t : Ty) (c : Bool) (v : Val) (k : Site α) :
    Follows cap (siteUse p t c v k) (siteUse p t c v k) := by
  cases k <;> unfold siteUse <;>
    follows [handleUse_f, valueUse_f, conformAgg_f, typedAgg_f, item_f, dataAt_f, settle_f,
      conform_f, handleWrong_f, argHw_f, staticWait_f]

theorem typedUse_f (p : Pos) (t : Ty) (c : Bool) (v : Val) (k : Site α) :
    Follows cap (typedUse p t c v k) (typedUse p t c v k) := by
  unfold typedUse; follows [siteUse_f]

theorem recordOf_f (p : Pos) (t : Ty) (fs : List Ty) (ps : List Pos) (vs : List Val) :
    Follows cap (recordOf p t fs ps vs) (recordOf p t fs ps vs) := by
  unfold recordOf; follows [typedUse_f, made_f]

theorem basePart_f (p : Pos) (t : Ty) (k : Nat) (x : String) (ft : Ty) (a : Agg) :
    Follows cap (basePart p t k x ft a) (basePart p t k x ft a) := by
  unfold basePart; follows [normal_f]

theorem recordLit_f (p : Pos) (t : Ty) (fs : Array (String × Ty))
    (es : List (Ident × Pos × Val)) (b : Option (Pos × Val)) :
    Follows cap (recordLit p t fs es b) (recordLit p t fs es b) := by
  unfold recordLit; follows [fieldBy_f, typedUse_f, basePart_f, made_f, Follows.forInArray]

theorem atHole_f (h : Option HolePart) {x y : M α} (hx : Follows cap x y) :
    Follows cap (atHole h x) (atHole h y) := by
  unfold atHole; follows [hx]

theorem entryParts_f (hp : Option HolePart) (t : Ty) (fs : List Resolve.RecordEntry) :
    Follows cap (entryParts hp t fs) (entryParts hp t fs) := by
  unfold entryParts; follows

theorem hole_f (p : Pos) (hp : Option HolePart) : Follows cap (hole p hp) (hole p hp) := by
  unfold hole; follows [zero_f]

theorem baseHoles_f (path : List Names.Field) (ts : Array (String × Ty))
    (fs : List Resolve.RecordEntry) (start : Nat) :
    Follows cap (baseHoles path ts fs start) (baseHoles path ts fs start) := by
  unfold baseHoles; follows [Follows.forInArray]

theorem heldUse_f (p : Pos) (h : Val) (o : Out) :
    Follows cap (heldUse p h o) (heldUse p h o) := by
  unfold heldUse; follows [typedUse_f, copy_f]

theorem variantOf_f (p : Pos) (t : Ty) (j : Nat) (vs : List Val) :
    Follows cap (variantOf p t j vs) (variantOf p t j vs) := by
  unfold variantOf; follows [bounded_f, readUse_f, packHw_f]

theorem version_f (k : Tag) (b : Names.Path) :
    Follows cap (version k b) (version k b) := by
  unfold version; follows

theorem fresh_f (i : Nat) (u : String) :
    Follows cap (fresh i u) (fresh i u) := by
  unfold fresh; follows [version_f]

theorem bindHw_f (p : Pos) (q : Names.Path) (h : Hw) :
    Follows cap (bindHw p q h) (bindHw p q h) := by
  unfold bindHw; follows

theorem bindAgg_f (p : Pos) (q : Names.Path) (a : Agg) :
    Follows cap (bindAgg p q a) (bindAgg p q a) := by
  unfold bindAgg; follows

theorem named_f (p : Pos) (i : Nat) (u : String) (v : Val) :
    Follows cap (named p i u v) (named p i u v) := by
  unfold named; follows [fresh_f, bindHw_f, bindAgg_f]

theorem bindLocal_f (i : Nat) (sl : Slot) :
    Follows cap (bindLocal i sl) (bindLocal i sl) := by
  unfold bindLocal; follows

theorem setConst_f (i : Nat) (e : Entry) :
    Follows cap (setConst i e) (setConst i e) := by
  unfold setConst; follows

theorem mutation_f (p : Pos) (x : String) : Follows cap (mutation p x) (mutation p x) := by
  unfold mutation; follows

theorem setAt_f (p : Pos) (a y : Agg) (ks : List Nat) :
    Follows cap (setAt p a y ks) (setAt p a y ks) := by
  unfold setAt; follows

theorem changeAt_f (p : Pos) (pl : Place) (f : Value → Value) (g : Array Agg → Array Agg)
    (sz : Nat → Nat) (d : Option Nat) :
    Follows cap (changeAt p pl f g sz d) (changeAt p pl f g sz d) := by
  unfold changeAt; follows [held_f, bindLocal_f, setAt_f]

theorem rebind_f (p : Pos) (pl : Place) (sl : Slot) (a o x : Agg) :
    Follows cap (rebind p pl sl a o x) (rebind p pl sl a o x) := by
  unfold rebind; follows [held_f, setAt_f, bindAgg_f, fresh_f, bindLocal_f]

theorem store_f (p q : Pos) (pl : Place) (y : Val) :
    Follows cap (store p q pl y) (store p q pl y) := by
  unfold store; follows [named_f, held_f, bindLocal_f, item_f, bounded_f, changeAt_f, rebind_f]

theorem finals_f (ps : List Resolve.Param) (acts : List Actual) :
    Follows cap (finals ps acts) (finals ps acts) := by
  unfold finals; follows

theorem writeBack_f (p : Pos) (outs : List (Place × Val)) :
    Follows cap (writeBack p outs) (writeBack p outs) := by
  unfold writeBack; follows [mutation_f, bounded_f, store_f]

theorem prim_f (p : Pos) (x : String) (k : PrimType) :
    Follows cap (prim p x k) (prim p x k) := by
  unfold prim; follows

theorem frameOf_f (u : String) (y : Nat) (f : Names.Field) :
    Follows cap (frameOf u y f) (frameOf u y f) := by
  apply Follows.of_frame
  intro c s a s' h
  simp only [frameOf, bind_apply, read_apply, get_apply] at h ⊢
  cases hk : s.naming.frames[(c.frame.id, y, f)]? <;>
    simp only [hk, bind_apply, set_apply, pure_apply] at h ⊢ <;>
    cases h <;> exact ⟨rfl, fun _ => rfl⟩

theorem nested_f (p : Pos) {x y : M α} (h : Follows cap x y) :
    Follows cap (nested p x) (nested p y) := by
  unfold nested; follows [h]

theorem guardedBy_f (k : GuardKind) {x y : M α} (h : Follows cap x y) :
    Follows cap (guardedBy k x) (guardedBy k y) := by
  unfold guardedBy; follows [h]

theorem structural_f {x y : M α} (h : Follows cap x y) :
    Follows cap (structural x) (structural y) := by
  unfold structural; follows [guardedBy_f, h]

theorem inFrame_f (r : Option Ty) {x y : M α} (h : Follows cap x y) :
    Follows cap (inFrame r x) (inFrame r y) := by
  unfold inFrame; follows [h]

theorem inFrameOf_f (fr : Frame) {x y : M α} (h : Follows cap x y) :
    Follows cap (inFrameOf fr x) (inFrameOf fr y) := by
  unfold inFrameOf; follows [h]

theorem constant_f (p : Pos) (x : String) (i : Nat) {b b' : M (Value × Ty)}
    (h : Follows cap b b') :
    Follows cap (constant p x i b) (constant p x i b') := by
  unfold constant; follows [h, setConst_f, nested_f, inFrame_f, structural_f]

theorem specialize_f (p : Pos) (x : String) (i : Nat) (o : Origin) (args : List Value)
    {f g : M (List (String × Ty) × Option (Nat × List Span))} (h : Follows cap f g) :
    Follows cap (specialize p x i o args f) (specialize p x i o args g) := by
  unfold specialize; follows [h, bounded_f, sums_f]

/-! A moved error keeps its code, so a run without the fuel still gives `S015`. -/
theorem atUse_f (p : Pos) {x y : M α} (h : Follows cap x y) :
    Follows cap (atUse p x) (atUse p y) := by
  unfold Follows at h ⊢
  intro c s a s' hx
  simp only [atUse] at hx
  split at hx
  · next r hr =>
    cases hx
    obtain ⟨h1, h2⟩ := h c s a s' hr
    refine ⟨h1, fun F hF => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · simp only [atUse, (h2 F hF).1 hu]
    · obtain ⟨q, m, rs, e⟩ := (h2 F hF).2 hu
      exact ⟨p, m, rs, by simp only [atUse, e]⟩
  · cases hx

theorem iteration_f (p : Pos) (i : Binder) (v : Int) {x y : M α} (h : Follows cap x y) :
    Follows cap (iteration p i v x) (iteration p i v y) := by
  unfold iteration; follows [h, frameOf_f, inFrameOf_f, bindLocal_f]

theorem copyIn_f (p : Pos) (c : Bool) (q : Resolve.Param) (t : Ty) (a : Actual) :
    Follows cap (copyIn p c q t a) (copyIn p c q t a) := by
  unfold copyIn
  follows [handleWrong_f, staticValue_f, staticHandle_f, static_f, conform_f, staticAt_f,
    typedUse_f, named_f, bindLocal_f]

theorem noted_f (nt : Option Note) {x y : M α} (h : Follows cap x y) :
    Follows cap (noted nt x) (noted nt y) := by
  unfold noted; exact Follows.withReader _ h

/-- The steps 4 to 6 of a short call follow themselves: the walk is pure, and its visits charge. -/
theorem short_f (p : Pos) (g : String) (ps : List Resolve.Param) (f : Resolve.Form)
    (acts : List Actual) : Follows cap (short p g ps f acts) (short p g ps f acts) := by
  unfold short; follows

/-- A call of a function item follows itself when its actions do. -/
theorem itemCall_f (p : Pos) (g : String) (i : Nat) (ps : List Resolve.Param) (count b : Nat)
    {a a' : List Bool → M (List Actual)} {r r' : M Unit}
    {run run' : List Actual → List (Option Note) → M α}
    (ha : ∀ ms, Follows cap (a ms) (a' ms)) (hr : Follows cap r r')
    (hrun : ∀ acts notes, Follows cap (run acts notes) (run' acts notes)) :
    Follows cap (itemCall p g i ps count b a r run) (itemCall p g i ps count b a' r' run') := by
  unfold itemCall; follows [ha, hr, hrun, short_f]

theorem result_f (p : Pos) (path : Names.Path) (u : String) (o : Option Val) :
    Follows cap (result p path u o) (result p path u o) := by
  unfold result; follows [bindHw_f, bindAgg_f]

theorem pushOnto_f (p x : Pos) (g : String) (pl : Place) (v : Val) :
    Follows cap (pushOnto p x g pl v) (pushOnto p x g pl v) := by
  unfold pushOnto
  follows [mutation_f, typedUse_f, bounded_f, changeAt_f]

theorem popFrom_f (p : Pos) (g : String) (pl : Place) :
    Follows cap (popFrom p g pl) (popFrom p g pl) := by
  unfold popFrom; follows [mutation_f, changeAt_f]

theorem dataBitsOf_f (p : Pos) (g : String) (vs : List Val) :
    Follows cap (dataBitsOf p g vs) (dataBitsOf p g vs) := by
  unfold dataBitsOf; follows [notHandle_f]

theorem message_f (p : Pos) (g : String) (v : Val) :
    Follows cap (message p g v) (message p g v) := by
  unfold message; follows [data_f, waitFirst_f]

theorem diagnose_f (p : Pos) (g : String) (m v : Val) :
    Follows cap (diagnose p g m v) (diagnose p g m v) := by
  unfold diagnose; follows [message_f, waitFirst_f]

theorem readOf_f (p : Pos) (g : String) (vs : List Val) :
    Follows cap (readOf p g vs) (readOf p g vs) := by
  unfold readOf; follows [readRef_f]

theorem resetOf_f (p : Pos) (q : Option Pos) (vs : List Val) :
    Follows cap (resetOf p q vs) (resetOf p q vs) := by
  unfold resetOf; follows

theorem widthOf_f (p : Pos) (h : PrimFn) (x w : Val) :
    Follows cap (widthOf p h x w) (widthOf p h x w) := by
  unfold widthOf; follows [static_f, conform_f, untyped_f]

theorem primCall_f (p : Pos) (g : String) (h : PrimFn) (vs : List Val) :
    Follows cap (primCall p g h vs) (primCall p g h vs) := by
  unfold primCall
  follows [lenOf_f, dataBitsOf_f, static_f, data_f, apply_f, hwConvert_f, bounded_f,
    diagnose_f, recast_f, readOf_f, notInside_f, widthOf_f]

theorem bindParams_f {ty ty' : Resolve.TypeExpr → M Ty} (h : ∀ t, Follows cap (ty t) (ty' t))
    (p : Pos) (s : String) (ps : List Resolve.Param) (args : List Val) :
    Follows cap (bindParams ty p s ps args) (bindParams ty' p s ps args) := by
  unfold bindParams
  follows [h, staticHandle_f, conform_f, static_f, staticAt_f, bindLocal_f]

theorem fieldTy_f {ty ty' : Resolve.TypeExpr → M Ty} (h : ∀ t, Follows cap (ty t) (ty' t))
    (st : Ty) (f : Resolve.StructField) : Follows cap (fieldTy ty st f) (fieldTy ty' st f) := by
  unfold fieldTy; follows [h, notInside_f]

theorem layoutRange_f {ev ev' : Resolve.Expr → M Val} (he : ∀ e, Follows cap (ev e) (ev' e))
    (w : Nat) (next : Int) (prev x : String) (r : Resolve.Range) :
    Follows cap (layoutRange ev w next prev x r) (layoutRange ev' w next prev x r) := by
  unfold layoutRange; follows [he, static_f, indexOf_f]

theorem layoutField_f {ty ty' : Resolve.TypeExpr → M Ty} (h : ∀ t, Follows cap (ty t) (ty' t))
    (st : Ty) (f : Resolve.StructField) (hv lv : Int) (k : Nat) :
    Follows cap (layoutField ty st f hv lv k) (layoutField ty' st f hv lv k) := by
  unfold layoutField; follows [fieldTy_f h]

theorem layoutOf_f {ty ty' : Resolve.TypeExpr → M Ty} (h : ∀ t, Follows cap (ty t) (ty' t))
    {ev ev' : Resolve.Expr → M Val} (he : ∀ e, Follows cap (ev e) (ev' e)) (st : Ty)
    (s : String) (l : Resolve.Layout) :
    Follows cap (layoutOf ty ev st s l) (layoutOf ty' ev' st s l) := by
  unfold layoutOf; follows [h, layoutRange_f he, layoutField_f h]

theorem specOf_f {ty ty' : Resolve.TypeExpr → M Ty} (h : ∀ t, Follows cap (ty t) (ty' t))
    {ev ev' : Resolve.Expr → M Val} (he : ∀ e, Follows cap (ev e) (ev' e))
    (p : Pos) (i : Nat) (x : Ident) (ps : List Resolve.Param) (fs : List Resolve.StructField)
    (l : Option Resolve.Layout) (pre : Bool) (args : List Val) :
    Follows cap (specOf ty ev p i x ps fs l pre args) (specOf ty' ev' p i x ps fs l pre args) := by
  unfold specOf
  follows [h, bindParams_f h, specialize_f, nested_f, inFrame_f, atUse_f, fieldTy_f h,
    layoutOf_f h he]

theorem arguments_f {ev ev' : Resolve.Expr → M (Option Out)} {ty ty' : Resolve.TypeExpr → M Ty}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (ht : ∀ t, Follows cap (ty t) (ty' t)) (p : Pos)
    (i : Nat) (xs : List Resolve.Expr) :
    Follows cap (arguments ev ty p i xs) (arguments ev' ty' p i xs) := by
  unfold arguments
  follows [he, need_f, staticValue_f, static_f, nested_f, inFrame_f, bindParams_f ht, hold_f,
    release_f]

theorem instanceTy_f {ev ev' : Resolve.Expr → M (Option Out)} {ty ty' : Resolve.TypeExpr → M Ty}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (ht : ∀ t, Follows cap (ty t) (ty' t)) (p : Pos)
    (i : Nat) (xs : List Resolve.Expr) :
    Follows cap (instanceTy ev ty p i xs) (instanceTy ev' ty' p i xs) := by
  unfold instanceTy
  follows [arguments_f he ht, bounded_f]

theorem responseTy_f {ty ty' : Resolve.TypeExpr → M Ty} (h : ∀ t, Follows cap (ty t) (ty' t))
    (p : Pos) (t : Ty) : Follows cap (responseTy ty p t) (responseTy ty' p t) := by
  unfold responseTy; follows [specOf_f h (fun _ => Follows.pure _)]

theorem setEnum_f (i : Nat) (e : EnumState) : Follows cap (setEnum i e) (setEnum i e) := by
  unfold setEnum; follows

theorem enumOf_f {ty ty' : Resolve.TypeExpr → M Ty} (h : ∀ t, Follows cap (ty t) (ty' t))
    {ev ev' : Resolve.Expr → M Val} (he : ∀ e, Follows cap (ev e) (ev' e)) (p : Pos) (i : Nat)
    (ep : Pos) (x : String) (tag : Resolve.TypeExpr) (vs : List Resolve.Variant) :
    Follows cap (enumOf ty ev p i ep x tag vs) (enumOf ty' ev' p i ep x tag vs) := by
  unfold enumOf
  follows [h, he, conform_f, static_f, setEnum_f, sums_f, nested_f, inFrame_f]

theorem scrutTy_f (sp : Pos) (v : Val) : Follows cap (scrutTy sp v) (scrutTy sp v) := by
  unfold scrutTy; follows

theorem kindFail_f (qp : Pos) (t : Ty) (q : Resolve.Pattern) :
    Follows cap (kindFail qp t q : M α) (kindFail qp t q) := by
  unfold kindFail; follows

theorem patternKey_f (t : Ty) (s : Nat) (q : Resolve.Pattern) :
    Follows cap (patternKey t s q) (patternKey t s q) := by
  unfold patternKey; follows [kindFail_f]

theorem coverArm_f (t : Ty) (log s : Nat) (c : Cover) (i : Nat) (q : Resolve.Pattern) :
    Follows cap (coverArm t log s c i q) (coverArm t log s c i q) := by
  unfold coverArm; follows [patternKey_f]

theorem coverCheck_f (p : Pos) (t : Ty) (c : Cover) :
    Follows cap (coverCheck p t c) (coverCheck p t c) := by
  unfold coverCheck; follows

theorem matchArms_f (p : Pos) (t : Ty) (as : List Resolve.Arm) :
    Follows cap (matchArms p t as) (matchArms p t as) := by
  unfold matchArms; follows [coverArm_f, coverCheck_f]

theorem binderTys_f (q : Resolve.Pattern) : Follows cap (binderTys q) (binderTys q) := by
  unfold binderTys; follows

theorem armBinders_f (qs : List Resolve.Pattern) :
    Follows cap (armBinders qs) (armBinders qs) := by
  unfold armBinders; follows [binderTys_f]

theorem bindArm_f (y : Payload) (bs : List (Binder × Ty × Nat)) :
    Follows cap (bindArm y bs) (bindArm y bs) := by
  unfold bindArm
  follows [bounded_f, bindLocal_f, unpackHw_f _ _ _ (fun _ _ => hwNode_f _ _ _ _), named_f]

theorem scrutParts_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (scrutParts p t v) (scrutParts p t v) := by
  unfold scrutParts; follows [lit_f]

theorem onehotLeaf_f (p : Pos) (cs : List Hw) (t : Ty) (as : List Agg) :
    Follows cap (onehotLeaf p cs t as) (onehotLeaf p cs t as) := by
  unfold onehotLeaf; follows [litAt_f, armsType_f, hwNode_f]

theorem armSelect_f (p : Pos) (sel : Hw) (u : Nat) (ks : List Int) :
    Follows cap (armSelect p sel u ks) (armSelect p sel u ks) := by
  unfold armSelect; follows [hwNode_f, shared_f]

theorem matchHw_f (p : Pos) (sel : Hw) (keys : List (List Int)) (vs : List Val)
    (spots : List Pos) :
    Follows cap (matchHw p sel keys vs spots) (matchHw p sel keys vs spots) := by
  unfold matchHw
  follows [item_f, walked_f, conformAgg_f, selectUse_f, untyped_f, shared_f, hwNode_f,
    selectCompares_f, armSelect_f, armWalk_f _ _ _ _ (onehotLeaf_f _ _),
    armPart_f _ _ _ (onehotLeaf_f _ _)]

theorem requestPart_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (requestPart p t v) (requestPart p t v) := by
  unfold requestPart; follows [readUse_f]

theorem again_f (p : Pos) (b : Pos × Nat) : Follows cap (Elab.again p b) (Elab.again p b) := by
  unfold Elab.again; follows

theorem breach_f (p : Pos) (x : Breach) : Follows cap (Elab.breach p x) (Elab.breach p x) := by
  unfold Elab.breach; follows

theorem second_f (p : Pos) (r : Res) (b : Pos × Nat) (d : Pos) :
    Follows cap (Elab.second p r b d) (Elab.second p r b d) := by
  unfold Elab.second; follows [again_f]

theorem portPart_f (p : Pos) (id : Nat) (path : Names.Path) (q : Port) :
    Follows cap (portPart p id path q) (portPart p id path q) := by
  unfold portPart; follows [readRef_f]

theorem portFind_f (p : Pos) (i : Iface) (t : Ty) (y : Option Nat) (n : String)
    (b : Option Resolve.Expr) : Follows cap (portFind p i t y n b) (portFind p i t y n b) := by
  unfold portFind; follows

theorem portOf_f (p : Pos) (id : Nat) (path : Names.Path) (i : Iface) (t : Ty) (y : Option Nat)
    (n : String) : Follows cap (portOf p id path i t y n) (portOf p id path i t y n) := by
  unfold portOf; follows [portFind_f, portPart_f]

theorem childPort_f (kp : Pos) (i : Iface) (t : Ty) (y : Nat) (n : String) (key : Nat) :
    Follows cap (childPort kp i t y n key) (childPort kp i t y n key) := by
  unfold childPort; follows

theorem symbolFind_f (x : String) : Follows cap (symbolFind x) (symbolFind x) := by
  unfold symbolFind; follows

theorem fieldKeyOf_f (kp : Pos) (b : FieldBase) (a : Unit → String) (k : Value) :
    Follows cap (fieldKeyOf kp b a k) (fieldKeyOf kp b a k) := by
  unfold fieldKeyOf; follows [symbolFind_f]

theorem keyPort_f (kp : Pos) (i : Iface) (t : Ty) (b : Resolve.Expr) (y : Option Nat)
    (n : String) (k : Option Nat) :
    Follows cap (keyPort kp i t b y n k) (keyPort kp i t b y n k) := by
  cases k <;> unfold keyPort <;> follows [portFind_f, childPort_f]

theorem fieldOut_f (p : Pos) (b : Resolve.Expr) (kp : Pos) (o : Out) (key : Value) :
    Follows cap (fieldOut p b kp o key) (fieldOut p b kp o key) := by
  unfold fieldOut
  follows [baseData_f, fieldKeyOf_f, fieldKeyBy_f, pick_f, keyPort_f, portPart_f]

theorem queryField_f (g : QueryOp) (p : Pos) (b : Resolve.Expr) (kp : Pos) (q : Query)
    (key : Value) : Follows cap (queryField g p b kp q key) (queryField g p b kp q key) := by
  unfold queryField; follows [fieldKeyOf_f, queryStep_f, keyPort_f]

theorem childEntry_f (p kp : Pos) (id : Nat) (path : Names.Path) (i : Iface) (t : Ty) (y : Nat)
    (n : String) (key : Nat) :
    Follows cap (childEntry p kp id path i t y n key) (childEntry p kp id path i t y n key) := by
  unfold childEntry; follows [childPort_f, portPart_f]

theorem fieldPart_f (p : Pos) (o : Out) (f : Ident) :
    Follows cap (fieldPart p o f) (fieldPart p o f) := by
  unfold fieldPart; follows [portOf_f, baseData_f, field_f]

theorem portCall_f {u u' : Ty → M Ty} (h : ∀ t, Follows cap (u t) (u' t)) (p : Pos) (g : String)
    (f : PrimFn) (vs : List Val) : Follows cap (portCall p g f vs u) (portCall p g f vs u') := by
  unfold portCall; follows [h, requestPart_f, bounded_f, again_f, breach_f]

theorem familyKey_f (p : Pos) (v : Value) :
    Follows cap (Elab.familyKey p v) (Elab.familyKey p v) := by
  unfold Elab.familyKey; follows

theorem selectionKey_f (np p : Pos) (x : String) (v : Val) :
    Follows cap (selectionKey np p x v) (selectionKey np p x v) := by
  unfold selectionKey; follows [static_f, familyKey_f]

theorem childFamily_f (v : Val) (f : Ident) :
    Follows cap (Elab.childFamily v f) (Elab.childFamily v f) := by
  unfold Elab.childFamily; follows

theorem placeStep_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (v : Val) (t : Option Ty) (s : Sel) :
    Follows cap (placeStep ev v t s) (placeStep ev' v t s) := by
  unfold placeStep
  follows [he, need_f, static_f, pickKey_f, selectKey_f, fieldKey_f, staticValue_f, fieldKeyOf_f,
    fieldKeyBy_f, keyPort_f, rangeOperand_f]

theorem placePort_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (v : Val) (i : Iface) (t : Ty) (fp : Pos) (f : Ident)
    (rest : List Sel) :
    Follows cap (placePort (α := α) ev v i t fp f rest) (placePort ev' v i t fp f rest) := by
  unfold placePort
  follows [he, need_f, guardedBy_f, selectionKey_f, childPort_f, portFind_f, childFamily_f]

theorem rangeBase_f {base base' : M Out} (hb : Follows cap base base') (p : Pos)
    (b : Resolve.Expr) : Follows cap (rangeBase base p b) (rangeBase base' p b) := by
  unfold rangeBase; follows [hb, baseData_f]

theorem holdBase_f (r : Option (Out × Val)) : Follows cap (holdBase r) (holdBase r) := by
  unfold holdBase; follows [hold_f]

theorem releaseBase_f (r : Option (Out × Val)) :
    Follows cap (releaseBase r) (releaseBase r) := by
  unfold releaseBase; follows [release_f]

theorem rangeOf_f {ev ev' : Resolve.Expr → M (Option Out)} {base base' : M Out}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (hb : Follows cap base base') (p : Pos)
    (b h l : Resolve.Expr) : Follows cap (rangeOf ev base p b h l) (rangeOf ev' base' p b h l) := by
  unfold rangeOf
  follows [he, rangeBase_f hb, holdBase_f, releaseBase_f, need_f, static_f, rangeOperand_f,
    rangeBounds_f, selectBits_f]

theorem placeWalk_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows cap (ev e) (ev' e)) :
    ∀ (v : Val) (t : Option Ty) (ks : Array Nat) (l : Bool) (sels : List Sel),
      Follows cap (placeWalk ev v t ks l sels) (placeWalk ev' v t ks l sels)
  | v, t, ks, l, [] => by rw [placeWalk, placeWalk]; follows
  | v, t, ks, l, sel :: rest => by
    rw [placeWalk, placeWalk]
    follows [placePort_f he, placeStep_f he, placeWalk_f he]

theorem argNode_f (p : Pos) {f g : Bool → M (Option Out)} (h : ∀ b, Follows cap (f b) (g b)) :
    Follows cap (argNode p f) (argNode p g) := by
  unfold argNode; follows [h, argHw_f]

theorem onPlace_f (b : Bool) {x y : M α} (h : Follows cap x y) :
    Follows cap (onPlace b x) (onPlace b y) := by
  unfold onPlace; follows [h]

theorem argElement_f (p : Pos) (v : Val) :
    Follows cap (argElement p v) (argElement p v) := by
  unfold argElement; follows [element_f, argHw_f]

theorem operand_f (p : Pos) (x : Resolve.Expr) (v : Val) :
    Follows cap (operand p x v) (operand p x v) := by
  unfold operand; follows [data_f, argHw_f]

theorem binOperand_f (p : Pos) (x : Resolve.Expr) (v : Val) :
    Follows cap (binOperand p x v) (binOperand p x v) := by
  unfold binOperand; follows [operand_f]

end helpers

/-!
The functions of the mutual block. A helper gets the bound of its caller after the charge, so
its lemma takes the facts of the entry functions at the bounds `k` and `m`.
-/

section evaluator
variable {k m : Nat}

theorem operands_f (he : ∀ e, Follows m (eval k e) (eval m e)) (xs : List Resolve.Expr)
    (part : Nat → Option HolePart) {f : Resolve.Expr → Out → M α}
    (hf : ∀ x o, Follows m (f x o) (f x o)) :
    Follows m (operands k xs part f) (operands m xs part f) := by
  rw [operands.eq_def k, operands.eq_def m]
  follows [he, hf, atHole_f, need_f, hold_f, release_f]

theorem index_f (he : ∀ e, Follows m (eval k e) (eval m e))
    (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t)) (p : Pos) (kd : PrimType)
    (xs : List Resolve.Expr) : Follows m (index k p kd xs) (index m p kd xs) := by
  rw [index.eq_def k, index.eq_def m]
  follows [he, operands_f he, static_f, need_f, bounded_f, handleTy_f, instanceTy_f he ht,
    notInside_f]

theorem spec_f (he : ∀ e, Follows m (eval k e) (eval m e))
    (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t)) (p : Pos) (i : Nat)
    (xs : List Resolve.Expr) : Follows m (spec k p i xs) (spec m p i xs) := by
  rw [spec.eq_def k, spec.eq_def m]
  follows [operands_f he, need_f, staticValue_f, static_f,
    specOf_f ht (fun e => by follows [he, need_f]), structural_f]

theorem enumUse_f (he : ∀ e, Follows m (eval k e) (eval m e))
    (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t)) (p : Pos) (i : Nat) :
    Follows m (enumUse k p i) (enumUse m p i) := by
  rw [enumUse.eq_def k, enumUse.eq_def m]
  follows [enumOf_f ht (fun e => by follows [he, need_f]), structural_f]

theorem params_f (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t))
    (ps : List Resolve.FnParam) : Follows m (params k ps) (params m ps) := by
  rw [params.eq_def k, params.eq_def m]
  follows [ht]

theorem constItem_f (he : ∀ e, Follows m (eval k e) (eval m e))
    (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t)) (p cp : Pos) (x : String) (i : Nat)
    (ty : Resolve.TypeExpr) (v : Resolve.Expr) :
    Follows m (constItem k p cp x i ty v) (constItem m p cp x i ty v) := by
  rw [constItem.eq_def k, constItem.eq_def m]
  follows [he, ht, need_f, copy_f, staticValue_f, staticHandle_f, conform_f, static_f,
    staticAt_f, constant_f]

theorem name_f (he : ∀ e, Follows m (eval k e) (eval m e))
    (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t)) (p : Pos) (x : String) (r : Ref) :
    Follows m (name k p x r) (name m p x r) := by
  rw [name.eq_def k, name.eq_def m]
  follows [he, ht, prim_f, need_f, constant_f, constItem_f he ht, spec_f he ht, enumUse_f he ht,
    nested_f, inFrame_f, params_f ht, fnTy_f, normalize_f, readRef_f, bounded_f]

theorem placeAt_f (he : ∀ e, Follows m (eval k e) (eval m e)) (p : Pos) (c : ErrorCode)
    (t : Resolve.Expr) : Follows m (placeAt k p c t) (placeAt m p c t) := by
  rw [placeAt.eq_def k, placeAt.eq_def m]
  follows [place_f, pend_f, placeWalk_f he]

theorem args_f (he : ∀ e, Follows m (eval k e) (eval m e)) (b : Nat)
    (xs : List Resolve.Expr) : Follows m (args k b xs) (args m b xs) := by
  rw [args.eq_def k, args.eq_def m]
  follows [operands_f he, need_f]

theorem ctor_f (he : ∀ e, Follows m (eval k e) (eval m e)) (p : Pos) (o : Out)
    (b : Nat) (xs : List Resolve.Expr) : Follows m (ctor k p o b xs) (ctor m p o b xs) := by
  rw [ctor.eq_def k, ctor.eq_def m]
  follows [he, args_f he, need_f, static_f, conform_f, zero_f, recordOf_f, hold_f, release_f,
    notHandle_f, selectUse_f]

theorem record_f (he : ∀ e, Follows m (eval k e) (eval m e)) (p : Pos) (h : Resolve.Expr)
    (fs : List Resolve.RecordEntry) (b : Option Resolve.Expr) (hp : Option HolePart) :
    Follows m (record k p h fs b hp) (record m p h fs b hp) := by
  rw [record.eq_def k, record.eq_def m]
  follows [he, operands_f he, need_f, hold_f, release_f, recordLit_f, entryParts_f, baseHoles_f,
    fieldBy_f]

theorem compr_f (he : ∀ e, Follows m (eval k e) (eval m e)) (p : Pos) (i : Binder)
    (lo hi b : Resolve.Expr) (hp : Option HolePart) :
    Follows m (compr k p i lo hi b hp) (compr m p i lo hi b hp) := by
  rw [compr.eq_def k, compr.eq_def m]
  follows [he, atHole_f, need_f, int_f, hold_f, release_f, range_f, iteration_f, argElement_f,
    arrayJoin_f, Follows.forInArray]

theorem actuals_f (he : ∀ e, Follows m (eval k e) (eval m e)) (xs : List Resolve.Expr)
    (muts : List Bool) : Follows m (actuals k xs muts) (actuals m xs muts) := by
  rw [actuals.eq_def k, actuals.eq_def m]
  follows [he, placeAt_f he, need_f, hold_f, release_f, shut_f]

theorem invoke_f (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t))
    (hb : ∀ p ss, Follows m (block k p ss) (block m p ss)) (p : Pos) (i j : Nat) (c : Bool)
    (u : Ident) (ps : List Resolve.Param) (ret : Resolve.TypeExpr) (ip : Pos)
    (body : List Resolve.Stmt) (acts : List Actual) (notes : List (Option Note)) :
    Follows m (invoke k p i j c u ps ret ip body acts notes)
      (invoke m p i j c u ps ret ip body acts notes) := by
  rw [invoke.eq_def k, invoke.eq_def m]
  follows [ht, hb, noted_f, copyIn_f, result_f, frameOf_f, nested_f, inFrame_f, finals_f,
    writeBack_f]

theorem call_f (he : ∀ e, Follows m (eval k e) (eval m e))
    (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t))
    (hb : ∀ p ss, Follows m (block k p ss) (block m p ss)) (p : Pos) (f : Resolve.Expr)
    (xs : List Resolve.Expr) (b j : Nat) :
    Follows m (call k p f xs b j) (call m p f xs b j) := by
  rw [call.eq_def k, call.eq_def m]
  follows [he, placeAt_f he, args_f he, ctor_f he, actuals_f he, invoke_f ht hb,
    itemCall_f, need_f, hold_f, release_f, shut_f, pushOnto_f, popFrom_f, primCall_f, resetOf_f,
    portCall_f (responseTy_f ht _)]

end evaluator

/-! The two directions of `Follows` for one run. -/

/-- With `δ` more fuel and room for it in the cap, the run gives the same value. -/
theorem Follows.shift {x y : M α} (h : Follows cap x y) {c : Ctx} {s s' : St} {a : α}
    (hx : x c s = .ok (a, s')) (δ : Nat) (hcap : s.fuel + δ ≤ cap) :
    y c { s with fuel := s.fuel + δ } = .ok (a, { s' with fuel := s'.fuel + δ }) := by
  delta Follows at h
  obtain ⟨m, k⟩ := h c s a s' hx
  rw [(k _ hcap).1 (by simp only [used]; omega)]
  congr 3; simp only [used]; omega

/-- With less fuel than the run of `x` used, the run gives `S015`. -/
theorem Follows.short {x y : M α} (h : Follows cap x y) {c : Ctx} {s s' : St} {a : α}
    (hx : x c s = .ok (a, s')) {F : Nat} (hF : F < s.fuel - s'.fuel) (hcap : F ≤ cap) :
    ∃ p m rs, y c { s with fuel := F } = .error ⟨⟨.S015, p, m⟩, rs⟩ := by
  delta Follows at h
  exact ((h c s a s' hx).2 F hcap).2 hF

theorem observeRun_apply (budget : Budget) (items : Array Resolve.Item) (act : Nat → M α)
    (top : Scan) :
    observeRun budget items act top =
      match act budget.fuel (start budget items top).1 (start budget items top).2 with
      | .ok (a, s) => (s.records, .ok (a, budget.fuel - s.fuel))
      | .error e => (e.records, .error e.err) := by
  unfold observeRun
  rcases hs : start budget items top with ⟨ctx, st⟩
  rfl

/--
The budget boundary of `Eval.observeRun`. Let the runs of an action follow each other at each
pair of bounds. Then the action uses the same fuel `u` with each budget. Each fuel from `u`
gives the same records and result, and each fuel below `u` gives `S015`.
-/
theorem observe_budget {act : Nat → M α} (hact : ∀ n n', Follows n' (act n) (act n'))
    {budget : Budget} {items : Array Resolve.Item} {top : Scan} {rs : Array Record} {a : α}
    {u : Nat} (h : observeRun budget items act top = (rs, .ok (a, u))) (F : Nat) :
    (u ≤ F → observeRun { budget with fuel := F } items act top = (rs, .ok (a, u))) ∧
    (F < u → ∃ p m,
      (observeRun { budget with fuel := F } items act top).2 = .error ⟨.S015, p, m⟩) := by
  rw [observeRun_apply] at h
  split at h
  next a' s' hx =>
    simp only [Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hf := hact budget.fuel F
    unfold Follows at hf
    obtain ⟨_, k⟩ := hf _ _ a' s' hx
    have r := k F (Nat.le_refl F)
    have e : start { budget with fuel := F } items top =
        ((start budget items top).1, { (start budget items top).2 with fuel := F }) := rfl
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · rw [observeRun_apply, e]
      have hs : (start budget items top).2.fuel = budget.fuel := rfl
      simp only [r.1 hu, Prod.mk.injEq, Except.ok.injEq, true_and]
      simp only [used, hs] at hu ⊢
      omega
    · obtain ⟨p, m, rs, he⟩ := r.2 hu
      exact ⟨p, m, by rw [observeRun_apply, e]; simp only [he]⟩
  next => simp at h

/--
The budget boundary of `Eval.run`. Let the runs of an action follow each other at each pair
of bounds. Then the action uses the same fuel `u` with each budget. Each fuel from `u` gives
the same result, and each fuel below `u` gives `S015`.
-/
theorem run_budget {act : Nat → M α} (hact : ∀ n n', Follows n' (act n) (act n'))
    {budget : Budget} {items : Array Resolve.Item} {top : Scan} {a : α} {u : Nat}
    (h : run budget items act top = .ok (a, u)) (F : Nat) :
    (u ≤ F → run { budget with fuel := F } items act top = .ok (a, u)) ∧
    (F < u → ∃ p m, run { budget with fuel := F } items act top = .error ⟨.S015, p, m⟩) :=
  have r := observe_budget hact
    (Prod.ext rfl h : observeRun budget items act top = (_, .ok (a, u))) F
  ⟨fun hu => congrArg Prod.snd (r.1 hu), r.2⟩

end Silicon.Source.Eval.Fuel
