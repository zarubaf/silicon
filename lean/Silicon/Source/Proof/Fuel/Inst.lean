-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Proof.Fuel

/-!
The fuel of the module statements and the instantiations: a part of the theorem `eval_cost` of
section 10.3 of the front-end spec. `hwStmt` and `instantiate` are in the mutual
block of `Eval`, so this module closes `follows_all` over the whole block.

The parts of `Source.Eval.Inst` follow themselves. The target of a `:=` evaluates its indices and
its root by a closure, as `arguments` does. `hwStmt_f` and `instantiate_f` get the facts of the
entry functions at the bounds `k` and `m`, as the helpers of `Proof.Fuel` do. The only read of
the absolute fuel besides `charge` is `measure` in `instantiate`, and `Follows.measure` keeps it.
`evalExpr_budget` is the budget boundary of a static expression.
-/
namespace Silicon.Source.Eval.Fuel

open Resolve

section helpers
variable {cap : Nat}

theorem bindings_f : Follows cap Elab.bindings Elab.bindings := by
  unfold Elab.bindings; follows [Follows.forInArray]

theorem externPort_f (tp : Pos) (x : Ident) (t : Ty) :
    Follows cap (Elab.externPort tp x t) (Elab.externPort tp x t) := by
  unfold Elab.externPort; follows

theorem externDeps_f (pos : Pos) (m : String) (x : Package.Extern)
    (dirs : Std.TreeMap String Bool compare) :
    Follows cap (Elab.externDeps pos m x dirs) (Elab.externDeps pos m x dirs) := by
  unfold Elab.externDeps; follows [Follows.forInArray]

theorem externCrossings_f (pos : Pos) (m : String) (d : List String) (x : Package.Extern)
    (b : Elab.Body) :
    Follows cap (Elab.externCrossings pos m d x b) (Elab.externCrossings pos m d x b) := by
  unfold Elab.externCrossings; follows [Follows.forInArray]

theorem externPaths_f (pos : Pos) (m : String) (d : List String) (x : Package.Extern)
    (b : Elab.Body) (c : Std.TreeMap String Unit compare) :
    Follows cap (Elab.externPaths pos m d x b c) (Elab.externPaths pos m d x b c) := by
  unfold Elab.externPaths; follows [Follows.forInArray]

theorem externChecks_f (pos : Pos) (m : String) (d : List String) (x : Package.Extern)
    (b : Elab.Body) :
    Follows cap (Elab.externChecks pos m d x b) (Elab.externChecks pos m d x b) := by
  unfold Elab.externChecks
  follows [Follows.forInArray, externDeps_f, externCrossings_f, externPaths_f]

theorem modifyBody_f (f : Elab.Body → Elab.Body) :
    Follows cap (Elab.modifyBody f) (Elab.modifyBody f) := by
  unfold Elab.modifyBody; follows

theorem dataType_f (p : Pos) (t : Ty) : Follows cap (Elab.dataType p t) (Elab.dataType p t) := by
  unfold Elab.dataType; follows [notHandle_f]

theorem resource_f (k : Kind) (path : Names.Path) (t : Ty) (p : Pos) (x : String)
    (key : Option Nat) (binder : Option String) :
    Follows cap (Elab.resource k path t p x key binder) (Elab.resource k path t p x key binder) :=
  by unfold Elab.resource; follows

theorem publish_f (y : Nat) (f : Elab.Public) (p : Pos) :
    Follows cap (Elab.publish y f p) (Elab.publish y f p) := by
  unfold Elab.publish; follows

theorem reserve_f (y : Nat) : Follows cap (Elab.reserve y) (Elab.reserve y) := by
  refine Follows.of_frame ?_
  intro c s a s' h
  simp only [Elab.reserve, bind_apply, get_apply, set_apply, pure_apply] at h ⊢
  cases h
  exact ⟨rfl, fun _ => rfl⟩

theorem publicOf_f (y : Nat) : Follows cap (Elab.publicOf y) (Elab.publicOf y) := by
  unfold Elab.publicOf; follows

theorem portValue_f (p : Pos) (input : Bool) (x : String) (path : Names.Path) (t : Ty)
    (key : Option Nat) (b : Option String) :
    Follows cap (Elab.portValue p input x path t key b)
      (Elab.portValue p input x path t key b) := by
  unfold Elab.portValue; follows [resource_f, normalize_f]

theorem defaultDomain_f (p : Pos) (req : Bool) (kd x : String) :
    Follows cap (Elab.defaultDomain p req kd x) (Elab.defaultDomain p req kd x) := by
  unfold Elab.defaultDomain; follows

theorem annotated_f (p : Pos) (v : Val) :
    Follows cap (Elab.annotated p v) (Elab.annotated p v) := by
  unfold Elab.annotated; follows

theorem mapped_f (f : String) (p : Pos) (v : Val) :
    Follows cap (Elab.mapped f p v) (Elab.mapped f p v) := by
  unfold Elab.mapped; follows

theorem mapFormal_f (c : String) (formals : Std.HashMap String Unit)
    (got : Std.HashMap String Nat) (f : Ident) :
    Follows cap (Elab.mapFormal c formals got f) (Elab.mapFormal c formals got f) := by
  unfold Elab.mapFormal; follows

theorem mapComplete_f (p : Pos) (c : String) (ds : List Binder) (got : Std.HashMap String Nat) :
    Follows cap (Elab.mapComplete p c ds got) (Elab.mapComplete p c ds got) := by
  unfold Elab.mapComplete; follows

theorem port_f (p : Pos) (input : Bool) (x : String) (y : Nat) (t : Ty) (b : Option String)
    {d d' : M (Option Nat)} (hd : Follows cap d d') :
    Follows cap (Elab.port p input x y t b d) (Elab.port p input x y t b d') := by
  unfold Elab.port
  follows [publicOf_f, again_f, publish_f, reserve_f, modifyBody_f, portValue_f, hd]

theorem entry_f (p : Pos) (input : Bool) (x : String) (y k : Nat) (t : Ty) (b : Option String)
    {d d' : M (Option Nat)} (hd : Follows cap d d') :
    Follows cap (Elab.entry p input x y k t b d) (Elab.entry p input x y k t b d') := by
  unfold Elab.entry; follows [publicOf_f, publish_f, modifyBody_f, portValue_f, hd]

theorem symbolOf_f (x : String) : Follows cap (symbolOf x) (symbolOf x) := by
  unfold symbolOf; follows [symbolFind_f]

theorem nameRule_f (p : Pos) (x kind : String) : Follows cap (nameRule p x kind)
    (nameRule p x kind) := by
  unfold nameRule; follows

theorem structArg_f (p : Pos) (v : Val) : Follows cap (structArg p v) (structArg p v) := by
  unfold structArg; follows [waitFirst_f]

theorem genFields_f (p : Pos) : ∀ (xs : List (String × Ty)) (ms : Std.TreeMap Nat Nat compare)
    (fs : Array (String × Ty)), Follows cap (genFields p xs ms fs) (genFields p xs ms fs)
  | [], ms, fs => by rw [genFields]; follows
  | _ :: xs, ms, fs => by
    rw [genFields]
    follows [nameRule_f, symbolOf_f, fun ms fs => genFields_f p xs ms fs]

theorem generated_f (p : Pos) (xs : List (String × Ty)) :
    Follows cap (generated p xs) (generated p xs) := by
  unfold generated; follows [notInside_f, genFields_f, sums_f]

theorem builtinTy_f (p : Pos) (q : Builtin) (v : Val) :
    Follows cap (builtinTy p q v) (builtinTy p q v) := by
  unfold builtinTy; follows

theorem callTy_f (p : Pos) (v : Val) : Follows cap (callTy p v) (callTy p v) := by
  unfold callTy; follows

theorem keyed_f (p : Pos) (input : Bool) (b : Binder) (t : Ty) (kp : Pos) (v : Value)
    {d d' : String → Option Nat → M (Option Nat)} (hd : ∀ y k, Follows cap (d y k) (d' y k)) :
    Follows cap (Elab.keyed p input b t kp v d) (Elab.keyed p input b t kp v d') := by
  unfold Elab.keyed; follows [nameRule_f, symbolOf_f, port_f, entry_f, bindLocal_f, hd]

theorem hwCheck_f (p : Pos) (s : Resolve.Stmt) : Follows cap (hwCheck p s) (hwCheck p s) := by
  unfold hwCheck; follows

theorem entryVal_f (p : Pos) (x : String) (id k : Nat) :
    Follows cap (entryVal p x id k) (entryVal p x id k) := by
  unfold entryVal; follows

theorem entryAt_f (p kp : Pos) (x : String) (id k : Nat) :
    Follows cap (entryAt p kp x id k) (entryAt p kp x id k) := by
  unfold entryAt; follows [entryVal_f, readRef_f]

theorem clash_f (p : Pos) (r : String → Res) (t : Ty) (keys : List Nat) (b : Elab.Bound)
    (d : Pos) : Follows cap (Elab.clash p r t keys b d) (Elab.clash p r t keys b d) := by
  unfold Elab.clash; follows [second_f]

theorem bindTarget_f (p : Pos) (t : Elab.Target) (h : Agg) :
    Follows cap (Elab.bindTarget p t h) (Elab.bindTarget p t h) := by
  unfold Elab.bindTarget; follows [modifyBody_f, breach_f, clash_f]

theorem serialize_f (p : Pos) (id : InstantiationId) :
    Follows cap (Elab.serialize p id) (Elab.serialize p id) := by
  unfold Elab.serialize; follows

theorem targetPort_f (s : Pos) (id : Nat) (path : Names.Path) (q : Port) :
    Follows cap (targetPort s id path q) (targetPort s id path q) := by
  unfold targetPort; follows

theorem fieldTarget_f (s q : Pos) (v : Val) (b : Resolve.Expr) (kp : Pos) (k : Value) :
    Follows cap (fieldTarget s q v b kp k) (fieldTarget s q v b kp k) := by
  unfold fieldTarget; follows [fieldKeyOf_f, pickKey_f, fieldKeyBy_f, keyPort_f, targetPort_f]

theorem partStep_f (s : Pos) (p : Elab.Piece) (step : TargetStep) :
    Follows cap (partStep s p step) (partStep s p step) := by
  unfold partStep; follows [tyStepKey_f, rangeKind_f, fieldKeyOf_f]

theorem ownInput_f (v : Val) : Follows cap (ownInput v) (ownInput v) := by
  unfold ownInput; follows

theorem handleStep_f (s : Pos) (v : Val) (step : TargetStep) :
    Follows cap (handleStep s v step) (handleStep s v step) := by
  unfold handleStep
  follows [pickKey_f, selectKey_f, fieldKey_f, targetPort_f, fieldTarget_f, rangeKind_f]

theorem targetStep_f (s : Pos) (a : Aim) (step : TargetStep) :
    Follows cap (targetStep s a step) (targetStep s a step) := by
  unfold targetStep; follows [partStep_f, ownInput_f, handleStep_f]

theorem childTarget_f (s : Pos) (v : Val) (f : Ident) (kp : Pos) (k : Value) :
    Follows cap (childTarget s v f kp k) (childTarget s v f kp k) := by
  unfold childTarget; follows [familyKey_f, childPort_f, targetPort_f]

theorem walkStep_f (s : Pos) (a : Aim) (fam : Option Ident) (step : TargetStep) :
    Follows cap (walkStep s a fam step) (walkStep s a fam step) := by
  unfold walkStep; follows [targetStep_f, childFamily_f, childTarget_f]

theorem targetWalk_f (s : Pos) :
    ∀ (a : Aim) (fam : Option Ident) (steps : List TargetStep),
      Follows cap (targetWalk s a fam steps) (targetWalk s a fam steps)
  | a, none, [] => by rw [targetWalk]; follows
  | a, some f, [] => by rw [targetWalk]; follows
  | a, fam, step :: rest => by
    rw [targetWalk]
    exact Follows.bind (walkStep_f s a fam step) fun (w, g) => targetWalk_f s w g rest

theorem sinkValue_f (p : Pos) (t : Ty) (v : Val) :
    Follows cap (sinkValue p t v) (sinkValue p t v) := by
  unfold sinkValue; follows [lit_f]

theorem targetKeys_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (sels : List Sel) :
    Follows cap (targetKeys ev sels) (targetKeys ev' sels) := by
  unfold targetKeys; follows [he, need_f, static_f, guardedBy_f, staticValue_f]

theorem targetRoot_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (root : Resolve.Expr) :
    Follows cap (targetRoot ev root) (targetRoot ev' root) := by
  unfold targetRoot; follows [he, need_f]

theorem familyTarget_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (s rp : Pos) (x : String) (id : Nat)
    (sels : List Sel) :
    Follows cap (familyTarget ev s rp x id sels) (familyTarget ev' s rp x id sels) := by
  unfold familyTarget
  follows [he, need_f, guardedBy_f, selectionKey_f, targetKeys_f he, targetWalk_f, entryVal_f]

theorem targetPart_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (e : Resolve.Expr) :
    Follows cap (targetPart ev e) (targetPart ev' e) := by
  unfold targetPart
  follows [targetRoot_f he, targetKeys_f he, targetWalk_f, familyTarget_f he]

theorem target_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (e : Resolve.Expr) :
    Follows cap (target ev e) (target ev' e) := by
  unfold target; follows [targetPart_f he]

theorem queryKey_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (q : QueryOp) (i : Resolve.Expr) :
    Follows cap (queryKey ev q i) (queryKey ev' q i) := by
  unfold queryKey; follows [he, need_f, guardedBy_f, staticValue_f, static_f]

theorem queryWalk_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows cap (ev e) (ev' e)) (q : QueryOp) :
    ∀ (cur : Query) (sels : List Sel),
      Follows cap (queryWalk ev q cur sels) (queryWalk ev' q cur sels)
  | cur, [] => by rw [queryWalk.eq_def, queryWalk.eq_def]; follows
  | cur, sel :: rest => by
    rw [queryWalk.eq_def, queryWalk.eq_def]
    follows [he, need_f, guardedBy_f, selectionKey_f, childPort_f, portFind_f, childFamily_f,
      queryKey_f he, queryStep_f, queryField_f, queryWalk_f he q]
termination_by _ sels => sels.length
decreasing_by all_goals simp_all <;> omega

end helpers

/-! `hwStmt` and `instantiate` get the bound of their caller after the charge. -/

section walk
variable {k m : Nat}

theorem instantiate_f (he : ∀ e, Follows m (eval k e) (eval m e))
    (hb : ∀ p ss, Follows m (block k p ss) (block m p ss)) (pos : Pos)
    (i : Nat) (tvs : List (Ty × Value)) :
    Follows m (instantiate k pos i tvs) (instantiate m pos i tvs) := by
  rw [instantiate.eq_def k, instantiate.eq_def m]
  follows [he, hb, serialize_f, bindings_f, nested_f, inFrame_f, Follows.measure, bindLocal_f,
    externChecks_f, need_f, static_f, structural_f]

theorem childSel_f {ev ev' : Resolve.Expr → M (Option Out)}
    (he : ∀ e, Follows m (ev e) (ev' e)) (p q : Pos) (o : Out) (f : Ident) (x : Resolve.Expr) :
    Follows m (childSel ev p q o f x) (childSel ev' p q o f x) := by
  unfold childSel; follows [he, childFamily_f, need_f, guardedBy_f, selectionKey_f, childEntry_f]

theorem indexBase_f (he : ∀ e, Follows m (eval k e) (eval m e)) (place : Bool) (p : Pos)
    (b x : Resolve.Expr) : Follows m (indexBase k place p b x) (indexBase m place p b x) := by
  rw [indexBase.eq_def k, indexBase.eq_def m]
  follows [he, need_f, fieldPart_f, childSel_f he, onPlace_f, argHw_f]

theorem familySel_f (he : ∀ e, Follows m (eval k e) (eval m e)) (p np : Pos) (x : String)
    (id : Nat) (e : Resolve.Expr) :
    Follows m (familySel k p np x id e) (familySel m p np x id e) := by
  rw [familySel.eq_def k, familySel.eq_def m]
  follows [he, need_f, guardedBy_f, selectionKey_f, entryAt_f]

theorem queryPart_f (he : ∀ e, Follows m (eval k e) (eval m e))
    (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t)) (q : QueryOp) (x : Resolve.Expr) :
    Follows m (queryPart k q x) (queryPart m q x) := by
  rw [queryPart.eq_def k, queryPart.eq_def m]
  follows [he, name_f he ht, constItem_f he ht, queryWalk_f he, need_f, guardedBy_f,
    selectionKey_f, entryVal_f]

theorem declDomain_f (he : ∀ e, Follows m (eval k e) (eval m e)) (p : Pos) (req : Bool)
    (kd x : String) (dm : Option Resolve.Expr) :
    Follows m (declDomain k p req kd x dm) (declDomain m p req kd x dm) := by
  rw [declDomain.eq_def k, declDomain.eq_def m]
  follows [he, need_f, annotated_f, defaultDomain_f]

theorem domainMap_f (he : ∀ e, Follows m (eval k e) (eval m e)) (p : Pos) (c : String)
    (ds : List Binder) (map : Option (List (Ident × Resolve.Expr))) :
    Follows m (domainMap k p c ds map) (domainMap m p c ds map) := by
  rw [domainMap.eq_def k, domainMap.eq_def m]
  follows [he, need_f, mapped_f, mapFormal_f, mapComplete_f]

theorem entryDecl_f (he : ∀ e, Follows m (eval k e) (eval m e))
    (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t)) (p : Pos) (input : Bool) (x : Binder)
    (e : Resolve.Expr) (ty : Resolve.TypeExpr) (dm : Option Resolve.Expr) :
    Follows m (entryDecl k p input x e ty dm) (entryDecl m p input x e ty dm) := by
  rw [entryDecl.eq_def k, entryDecl.eq_def m]
  follows [he, ht, need_f, guardedBy_f, static_f, familyKey_f, dataType_f, entry_f,
    declDomain_f he]

theorem hwStmt_f (he : ∀ e, Follows m (eval k e) (eval m e))
    (ht : ∀ t, Follows m (typeExpr k t) (typeExpr m t))
    (hb : ∀ p ss, Follows m (block k p ss) (block m p ss)) (s : Resolve.Stmt) :
    Follows m (hwStmt k s) (hwStmt m s) := by
  rw [hwStmt.eq_def k, hwStmt.eq_def m]
  follows [he, ht, instantiate_f he hb, arguments_f he ht, need_f, copy_f, conform_f, static_f,
    lit_f, fresh_f, bindLocal_f, dataType_f, memWord_f, memDepth_f, port_f, resource_f,
    modifyBody_f, target_f he, bindTarget_f, sinkValue_f, typedUse_f, staticAt_f, structural_f,
    entryDecl_f he ht, guardedBy_f, keyed_f, externPort_f, declDomain_f he, domainMap_f he,
    atHole_f]

end walk

set_option maxHeartbeats 800000 in
/--
Each function of the evaluator at any bound `n` is followed by the same function at the
bound `n'`, with each fuel up to `n'`. The proof splits each branch of the evaluator, so it
needs more than the default heartbeats.
-/
theorem follows_all : ∀ n,
    (∀ n' e, Follows n' (eval n e) (eval n' e)) ∧
    (∀ n' t, Follows n' (typeExpr n t) (typeExpr n' t)) ∧
    (∀ n' s, Follows n' (stmt n s) (stmt n' s)) ∧
    (∀ n' p ss, Follows n' (block n p ss) (block n' p ss))
  | 0 => by
    refine ⟨fun _ e => ?_, fun _ t => ?_, fun _ s => ?_, fun _ p ss => ?_⟩
    · rw [eval.eq_def]; exact Follows.exhausted_left _ _
    · rw [typeExpr.eq_def]; exact Follows.exhausted_left _ _
    · rw [stmt.eq_def]; exact Follows.exhausted_left _ _
    · rw [block.eq_def]; exact Follows.exhausted_left _ _
  | k + 1 => by
    obtain ⟨he, ht, hs, hb⟩ := follows_all k
    refine ⟨fun n' e => ?_, fun n' t => ?_, fun n' s => ?_, fun n' p ss => ?_⟩
    · rcases n' with _ | m
      · rw [eval.eq_def (k + 1), eval.eq_def 0]
        apply Follows.exhaust (cap := k)
        intro _
        follows [he k, ht k, index_f (he k) (ht k), name_f (he k) (ht k),
          call_f (he k) (ht k) (hb k), spec_f (he k) (ht k), need_f, data_f, baseData_f, apply_f,
          hwUnary_f, test_f, hwBinary_f, unify_f, mux_f, static_f, pick_f, element_f, tupleOf_f,
          arrayOf_f, select_f, containerOp_f, arrayTy_f, field_f, strAt_f, hold_f, release_f,
          changesOf_f, normalize_f, readRef_f, aggEq_f, fieldPart_f, indexBase_f (he k),
          selectBits_f, bitIndex_f, rangeOf_f (he k), catOf_f,
          enumUse_f (he k) (ht k), variantOf_f,
          operands_f (he k), comparable_f, params_f (ht k), fnTy_f, structural_f, scrutTy_f,
          matchArms_f, binderTys_f, armBinders_f, bindArm_f, scrutParts_f, shared_f, matchHw_f,
          familySel_f (he k), queryPart_f (he k) (ht k), queryTy_f, staticValue_f, fieldOut_f,
          argNode_f, onPlace_f, operand_f, argElement_f, guardedBy_f, typeInfoArg_f, typeInfo_f,
          structArg_f, generated_f, atUse_f, conformVal_f, portsArg_f, portsOf_f, binOperand_f,
          selectPair_f, armData_f, arrayParts_f, record_f (he k), arrayJoin_f,
          compr_f (he k), hole_f]
      · rw [eval.eq_def (k + 1), eval.eq_def (m + 1)]
        apply Follows.charge_one
        intro _
        follows [he m, ht m, index_f (he m) (ht m), name_f (he m) (ht m),
          call_f (he m) (ht m) (hb m), spec_f (he m) (ht m), need_f, data_f, baseData_f, apply_f,
          hwUnary_f, test_f, hwBinary_f, unify_f, mux_f, static_f, pick_f, element_f, tupleOf_f,
          arrayOf_f, select_f, containerOp_f, arrayTy_f, field_f, strAt_f, hold_f, release_f,
          changesOf_f, normalize_f, readRef_f, aggEq_f, fieldPart_f, indexBase_f (he m),
          selectBits_f, bitIndex_f, rangeOf_f (he m), catOf_f,
          enumUse_f (he m) (ht m), variantOf_f,
          operands_f (he m), comparable_f, params_f (ht m), fnTy_f, structural_f, scrutTy_f,
          matchArms_f, binderTys_f, armBinders_f, bindArm_f, scrutParts_f, shared_f, matchHw_f,
          familySel_f (he m), queryPart_f (he m) (ht m), queryTy_f, staticValue_f, fieldOut_f,
          argNode_f, onPlace_f, operand_f, argElement_f, guardedBy_f, typeInfoArg_f, typeInfo_f,
          structArg_f, generated_f, atUse_f, conformVal_f, portsArg_f, portsOf_f, binOperand_f,
          selectPair_f, armData_f, arrayParts_f, record_f (he m), arrayJoin_f,
          compr_f (he m), hole_f]
    · rcases n' with _ | m
      · rw [typeExpr.eq_def (k + 1), typeExpr.eq_def 0]
        apply Follows.exhaust (cap := k)
        intro _
        follows [he k, ht k, index_f (he k) (ht k), name_f (he k) (ht k), spec_f (he k) (ht k),
          typeOf_f, tupleTy_f, arrayTy_f, static_f, need_f, params_f (ht k), fnTy_f,
          structural_f, builtinTy_f, callTy_f]
      · rw [typeExpr.eq_def (k + 1), typeExpr.eq_def (m + 1)]
        apply Follows.charge_one
        intro _
        follows [he m, ht m, index_f (he m) (ht m), name_f (he m) (ht m), spec_f (he m) (ht m),
          typeOf_f, tupleTy_f, arrayTy_f, static_f, need_f, params_f (ht m), fnTy_f,
          structural_f, builtinTy_f, callTy_f]
    · rcases n' with _ | m
      · rw [stmt.eq_def (k + 1), stmt.eq_def 0]
        apply Follows.exhaust (cap := k)
        intro _
        follows [he k, ht k, hs k, hb k, placeAt_f (he k), need_f, copy_f, typedUse_f,
          heldUse_f, known_f, named_f, bindLocal_f, test_f, int_f, range_f, iteration_f,
          static_f, store_f, hold_f, release_f, shut_f, hwCheck_f, hwStmt_f (he k) (ht k) (hb k)]
      · rw [stmt.eq_def (k + 1), stmt.eq_def (m + 1)]
        apply Follows.charge_one
        intro _
        follows [he m, ht m, hs m, hb m, placeAt_f (he m), need_f, copy_f, typedUse_f,
          heldUse_f, known_f, named_f, bindLocal_f, test_f, int_f, range_f, iteration_f,
          static_f, store_f, hold_f, release_f, shut_f, hwCheck_f, hwStmt_f (he m) (ht m) (hb m)]
    · rcases n' with _ | m
      · rw [block.eq_def (k + 1), block.eq_def 0]
        apply Follows.exhaust (cap := k)
        intro _
        follows [hs k]
      · rw [block.eq_def (k + 1), block.eq_def (m + 1)]
        apply Follows.charge_one
        intro _
        follows [hs m]

/-- The budget boundary of a static expression in the file scope. -/
theorem evalExpr_budget {budget : Budget} {items : Array Resolve.Item} {e : Resolve.Expr}
    {ids : Array Package.Id} {files : Array Package.FileInfo} {v : Value} {u : Nat}
    (h : evalExpr budget items e ids files = .ok (v, u)) (F : Nat) :
    (u ≤ F → evalExpr { budget with fuel := F } items e ids files = .ok (v, u)) ∧
    (F < u → ∃ p m, evalExpr { budget with fuel := F } items e ids files = .error ⟨.S015, p, m⟩) :=
  run_budget (fun n n' => by follows [(follows_all n).1 n', static_f, need_f]) h F

end Silicon.Source.Eval.Fuel
