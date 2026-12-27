-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Proof.Schema.Statement

/-!
The proofs of `schema_ports` and `schema_leaves` of section 10.3 of the front-end spec.
`Source.Proof.Schema.Statement` states them as `Ports` and `Leaves`. The proof of `Leaves` has
three parts. `order_map` gives the port layout as one sorted list of the ports, split by
direction. `fold_leafList` gives the leaves that `Layout.foldLeaves` visits, and
`leaves_leafList` compares them with the leaves of the schema type. `observe_parts` shows that
each design of `Elab.observe` has the leaf fields and the parts of one table of specializations,
as `Leaves` needs. `Counted.check_sound` gives `Counted` from a `Bool` check, so a test can show
it on an elaborated design.
-/
namespace Silicon.Source.Schema

open Names Eval Elab

/-! ## The leaves of a schema type and of a layout -/


theorem LeanTy.leavesAll_eq (ts : List LeanTy) :
    LeanTy.leavesAll ts = ts.flatMap LeanTy.leaves := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [LeanTy.leavesAll, ih]

/-!
The leaf types of the part of the type `t` that `Layout.foldLeaves` visits with the fields `fs`
and the bound `d`, in packing order.
-/
def leafList (fs : Layout.Fields) : Nat → Ty → List Ty
  | 0, _ => []
  | d + 1, t =>
    if t.info.leaves = 0 then [] else
    match t with
    | .bool | .uint _ | .sint _ => [t]
    | .array e n => (List.replicate n (leafList fs d e)).flatten
    | .tuple ts => ts.toList.flatMap (leafList fs d)
    | .struct .. | .enum .. =>
      match fs t with
      | some nfs => nfs.toList.flatMap fun x => leafList fs d x.2.2
      | none => []
    | _ => []

/-! ## Lemmas on lists -/

theorem flatMap_congr' {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sum_zero {l : List Nat} (h : l.sum = 0) {x : Nat} (hx : x ∈ l) : x = 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.sum_cons] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ih (by omega) hx

theorem flatMap_range' (X : List β) : ∀ (s n : Nat),
    (List.range' s n).flatMap (fun _ => X) = (List.replicate n X).flatten := by
  intro s n
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [List.range'_succ, List.replicate_succ, ih]

theorem flatMap_getElem (g : Ty → List β) : ∀ (l pre : List Ty),
    (List.range' pre.length l.length).flatMap (fun k => g ((pre ++ l)[k]?.getD .unit)) =
      l.flatMap g := by
  intro l
  induction l with
  | nil => intro pre; rfl
  | cons a l ih =>
    intro pre
    have h := ih (pre ++ [a])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at h
    simp only [List.length_cons, List.range'_succ, List.flatMap_cons, h]
    simp

theorem infoAll_eq (ts : List Ty) : Ty.infoAll ts = ts.map Ty.info := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Ty.infoAll, ih]

/-! ## The walk of `Layout.foldLeaves` -/

/-! A loop of `foldLeaves` over the list `L`, in the monad `Id`. -/
theorem foldl_leaves {γ δ : Type} (π : γ → Ty) (L : List δ) (g : δ → Array γ → Id (Array γ))
    (o : δ → List Ty) (hg : ∀ k acc, (g k acc).run.toList.map π = acc.toList.map π ++ o k)
    (acc : Array γ) :
    (L.foldlM (fun s k => g k s) acc).run.toList.map π = acc.toList.map π ++ L.flatMap o := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldlM_cons, Id.run_bind, List.flatMap_cons]
    rw [ih, hg, List.append_assoc]

/-! A loop of `foldLeaves` over the parts of a struct or an enum, in the monad `Id`. -/
theorem foldl_pure {γ δ : Type} (π : γ → Ty) (L : List δ) (g : δ → Array γ → Array γ)
    (o : δ → List Ty) (hg : ∀ k acc, (g k acc).toList.map π = acc.toList.map π ++ o k)
    (acc : Array γ) :
    (L.foldl (fun s k => g k s) acc).toList.map π = acc.toList.map π ++ L.flatMap o := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih, hg, List.append_assoc]

/-!
`foldLeaves` with a step that pushes one value for each leaf gives the leaves of `leafList`, in
order. `π` reads the type of a leaf back from its value.
-/
theorem fold_leafList {α : Sort u} {γ : Type} (fs : Layout.Fields)
    (sub : α → Field → Nat → Ty → α) (h : Layout.Leaf → γ) (π : γ → Ty)
    (hπ : ∀ l, π (h l) = l.ty) :
    ∀ (d : Nat) (p : Path) (t : Ty) (x : α) (acc : Array γ),
      (Id.run (Layout.foldLeaves fs sub (fun b l _ => pure (b.push (h l)))
        (fun b _ => pure b) d p t x acc)).toList.map π = acc.toList.map π ++ leafList fs d t := by
  intro d
  induction d with
  | zero => intro p t x acc; simp [Layout.foldLeaves, leafList]
  | succ d ih =>
    intro p t x acc
    by_cases h0 : t.info.leaves = 0
    · cases t <;> simp [Layout.foldLeaves, leafList, h0]
    · cases t with
      | bool | uint _ | sint _ => simp [Layout.foldLeaves, leafList, h0, hπ]
      | array e n =>
        simp [Layout.foldLeaves, leafList, h0]
        refine (foldl_leaves π _ _ (fun _ => leafList fs d e) ?_ acc).trans ?_
        · intro k acc; exact ih _ _ _ acc
        · rw [flatMap_range']
      | tuple ts =>
        rcases ts with ⟨ts⟩
        simp [Layout.foldLeaves, leafList, h0]
        refine (foldl_leaves π _ _ (fun k => leafList fs d (ts[k]?.getD .unit)) ?_ acc).trans ?_
        · intro k acc; exact ih _ _ _ acc
        · have := flatMap_getElem (leafList fs d) ts []
          simp only [List.length_nil, List.nil_append] at this
          rw [this]
      | struct k i a m o =>
        cases hf : fs (.struct k i a m o) with
        | none => simp [Layout.foldLeaves, leafList, h0, hf]
        | some nfs =>
          simp [Layout.foldLeaves, leafList, h0, hf]
          rw [← Array.foldl_toList]
          refine foldl_pure π _ _ (fun x : Nat × String × Ty => leafList fs d x.2.2) ?_ acc
          intro y acc; exact ih _ _ _ acc
      | enum i n m =>
        cases hf : fs (.enum i n m) with
        | none => simp [Layout.foldLeaves, leafList, h0, hf]
        | some nfs =>
          simp [Layout.foldLeaves, leafList, h0, hf]
          rw [← Array.foldl_toList]
          refine foldl_pure π _ _ (fun x : Nat × String × Ty => leafList fs d x.2.2) ?_ acc
          intro y acc; exact ih _ _ _ acc
      | nat | int | unit | type | string | list _ | fn _ _ | reg _ | wire _ | input _
        | mem _ _ | inst _ _ _ | domain =>
        simp [Layout.foldLeaves, leafList, h0]

/-! ## The schema type and the layout -/

/-! The leaf fields of a design agree with its parts: `leafParts` of the parts. -/
theorem fields_parts (specs : Specs) (t : Ty) :
    fieldsOf specs (leafFields specs) t = (specs.parts t).map leafParts := by
  cases t with
  | struct k i a m o =>
    simp only [fieldsOf, leafFields, Specs.parts, Array.getElem?_map]
    cases specs.entries[k]? with
    | none => rfl
    | some e =>
      rcases e with ⟨_, st⟩
      cases st <;> rfl
  | _ => rfl

theorem enum_parts {specs : Specs} {i : Nat} {n : String} {m : Meta}
    {ps : Array (String × Ty)} (hp : specs.parts (.enum i n m) = some ps) :
    ∃ w p, ps = #[("tag", .uint w)] ++ (if p = 0 then #[] else #[("payload", .uint p)]) := by
  simp only [Specs.parts] at hp
  cases hw : specs.widths (.enum i n m) with
  | none => simp [hw] at hp
  | some wp =>
    obtain ⟨w, p⟩ := wp
    simp only [hw] at hp
    exact ⟨w, p, (Option.some.inj hp).symm⟩

/-! A type with no leaf by its stored count has no schema leaf. -/
theorem leaves_zero (specs : Specs) : ∀ (b : Nat) (t : Ty), Counted specs.parts b t →
    t.info.leaves = 0 → (leanTy specs.parts b t).leaves = [] := by
  intro b
  induction b with
  | zero => intro t _ _; simp [leanTy, LeanTy.leaves, LeanTy.leavesAll]
  | succ b ih =>
    intro t hc h0
    cases t with
    | bool => simp [Ty.info, Meta.bool] at h0
    | uint w => simp [Ty.info, Meta.finite] at h0
    | sint w => simp [Ty.info, Meta.finite] at h0
    | array e n =>
      simp only [Ty.info, Meta.array, Nat.mul_eq_zero] at h0
      simp only [Counted] at hc
      simp only [leanTy, LeanTy.leaves]
      rcases h0 with rfl | h0
      · simp
      · rw [ih e hc h0]; simp
    | tuple ts =>
      rcases ts with ⟨ts⟩
      simp only [Counted] at hc
      simp only [Ty.info, Meta.tuple, Meta.sum, infoAll_eq, List.map_map] at h0
      simp only [leanTy, LeanTy.leaves, LeanTy.leavesAll_eq, List.flatMap_map,
        List.flatMap_eq_nil_iff]
      intro u hu
      exact ih u (hc u hu) (sum_zero h0 (List.mem_map.2 ⟨u, hu, rfl⟩))
    | struct k i a m o =>
      obtain ⟨ps, hp, hm, hcs⟩ := hc
      simp only [Ty.info] at hm h0
      simp only [leanTy, hp, Option.getD_some, LeanTy.leaves, LeanTy.leavesAll_eq,
        List.flatMap_map, List.flatMap_eq_nil_iff]
      intro x hx
      obtain ⟨y, u⟩ := x
      exact ih u (hcs _ hx) (sum_zero (hm ▸ h0) (List.mem_map.2 ⟨(y, u), hx, rfl⟩))
    | enum i n m =>
      obtain ⟨ps, hp, hm, _⟩ := hc
      obtain ⟨w, p, rfl⟩ := enum_parts hp
      simp only [Ty.info] at hm h0
      by_cases hp0 : p = 0 <;> simp [hp0, Ty.info, Meta.finite] at hm <;> omega
    | nat | int | unit | type | string | list _ | fn _ _ | reg _ | wire _ | input _
      | mem _ _ | inst _ _ _ | domain =>
      simp [leanTy, LeanTy.leaves, LeanTy.leavesAll]

theorem leafParts_flatMap (ps : Array (String × Ty)) (g : Ty → List β) :
    (leafParts ps).toList.flatMap (fun x => g x.2.2) =
      ps.toList.flatMap fun x => if x.2.info.leaves = 0 then [] else g x.2 := by
  have key : ∀ (l : List (String × Ty)) (n : Nat),
      ((l.zipIdx n).filterMap fun (x : (String × Ty) × Nat) =>
        if x.1.2.info.leaves = 0 then none else some (x.2, x.1.1, x.1.2)).flatMap
          (fun x => g x.2.2) =
        l.flatMap fun x => if x.2.info.leaves = 0 then [] else g x.2 := by
    intro l
    induction l with
    | nil => intro n; simp
    | cons a l ih =>
      intro n
      obtain ⟨x, u⟩ := a
      by_cases h : u.info.leaves = 0 <;> simp [List.zipIdx_cons, h, ih]
  have := key ps.toList 0
  simp only [leafParts, Array.toList_filterMap, Array.toList_zipIdx]
  exact this

/-!
The schema leaves of a type are the leaf types of the layout walk. The walk uses the leaf fields
of the same table and the same bound.
-/
theorem leaves_leafList (specs : Specs) (fs : Layout.Fields)
    (hfs : ∀ t, fs t = (specs.parts t).map leafParts) :
    ∀ (b : Nat) (t : Ty), Counted specs.parts b t →
      (leanTy specs.parts b t).leaves = (leafList fs b t).map leafTy := by
  intro b
  induction b with
  | zero => intro t _; simp [leanTy, leafList, LeanTy.leaves, LeanTy.leavesAll]
  | succ b ih =>
    intro t hc
    by_cases h0 : t.info.leaves = 0
    · rw [leaves_zero specs (b + 1) t hc h0]; simp [leafList, h0]
    · cases t with
      | bool | uint _ | sint _ => simp [leanTy, leafList, h0, LeanTy.leaves, leafTy]
      | array e n =>
        simp only [Counted] at hc
        simp [leanTy, leafList, h0, LeanTy.leaves, ih e hc, List.map_flatten, List.map_replicate]
      | tuple ts =>
        rcases ts with ⟨ts⟩
        simp only [Counted] at hc
        simp only [leanTy, leafList, h0, ite_false, LeanTy.leaves, LeanTy.leavesAll_eq,
          List.flatMap_map, List.map_flatMap]
        exact flatMap_congr' fun u hu => ih u (hc u hu)
      | struct k i a m o =>
        obtain ⟨ps, hp, hm, hcs⟩ := hc
        simp only [leanTy, leafList, h0, ite_false, hfs, hp, Option.map_some, Option.getD_some,
          LeanTy.leaves, LeanTy.leavesAll_eq, List.flatMap_map, List.map_flatMap]
        rw [leafParts_flatMap ps (fun u => (leafList fs b u).map leafTy)]
        refine flatMap_congr' fun x hx => ?_
        obtain ⟨y, u⟩ := x
        by_cases hu : u.info.leaves = 0
        · simp only [hu, ite_true]; exact leaves_zero specs b u (hcs _ hx) hu
        · simp only [hu, ite_false]; exact ih u (hcs _ hx)
      | enum i n m =>
        obtain ⟨ps, hp, _, hb⟩ := hc
        obtain ⟨w, p, rfl⟩ := enum_parts hp
        simp only [Ty.info] at h0
        cases b with
        | zero => omega
        | succ b =>
          by_cases hp0 : p = 0 <;>
            simp [leanTy, leafList, h0, hfs, hp, hp0, enumWidth, leafParts, LeanTy.leaves,
              leafTy, Ty.info, Meta.finite]
      | nat | int | unit | type | string | list _ | fn _ _ | reg _ | wire _ | input _
        | mem _ _ | inst _ _ _ | domain =>
        simp [leanTy, leafList, LeanTy.leaves, LeanTy.leavesAll]

/-! ## The order of the ports -/

/-! The declared ports `qs` in the order of the port layout, before the split by direction. -/
def sorted (qs : Array PortDecl) : List PortDecl :=
  qs.toList.mergeSort fun x y => portBefore (x.name, x.sym, x.key) (y.name, y.sym, y.key)

/-!
The port layout of the ports `qs`, each with the value `g q`, is the order `sorted`, split by
direction. Thus `Layout.arrange` and the binding schema have one order of the ports.
-/
theorem order_map {β : Type} (qs : Array PortDecl) (g : PortDecl → β) :
    (Layout.order (qs.map fun q => (q, g q))).inputs =
        ((sorted qs).filter (·.input)).map (fun q => (q, g q)) ∧
      (Layout.order (qs.map fun q => (q, g q))).outputs =
        ((sorted qs).filter fun q => !q.input).map (fun q => (q, g q)) := by
  have h : (qs.toList.map fun q => (q, g q)).mergeSort
      (fun x y => portBefore (x.1.name, x.1.sym, x.1.key) (y.1.name, y.1.sym, y.1.key)) =
      (sorted qs).map fun q => (q, g q) :=
    (List.map_mergeSort (f := fun q => (q, g q)) (l := qs.toList)
      (r := fun x y => portBefore (x.name, x.sym, x.key) (y.name, y.sym, y.key))
      fun _ _ _ _ => rfl).symm
  simp [Layout.order, layoutOrder, h, List.filter_map, Function.comp_def]

theorem ports_eq (qs : Array PortDecl) :
    (ports qs).inputs = (sorted qs).filter (·.input) ∧
      (ports qs).outputs = (sorted qs).filter fun q => !q.input := by
  obtain ⟨hi, ho⟩ := order_map qs fun _ => ()
  simp [ports, hi, ho, List.map_map, Function.comp_def]

/-! ## The theorems -/

/-! The theorem `schema_ports`. -/
theorem schema_ports : Ports := by
  intro qs
  obtain ⟨hi, ho⟩ := ports_eq qs
  refine ⟨?_, ?_, ?_⟩
  · rw [hi, ho]
    exact (List.filter_append_perm _ _).trans (List.mergeSort_perm _ _)
  · intro q hq; rw [hi] at hq; exact (List.mem_filter.1 hq).2
  · intro q hq; rw [ho] at hq; simpa using (List.mem_filter.1 hq).2

/-! The schema leaves of a port are the types of its entries, with the leaf fields of `specs`. -/
theorem fold_entries (specs : Specs) (q : PortDecl) (hc : Counted specs.parts q.ty.depth q.ty) :
    (Id.run (Layout.foldPort (fieldsOf specs (leafFields specs)) q #[]
      (fun es l => pure (es.push (⟨l.entry, encode l.name, l.ty⟩ : Vectors.Entry)))
      fun es _ => pure es)).toList.map (fun e => leafTy e.ty) =
      (leanTy specs.parts q.ty.depth q.ty).leaves := by
  have hf := fold_leafList (fieldsOf specs (leafFields specs)) (fun _ _ _ _ => ())
    (fun l => (⟨l.entry, encode l.name, l.ty⟩ : Vectors.Entry)) (·.ty) (fun _ => rfl)
    q.ty.depth q.path q.ty () #[]
  have hm : ∀ (es : Array Vectors.Entry), es.toList.map (fun e => leafTy e.ty) =
      (es.toList.map (·.ty)).map leafTy := by intro es; simp [List.map_map, Function.comp_def]
  rw [hm, leaves_leafList specs _ (fields_parts specs) _ _ hc]
  unfold Layout.foldPort
  rw [hf]
  simp

/-! The schema leaves of a port of `d` are the types of its entries in the vectors. -/
theorem entries_leaves (specs : Specs) (d : Design)
    (hf : d.fields = fieldsOf specs (leafFields specs)) (hp : d.parts = specs.parts)
    (q : PortDecl) (hc : Counted d.parts q.ty.depth q.ty) :
    (Vectors.entries d q).toList.map (fun e => leafTy e.ty) =
      (leanTy d.parts q.ty.depth q.ty).leaves := by
  rw [hp] at hc ⊢
  unfold Vectors.entries
  rw [hf]
  exact fold_entries specs q hc

/-! The theorem `schema_leaves`. -/
theorem schema_leaves : Leaves := by
  intro specs d hf hp top ht hc s v hs hv
  simp only [leanSchema, ht, Option.bind_eq_bind, Option.bind, Option.pure_def,
    Option.some.injEq] at hs
  simp only [Vectors.schema, ht, Option.bind_eq_bind, Option.bind, Option.pure_def,
    Option.some.injEq] at hv
  subst hs hv
  obtain ⟨hi, ho⟩ := order_map top.body.ports (Vectors.entries d)
  obtain ⟨pi, po⟩ := ports_eq top.body.ports
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · simp only [Layout.arrange]
    rw [hi, pi, List.flatMap_map]
  · simp only [Layout.arrange]
    rw [ho, po, List.flatMap_map]
  · intro e he
    simp only [Vectors.resets, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    rfl
  · intro q hq
    exact entries_leaves specs d hf hp q (hc q hq)

/-! ## The designs of the elaboration -/

/-!
Each design of `Elab.observe` has the leaf fields and the parts of one table of specializations.
-/
theorem observe_parts {budget : Budget} {items : Array Resolve.Item} {digest : String → String}
    {ids : Array Package.Id} {files : Array Package.FileInfo} {pos : Pos} {top : Nat}
    {xs : List Resolve.Expr} {d : Design} {u : Nat}
    (h : (observe budget items digest ids files pos top xs).2 = .ok (d, u)) :
    ∃ specs : Specs, d.fields = fieldsOf specs (leafFields specs) ∧ d.parts = specs.parts := by
  simp only [observe, observeRun] at h
  split at h
  · rename_i a s hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [withTheReader, MonadWithReaderOf.withReader, bind, ReaderT.bind,
      StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      pure, ReaderT.pure, StateT.pure, Except.pure] at hr
    repeat' split at hr
    all_goals first
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, -⟩ := hr;
          exact ⟨_, rfl, rfl⟩)
      | simp at hr
  · simp at h

/-! ## The check of `Counted` -/

theorem Counted.check_sound (parts : Parts) :
    ∀ (b : Nat) (t : Ty), Counted.check parts b t = true → Counted parts b t := by
  intro b
  induction b with
  | zero => intro t _; simp [Counted]
  | succ b ih =>
    intro t h
    cases t with
    | array e n => simp only [Counted.check] at h; simp only [Counted]; exact ih e h
    | tuple ts =>
      simp only [Counted.check, List.all_eq_true] at h
      simp only [Counted]
      exact fun u hu => ih u (h u hu)
    | struct k i a m o =>
      simp only [Counted.check] at h
      simp only [Counted]
      split at h
      · rename_i ps hp
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        exact ⟨ps, hp, h.1, fun x hx => ih _ (h.2 x hx)⟩
      · simp at h
    | enum i n m =>
      simp only [Counted.check] at h
      simp only [Counted]
      split at h
      · rename_i ps hp
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        exact ⟨ps, hp, h.1, h.2⟩
      · simp at h
    | bool | nat | int | uint _ | sint _ | unit | type | string | list _ | fn _ _ | reg _
      | wire _ | input _ | mem _ _ | inst _ _ _ | domain => simp [Counted]

end Silicon.Source.Schema
