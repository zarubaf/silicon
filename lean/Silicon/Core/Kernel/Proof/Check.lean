-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Kernel.Check
import Silicon.Core.Kernel.Proof.Tree

/-!
`namesOk`, `resolvedOk`, `clocksOk`, and `connectionsOk` are sound against the rules `Names`,
`Resolved`, `Clocks`, and `Connections`.
-/
namespace Silicon.Core.Kernel

open Rules

theorem unique_sound {names : List String} (h : unique names = true) : Unique names := by
  simp only [unique, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨(List.pairwise_map.mp (distinct_nodup h.2)).imp fun ne e => ne (congrArg key e),
    fun n hn => ?_⟩
  simp [invalidName, valid_namePattern (h.1 n hn)]

theorem namesOk_sound {d : Design} (h : namesOk d = true) : Names d := by
  simp only [namesOk, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨unique_sound h.1, fun i hi => unique_sound (h.2 i hi)⟩

/-! The trees of a scope answer as the look-ups of the rules. -/
structure Scope.Spec (d : Design) (m : Module) (sc : Scope) : Prop where
  items : ∀ n, sc.items.get? n = (findItem d n).map fun i => (i, portTree (Item.ports i))
  children : ∀ i ∈ d.items, ∀ n,
    (portTree (Item.ports i)).get? n = (Item.ports i).find? (·.name == n)
  values : ∀ n, sc.values.get? n = (Typed.context d m).lookup (.name n)
  ports : ∀ n, sc.ports.get? n = findPort m n
  stmts : ∀ n, sc.stmts.get? n = findStmt m n

private theorem lookup_map {β γ : Type} (l : List β) (f : β → String) (g : β → γ) (n : String) :
    (l.map fun x => (f x, g x)).lookup n = (l.find? fun x => f x == n).map g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : f x = n
    · simp [h]
    · have left : (n == f x) = false := by simp [Ne.symm h]
      have right : (f x == n) = false := by simp [h]
      simp [List.lookup_cons, left, right, ih]

private theorem lookup_filterMap {β : Type} (l : List β) (f : β → Option String) (n : String) :
    (l.filterMap fun x => (f x).map (·, x)).lookup n = l.find? fun x => f x == some n := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.filterMap_cons, List.find?_cons]
    cases hf : f x with
    | none => simp [ih]
    | some k =>
      by_cases h : k = n
      · simp [h]
      · have left : (n == k) = false := by simp [Ne.symm h]
        have right : (k == n) = false := by simp [h]
        simp [List.lookup_cons, left, right, ih]

private theorem lookup_names {β : Type} (l : List (String × β)) (n : String) :
    (l.map fun e => (Deps.Node.name e.1, e.2)).lookup (.name n) = l.lookup n := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨k, v⟩
    by_cases h : k = n
    · subst h; simp
    · have left : (Deps.Node.name n == .name k) = false := by simp [Ne.symm h]
      have right : (n == k) = false := by simp [Ne.symm h]
      simp only [List.map_cons, List.lookup_cons, left, right]
      exact ih

private theorem lookup_ports_of (ps : List Port) (n x : String) :
    (ps.filterMap fun p => if p.dir == .output then
      some (Deps.Node.port n p.name, Typed.Kind.value p.ty) else none).lookup (.name x) =
      none :=
  lookup_none fun e he => by
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp he
    split at hp
    · cases hp; simp
    · cases hp

private theorem lookup_flatMap {β : Type} (l : List Stmt)
    (f : Stmt → List (Deps.Node × β)) (g : Stmt → List (String × β)) (n : String)
    (h : ∀ s, (f s).lookup (.name n) = (g s).lookup n) :
    (l.flatMap f).lookup (.name n) = (l.flatMap g).lookup n := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [List.flatMap_cons, List.lookup_append, h, ih]

theorem valueEntries_lookup (d : Design) (m : Module) (n : String) :
    (valueEntries m).lookup n = (Typed.context d m).lookup (.name n) := by
  simp only [valueEntries, Typed.context, Typed.contextFromPorts, List.lookup_append]
  congr 1
  · rw [← lookup_names]
    simp [List.map_map, Function.comp_def]
  · symm
    apply lookup_flatMap
    intro s
    cases s with
    | let_ _ k _ _ => exact lookup_names [(k, _)] n
    | reg _ k _ _ _ => exact lookup_names [(k, _)] n
    | mem _ k _ _ _ => exact lookup_names [(k, _)] n
    | inst _ k _ _ => exact lookup_ports_of _ _ _
    | next => rfl
    | write => rfl
    | assign => rfl

private theorem valueEntries_sublist (m : Module) :
    ((valueEntries m).map Prod.fst).Sublist (scopeNames (.module m)) := by
  simp only [valueEntries, scopeNames, Item.ports, List.map_append, List.map_map]
  apply List.Sublist.append (by simp [Function.comp_def])
  induction m.body with
  | nil => simp
  | cons s body ih =>
    cases s <;> simp only [List.flatMap_cons, List.map_append, List.filterMap_cons,
      definition] <;> simp [ih, List.Sublist.cons]

private theorem stmtEntries_names (m : Module) :
    (stmtEntries m).map Prod.fst = m.body.filterMap definition := by
  simp only [stmtEntries, List.map_filterMap]
  congr
  funext s
  cases definition s <;> rfl

private theorem module_mem {d : Design} {m : Module} (hm : m ∈ Typed.modules d) :
    Item.module m ∈ d.items := by
  obtain ⟨i, hi, hs⟩ := List.mem_filterMap.mp hm
  cases i with
  | module m' => cases hs; exact hi
  | extern _ => cases hs

private theorem ports_nodup {d : Design} (hn : Names d) {i : Item} (hi : i ∈ d.items) :
    ((Item.ports i).map Port.name).Nodup :=
  (List.nodup_append.mp (hn.2 i hi).1).1

theorem children_spec {d : Design} (hn : Names d) (i : Item) (hi : i ∈ d.items)
    (n : String) : (portTree (Item.ports i)).get? n = (Item.ports i).find? (·.name == n) := by
  unfold portTree
  rw [get?_ofList _ (by simpa [List.map_map, Function.comp_def] using ports_nodup hn hi)]
  simpa using lookup_map (Item.ports i) Port.name id n

theorem itemTree_get? {d : Design} (hn : Names d) (n : String) :
    (itemTree d).get? n = (findItem d n).map fun i => (i, portTree (Item.ports i)) := by
  unfold itemTree findItem
  rw [get?_ofList _ (by simpa [List.map_map, Function.comp_def] using hn.1.1), lookup_map]

theorem scope_spec {d : Design} (hn : Names d) {m : Module} (hm : m ∈ Typed.modules d) :
    Scope.Spec d m (Scope.of (itemTree d) m) := by
  have mem := module_mem hm
  have scope := (hn.2 _ mem).1
  refine ⟨itemTree_get? hn, children_spec hn, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · simp only [Scope.of]
    rw [get?_ofList _ (scope.sublist (valueEntries_sublist m)), valueEntries_lookup d]
  · exact children_spec hn _ mem n
  · simp only [Scope.of]
    have names : ((stmtEntries m).map Prod.fst).Nodup := by
      rw [stmtEntries_names]
      exact (List.nodup_append.mp scope).2.1
    rw [get?_ofList _ names, stmtEntries, lookup_filterMap]
    rfl

private theorem instancePortK_eq {d : Design} {m : Module} {sc : Scope} (hs : Scope.Spec d m sc)
    (i n : String) : instancePortK sc i n = instancePort d m i n := by
  unfold instancePortK instancePort
  rw [hs.stmts]
  cases findStmt m i with
  | none => rfl
  | some s =>
    cases s <;> try rfl
    case inst p name child xs =>
      cases hf : findItem d child with
      | none => simp [hs.items, hf]
      | some it => simp [hs.items, hf, hs.children it (List.mem_of_find?_eq_some hf) n]

private theorem nodeOk_sound {d : Design} {m : Module} {sc : Scope} (hs : Scope.Spec d m sc)
    (e : Expr) (h : nodeOk sc e = true) : ResolvedNode d m e := by
  cases e with
  | ref p n =>
    simp only [nodeOk, hs.values] at h
    simp only [ResolvedNode, Typed.valueTy]
    revert h
    cases (Typed.context d m).lookup (.name n) with
    | none => simp
    | some k => cases k <;> simp
  | port p i n =>
    simp only [nodeOk, instancePortK_eq hs] at h
    exact h
  | read p n a =>
    simp only [nodeOk, hs.values] at h
    simp only [ResolvedNode, memory]
    revert h
    cases (Typed.context d m).lookup (.name n) with
    | none => simp
    | some k => cases k <;> simp
  | _ => trivial

private theorem targetOk_sound {d : Design} {m : Module} {sc : Scope} (hs : Scope.Spec d m sc)
    (s : Stmt) (h : targetOk sc s = true) : ResolvedTarget d m s := by
  cases s with
  | reg p n w c r =>
    simp only [targetOk, hs.ports] at h
    exact h
  | mem p n w depth c =>
    simp only [targetOk, hs.ports] at h
    exact h
  | next p n e =>
    simp only [targetOk, hs.stmts] at h
    exact h
  | write p n index a v en =>
    simp only [targetOk, hs.values] at h
    simp only [ResolvedTarget, memory]
    revert h
    cases (Typed.context d m).lookup (.name n) with
    | none => simp
    | some k => cases k <;> simp
  | assign p n e =>
    simp only [targetOk, hs.ports] at h
    exact h
  | inst p name child xs =>
    simp only [targetOk, hs.items] at h
    cases hf : findItem d child with
    | none => simp [hf] at h
    | some i =>
      simp only [hf, Option.map_some, List.all_eq_true] at h
      refine ⟨i, hf, fun x hx => ?_⟩
      have hx := h x hx
      rw [hs.children i (List.mem_of_find?_eq_some hf)] at hx
      cases hp : (Item.ports i).find? (·.name == x.1) with
      | none => simp [hp] at hx
      | some q =>
        simp only [hp, Option.any_some] at hx
        have hq := List.find?_some hp
        exact List.any_eq_true.mpr ⟨q, List.mem_of_find?_eq_some hp, by simp_all⟩
  | let_ => trivial

theorem resolvedOk_sound {d : Design} (hn : Names d) (h : resolvedOk d = true) :
    Resolved d := by
  simp only [resolvedOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨htop, hmods⟩ := h
  refine ⟨?_, fun m hm s hs => ?_⟩
  · rw [itemTree_get? hn] at htop
    cases hf : findItem d d.top with
    | none => simp [hf] at htop
    | some i => cases i <;> simp_all
  · have spec := scope_spec hn hm
    have := hmods m hm s hs
    refine ⟨targetOk_sound spec s this.1, fun e he node hnode => ?_⟩
    exact nodeOk_sound spec node (this.2 e he node hnode)

/-! ## `Clocks` -/
private theorem find_any {ps : List Port} (h : (ps.map Port.name).Nodup) (n : String)
    (q : Port → Bool) :
    (ps.find? (·.name == n)).any q = ps.any fun p => p.name == n && q p := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hp : p.name = n
    · have out : ∀ x ∈ ps, x.name ≠ n := fun x hx hxn =>
        h.1 (by rw [hp, ← hxn]; exact List.mem_map_of_mem hx)
      have rest : (ps.any fun x => x.name == n && q x) = false :=
        List.any_eq_false.mpr fun x hx => by simp [out x hx]
      simp [hp, rest]
    · have hb : (p.name == n) = false := by simpa using hp
      simp [hb, ih h.2]

private theorem directClockK_eq {d : Design} {m : Module} {sc : Scope} (hs : Scope.Spec d m sc)
    (e : Expr) : directClockK sc e = directClock m e := by
  cases e <;> simp only [directClockK, directClock, clockName, hs.ports]

private theorem valueExprsK_eq {d : Design} (hn : Names d) {m : Module} {sc : Scope}
    (hs : Scope.Spec d m sc) (s : Stmt) : valueExprsK sc s = valueExprs d m s := by
  cases s with
  | inst p n child xs =>
    simp only [valueExprsK, valueExprs, hs.items, directClockK_eq hs]
    congr 1
    funext x
    obtain ⟨k, e⟩ := x
    cases hf : findItem d child with
    | none => simp
    | some i =>
      have hi : i ∈ d.items := List.mem_of_find?_eq_some hf
      simp only [Option.map_some, Option.any_some, hs.children i hi, find_any (ports_nodup hn hi)]
  | _ => rfl

private theorem clockNodeOk_sound {d : Design} {m : Module} {sc : Scope} (hs : Scope.Spec d m sc)
    (e : Expr) (h : clockNodeOk sc e = true) : ClockNode d m e := by
  cases e with
  | ref p n =>
    simp only [clockNodeOk, valueTyK, hs.values] at h
    simp only [ClockNode, Typed.valueTy]
    revert h
    cases (Typed.context d m).lookup (.name n) with
    | none => simp
    | some k => cases k <;> simp
  | port p i n =>
    simp only [clockNodeOk, instancePortK_eq hs] at h
    simpa [ClockNode] using h
  | _ => trivial

theorem clocksOk_sound {d : Design} (hn : Names d) (h : clocksOk d = true) : Clocks d := by
  simp only [clocksOk, List.all_eq_true, Bool.and_eq_true] at h
  intro i hi
  obtain ⟨hp, hb⟩ := h i hi
  refine ⟨fun p hp' hd hc => by simpa [hd, hc] using hp p hp', ?_⟩
  cases i with
  | extern => trivial
  | module m =>
    have spec := scope_spec hn (List.mem_filterMap.mpr ⟨.module m, hi, rfl⟩)
    simp only [List.all_eq_true] at hb
    intro s hs e he node hnode
    rw [← valueExprsK_eq hn spec] at he
    exact clockNodeOk_sound spec node (hb s hs e he node hnode)

/-! ## `Connections` -/
private theorem eq_of_name {ps : List Port} (h : (ps.map Port.name).Nodup) {a b : Port}
    (ha : a ∈ ps) (hb : b ∈ ps) (he : a.name = b.name) : a = b := by
  induction ps with
  | nil => cases ha
  | cons c ps ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    have out : ∀ x ∈ ps, x.name ≠ c.name := fun x hx hxc =>
      h.1 (by rw [← hxc]; exact List.mem_map_of_mem hx)
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [ha, hb]
    · exact absurd (by rw [← ha]; exact he) (out b hb).symm
    · exact absurd (by rw [← hb]; exact he) (out a ha)
    · exact ih h.2 ha hb

/-! Distinct names in `ns` that cover the distinct names `is`, as many as they, are all of them. -/
private theorem mem_of_cover {ns is : List String} (hn : ns.Nodup) (hi : is.Nodup)
    (sub : ∀ a ∈ ns, a ∈ is) (len : ns.length = is.length) : ∀ a ∈ is, a ∈ ns := by
  induction ns generalizing is with
  | nil =>
    intro a ha
    rw [List.eq_nil_of_length_eq_zero len.symm] at ha
    cases ha
  | cons x ns ih =>
    intro a ha
    have hx : x ∈ is := sub x (by simp)
    have hn' := List.nodup_cons.mp hn
    by_cases hax : a = x
    · subst hax
      simp
    · refine List.mem_cons_of_mem _ (ih hn'.2 (hi.erase x) (fun b hb => ?_) ?_ a ?_)
      · refine hi.mem_erase_iff.mpr ⟨fun hbx => hn'.1 ?_, sub b (List.mem_cons_of_mem _ hb)⟩
        rw [← hbx]
        exact hb
      · rw [List.length_erase_of_mem hx]
        simp only [List.length_cons] at len
        omega
      · exact hi.mem_erase_iff.mpr ⟨hax, ha⟩

theorem connectionsOk_sound {d : Design} (hn : Names d) (h : connectionsOk d = true) :
    Connections d := by
  simp only [connectionsOk, List.all_eq_true] at h
  intro m hm s hs
  have spec := scope_spec hn hm
  have hb := h m hm s hs
  cases s with
  | inst p n child xs =>
    intro i hf port hport hdir
    simp only [itemTree_get? hn, hf, Option.map_some, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at hb
    obtain ⟨⟨hdist, hlen⟩, hall⟩ := hb
    have hi : i ∈ d.items := List.mem_of_find?_eq_some hf
    have names := ports_nodup hn hi
    have hk := distinct_nodup hdist
    have hN : (xs.map Prod.fst).Nodup :=
      List.pairwise_map.mpr ((List.pairwise_map.mp hk).imp fun hne he => hne (congrArg key he))
    have hI : (((Item.ports i).filter (·.dir == .input)).map Port.name).Nodup :=
      List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) names
    have conn : ∀ x ∈ xs, ∃ q ∈ Item.ports i, q.name = x.1 ∧ q.dir = .input ∧
        (q.ty != .clock || directClockK (Scope.of (itemTree d) m) x.2) = true := by
      intro x hx
      have hx' := hall x hx
      rw [children_spec hn i hi] at hx'
      obtain ⟨q, hq, hqok⟩ := (Option.any_eq_true _ _).mp hx'
      simp only [Bool.and_eq_true, beq_iff_eq] at hqok
      exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq, hqok.1, hqok.2⟩
    have sub : ∀ a ∈ xs.map Prod.fst,
        a ∈ ((Item.ports i).filter (·.dir == .input)).map Port.name := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, hq, hname, hdir', -⟩ := conn x hx
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hdir']⟩, hname⟩
    have len : (xs.map Prod.fst).length =
        (((Item.ports i).filter (·.dir == .input)).map Port.name).length := by
      simp [hlen]
    have hmem : port.name ∈ xs.map Prod.fst := mem_of_cover hN hI sub len _
      (List.mem_map.mpr ⟨port, List.mem_filter.mpr ⟨hport, by simp [hdir]⟩, rfl⟩)
    constructor
    · have count : (xs.filter (·.1 == port.name)).length = (xs.map Prod.fst).count port.name := by
        rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
        rfl
      rw [count, hN.count]
      simp [hmem]
    · intro hclock x hx hxn
      obtain ⟨q, hq, hname, -, hok⟩ := conn x hx
      have hqp : q = port := eq_of_name names hq hport (hname.trans hxn)
      subst hqp
      simp only [hclock, bne_self_eq_false, Bool.false_or] at hok
      rw [← directClockK_eq spec]
      exact hok
  | _ => trivial

end Silicon.Core.Kernel
