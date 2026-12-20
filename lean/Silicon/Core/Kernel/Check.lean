-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Check
import Silicon.Core.Kernel.Tree

/-!
The kernel forms of the passes `e002` and `e003` (#585). `namesOk` and `resolvedOk` decide that
a pass finds no error. They look up names with keys and search trees, so the kernel reduces them
in a time near linear in the size of the design. When a check fails, the kernel form gives the
errors of the normative pass. Thus each kernel form equals its pass on each design.
-/
namespace Silicon.Core.Kernel

open Rules

/-! ## `e002` -/

def unique (names : List String) : Bool :=
  names.all valid && distinct (names.map key)

theorem unique_sound {names : List String} (h : unique names = true) : Unique names := by
  simp only [unique, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨(List.pairwise_map.mp (distinct_nodup h.2)).imp fun ne e => ne (congrArg key e),
    fun n hn => ?_⟩
  simp [invalidName, valid_namePattern (h.1 n hn)]

def namesOk (d : Design) : Bool :=
  unique (d.items.map Item.name) && d.items.all fun i => unique (scopeNames i)

theorem namesOk_sound {d : Design} (h : namesOk d = true) : Names d := by
  simp only [namesOk, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨unique_sound h.1, fun i hi => unique_sound (h.2 i hi)⟩

def e002K (d : Design) : List Error := if namesOk d then [] else Check.e002 d

theorem e002K_eq (d : Design) : e002K d = Check.e002 d := by
  unfold e002K
  split
  · rename_i h
    exact ((Check.e002_spec d).mpr (namesOk_sound h)).symm
  · rfl

/-! ## The look-ups of a module -/

def portTree (ports : List Port) : Tree Port := Tree.ofList (ports.map fun p => (p.name, p))

def itemTree (d : Design) : Tree (Item × Tree Port) :=
  Tree.ofList (d.items.map fun i => (Item.name i, (i, portTree (Item.ports i))))

/-! The entries of `Typed.context` with a name, in the same order. -/
def valueEntries (m : Module) : List (String × Typed.Kind) :=
  (m.ports.map fun p =>
    (p.name, if p.ty == .clock && p.dir == .input then .clock else .value p.ty)) ++
  m.body.flatMap fun s => match s with
    | .let_ _ n w _ | .reg _ n w _ _ => [(n, .value (.bits w))]
    | .mem _ n w depth _ => [(n, .memory w depth)]
    | _ => []

def stmtEntries (m : Module) : List (String × Stmt) :=
  m.body.filterMap fun s => (definition s).map (·, s)

structure Scope where
  items : Tree (Item × Tree Port)
  values : Tree Typed.Kind
  ports : Tree Port
  stmts : Tree Stmt

def Scope.of (items : Tree (Item × Tree Port)) (m : Module) : Scope :=
  ⟨items, Tree.ofList (valueEntries m), portTree m.ports, Tree.ofList (stmtEntries m)⟩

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

private theorem children_spec {d : Design} (hn : Names d) (i : Item) (hi : i ∈ d.items)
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

/-! ## `e003` -/

def instancePortK (sc : Scope) (i n : String) : Option Port :=
  match sc.stmts.get? i with
  | some (.inst _ _ child _) => (sc.items.get? child).bind fun e => e.2.get? n
  | _ => none

def nodeOk (sc : Scope) : Expr → Bool
  | .ref _ n => match sc.values.get? n with
    | some (.value _) | some .clock => true
    | _ => false
  | .port _ i n => (instancePortK sc i n).any (·.dir == .output)
  | .read _ n _ => match sc.values.get? n with
    | some (.memory ..) => true
    | _ => false
  | _ => true

def targetOk (sc : Scope) : Stmt → Bool
  | .reg _ _ _ c _ | .mem _ _ _ _ c =>
    (sc.ports.get? c).any fun p => p.dir == .input && p.ty == .clock
  | .next _ n _ => match sc.stmts.get? n with
    | some (.reg ..) => true
    | _ => false
  | .write _ n _ _ _ _ => match sc.values.get? n with
    | some (.memory ..) => true
    | _ => false
  | .assign _ n _ => (sc.ports.get? n).any (·.dir == .output)
  | .inst _ _ child xs => match sc.items.get? child with
    | none => false
    | some e => xs.all fun x => (e.2.get? x.1).any (·.dir == .input)
  | _ => true

def resolvedOk (d : Design) : Bool :=
  let items := itemTree d
  ((items.get? d.top).any fun e => match e.1 with | .module _ => true | _ => false) &&
  (Typed.modules d).all fun m =>
    let sc := Scope.of items m
    m.body.all fun s => targetOk sc s && (stmtExprs s).all fun e => (exprNodes e).all (nodeOk sc)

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

def e003K (d : Design) : List Error :=
  if namesOk d && resolvedOk d then [] else Check.e003 d

theorem e003K_eq (d : Design) : e003K d = Check.e003 d := by
  unfold e003K
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact ((Check.e003_spec d).mpr (resolvedOk_sound (namesOk_sound h.1) h.2)).symm
  · rfl

end Silicon.Core.Kernel
