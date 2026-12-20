-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Check
import Silicon.Core.Kernel.Tree

/-!
The kernel forms of the passes `e002` and `e003` (#585). `namesOk` and `resolvedOk` decide that
a pass finds no error. They look up names with keys and search trees, so the kernel reduces them
in a time near linear in the size of the design.
-/
namespace Silicon.Core.Kernel

open Rules

/-! ## `e002` -/
def unique (names : List String) : Bool :=
  names.all valid && distinct (names.map key)

def namesOk (d : Design) : Bool :=
  unique (d.items.map Item.name) && d.items.all fun i => unique (scopeNames i)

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

end Silicon.Core.Kernel
