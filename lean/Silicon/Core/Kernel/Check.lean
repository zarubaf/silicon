-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Check
import Silicon.Core.Kernel.Tree

/-!
The kernel forms of the passes `e002`, `e003`, `e009`, and `e011` (#585). `namesOk`,
`resolvedOk`, `clocksOk`, and `connectionsOk` are sound for their rules: when one gives `true`,
its rule holds (`Kernel/Proof/Check.lean`). No theorem states that each one gives `true` when its
rule holds. They look up names with keys and search trees, so the kernel reduces them in a time
near linear in the size of the design.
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

/-! ## `e009` -/
def valueTyK (sc : Scope) (n : String) : Option Ty :=
  match sc.values.get? n with
  | some (.value ty) => some ty
  | some .clock => some .clock
  | _ => none

def directClockK (sc : Scope) : Expr → Bool
  | .ref _ n => (sc.ports.get? n).any fun p => p.dir == .input && p.ty == .clock
  | _ => false

/-! `valueExprs` with the look-ups of the scope. -/
def valueExprsK (sc : Scope) : Stmt → List Expr
  | .inst _ _ child xs => xs.filterMap fun x =>
    let clock := (sc.items.get? child).any fun e => (e.2.get? x.1).any (·.ty == .clock)
    if clock && directClockK sc x.2 then none else some x.2
  | s => stmtExprs s

def clockNodeOk (sc : Scope) : Expr → Bool
  | .ref _ n => valueTyK sc n != some .clock
  | .port _ i n => !((instancePortK sc i n).any (·.ty == .clock))
  | _ => true

/-!
The pass `e009` looks up each name in the list of the context. Thus its cost is the product of
the names and the uses of a module. `clocksOk` looks up each name in a search tree.
-/
def clocksOk (d : Design) : Bool :=
  let items := itemTree d
  d.items.all fun i =>
    (Item.ports i).all (fun p => !(p.dir == .output && p.ty == .clock)) && match i with
    | .extern _ => true
    | .module m =>
      let sc := Scope.of items m
      m.body.all fun s => (valueExprsK sc s).all fun e => (exprNodes e).all (clockNodeOk sc)

/-! ## `e011` -/
/-!
The pass `e011` scans the connections of an instance for each input port of its module, so its
cost is the product of the two. `connectionsOk` checks three facts. The connections have distinct
names, each names an input port, and their count is the count of the input ports. Then each input
port has exactly one connection. A clock input takes a clock input of the parent.
-/
def connectionsOk (d : Design) : Bool :=
  let items := itemTree d
  (Typed.modules d).all fun m =>
    let sc := Scope.of items m
    m.body.all fun s => match s with
      | .inst _ _ child xs => match items.get? child with
        | none => true
        | some (i, ports) =>
          distinct (xs.map fun x => key x.1) &&
          ((Item.ports i).filter (·.dir == .input)).length == xs.length &&
          xs.all fun x => (ports.get? x.1).any fun p =>
            p.dir == .input && (p.ty != .clock || directClockK sc x.2)
      | _ => true

end Silicon.Core.Kernel
