-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Kernel.Key

/-!
A sort and a search tree that the kernel reduces (#585). `List.mergeSort` and `List.merge` use
well-founded recursion, so the kernel does not reduce them well. `sort` is a merge sort with fuel,
and `merge` is structural. A search tree built from the sorted entries answers each look-up
with `Nat.blt`, in a number of steps that the logarithm of the size bounds.
-/
namespace Silicon.Core.Kernel

variable {α : Type}

/-! ## Merge sort -/
def split : List α → List α × List α
  | a :: b :: rest =>
    let p := split rest
    (a :: p.1, b :: p.2)
  | l => (l, [])
termination_by structural l => l

/-! `rest` is the merge of the tail of the left list, so each recursion is structural. -/
def mergeInto (le : α → α → Bool) (x : α) (xs : List α) (rest : List α → List α) :
    List α → List α
  | [] => x :: xs
  | y :: ys => if le x y then x :: rest (y :: ys) else y :: mergeInto le x xs rest ys
termination_by structural ys => ys

def merge (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => mergeInto le x xs (fun zs => merge le xs zs) ys
termination_by structural xs _ => xs

/-! The fuel `l.length` is enough to sort `l` (`sort_sorted`). -/
def sort (le : α → α → Bool) : Nat → List α → List α
  | n + 1, a :: b :: rest =>
    let p := split rest
    merge le (sort le n (a :: p.1)) (sort le n (b :: p.2))
  | _, l => l
termination_by structural n _ => n

/-! ## Distinct keys -/
/-! Each key after `a` is greater than the key before it. -/
def ascendingFrom (a : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => Nat.blt a b && ascendingFrom b rest
termination_by structural l => l

def ascending : List Nat → Bool
  | [] => true
  | a :: rest => ascendingFrom a rest

/-! The keys are distinct when the sorted keys ascend strictly. -/
def distinct (keys : List Nat) : Bool := ascending (sort Nat.ble keys.length keys)

/-! ## Search tree -/
inductive Tree (α : Type) where
  | leaf
  | node (left : Tree α) (key : Nat) (value : α) (right : Tree α)

def Tree.find? : Tree α → Nat → Option α
  | .leaf, _ => none
  | .node l k v r, q =>
    if Nat.blt q k then l.find? q else if Nat.blt k q then r.find? q else some v
termination_by structural t _ => t

/-! The middle entry of the sorted list is the root. The fuel `l.length` is enough. -/
def Tree.build : Nat → List (Nat × α) → Tree α
  | 0, _ => .leaf
  | n + 1, l =>
    match l.drop (l.length / 2) with
    | [] => .leaf
    | (k, v) :: r => .node (build n (l.take (l.length / 2))) k v (build n r)
termination_by structural n _ => n

/-! The value of the key `q` after the change `f`. The tree keeps its shape. -/
def Tree.update (f : α → α) : Tree α → Nat → Tree α
  | .leaf, _ => .leaf
  | .node l k v r, q =>
    if Nat.blt q k then .node (l.update f q) k v r
    else if Nat.blt k q then .node l k v (r.update f q) else .node l k (f v) r
termination_by structural t _ => t

/-! ## Maps from keys and from names -/
def Tree.ofKeys (entries : List (Nat × α)) : Tree α :=
  Tree.build entries.length (sort (fun a b => Nat.ble a.1 b.1) entries.length entries)

def Tree.ofList (entries : List (String × α)) : Tree α :=
  Tree.ofKeys (entries.map fun e => (key e.1, e.2))

def Tree.get? (t : Tree α) (n : String) : Option α := t.find? (key n)

end Silicon.Core.Kernel
