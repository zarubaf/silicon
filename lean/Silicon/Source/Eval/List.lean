-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Agg

/-!
The list operations `push` and `pop` on a place (section 5.4). The Rust front end holds them in
`eval/list.rs`.

These rules settle open points of the front-end spec:

- `push(xs, x)` and `pop(xs)` change the place `xs` directly, with no copy of the list. The
  place resolves first, by the steps of an assignment target, and then `x` evaluates. The place
  must hold a list (`S010`). `pop` of an empty list is `S013`. Then each checks the mutation
  rule (`S016`). `push` then makes the typed use of `x` at the element type, and a hardware
  element is `S011`. It checks the new depth of the root from the element and the number of
  steps of the place (`S015`). Each charges the
  size of the element before the change. `push` gives `()`, and `pop` gives the element.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The element type, the length, and the last element of the list `v`: a static list or a list
node (section 5.1). Another value is no list.
-/
def listView : Val → Option (Ty × Nat × Option Agg)
  | .static (.list e ys) => some (e, ys.size, ys.back?.map .static)
  | .agg (.list _ e ys) => some (e, ys.size, ys.back?)
  | _ => none

/-!
`push` at `p` of the value `v` at the node `x` onto the list at the place `pl`. `g` is the name
of the callee. The module doc gives the steps. It checks the list and the mutation rule. Then it
makes the typed use of the element and checks the depth. Then it checks the size limit of the
list and charges the size of the element. A list node refreshes by the size and the depth of
the element (section 5.4).
-/
def pushOnto (p x : Pos) (g : String) (pl : Place) (v : Val) : M (Option Out) := do
  let some (e, n, _) := listView pl.part
    | fail .S010 p s!"`{g}` needs a list, not {pl.part.text}"
  mutation p pl.name
  let w ← typedUse p e false v (.element x)
  -- The root is within the nesting depth, so only the element on the path can raise it.
  bounded p (pl.keys.length + 1 + w.depth)
  if over (n + 1) then fail .S015 p listLimitText
  charge p w.size
  -- A static list holds only static elements, because its element type has no handle flag.
  let f : Value → Value := fun
    | .list t ys => match w with | .static y => .list t (ys.push y) | _ => .list t ys
    | v => v
  changeAt p pl f (·.push w) (· + w.size) (some (1 + w.depth))
  return some ⟨.static .unit, false, none⟩

/-!
`pop` at `p` of the list at the place `pl`. `g` is the name of the callee. An empty list is
`S013`. Then it checks the mutation rule and charges the size of the element.
-/
def popFrom (p : Pos) (g : String) (pl : Place) : M (Option Out) := do
  let some (e, _, last) := listView pl.part
    | fail .S010 p s!"`{g}` needs a list, not {pl.part.text}"
  let some w := last | fail .S013 p "`pop` of an empty list"
  mutation p pl.name
  charge p w.size
  -- The element type bounds the depth of a list from below, so only a deeper element lowers it.
  let d := if w.depth ≤ e.depth then some 0 else none
  changeAt p pl (fun | .list t ys => .list t ys.pop | v => v) Array.pop (· - w.size) d
  return some ⟨w.val, false, none⟩

end Silicon.Source.Eval
