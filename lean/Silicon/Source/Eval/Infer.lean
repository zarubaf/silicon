-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Call

/-!
The short form of a call (ADR 0043, section 5.6 of the front-end spec). This module holds the
note of an inferred parameter that the `S010` text of a typed use of step 7 names (`Note`).

- A note replaces the text `expected {e}, but the value is {t}` of a typed use (section 6.2).
  A text of a handle type starts with `expected` and a backtick, so it keeps its form.
- `noted` gives the note to each error of its action at the call. Only an `S010` at the call
  changes, so an `S015` stays an `S015`, and the fuel of the action does not change.
-/
namespace Silicon.Source.Eval

open Resolve

/-!
The `S010` text "Typed use at an inferred parameter" of section 6.2.
`e` is the expected type, `t` the value, `P` the inferred parameter, and `v` its value.
`q` is the source of `v`, and `decl` is the call form with the names of all parameters.
-/
def inferredText (e P v q decl t : String) : String :=
  s!"expected {e} (`{P}` = {v} from `{q}`), but the value is {t}; give a value of {e}, or give " ++
    s!"each static argument, as in `{decl}`"

/-!
A note names an inferred parameter in a text of step 7 (section 6.2).
It holds the parameter `param`, the text of its value, and the name of its source.
It also holds the call form `decl` with the names of all parameters.
-/
structure Note where
  param : String
  value : String
  source : String
  decl : String

/-!
Gives the note `nt` to the text `m` of a typed use.
Only the plain text of a typed use changes (section 6.2).
That text starts with its expected type, and the first `sep` ends that type.
-/
def Note.text (nt : Note) (m : String) : String :=
  let sep := ", but the value is "
  if m.startsWith "expected " && !m.startsWith "expected `" then
    match m.splitOn sep with
    | e :: t :: ts =>
      inferredText (e.drop "expected ".length).toString nt.param nt.value nt.source nt.decl
        (sep.intercalate (t :: ts))
    | _ => m
  else m

/-!
Runs the action `x`, and gives the text `g m` to an `S010` error at `p` with the text `m`.
Each other error and each result stay as they are.
-/
def retext (p : Pos) (g : String → String) (x : M α) : M α := fun c s =>
  match x c s with
  | .ok r => .ok r
  | .error st =>
    let e := st.err
    .error { st with err := { e with msg := if e.code == .S010 && e.pos == p then g e.msg
                                              else e.msg } }

/-! Runs the action `x` of a typed use at the call `p`. A note `nt` changes its texts. -/
def noted (p : Pos) : Option Note → M α → M α
  | none, x => x
  | some nt, x => retext p nt.text x

end Silicon.Source.Eval
