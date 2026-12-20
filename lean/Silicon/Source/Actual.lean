-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Schema

/-!
The text of the actual module (contracts spec, section 5.1): the output of
`silicon-check schema --lean`. This module defines its bytes, and the Rust front end prints the
same bytes. The text holds the Lean schema of the top (`Schema.lean`) and the canonical core
design. The design is a literal with each position `default`. Then come the proof `checked`, the
machine, and the projections of the registers and the memories. `checked` applies `checkK_sound`
to a kernel check of `checkK`, so the kernel never reduces `Core.check` (#585). The text imports
`Silicon.Contract.Actual.Proof.Kernel`, but this module does not import it, so `silicon-check`
does not either.

A design that reaches an extern has no actual module. It is `C002` at the `conforms` of the top,
or at its `module` keyword without an attachment (contracts spec, section 8.6).
-/
namespace Silicon.Source.Actual

open Names Eval

/-! The Lean form of a core name: the name in double quotes. A core name needs no escape. -/
def str (s : String) : String := "\"" ++ s ++ "\""

/-! The name of a binary operation in the core text. -/
def binOp : Core.BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .and => "and" | .or => "or"
  | .xor => "xor" | .shl => "shl" | .shru => "shru" | .shrs => "shrs" | .concat => "concat"

/-! The name of a comparison in the core text. -/
def pred : Core.Pred → String
  | .eq => "eq" | .ne => "ne" | .ult => "ult" | .ule => "ule" | .ugt => "ugt" | .uge => "uge"
  | .slt => "slt" | .sle => "sle" | .sgt => "sgt" | .sge => "sge"

/-! The Lean form of a core expression, in parentheses. -/
def expr : Core.Expr → String
  | .ref _ n => s!"(.ref default {str n})"
  | .port _ u q => s!"(.port default {str u} {str q})"
  | .const _ w v => s!"(.const default {w} {v})"
  | .un _ .not a => s!"(.un default .not {expr a})"
  | .bin _ op a b => s!"(.bin default .{binOp op} {expr a} {expr b})"
  | .icmp _ p a b => s!"(.icmp default .{pred p} {expr a} {expr b})"
  | .mux _ c a b => s!"(.mux default {expr c} {expr a} {expr b})"
  | .extract _ a lo w => s!"(.extract default {expr a} {lo} {w})"
  | .replicate _ a k => s!"(.replicate default {expr a} {k})"
  | .read _ m a => s!"(.read default {str m} {expr a})"

/-! The Lean form of a core statement. -/
def stmt : Core.Stmt → String
  | .let_ _ n w e => s!".let_ default {str n} {w} {expr e}"
  | .reg _ n w c none => s!".reg default {str n} {w} {str c} none"
  | .reg _ n w c (some r) =>
    s!".reg default {str n} {w} {str c} (some ⟨.sync, {expr r.signal}, {expr r.value}⟩)"
  | .next _ n e => s!".next default {str n} {expr e}"
  | .mem _ n w d c => s!".mem default {str n} {w} {d} {str c}"
  | .write _ m k a d e => s!".write default {str m} {k} {expr a} {expr d} {expr e}"
  | .inst _ u m xs =>
    let cs := xs.map fun (a, e) => s!"({str a}, {expr e})"
    s!".inst default {str u} {str m} " ++ "[" ++ ", ".intercalate cs ++ "]"
  | .assign _ n e => s!".assign default {str n} {expr e}"

/-! The Lean form of a core port. -/
def port (p : Core.Port) : String :=
  let dir := match p.dir with
    | .input => ".input"
    | .output => ".output"
  let ty := match p.ty with
    | .clock => ".clock"
    | .bits w => s!"(.bits {w})"
  s!"⟨default, {dir}, {str p.name}, {ty}⟩"

/-! The Lean form of a core module, at the indent 4. -/
def module (m : Core.Module) : String :=
  s!".module ⟨default, {str m.name}, {Schema.leanList 6 (m.ports.map port)}, " ++
    s!"{Schema.leanList 6 (m.body.map stmt)}⟩"

/-! The two lines of the projection of a register or a memory at the path `path`. -/
def projection (path : List String) (rest : String) (kind : String) (ty : String) : String :=
  let p := ".".intercalate path
  let l := "[" ++ ", ".intercalate (path.map str) ++ "]"
  s!"noncomputable def {kind}.«{p}» : machine.State → {ty} :=\n" ++
    s!"  Silicon.Contract.Actual.{kind} design schema checked {l} {rest}"

/-!
The names of the modules with state: a module with a `reg` or a `mem`, or with an instance of a
module with state. Each round adds the modules one level higher, and the hierarchy has at most
as many levels as items.
-/
def stateful (items : List Core.Item) : List String :=
  (List.range items.length).foldl (fun s _ => items.filterMap fun
    | .module m =>
      let own := m.body.any fun
        | .reg .. | .mem .. => true
        | .inst _ _ c _ => s.contains c
        | _ => false
      if own then some m.name else none
    | .extern _ => none) []

/-!
The projections of the module `m` with the path `path`, and of each module that its instances
reach. They come in the order of the walk of section 5.1. The bound `b` is the number of items.
The hierarchy has no cycle, so a walk never goes deeper. The walk enters only an instance of a
module with state (`st`), so its work follows the length of its output.
-/
def projections (items : List Core.Item) (st : List String) :
    Nat → List String → Core.Module → List String
  | 0, _, _ => []
  | b + 1, path, m => m.body.flatMap fun
    | .reg _ n w .. => [projection (path ++ [n]) s!"{w}" "reg" s!"BitVec {w}"]
    | .mem _ n w d _ => [projection (path ++ [n]) s!"{w} {d}" "mem" s!"Fin {d} → BitVec {w}"]
    | .inst _ u child _ => if !st.contains child then [] else
      match items.find? (·.name == child) with
      | some (.module c) => projections items st b (path ++ [u]) c
      | _ => []
    | _ => []

/-! The message of `C002`: the top `m` reaches the extern `x` (contracts spec, section 8.6). -/
def noModelText (m x : String) : String :=
  s!"the design of `{m}` reaches the extern `{x}`, which has no model; " ++
    "certify a module without an extern"

/-! The `C002` text "Top with more domains" for the top `m` with `n` domains (section 8.6). -/
def domainsText (m : String) (n : Nat) : String :=
  s!"the module `{m}` has {n} domains, and a contract on more domains comes in a later phase " ++
    "(#602); certify a module with one domain or none"

/-!
The `C002` error of a top with two or more domains (front-end spec, section 12.7). Until phase 16
of section 14.6, such a top has no actual machine. The error is at the `conforms` of the top, or
at its `module` keyword without an attachment, as each `C002`.
-/
def moreDomains (body : Elab.Body) (pos : Pos) (attach : Option Elab.Attached) (m : String) :
    Option Error :=
  let n := body.domains.length
  if n < 2 then none
  else some ⟨.C002, (attach.map (·.pos)).getD pos, domainsText m n⟩

/-!
The text of the actual module of the top of the elaborated design `d`, with its final LF
(contracts spec, section 5.1). `core` is the lowered core design. A design that reaches an
extern is `C002`. The result is `none` when the top is not a done instantiation.
-/
def text (d : Elab.Design) (core : Core.Design) : Option (Except Error String) := do
  let top ← d.insts[d.top]?
  if let some e := moreDomains top.body top.pos top.attach top.id.module then return .error e
  let schema ← Schema.lean d
  let c := Core.canonicalize core
  let externs := c.items.filterMap fun | .extern e => some e.name | _ => none
  if let some x := externs.head? then
    let pos := match top.attach with
      | some a => a.pos
      | none => top.pos
    return .error ⟨.C002, pos, noModelText top.id.module x⟩
  let mods := c.items.filterMap fun | .module m => some m | _ => none
  let name := encode top.iface.name
  let parts := match mods.find? (·.name == c.top) with
    | some m => projections c.items (stateful c.items) c.items.length [] m
    | none => []
  let sections := [
    "import Silicon.Contract.Actual.Proof.Kernel",
    s!"namespace SiliconActual.«{name}»",
    "def schema : Silicon.Contract.Schema :=\n" ++ schema,
    "def design : Silicon.Core.Design :=\n" ++
      s!"  ⟨{str c.top}, {Schema.leanList 4 (mods.map module)}, default⟩",
    "theorem checked : Silicon.Contract.Actual.accepts design schema = true :=\n" ++
      "  Silicon.Contract.Actual.checkK_sound (by decide +kernel)",
    "noncomputable def machine : Silicon.Contract.Machine schema :=\n" ++
      "  Silicon.Contract.Actual.machine design schema checked"] ++ parts ++
    [s!"end SiliconActual.«{name}»"]
  return .ok ("\n\n".intercalate sections ++ "\n")

end Silicon.Source.Actual
