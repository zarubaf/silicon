-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Eval.Spec

/-!
The memory port calls `read_port` and `write_port` (sections 6.2 and 7.6). The Rust front end
holds them in `eval/mem.rs`.

Hardware values follow v0.1 sections 1 and 3:

- A memory port call `read_port(m, addr, en)` or `write_port(m, addr, data, en)` runs in the
  order of section 6.2, each error at the call (`portCall`). The copies of the arguments charge
  first, and the memory handle has the size 1. The first argument is a raw context: a memory,
  else `S010`. An enclosing guard is `S016`. Then `addr` takes `UInt[A]`, `en` takes
  `Bool`, and `data` takes the word type, each as a typed use. The memory records the first
  request of each kind. A second call runs the same steps and charges, keeps the first request,
  and records its `S018`, which waits for the end of the body. `read_port` then charges the
  struct use of `ReadResponse[T]`, checks the depth of the response, and charges its zero size.
  The response refers to the word and to `m$0rvalid`, so it has no other charge.
-/
namespace Silicon.Source.Eval

open Resolve Names

/-!
The typed use of `v` at `t` at `pos` as a part of a request (`readUse`). A typed use gives a
static value, a hardware value, or a hardware aggregate.
-/
def requestPart (pos : Pos) (t : Ty) (v : Val) : M Agg := do
  match (← readUse pos t v).agg? with
  | some a => return a
  | none => fail .S010 pos s!"{v.text} is not data"

/-!
A call at `p` of the memory port `h` with the values `vs` of its arguments in the order of the
parameters (section 6.2). `g` is the name of the callee, and `use` gives `ReadResponse[T]` for a
word type `T` (`responseTy`). The copies of the arguments charge first, and the memory handle
has the size 1. The first argument is a raw context, so a memory is never read. Then come the
effect rule (`S016`), the typed uses in the order of the arguments, and the count of the call.
A second call of one kind runs the same steps and charges, and it gives the same response. It
keeps the first request and records its `S018` at the call, which waits for the end of the body.
The first call keeps its position and its call frame number for the text (section 6.2).
The response of `read_port` is a record of `ReadResponse[T]`: `data` refers to the word of the
memory at the offset 0, and `valid` refers to `m$0rvalid` (section 7.6). It charges the zero
size of its type before it exists, so it never walks the word. `write_port` gives `()`.
-/
def portCall (p : Pos) (g : String) (h : PrimFn) (vs : List Val) (use : Ty → M Ty) :
    M (Option Out) := do
  charge p (vs.map Val.size).sum
  let .handle (.mem id path t k) :: rest := vs
    | fail .S010 p s!"`{g}` needs a memory, not {(vs.head?.map Val.text).getD "nothing"}"
  if let some gd := (← read).guard then fail .S016 p (gd.effect g)
  let a := Ty.uint (addrWidth k)
  let here := (p, (← read).call)
  let second (w : Bool) (first : Mem → Option (Pos × Nat)) : M Bool := do
    let some m := (← get).naming.mems[id]? | return false
    let some b := first m | return false
    Elab.breach p <| match ← Elab.again p b with
      | some i => .portIn m.name w i
      | none => .port m.name w b.1
    return true
  match h, rest with
  | .readPort, [x, e] =>
    let addr ← requestPart p a x
    let en ← requestPart p .bool e
    unless ← second false (·.readAt) do
      modify fun s => { s with naming.mems := s.naming.mems.modify id fun m =>
        { m with read := some (addr, en), readAt := some here } }
    let r ← use t
    bounded p r.zeroDepth
    charge p r.info.zeroSize
    let some d := Agg.part (← get).specs p (.word path 0) t
      | fail .S010 p s!"{t.text} has no zero"
    let valid := Agg.hw (.mk p .bool (.ref (path.push (.role .rvalid))) [])
    return some ⟨(Agg.mkRecord r #[d, valid]).val, false, none⟩
  | .writePort, [x, y, e] =>
    let addr ← requestPart p a x
    let d ← requestPart p t y
    let en ← requestPart p .bool e
    unless ← second true (·.writeAt) do
      modify fun s => { s with naming.mems := s.naming.mems.modify id fun m =>
        { m with write := some (addr, d, en), writeAt := some here } }
    return some ⟨.static .unit, false, none⟩
  | _, vs => fail .S010 p s!"`{g}` does not accept {vs.map Val.text}"

end Silicon.Source.Eval
