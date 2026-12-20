-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Test.Flatten

/-!
These tests check the tag check of `Source.Tags` (front-end spec, section 7.5). They check the
targets of "Crossing", the mix of "Mixed domains", and their positions. They also check the order
of the walk and the accepted cases. Each design has the two domains `a` and `b` of the example
`Two`.
-/

namespace Silicon.Source.Test.Tags

open Silicon.Source

/-! The result of `elab`: `ok`, or the code, the position, and the message of the error. -/
def said (src : String) (t : String := "T()") : String :=
  match Cli.elabText {} src t with
  | .ok _ => "ok"
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col} {e.msg}"
  | .reject line => line
  | .usage _ => "usage"
  | .defect m => s!"defect {m}"

/-! A module `T` with the domains `a` and `b`, the declarations of `Two`, and the body `b`. -/
def two (body : String) : String :=
  "module T() domains(a, b) {\n" ++
  "    input x: UInt[8] in a;\n" ++
  "    input z: UInt[8] in b;\n" ++
  "    output p: UInt[8] in a;\n" ++
  "    output q: UInt[8] in b;\n" ++
  "    reg r: UInt[8] in a = 0;\n" ++
  "    reg s: UInt[8] in b = 1;\n" ++
  body ++ "}\n"

/-! The rest of the bindings of `Two`, after the line `first`. -/
def rest (first : String) : String :=
  first ++ "    s := s +% z;\n    p := r;\n    q := s;\n"

def cross (t a b : String) : String :=
  s!"S024 " ++ t ++ s!" is in the domain `{a}`, but its value is in the domain `{b}`; compute " ++
    s!"the value in `{a}`, or cross through an extern input with a `crossing` entry"

def mixed (a b : String) : String :=
  s!"this operation mixes the domain `{a}` and the domain `{b}`; compute it in one domain, " ++
    "or cross through an extern input with a `crossing` entry"

/-! The example `Two` passes. -/
#guard said (two (rest "    r := x;\n")) == "ok"

/-! `r := z;` crosses at the statement. -/
#guard said (two (rest "    r := z;\n")) ==
  (cross "8:5 the register `r`" "a" "b")

/-! An output of `b` gets a register of `a`. -/
#guard said (two "    r := x;\n    s := s +% z;\n    p := r;\n    q := r;\n") ==
  (cross "11:5 the output `q`" "b" "a")

/-! `p := r +% s;` mixes at the start of `r +% s`. -/
#guard said (two "    r := x;\n    s := s +% z;\n    p := r +% s;\n    q := s;\n") ==
  s!"S024 10:10 {mixed "a" "b"}"

/-! A `let` without a use mixes too, because the walk reads each `let`. -/
#guard said (two (rest "    r := x;\n    let t = r +% s;\n")) == s!"S024 9:13 {mixed "a" "b"}"

/-! A wire of `b` gets a value of `a`. -/
#guard said (two (rest "    r := x;\n    wire w: UInt[8] in b;\n    w := x;\n")) ==
  (cross "10:5 the wire `w`" "b" "a")

/-! A wire without a domain takes the tag of its value, so a later use crosses. -/
#guard said (two ("    wire w: UInt[8];\n    w := z;\n    r := w;\n" ++
  "    s := s +% z;\n    p := r;\n    q := s;\n")) ==
  (cross "10:5 the register `r`" "a" "b")

/-! `reset(b)` has the domain `b`. -/
#guard said (two (rest "    r := if (reset(b)) { x } else { r };\n")) ==
  s!"S024 8:10 {mixed "b" "a"}"

/-! A constant fits each target, and an output of `a` gets `reset(a)`. -/
#guard said (two ("    r := 7;\n    s := s +% z;\n" ++
  "    p := if (reset(a)) { r } else { 0 };\n    q := s;\n")) == "ok"

/-! The walk takes `next` before `assign`, so the crossing of `r` comes first. -/
#guard said (two "    r := z;\n    s := s +% z;\n    p := r;\n    q := r;\n") ==
  (cross "8:5 the register `r`" "a" "b")

/-! The walk takes a `let` before a `next`. -/
#guard said (two (rest "    r := z;\n    let t = r +% s;\n")) == s!"S024 9:13 {mixed "a" "b"}"

/-! The target of an aggregate leaf names its core name. -/
#guard said ("module T() domains(a, b) {\n    input x: UInt[8] in a;\n" ++
  "    input z: UInt[8] in b;\n" ++
  "    reg r: (UInt[8], UInt[8]) in a = (0, 0);\n    output p: UInt[8] in a;\n" ++
  "    r := (x, z);\n    p := r.0;\n}\n") ==
  (cross "6:5 the register `r$1e`" "a" "b")

/-! A memory of `a` with an address of `b` crosses at the `read_port` call. -/
#guard said (two ("    r := x;\n    s := s +% z;\n    mem m: [UInt[8]; 256] in a;\n" ++
  "    let v = m.read_port(z, true);\n    m.write_port(x, x, false);\n    p := v.data;\n" ++
  "    q := s;\n")) == (cross "11:13 the memory `m`" "a" "b")

/-! The data of the write is a target too, at the `write_port` call. -/
#guard said (two ("    r := x;\n    s := s +% z;\n    mem m: [UInt[8]; 256] in a;\n" ++
  "    let v = m.read_port(x, true);\n    m.write_port(x, z, false);\n    p := v.data;\n" ++
  "    q := s;\n")) == (cross "12:5 the memory `m`" "a" "b")

/-! A memory in its own domain passes, and the word has the domain of the memory. -/
#guard said (two ("    r := x;\n    s := s +% z;\n    mem m: [UInt[8]; 256] in a;\n" ++
  "    let v = m.read_port(x, true);\n    m.write_port(x, r, true);\n    p := v.data;\n" ++
  "    q := s;\n")) == "ok"

/-! A combinational child is neutral until phase 15, and a connection to it has no target. -/
#guard said ("module C() domains() {\n    input i: UInt[8];\n    output o: UInt[8];\n" ++
  "    o := i;\n}\n" ++ two ("    instance u = C();\n    u.i := z;\n    r := u.o;\n" ++
  "    s := s +% z;\n    p := r;\n    q := s;\n")) == "ok"

/-! A module with one domain has no check. -/
#guard said "module T() {\n    input x: UInt[8];\n    output p: UInt[8];\n    p := x;\n}\n" ==
  "ok"

end Silicon.Source.Test.Tags
