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

/-! "Mixed domains" at the output `q` of the child without a domain `u`. -/
def childMixed (q u a b : String) : String :=
  s!"the output `{q}` of the combinational child `{u}` mixes the domain `{a}` and the domain " ++
    s!"`{b}`; compute it in one domain, or cross through an extern input with a `crossing` entry"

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

/-! The output of a combinational child has the tag of the connection in its dependencies. -/
#guard said ("module C() domains() {\n    input i: UInt[8];\n    output o: UInt[8];\n" ++
  "    o := i;\n}\n" ++ two ("    instance u = C();\n    u.i := z;\n    r := u.o;\n" ++
  "    s := s +% z;\n    p := r;\n    q := s;\n")) == (cross "15:5 the register `r`" "a" "b")

/-! A child `C` without a domain: `o` reads `i` and `j`, and `k` reads `i`. `T` starts on line 9. -/
def mixer : String :=
  "module C() domains() {\n    input i: UInt[8];\n    input j: UInt[8];\n" ++
  "    output o: UInt[8];\n    output k: UInt[8];\n    o := i +% j;\n    k := i;\n}\n"

/-! The connections in the dependencies of `o` hold `a` and `b`, so the instance mixes. -/
#guard said (mixer ++ two (rest "    instance u = C();\n    u.i := x;\n    u.j := z;\n" ++
  "    r := x;\n")) == s!"S024 16:5 {childMixed "o" "u" "a" "b"}"

/-! The domains of the message come in the port order of the inputs. -/
#guard said (mixer ++ two (rest "    instance u = C();\n    u.j := x;\n    u.i := z;\n" ++
  "    r := x;\n")) == s!"S024 16:5 {childMixed "o" "u" "b" "a"}"

/-! A child used in one domain passes. -/
#guard said (mixer ++ two (rest "    instance u = C();\n    u.i := x;\n    u.j := x;\n" ++
  "    r := u.o +% u.k;\n")) == "ok"

/-! A child `D` whose outputs read disjoint inputs: each output has one domain. -/
def split : String :=
  "module D() domains() {\n    input i: UInt[8];\n    input j: UInt[8];\n" ++
  "    output o: UInt[8];\n    output k: UInt[8];\n    o := i;\n    k := j;\n}\n"

/-! The dependencies are by output, so `o` stays in `a` and `k` in `b`. -/
#guard said (split ++ two ("    instance u = D();\n    u.i := x;\n    u.j := z;\n" ++
  "    r := u.o;\n    s := s +% u.k;\n    p := r;\n    q := s;\n")) == "ok"

/-! `k` reads only `j`, so it carries `b` into a register of `a`. -/
#guard said (split ++ two ("    instance u = D();\n    u.i := x;\n    u.j := z;\n" ++
  "    r := u.k;\n    s := s +% z;\n    p := r;\n    q := s;\n")) ==
  (cross "19:5 the register `r`" "a" "b")

/-! A child `W` without a domain reads `i` through its own child `N`. `T` starts on line 16. -/
def nested : String :=
  "module N() domains() {\n    input i: UInt[8];\n    output o: UInt[8];\n    o := i;\n}\n" ++
  "module W() domains() {\n    input i: UInt[8];\n    input j: UInt[8];\n" ++
  "    output o: UInt[8];\n    output k: UInt[8];\n    instance n = N();\n    n.i := i;\n" ++
  "    o := n.o;\n    k := j;\n}\n"

/-! The dependency of `o` on `i` passes through `N`. -/
#guard said (nested ++ two ("    instance w = W();\n    w.i := z;\n    w.j := x;\n" ++
  "    r := w.o;\n    s := s +% z;\n    p := r;\n    q := s;\n")) ==
  (cross "26:5 the register `r`" "a" "b")

#guard said (nested ++ two ("    instance w = W();\n    w.i := z;\n    w.j := x;\n" ++
  "    r := w.k;\n    s := s +% w.o;\n    p := r;\n    q := s;\n")) == "ok"

/-! A child with two domains checks its own combinational child, under a map of its parent. -/
#guard said ("module Inv() domains() {\n    input a: Bool;\n    output y: Bool;\n" ++
  "    y := a;\n}\n" ++
  "module M() domains(c, d) {\n    input i: Bool in c;\n    output o: Bool in d;\n" ++
  "    instance w = Inv();\n    w.a := i;\n    o := w.y;\n}\n" ++
  "module T() domains(a, b) {\n    input x: Bool in a;\n    output z: Bool in b;\n" ++
  "    instance m = M() with { c = a, d = b };\n    m.i := x;\n    z := m.o;\n}\n") ==
  (cross "11:5 the output `o`" "d" "c")

/-! The child `Cnt` with the one formal `clock`: `T` starts on line 8. -/
def cnt : String :=
  "module Cnt() {\n    input en: Bool;\n    output q: UInt[4];\n    reg c: UInt[4] = 0;\n" ++
  "    c := if (en) { c +% 1 } else { c };\n    q := c;\n}\n"

/-! The map of `u` with the value `v` of its input `en`. -/
def mapIn (map v : String) : String :=
  cnt ++ two (rest (s!"    instance u = Cnt() with \{ clock = {map} };\n" ++
    s!"    u.en := {v} == 0;\n    r := x;\n"))

/-! A map gives the input of a child the parent domain of its declared domain. -/
#guard said (mapIn "a" "x") == "ok"
#guard said (mapIn "b" "z") == "ok"
#guard said (mapIn "a" "z") == (cross "16:5 the input `en` of `u`" "a" "b")
#guard said (mapIn "b" "r") == (cross "16:5 the input `en` of `u`" "b" "a")

/-! The map of `u`, and a wire of `a` that reads its output. -/
def mapOut (map : String) : String :=
  cnt ++ two (rest (s!"    instance u = Cnt() with \{ clock = {map} };\n" ++
    s!"    u.en := reset({map});\n    r := x;\n    wire w: Bool in a;\n    w := u.q == 0;\n"))

/-! A map gives the output of a child the parent domain of its declared domain. -/
#guard said (mapOut "a") == "ok"
#guard said (mapOut "b") == (cross "19:5 the wire `w`" "a" "b")
#guard said (cnt ++ two (rest ("    instance u = Cnt() with { clock = b };\n" ++
  "    u.en := reset(b);\n    r := if (u.q == 0) { x } else { r };\n"))) ==
  s!"S024 17:10 {mixed "b" "a"}"

/-! A module with one domain has no check. -/
#guard said "module T() {\n    input x: UInt[8];\n    output p: UInt[8];\n    p := x;\n}\n" ==
  "ok"

end Silicon.Source.Test.Tags
