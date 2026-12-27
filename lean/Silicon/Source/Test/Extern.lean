-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Cli
import Silicon.Source.Proof.WellFormed

/-!
These tests check `extern module` (slice 5b). They check its run at each `instance` and the
checks of its entry in the order of section 5.6. They also check its lowering to a core extern
with `deps` (section 7.5).
Each form of done criterion 10 of section 12.6 has a test. The map holds the extern entries of
each test, and an error shows its code, its line, its column, and its message.
-/

namespace Silicon.Source.Test.Extern

open Silicon.Source

/-! The extern entry of the key `k` with the external name `n`. -/
def entry (k n : String) (clock reset : Option String := none)
    (deps : List (String × List String) := []) : Package.Extern :=
  { key := k, keyPos := default, name := n, namePos := default,
    clock := clock.map (·, default), reset := reset.map (·, default),
    deps := (deps.map fun (o, is) =>
      ({ output := o, outputPos := default, inputs := (is.map (·, default)).toArray } :
        Package.Dep)).toArray }

def files (src : String) (es : List Package.Extern) : Cli.Files :=
  { root := #[{ file := src }], externs := es.foldl (fun t x => t.insert x.key x) {} }

def outcome : Cli.Outcome → String
  | .ok text => text
  | .error e => s!"{e.code} {e.pos.line}:{e.pos.col} {e.msg}"
  | .reject line => line
  | .usage m => "usage " ++ m
  | .defect m => "defect " ++ m

/-! The canonical core text of `src` with the top `Top`, or its first error. -/
def core (src : String) (es : List Package.Extern) (t : String := "Top") : String :=
  outcome (Cli.elabText {} (files src es) t)

def names (src : String) (es : List Package.Extern) (t : String := "Top") : String :=
  outcome (Cli.namesText {} (files src es) t)

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-! A clocked SRAM macro, and a parent that connects it. The parent has the domain `clock`. -/
def sram : String :=
  "extern module S() domains(clk) = \"v::sram\" {\n  input addr: UInt[10];\n" ++
  "  output rdata: UInt[32];\n}\n"
def top : String :=
  "module Top() {\n  input a: UInt[10];\n  output d: UInt[32];\n  instance u = S();\n" ++
  "  u.addr := a;\n  d := u.rdata;\n}\n"
def withReset : Package.Extern := entry "v::sram" "sram" "CLK" "RST" [("rdata", [])]

/-! One domain with a reset, and declared `deps`: the entry gives the ports and the inputs. -/
#guard let o := core (sram ++ top) [withReset]
  has o "(extern sram" && has o "(input CLK clock)" && has o "(input RST (bits 1))" &&
  has o "(input addr (bits 10))" && has o "(output rdata (bits 32))" &&
  has o "(deps rdata ())" && has o "(CLK clock$0clk)" && has o "(RST clock$0rst)"

/-! One domain without a reset: no reset port, and no reset connection. -/
#guard let o := core (sram ++ top) [entry "v::sram" "sram" "CLK" none [("rdata", [])]]
  has o "(input CLK clock)" && !has o "RST"

/-! Missing `deps`: an output depends on each input, not on the clock or the reset. -/
#guard let o := core (sram ++ top) [entry "v::sram" "sram" "CLK" "RST"]
  has o "(deps rdata (addr))"

/-! No domain: no clock port, and a combinational parent. -/
def comb : String :=
  "extern module A() domains() = \"k::a\" {\n  input a: UInt[4];\n  input b: Bool;\n" ++
  "  output y: UInt[4];\n}\nmodule Top() domains() {\n  input p: UInt[4];\n  input q: Bool;\n" ++
  "  output o: UInt[4];\n  instance u = A();\n  u.a := p;\n  u.b := q;\n  o := u.y;\n}\n"
#guard let o := core comb [entry "k::a" "xa"]
  has o "(extern xa" && has o "(deps y (a b))" && !has o "clock"

/-! A shared key: two instances and two items with equal ports give one core extern. -/
def twice : String := sram ++
  "extern module R() domains(c) = \"v::sram\" {\n  output rdata: UInt[32];\n" ++
  "  input addr: UInt[10];\n}\nmodule Top() {\n  input a: UInt[10];\n  output d: UInt[32];\n" ++
  "  output e: UInt[32];\n  instance u = S();\n  instance v = R();\n  u.addr := a;\n" ++
  "  v.addr := a;\n  d := u.rdata;\n  e := v.rdata;\n}\n"
#guard let o := core twice [withReset]
  (o.splitOn "(extern sram").length == 2 && has o "(inst u sram" && has o "(inst v sram"
/-! The name map has one extern line, for the item of the first emission. -/
#guard names twice [withReset] ==
  "(module Top root Top () root 9 1)\n(extern sram root S \"v::sram\" root 1 1)\n"

/-! The rejections in the order of section 5.6, each at its position. -/
#guard core (sram ++ top) [entry "v::sram" "sram"] ==
  s!"S023 8:3 {Elab.noClockText "S" "clk" "v::sram"}"
#guard core ("extern module S() domains() = \"v::sram\" {\n  input addr: UInt[10];\n" ++
    "  output rdata: UInt[32];\n}\n" ++ top) [entry "v::sram" "sram" none "RST"] ==
  s!"S023 8:3 {Elab.clockNoDomainText "S" "v::sram"}"
#guard core (sram ++ top) [entry "v::sram" "sram" "CLK" none [("q", [])]] ==
  s!"S023 8:3 {Elab.depsPortText "v::sram" "q" "S"}"
#guard core (sram ++ top) [entry "v::sram" "sram" "CLK" none [("addr", [])]] ==
  s!"S023 8:3 {Elab.inputAsOutputText "v::sram" "addr" "S"}"
#guard core (sram ++ top) [entry "v::sram" "sram" "CLK" none [("rdata", ["rdata"])]] ==
  s!"S023 8:3 {Elab.outputAsInputText "v::sram" "rdata" "S"}"
#guard core (sram ++ top) [entry "v::sram" "sram" "CLK" none [("rdata", ["zz"])]] ==
  s!"S023 8:3 {Elab.depsPortText "v::sram" "zz" "S"}"
#guard core (sram ++ top) [entry "v::sram" "sram" "CLK" none [("rdata", []), ("rdata", [])]] ==
  s!"S023 8:3 {Elab.outputTwiceText "v::sram" "rdata"}"
#guard core (sram ++ top) [entry "v::sram" "sram" "CLK" none [("rdata", ["addr", "addr"])]] ==
  s!"S023 8:3 {Elab.inputTwiceText "v::sram" "addr"}"
/-! The domain comes before `deps`, and `deps` before the port names. -/
#guard core (sram ++ top) [entry "v::sram" "sram" none none [("q", [])]] ==
  s!"S023 8:3 {Elab.noClockText "S" "clk" "v::sram"}"
#guard core (sram ++ top) [entry "v::sram" "sram" "addr" none [("q", [])]] ==
  s!"S023 8:3 {Elab.depsPortText "v::sram" "q" "S"}"
/-! A clock or a reset name equal to a port name: at the port declaration. -/
#guard core (sram ++ top) [entry "v::sram" "sram" "addr"] ==
  s!"S019 2:3 {Elab.portTakenText "clock" "addr" "v::sram" "S"}"
#guard core (sram ++ top) [entry "v::sram" "sram" "CLK" "rdata"] ==
  s!"S019 3:3 {Elab.portTakenText "reset" "rdata" "v::sram" "S"}"
/-! Other ports for one key: at the second `instance`, with the first one. -/
def other : String := sram ++
  "extern module R() domains(c) = \"v::sram\" {\n  input addr: UInt[11];\n" ++
  "  output rdata: UInt[32];\n}\nmodule Top() {\n  instance u = S();\n  instance v = R();\n}\n"
#guard core other [withReset] == s!"S019 11:3 {Elab.twoIfacesText "v::sram" ⟨0, 10, 3⟩}"
/-! An external name equal to an emitted module name, in both orders. -/
def clash (first : Bool) : String := sram ++
  "module sram() {\n}\nmodule Top() {\n  input a: UInt[10];\n  output d: UInt[32];\n" ++
  (if first then "  instance m = sram();\n  instance u = S();\n"
   else "  instance u = S();\n  instance m = sram();\n") ++ "  u.addr := a;\n  d := u.rdata;\n}\n"
#guard core (clash true) [withReset] ==
  s!"S019 11:3 {Elab.externalTakenText "sram" "v::sram" "sram" ⟨0, 10, 3⟩}"
#guard core (clash false) [withReset] ==
  s!"S019 11:3 {Elab.moduleOfExternText "sram" "sram" "v::sram" ⟨0, 10, 3⟩}"
/-! The body: a port type, a keyword port, and a helper that declares a port. -/
#guard (core ("type W = [Bool; 2];\nextern module S() domains(clk) = \"v::sram\" {\n" ++
    "  input addr: W;\n}\nmodule Top() {\n  instance u = S();\n}\n") [withReset]).startsWith
  "S010 3:15 the port `addr` of an extern module has the type"
#guard core ("extern module S() domains(clk) = \"v::sram\" {\n  input mux: Bool;\n}\n" ++
    "module Top() {\n  instance u = S();\n}\n") [withReset] ==
  s!"S022 2:9 {Elab.keywordPortText "mux"}"
#guard core ("fn h() -> () {\n  input z: Bool;\n  return ();\n}\n" ++
    "extern module S() domains(clk) = \"v::sram\" {\n  h();\n}\n" ++
    "module Top() {\n  instance u = S();\n}\n") [withReset] ==
  s!"S011 2:3 {Eval.externHardwareText "S" "input" "h"}"
/-! A top selection that names an extern is a usage error. -/
#guard (core (sram ++ top) [withReset] "S").startsWith "usage"

/-! Slice 6b: an extern with two domains and a crossing input (section 7.5, the CDC example). -/
def sync2 (din : String := "dst") (q : String := "dst") : String :=
  "extern module Sync2() domains(src, dst) = \"vendor::sync2\" {\n" ++
  s!"  input d: Bool in {din};\n  output q: Bool in {q};\n}\n"
def cdc : String :=
  "module Cdc() domains(a, b) {\n  input x: Bool in a;\n  output y: Bool in b;\n" ++
  "  reg ra: Bool in a = false;\n  ra := x;\n  instance s = Sync2() with { src = a, dst = b };\n" ++
  "  s.d := ra;\n  y := s.q;\n}\n"
def dom (n c : String) (r : Option String := none) : Package.DomainField :=
  { name := n, namePos := default, clock := some (c, default), reset := r.map (·, default) }
def cross (u f t : String) : Package.Crossing :=
  { input := u, inputPos := default, src := f, srcPos := default, dst := t, dstPos := default }
def sync2Entry (cs : List Package.Crossing := [cross "d" "src" "dst"])
    (ds : List Package.DomainField := [dom "src" "CLK_S", dom "dst" "CLK_D" "RST_D"])
    (deps : List (String × List String) := [("q", [])]) : Package.Extern :=
  { entry "vendor::sync2" "sync2" none none deps with
    domains := ds.toArray, crossings := cs.toArray }
def cdcCore (e : Package.Extern) (s : String := sync2) : String := core (s ++ cdc) [e] "Cdc"
/-! The design lowers to the core design of section 7.5. -/
#guard let o := cdcCore (sync2Entry)
  has o "(inst s sync2 (CLK_S a$0clk) (CLK_D b$0clk) (RST_D b$0rst) (d ra))" &&
  has o "(input CLK_S clock)\n    (input CLK_D clock)\n    (input RST_D (bits 1))\n    (input d" &&
  has o "(deps q ())"
/-! The design has the clocks of both domains, and it passes the check of pass 6. -/
#guard let o := cdcCore (sync2Entry)
  has o "(input a$0clk clock)" && has o "(input b$0clk clock)"
/--
`elab_wellFormed` applies to this design with two clocks, a domain map, and a crossing input: the
theorem has no hypothesis on the number of clocks.
-/
example (c : Cli.Checked)
    (h : Cli.elabChecked {} (files (sync2 ++ cdc) [sync2Entry]) "Cdc" Names.sha16 = .ok c) :
    Core.WellFormed c.design :=
  (Proof.elab_wellFormed _ _ _ _ c h).elim fun _ w => w.2
/-! Without the `crossing` field, `s.d := ra;` is "Crossing". -/
#guard (cdcCore (sync2Entry [])).startsWith "S024 11:"
/-! The form of the entry: a field of slice 5b, and domains out of clause order. -/
#guard cdcCore (entry "vendor::sync2" "sync2" "C" none [("q", [])]) ==
  s!"S023 10:3 {Elab.externDomainsText "Sync2" 2 "vendor::sync2"}"
#guard cdcCore (sync2Entry [] [dom "dst" "CLK_D", dom "src" "CLK_S"]) ==
  s!"S023 10:3 {Elab.externDomainsText "Sync2" 2 "vendor::sync2"}"
#guard cdcCore (sync2Entry [] [dom "src" "CLK_S", { dom "dst" "" with clock := none }]) ==
  s!"S023 10:3 {Elab.noClockText "Sync2" "dst" "vendor::sync2"}"
/-! The crossing checks in their order. -/
#guard cdcCore (sync2Entry [cross "d" "src" "src"]) ==
  s!"S023 10:3 {Elab.crossingDomainsText "d" "vendor::sync2" "src" "src" "Sync2"}"
#guard cdcCore (sync2Entry [cross "d" "src" "zz"]) ==
  s!"S023 10:3 {Elab.crossingDomainsText "d" "vendor::sync2" "src" "zz" "Sync2"}"
#guard cdcCore (sync2Entry [cross "d" "dst" "src"]) ==
  s!"S023 10:3 {Elab.crossingInputText "vendor::sync2" "d" "Sync2" "src"}"
#guard cdcCore (sync2Entry [cross "q" "src" "dst"]) ==
  s!"S023 10:3 {Elab.crossingInputText "vendor::sync2" "q" "Sync2" "dst"}"
#guard cdcCore (sync2Entry [cross "d" "src" "dst", cross "d" "src" "dst"]) ==
  s!"S023 10:3 {Elab.crossingTwiceText "vendor::sync2" "d"}"
/-! The paths: a crossing input in a `deps` entry, or in the dependencies of an output without
an entry. -/
#guard cdcCore (sync2Entry (deps := [("q", ["d"])])) ==
  s!"S024 10:3 {Elab.crossingPathText "Sync2" "d" "q" "vendor::sync2"}"
#guard cdcCore (sync2Entry (deps := [])) ==
  s!"S024 10:3 {Elab.crossingPathText "Sync2" "d" "q" "vendor::sync2"}"
/-! An input of `src` in the dependencies of an output of `dst`, with no crossing. -/
#guard cdcCore (sync2Entry [] (deps := [("q", ["d"])])) (sync2 "src") ==
  s!"S024 10:3 {Elab.pathAcrossText "Sync2" "d" "src" "q" "dst" "vendor::sync2"}"
/-! An input of `src` without a crossing takes a value of the parent domain of `src`. -/
#guard has (cdcCore (sync2Entry []) (sync2 "src")) "(d ra)"
/-! Both domains of the extern under one parent domain: the crossing stays inside the extern. -/
#guard has (core (sync2 ++ "module Cdc() domains(a, b) {\n  input x: Bool in a;\n" ++
    "  output y: Bool in a;\n  instance s = Sync2() with { src = a, dst = a };\n  s.d := x;\n" ++
    "  y := s.q;\n}\n") [sync2Entry] "Cdc") "(CLK_S a$0clk) (CLK_D a$0clk) (RST_D a$0rst) (d x)"
/-! A port name taken by a clock of the second domain. -/
#guard cdcCore (sync2Entry [] [dom "src" "CLK_S", dom "dst" "q"]) ==
  s!"S019 3:3 {Elab.portTakenText "clock" "q" "vendor::sync2" "Sync2"}"

/-! Two externs of one key with other declared domains are "Two interfaces of one key". -/
def pq (first second : String) : String :=
  "extern module P() domains(p, q) = \"k::x\" {\n  input i: Bool in p;\n" ++
  "  output o: Bool in p;\n}\n" ++
  "extern module Q() domains(p, q) = \"k::x\" {\n  input i: Bool in q;\n" ++
  "  output o: Bool in p;\n}\n" ++
  "module Top() domains(a, b) {\n  input x: Bool in a;\n  output y: Bool in a;\n" ++
  s!"  instance u = {first}() with \{ p = a, q = b };\n" ++
  s!"  instance v = {second}() with \{ p = a, q = b };\n" ++
  "  u.i := x;\n  v.i := x;\n  y := u.o;\n}\n"
def pqEntry : Package.Extern :=
  { entry "k::x" "x" none none [("o", [])] with domains := #[dom "p" "CP", dom "q" "CQ"] }
#guard core (pq "P" "Q") [pqEntry] == s!"S019 13:3 {Elab.twoIfacesText "k::x" ⟨0, 12, 3⟩}"
#guard core (pq "Q" "P") [pqEntry] == s!"S019 13:3 {Elab.twoIfacesText "k::x" ⟨0, 12, 3⟩}"

end Silicon.Source.Test.Extern
