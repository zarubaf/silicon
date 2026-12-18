-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Cli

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
  { root := src, externs := es.foldl (fun t x => t.insert x.key x) {} }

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

end Silicon.Source.Test.Extern
