-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Package

/-!
These tests check the map parser (front-end spec, section 11.6) and pass 0 (section 6.2).
`run` gives the first `S023` of steps 2 to 5, or `ok`. An error shows its file, line, and column.
A pair of faults shows the order of the checks. The expected positions come from the text of
each map.
-/

namespace Silicon.Source.Test.Package

open Silicon.Source Package

/-! The workspace of the map `m` with a one-file root `r` and a package file for each of `fs`. -/
def oneFiles (m : Map) (r : String) (fs : Array String) : Workspace String :=
  workspace m #[{ file := r }] (fs.map fun f => #[{ file := f }])

def run (text : String) : String :=
  match check text with
  | .ok _ => "ok"
  | .error e => s!"{e.code} {e.pos.file}:{e.pos.line}:{e.pos.col} {e.msg}"

/-! The line of the package `i` of the chain of `n` packages: an alias of the next package. -/
def chainLine (n i : Nat) : String :=
  s!"\n(package {i} \"p{i}\" \"1.0.0\" \"path+x\" {String.ofList (List.replicate 64 'a')} " ++
    s!"\"p{i}/lib.si\" (aliases (n {(i + 1) % n})))"

def chain (n : Nat) : String :=
  "(deps (root (aliases (p 0)))" ++ String.join ((List.range n).map (chainLine n)) ++ ")"

/-! An empty map: "Map syntax" at the end of the file. -/
def map0 : String :=
  ""
#guard run map0 ==
  "S023 0:1:1 expected `(` in the dependency map; write each entry in the form of section 11.6"

/-! A map with a root table and no package. -/
def map1 : String :=
  "(deps (root (aliases)))"
#guard run map1 == "ok"

/-! A map that ends after its root entry (section 11.6). -/
def map2 : String :=
  "(deps (root (aliases))"
#guard run map2 ==
  "S023 0:1:23 expected `(` or `)` in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! An extern entry without port names and without `deps` (slice 5b). -/
def map3 : String :=
  "(deps (root (aliases)) (extern \"k\" x (clock) (reset) (deps)))"
#guard run map3 == "ok"

/-! The extern entries of slice 5b: their syntax, and the checks of step 3 (section 6.2). -/
def ext (s : String) : String := "(deps (root (aliases)) " ++ s ++ ")"
def stx (p : Nat) (e : String) : String :=
  s!"S023 0:1:{p} expected {e} in the dependency map; write each entry in the form of " ++
  "section 11.6"
#guard run (ext ("(extern \"vendor::sram\" sram_1024x32 (clock CLK) (reset) " ++
  "(deps (rdata ()) (q (a b))))")) == "ok"
#guard match check (ext "(extern \"k\" x (clock C) (reset) (deps (q (a b)) (r ())))") with
  | .ok m => m.externs.map (fun x => (x.key, x.name, x.clock.map (·.1), x.reset.map (·.1),
      x.deps.map fun d => (d.output, d.inputs.map (·.1)))) ==
    #[("k", "x", some "C", none, #[("q", #["a", "b"]), ("r", #[])])]
  | .error _ => false
#guard run (ext ("(extern \"k\" x (clock) (reset) (deps)) (package 0 \"a\" \"1.0.0\" \"s\" " ++
  String.ofList (List.replicate 64 'a') ++ " \"a.si\" (aliases))")) == stx 63 "`extern`"
#guard run (ext "(foo)") == stx 25 "`package` or `lean` or `extern`"
#guard run (ext "(extern \"k\" x (clock \"c\") (reset) (deps))") == stx 45 "a name or `)`"
#guard run (ext "(extern \"k\" x (clock) (reset) (deps (q \"a\")))") == stx 63 "`(`"
#guard run (ext "(extern \"k\" x (clock) (reset) (deps (q (\"a\"))))") == stx 64 "a name or `)`"
#guard run (ext "(extern \"k\" x (clock) (deps))") == stx 47 "`reset`"
/-! "Extern name form": the external name, the clock, and the reset are no core keyword. -/
#guard run (ext "(extern \"k\" module (clock) (reset) (deps))") ==
  "S023 0:1:36 the name `module` in the entry of `\"k\"` is not an ASCII identifier, or it is a " ++
  "core keyword; choose an identifier that is not a core keyword"
#guard run (ext "(extern \"k\" x (clock reg) (reset) (deps))") ==
  "S023 0:1:45 the name `reg` in the entry of `\"k\"` is not an ASCII identifier, or it is a " ++
  "core keyword; choose an identifier that is not a core keyword"
/-! A source keyword that is no core keyword is a valid name. -/
#guard run (ext "(extern \"k\" fn (clock wire) (reset if) (deps))") == "ok"
/-! "Clock and reset with one name": at the reset name. -/
#guard run (ext "(extern \"k\" x (clock C) (reset C) (deps))") ==
  "S023 0:1:55 the entry of `\"k\"` gives the clock and the reset the name `C`; give the reset " ++
  "port another name"
/-! The `domain` and `crossing` fields of slice 6b: their syntax and "Extern port name twice". -/
#guard match check (ext ("(extern \"k\" x (domain a (clock A) (reset)) " ++
    "(domain b (clock B) (reset R)) (deps (q ())) (crossing d a b))")) with
  | .ok m => m.externs.map (fun x => (x.clock.isNone, x.reset.isNone,
      x.domains.map (fun d => (d.name, d.clock.map (·.1), d.reset.map (·.1))),
      x.crossings.map fun c => (c.input, c.src, c.dst))) ==
    #[(true, true, #[("a", some "A", none), ("b", some "B", some "R")], #[("d", "a", "b")])]
  | .error _ => false
#guard run (ext "(extern \"k\" x (foo) (reset) (deps))") == stx 39 "`clock` or `domain`"
#guard run (ext "(extern \"k\" x (domain a (clock A) (reset)) (clock B) (reset) (deps))") ==
  stx 68 "`domain` or `deps`"
#guard run (ext "(extern \"k\" x (clock) (reset) (deps) x)") == stx 61 "`(` or `)`"
#guard run (ext "(extern \"k\" x (clock) (reset) (deps) (cross d a b))") == stx 62 "`crossing`"
#guard run (ext ("(extern \"k\" x (domain a (clock A) (reset R)) " ++
  "(domain b (clock B) (reset A)) (deps))")) == s!"S023 0:1:96 {portTwiceText "k" "A"}"
#guard run (ext ("(extern \"k\" x (domain a (clock A) (reset A)) " ++
  "(domain b (clock B) (reset)) (deps))")) == s!"S023 0:1:65 {clockResetText "k" "A"}"
/-! "Second extern entry" and "External name twice": at the key of the later entry. -/
#guard run (ext ("(extern \"k\" x (clock) (reset) (deps)) " ++
  "(extern \"k\" y (clock) (reset) (deps))")) ==
  "S023 0:1:70 the map has two entries for the extern key `\"k\"`; keep one entry for each key"
#guard run (ext ("(extern \"k\" x (clock) (reset) (deps)) " ++
  "(extern \"w\" x (clock) (reset) (deps))")) ==
  "S023 0:1:70 the external name `x` is in the entries of `\"k\"` and `\"w\"`; give each extern " ++
  "its own external name"
/-! The name form of an entry comes before "Second extern entry". -/
#guard (run (ext ("(extern \"k\" x (clock) (reset) (deps)) " ++
  "(extern \"k\" mux (clock) (reset) (deps))"))).startsWith "S023 0:1:74 the name `mux`"

/-! A token after the map expects the end of the file. -/
def map4 : String :=
  "(deps (root (aliases)))\nx"
#guard run map4 ==
  "S023 0:2:1 expected the end of the file in the dependency map; write each entry in the " ++
  "form of section 11.6"

/-! A string without an end on its line: at its `"`. -/
def map5 : String :=
  "(deps (root (aliases)) (package 0 \"abc"
#guard run map5 ==
  "S023 0:1:35 expected a string in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! An LF ends no string. -/
def map6 : String :=
  "(deps (root (aliases)) (package 0 \"a\nb\""
#guard run map6 ==
  "S023 0:1:35 expected a string in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! A string holds no backslash. -/
def map7 : String :=
  "(deps (root (aliases)) (package 0 \"a\\b\" "
#guard run map7 ==
  "S023 0:1:35 expected a string in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! A string without an end expects a string, also where the grammar expects another token. -/
def map8 : String :=
  "(deps \"x"
#guard run map8 ==
  "S023 0:1:7 expected a string in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! An uppercase digit is no digest. -/
def map9 : String :=
  "(deps (root (aliases)) (package 0 \"a\" \"1.0.0\" \"s\" " ++
  "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA \"a.si\" (aliases)))"
#guard run map9 ==
  "S023 0:1:51 expected a digest in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! A digest has 64 digits. -/
def map10 : String :=
  "(deps (root (aliases)) (package 0 \"a\" \"1.0.0\" \"s\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a.si\" (aliases)))"
#guard run map10 ==
  "S023 0:1:51 expected a digest in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! An index has no leading zero. -/
def map11 : String :=
  "(deps (root (aliases)) (package 01 \"a\""
#guard run map11 ==
  "S023 0:1:33 expected an index in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! An index is at most 4294967295. -/
def map12 : String :=
  "(deps (root (aliases)) (package 4294967296 \"a\""
#guard run map12 ==
  "S023 0:1:33 expected an index in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! An alias is a name. -/
def map13 : String :=
  "(deps (root (aliases (1a 0))))"
#guard run map13 ==
  "S023 0:1:23 expected a name in the dependency map; write each entry in the form of section " ++
  "11.6"

/-! An alias table holds aliases. -/
def map14 : String :=
  "(deps (root (aliases (a 0) x)))"
#guard run map14 ==
  "S023 0:1:28 expected `(` or `)` in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! An alias has one index. -/
def map15 : String :=
  "(deps (root (aliases (a 0 1))))"
#guard run map15 ==
  "S023 0:1:27 expected `)` in the dependency map; write each entry in the form of section " ++
  "11.6"

/-! A string is no index. -/
def map16 : String :=
  "(deps (root (aliases (a \"0\"))))"
#guard run map16 ==
  "S023 0:1:25 expected an index in the dependency map; write each entry in the form of " ++
  "section 11.6"

/-! The root entry comes first. -/
def map17 : String :=
  "(deps (rot (aliases)))"
#guard run map17 ==
  "S023 0:1:8 expected `root` in the dependency map; write each entry in the form of section " ++
  "11.6"

/-! Comments and whitespace separate tokens. -/
def map18 : String :=
  "; a comment (deps\n(deps (root ; x\n (aliases)))\t\r\n"
#guard run map18 == "ok"

/-! The keywords are keywords only at their place. -/
def map19 : String :=
  "(deps (root (aliases))\n(package 0 \"deps\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"deps/lib.si\" (aliases " ++
  "(deps 1) (root 1)))\n(package 1 \"root\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"root/lib.si\" " ++
  "(aliases)))"
#guard run map19 == "ok"

/-! "Index order" at the index. -/
def map20 : String :=
  "(deps (root (aliases))\n(package 1 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map20 ==
  "S023 0:2:10 the entry has the index 1, but the next index is 0; number the entries 0, 1, " ++
  "2, and so on, in file order"

/-! "Index order" at the index of the later entry. -/
def map21 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" " ++
  "(aliases))\n(package 0 \"b\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases)))"
#guard run map21 ==
  "S023 0:3:10 the entry has the index 0, but the next index is 1; number the entries 0, 1, " ++
  "2, and so on, in file order"

/-! "Package name" at the name. -/
def map22 : String :=
  "(deps (root (aliases))\n(package 0 \"axi-lite\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi-lite/lib.si\" " ++
  "(aliases)))"
#guard run map22 ==
  "S023 0:2:12 the package name `axi-lite` is not an ASCII identifier of at most 64 bytes, or " ++
  "it is a keyword; rename the package to an identifier that is not a keyword"

/-! A keyword is no package name. -/
def map23 : String :=
  "(deps (root (aliases))\n(package 0 \"module\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"module/lib.si\" " ++
  "(aliases)))"
#guard run map23 ==
  "S023 0:2:12 the package name `module` is not an ASCII identifier of at most 64 bytes, or " ++
  "it is a keyword; rename the package to an identifier that is not a keyword"

/-! A package name has at most 64 bytes. -/
def map24 : String :=
  "(deps (root (aliases))\n(package 0 " ++
  "\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa " ++
  "\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/lib.si\" (aliases)))"
#guard run map24 ==
  "S023 0:2:12 the package name " ++
  "`aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa` is not an ASCII " ++
  "identifier of at most 64 bytes, or it is a keyword; rename the package to an identifier " ++
  "that is not a keyword"

/-! A package name of 64 bytes. -/
def map25 : String :=
  "(deps (root (aliases))\n(package 0 " ++
  "\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa " ++
  "\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/lib.si\" (aliases)))"
#guard run map25 == "ok"

/-! An empty package name. -/
def map26 : String :=
  "(deps (root (aliases))\n(package 0 \"\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/lib.si\" (aliases)))"
#guard run map26 ==
  "S023 0:2:12 the package name `` is not an ASCII identifier of at most 64 bytes, or it is a " ++
  "keyword; rename the package to an identifier that is not a keyword"

/-! "Version form": `1.0`. -/
def map27 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map27 ==
  "S023 0:2:16 the version `1.0` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, " ++
  "each part below 2^64; give the package a version such as `1.0.0`"

/-! "Version form": `01.0.0`. -/
def map28 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"01.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map28 ==
  "S023 0:2:16 the version `01.0.0` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, " ++
  "each part below 2^64; give the package a version such as `1.0.0`"

/-! "Version form": `1.0.0_x`. -/
def map29 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0_x\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map29 ==
  "S023 0:2:16 the version `1.0.0_x` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, " ++
  "each part below 2^64; give the package a version such as `1.0.0`"

/-! "Version form": `18446744073709551616.0.0`. -/
def map30 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"18446744073709551616.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map30 ==
  "S023 0:2:16 the version `18446744073709551616.0.0` of `a` is not MAJOR.MINOR.PATCH with an " ++
  "optional suffix, each part below 2^64; give the package a version such as `1.0.0`"

/-! "Version form": `1.0.0.0`. -/
def map31 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map31 ==
  "S023 0:2:16 the version `1.0.0.0` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, " ++
  "each part below 2^64; give the package a version such as `1.0.0`"

/-! "Version form": `v1.0.0`. -/
def map32 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"v1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map32 ==
  "S023 0:2:16 the version `v1.0.0` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, " ++
  "each part below 2^64; give the package a version such as `1.0.0`"

/-! "Version form": ``. -/
def map33 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map33 ==
  "S023 0:2:16 the version `` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each " ++
  "part below 2^64; give the package a version such as `1.0.0`"

/-! A version `0.0.0`. -/
def map34 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"0.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map34 == "ok"

/-! A version `1.0.0-rc.1`. -/
def map35 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0-rc.1\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map35 == "ok"

/-! A version `1.0.0+build-7`. -/
def map36 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0+build-7\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map36 == "ok"

/-! A version `18446744073709551615.0.0`. -/
def map37 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"18446744073709551615.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map37 == "ok"

/-! A version `1.2.3-`. -/
def map38 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.2.3-\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map38 == "ok"

/-! "Path out of the root": `/abs/lib.si`. -/
def map39 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/abs/lib.si\" " ++
  "(aliases)))"
#guard run map39 ==
  "S023 0:2:98 the path `/abs/lib.si` is absolute or leaves the directory of the map; give a " ++
  "relative path under that directory, without `..`"

/-! "Path out of the root": `a/../lib.si`. -/
def map40 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/../lib.si\" " ++
  "(aliases)))"
#guard run map40 ==
  "S023 0:2:98 the path `a/../lib.si` is absolute or leaves the directory of the map; give a " ++
  "relative path under that directory, without `..`"

/-! "Path out of the root": `..`. -/
def map41 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"..\" (aliases)))"
#guard run map41 ==
  "S023 0:2:98 the path `..` is absolute or leaves the directory of the map; give a relative " ++
  "path under that directory, without `..`"

/-! A path `a/./lib.si`. -/
def map42 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/./lib.si\" (aliases)))"
#guard run map42 == "ok"

/-! A path `..a/lib.si`. -/
def map43 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"..a/lib.si\" (aliases)))"
#guard run map43 == "ok"

/-! A path `a..b/c`. -/
def map44 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a..b/c\" (aliases)))"
#guard run map44 == "ok"

/-! "Path without a file": the empty path. -/
def noFile0 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"\" (aliases)))"
#guard run noFile0 ==
  "S023 0:2:98 the path `` names no file; give the relative path of the package file, " ++
  "such as `fifo/lib.si`"

/-! "Path without a file": `a//`. A path `a/` names a package directory (F83). -/
def noFile1 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a//\" (aliases)))"
#guard run noFile1 ==
  "S023 0:2:98 the path `a//` names no file; give the relative path of the package file, " ++
  "such as `fifo/lib.si`"

/-! A map with the package path `f`. -/
def pathMap (f : String) : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  s!"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"{f}\" (aliases)))"

/-! The forms of a directory path (section 11.6, F83). -/
#guard run (pathMap "a/") == "ok" && run (pathMap "a/b/") == "ok" && run (pathMap "a.si/") == "ok"
#guard ["./", "a/./", "a//", "a/b//"].all fun f => run (pathMap f) == s!"S023 0:2:98 {noFileText f}"
#guard run (pathMap "../a/") == s!"S023 0:2:98 {rootPathText "../a/"}"
#guard run (pathMap "/a/") == s!"S023 0:2:98 {rootPathText "/a/"}"

/-! "Path without a file": `.`. -/
def noFile2 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \".\" (aliases)))"
#guard run noFile2 ==
  "S023 0:2:98 the path `.` names no file; give the relative path of the package file, " ++
  "such as `fifo/lib.si`"

/-! "Path without a file": `a/.`. -/
def noFile3 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/.\" (aliases)))"
#guard run noFile3 ==
  "S023 0:2:98 the path `a/.` names no file; give the relative path of the package file, " ++
  "such as `fifo/lib.si`"

/-! "Path out of the root" before "Path without a file". -/
def noFile4 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/\" (aliases)))"
#guard run noFile4 ==
  "S023 0:2:98 the path `/` is absolute or leaves the directory of the map; give a relative " ++
  "path under that directory, without `..`"

/-! "Second package entry" at the index of the later entry. -/
def map45 : String :=
  "(deps (root (aliases))\n(package 0 \"axi\" \"1.0.0\" \"registry+main\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi/lib.si\" " ++
  "(aliases))\n(package 1 \"axi\" \"1.0.0\" \"registry+main\" " ++
  "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb \"b.si\" (aliases)))"
#guard run map45 ==
  "S023 0:3:10 the entries 0 and 1 both give the package `axi@1.0.0` from `registry+main`; " ++
  "keep one entry, and point each alias at its index"

/-! One name with two sources or two versions. -/
def map46 : String :=
  "(deps (root (aliases))\n(package 0 \"axi\" \"1.0.0\" \"registry+main\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi/lib.si\" " ++
  "(aliases))\n(package 1 \"axi\" \"1.0.0\" \"path+axi\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi/lib.si\" " ++
  "(aliases))\n(package 2 \"axi\" \"1.0.1\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi/lib.si\" (aliases)))"
#guard run map46 == "ok"

/-! An entry checks "Index order" before "Package name". -/
def map47 : String :=
  "(deps (root (aliases))\n(package 1 \"a-b\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a-b/lib.si\" (aliases)))"
#guard run map47 ==
  "S023 0:2:10 the entry has the index 1, but the next index is 0; number the entries 0, 1, " ++
  "2, and so on, in file order"

/-! "Package name" before "Version form" and "Path out of the root". -/
def map48 : String :=
  "(deps (root (aliases))\n(package 0 \"a-b\" \"x\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/p\" (aliases)))"
#guard run map48 ==
  "S023 0:2:12 the package name `a-b` is not an ASCII identifier of at most 64 bytes, or it " ++
  "is a keyword; rename the package to an identifier that is not a keyword"

/-! "Version form" before "Path out of the root". -/
def map49 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"x\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/p\" (aliases)))"
#guard run map49 ==
  "S023 0:2:16 the version `x` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each " ++
  "part below 2^64; give the package a version such as `1.0.0`"

/-! "Path out of the root" before "Second package entry". -/
def map50 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" " ++
  "(aliases))\n(package 1 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"/p\" (aliases)))"
#guard run map50 ==
  "S023 0:3:98 the path `/p` is absolute or leaves the directory of the map; give a relative " ++
  "path under that directory, without `..`"

/-! The entries come in file order. -/
def map51 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"x\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" " ++
  "(aliases))\n(package 0 \"b\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases)))"
#guard run map51 ==
  "S023 0:2:16 the version `x` of `a` is not MAJOR.MINOR.PATCH with an optional suffix, each " ++
  "part below 2^64; give the package a version such as `1.0.0`"

/-! The entries come before the alias tables. -/
def map52 : String :=
  "(deps (root (aliases (a 0) (a 0)))\n(package 0 \"a-b\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a-b/lib.si\" (aliases)))"
#guard run map52 ==
  "S023 0:2:12 the package name `a-b` is not an ASCII identifier of at most 64 bytes, or it " ++
  "is a keyword; rename the package to an identifier that is not a keyword"

/-! "Second alias" at the later alias of the root table. -/
def map53 : String :=
  "(deps (root (aliases (a 0) (a 0)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map53 ==
  "S023 0:1:29 the package `root` has the alias `a` twice; give each dependency its own alias"

/-! "Second alias" of a package table. -/
def map54 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (x " ++
  "1) (y 1) (x 1)))\n(package 1 \"b\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases)))"
#guard run map54 ==
  "S023 0:2:131 the package `a` has the alias `x` twice; give each dependency its own alias"

/-! "Unknown index" at the index of the alias. -/
def map55 : String :=
  "(deps (root (aliases (a 5)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map55 ==
  "S023 0:1:25 the alias `a` of `root` names the index 5, but the map has no such entry; give " ++
  "the alias the index of a package entry"

/-! An alias checks "Second alias" before "Unknown index". -/
def map56 : String :=
  "(deps (root (aliases (a 0) (a 7)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map56 ==
  "S023 0:1:29 the package `root` has the alias `a` twice; give each dependency its own alias"

/-! The aliases come in file order. -/
def map57 : String :=
  "(deps (root (aliases (a 7) (a 0)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases)))"
#guard run map57 ==
  "S023 0:1:25 the alias `a` of `root` names the index 7, but the map has no such entry; give " ++
  "the alias the index of a package entry"

/-! An alias error of a package table. -/
def map58 : String :=
  "(deps (root (aliases (b 0)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (c " ++
  "9))))"
#guard run map58 ==
  "S023 0:2:121 the alias `c` of `a` names the index 9, but the map has no such entry; give " ++
  "the alias the index of a package entry"

/-! The alias tables come before the cycle check. -/
def map59 : String :=
  "(deps (root (aliases (b 3)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (a " ++
  "0))))"
#guard run map59 ==
  "S023 0:1:25 the alias `b` of `root` names the index 3, but the map has no such entry; give " ++
  "the alias the index of a package entry"

/-! A package that names itself. -/
def map60 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (me " ++
  "0))))"
#guard run map60 ==
  "S023 0:2:119 the package `a` depends on itself through `a`; remove one dependency of the " ++
  "cycle"

/-! "Dependency cycle" at the alias of the back edge. -/
def map61 : String :=
  "(deps (root (aliases (a 0)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (b " ++
  "1)))\n(package 1 \"b\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases (a " ++
  "0))))"
#guard run map61 ==
  "S023 0:3:119 the package `a` depends on itself through `b`; remove one dependency of the " ++
  "cycle"

/-! The walk starts at each package that it did not visit yet. -/
def map62 : String :=
  "(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (b " ++
  "1)))\n(package 1 \"b\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases (a " ++
  "0))))"
#guard run map62 ==
  "S023 0:3:119 the package `a` depends on itself through `b`; remove one dependency of the " ++
  "cycle"

/-! The walk starts at the root table: its cycle comes first. -/
def map63 : String :=
  "(deps (root (aliases (c 2)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (b " ++
  "1)))\n(package 1 \"b\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases (a " ++
  "0)))\n(package 2 \"c\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"c/lib.si\" (aliases (z " ++
  "2))))"
#guard run map63 ==
  "S023 0:4:119 the package `c` depends on itself through `c`; remove one dependency of the " ++
  "cycle"

/-! A diamond has no cycle. -/
def map64 : String :=
  "(deps (root (aliases (d 0) (g 1)))\n(package 0 \"dma\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"dma/lib.si\" (aliases " ++
  "(axi 2)))\n(package 1 \"gpu\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"gpu/lib.si\" (aliases " ++
  "(axi 2)))\n(package 2 \"axi\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"axi/lib.si\" (aliases)))"
#guard run map64 == "ok"

/-! The walk follows the aliases in file order. -/
def map65 : String :=
  "(deps (root (aliases (a 0)))\n(package 0 \"a\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"a/lib.si\" (aliases (b " ++
  "1) (c 2)))\n(package 1 \"b\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"b/lib.si\" (aliases (c " ++
  "2)))\n(package 2 \"c\" \"1.0.0\" \"path+x\" " ++
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa \"c/lib.si\" (aliases (b " ++
  "1))))"
#guard run map65 ==
  "S023 0:4:119 the package `b` depends on itself through `c`; remove one dependency of the " ++
  "cycle"

/-! A long chain back to its start. -/
def map66 : String :=
  chain 200
#guard run map66 ==
  "S023 0:201:127 the package `p0` depends on itself through `p199`; remove one dependency of " ++
  "the cycle"

/-! A map of two packages with the digests `d0` and `d1`. -/
def digestMap (d0 d1 : String) : String :=
  s!"(deps (root (aliases (a 0)))\n(package 0 \"a\" \"1.0.0\" \"s\" {d0} \"a.si\" " ++
    s!"(aliases (x 1)))\n(package 1 \"b\" \"1.0.0\" \"s\" {d1} \"b.si\" (aliases)))"

/-! The SHA-256 of the bytes `abc`. -/
def abc : String := "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

def zeros (c : Char) : String := String.ofList (List.replicate 64 c)

/-! Step 7 on two files with the bytes `abc`. -/
def digestRun (d0 d1 : String) : String :=
  match check (digestMap d0 d1) >>= fun m => checkDigests m #["abc".toUTF8, "abc".toUTF8] #[] with
  | .ok _ => "ok"
  | .error e => s!"{e.code} {e.pos.file}:{e.pos.line}:{e.pos.col} {e.msg}"

#guard digestRun abc abc == "ok"
/-! "Digest of a file" at the digest of the entry. -/
#guard digestRun abc (zeros '0') ==
  s!"S023 0:3:28 the bytes of `b.si` have the digest {abc}, but the map gives {zeros '0'}; " ++
    "lock the packages again, or restore the file"
/-! The digests come in index order. -/
#guard digestRun (zeros '1') (zeros '0') ==
  s!"S023 0:2:28 the bytes of `a.si` have the digest {abc}, but the map gives {zeros '1'}; " ++
    "lock the packages again, or restore the file"

/-! The SHA-256 of the listing of one member `a.si` with the bytes `abc` (section 11.6). -/
def abcListing : String := "18d00d6d27ae969731b30ee778e23245cbe66f398ca1e3cc5d675285cb31ac3c"

#guard (listing #[("a.si", "abc".toUTF8)]).toList == (s!"{abc}  a.si\n").toUTF8.toList
#guard Sha256.hex (Sha256.hash (listing #[("a.si", "abc".toUTF8)])) == abcListing
#guard (listing #[]).size == 0

/-! A map of a package directory `a/` and a package file `b.si` with the digests `d0` and `d1`. -/
def dirMap (d0 d1 : String) : String :=
  s!"(deps (root (aliases (a 0)))\n(package 0 \"a\" \"1.0.0\" \"s\" {d0} \"a/\" " ++
    s!"(aliases (x 1)))\n(package 1 \"b\" \"1.0.0\" \"s\" {d1} \"b.si\" (aliases)))"

/-! Step 7 on `dirMap` with the listing of `a.si` and the bytes `abc`. -/
def dirDigestRun (d0 d1 : String) : String :=
  let bytes := #[listing #[("a.si", "abc".toUTF8)], "abc".toUTF8]
  match check (dirMap d0 d1) >>= fun m => checkDigests m bytes #[] with
  | .ok _ => "ok"
  | .error e => s!"{e.code} {e.pos.file}:{e.pos.line}:{e.pos.col} {e.msg}"

#guard dirDigestRun abcListing abc == "ok"
/-! "Digest of a directory" at the digest of the entry, with the path of the entry. -/
#guard dirDigestRun (zeros '0') abc ==
  s!"S023 0:2:28 the files of `a/` have the digest {abcListing}, but the map gives " ++
    s!"{zeros '0'}; lock the packages again, or restore the files"
#guard dirDigestRun abcListing (zeros '0') ==
  s!"S023 0:3:28 the bytes of `b.si` have the digest {abc}, but the map gives {zeros '0'}; " ++
    "lock the packages again, or restore the file"

/-! The names of members: rules 1, 2, and 3 of the discovery (section 11.6, F83). -/
#guard ["alu.si", "csr_file.si", "a1.si", "alu.SI", "Alu.si", "lib.si", "x-y.si"].all isMember
#guard !(["._csr.si", ".#alu.si", "_draft.si", "README.md", "si", "a.sx"].any isMember)
#guard ["alu.si", "csr_file.si", "a1.si", "a_.si", String.ofList (List.replicate 64 'a') ++ ".si"]
  |>.all memberForm
#guard !(["alu.SI", "Alu.si", "csr-file.si", "lib.si", "std.si", "fn.si", "module.si", "1a.si",
  "_a.si", ".si", "a.b.si", "a\uFFFD.si", String.ofList (List.replicate 65 'a') ++ ".si"]
  |>.any memberForm)

/-!
The file table of a workspace with a root directory and a package directory (F83). The path of a
member is the path of its entry and its name. A struct, an enum, or a function of a member gets
its stem.
-/
#guard match check (dirMap abc abc) with
  | .ok m =>
    let w := workspace m #[⟨some "top.si", "r"⟩] #[#[⟨some "csr.si", "f0"⟩], #[{ file := "f1" }]]
    w.table == #[⟨0, some "top.si", some "top"⟩, ⟨1, some "a/csr.si", some "csr"⟩,
      ⟨2, some "b.si", none⟩] &&
      itemName w.table 0 "S" == stemmed "top" "S" &&
      itemName w.table 1 "S" == mark 1 (stemmed "csr" "S") &&
      itemName w.table 2 "S" == mark 2 "S" && w.path? 0 == some "top.si"
  | .error _ => false

/-!
The `lean` entries of slice 6a and their checks in step 3, in the order of section 6.2.
-/
def pkgLine (i : Nat) (n : String) : String :=
  s!"(package {i} \"{n}\" \"1.0.0\" \"s\" {String.ofList (List.replicate 64 'a')} \"{n}.si\" " ++
    "(aliases))"
def modLine (u f : String) : String :=
  s!"(module \"{u}\" \"{f}\" {String.ofList (List.replicate 64 'a')})"
def lean2 (rest : String) : String :=
  "(deps (root (aliases))\n" ++ pkgLine 0 "a" ++ "\n" ++ pkgLine 1 "b" ++ "\n" ++ rest ++ ")"
def errAt (l c : Nat) (m : String) : String := s!"S023 0:{l}:{c} {m}"

#guard run (lean2 ("(lean 0 Demo " ++ modLine "Demo" "d/Demo.lean" ++ " " ++
  modLine "Demo.A.B" "d/Demo/A/B.lean" ++ ")\n(lean 1 Other)")) == "ok"
#guard match check (lean2 ("(lean 1 Demo " ++ modLine "Demo.A" "d/A.lean" ++ ")")) with
  | .ok m => m.leanModules.map (·.path) == #["d/A.lean"] &&
      (oneFiles m "r" #["f0", "f1"]).namespaces.toList == [(1, "Demo")]
  | .error _ => false
/-! A `lean` entry after an extern entry, and a package entry after a `lean` entry. -/
#guard run (ext "(extern \"k\" x (clock) (reset) (deps)) (lean 0 D)") == stx 63 "`extern`"
#guard run (ext "(lean 0 D) (package)") == stx 36 "`lean` or `extern`"
#guard run (ext "(lean 0 1D)") == stx 32 "a name"
#guard run (ext "(lean 0 D (mod))") == stx 35 "`module`"
/-! "Lean index" at the index, before "Lean namespace". -/
#guard run (lean2 "(lean 2 Lean)") == errAt 4 7 (leanIndexText 2)
/-! "Lean namespace" for each name that the compiler uses. -/
#guard reservedNamespaces.all fun n =>
  run (lean2 s!"(lean 0 {n})") == errAt 4 9 (leanNamespaceText n)
/-! "Lean module form", then the path checks of a package file. -/
#guard run (lean2 ("(lean 0 Demo " ++ modLine "Other.A" "d/A.lean" ++ ")")) ==
  errAt 4 22 (leanModuleFormText "Other.A" "Demo")
#guard run (lean2 ("(lean 0 Demo " ++ modLine "Demo..A" "d/A.lean" ++ ")")) ==
  errAt 4 22 (leanModuleFormText "Demo..A" "Demo")
#guard run (lean2 ("(lean 0 Demo " ++ modLine "Demo.A" "../A.lean" ++ ")")) ==
  errAt 4 31 (rootPathText "../A.lean")
#guard run (lean2 ("(lean 0 Demo " ++ modLine "Demo.A" "d/" ++ ")")) ==
  errAt 4 31 (noFileText "d/")
/-! The form of each module comes before "Second Lean entry". -/
#guard run (lean2 ("(lean 0 Demo)\n(lean 0 Demo " ++ modLine "X" "d/A.lean" ++ ")")) ==
  errAt 5 22 (leanModuleFormText "X" "Demo")
/-! "Second Lean entry" at the index, before "Lean namespace twice". -/
#guard run (lean2 "(lean 0 Demo)\n(lean 0 Demo)") == errAt 5 7 (secondLeanText 0)
#guard run (lean2 "(lean 0 Demo)\n(lean 1 Demo)") == errAt 5 9 (leanNamespaceTwiceText "Demo")
/-! "Lean module twice", in one entry and in two entries. -/
#guard run (lean2 ("(lean 0 Demo " ++ modLine "Demo.A" "a.lean" ++ " " ++
  modLine "Demo.A" "b.lean" ++ ")")) == errAt 4 114 (leanModuleTwiceText "Demo.A")
#guard run (lean2 ("(lean 0 Demo)\n(lean 1 Demo " ++ modLine "Demo.A" "a.lean" ++ ")")) ==
  errAt 5 9 (leanNamespaceTwiceText "Demo")
/-! The `lean` entries come before the extern entries in step 3. -/
#guard run (lean2 ("(lean 0 Lean)\n(extern \"k\" x (clock) (reset) (deps))\n" ++
    "(extern \"k\" y (clock) (reset) (deps))")) ==
  errAt 4 9 (leanNamespaceText "Lean")
/-! The digests of the Lean modules come after those of the package files, in file order. -/
def leanDigestRun (d0 d1 : String) (pkg : String := abc) : String :=
  let text := s!"(deps (root (aliases))\n(package 0 \"a\" \"1.0.0\" \"s\" {pkg} \"a.si\" " ++
    s!"(aliases))\n(lean 0 D (module \"D.A\" \"A.lean\" {d0}) (module \"D.B\" \"B.lean\" {d1})))"
  match check text >>= fun m => checkDigests m #["abc".toUTF8] #["abc".toUTF8, "abc".toUTF8] with
  | .ok _ => "ok"
  | .error e => s!"{e.code} {e.pos.file}:{e.pos.line}:{e.pos.col} {e.msg}"
#guard leanDigestRun abc abc == "ok"
#guard leanDigestRun (zeros '1') (zeros '0') == errAt 3 34 (digestText "A.lean" abc (zeros '1'))
#guard leanDigestRun abc (zeros '0') == errAt 3 123 (digestText "B.lean" abc (zeros '0'))
#guard leanDigestRun (zeros '1') abc (zeros '2') == errAt 2 28 (digestText "a.si" abc (zeros '2'))

/-!
The workspace of a checked map: the files in index order, the paths of the dependency files, and
the alias tables.
-/
#guard match check (digestMap abc abc) with
  | .ok m =>
    let w := oneFiles m "r" #["f0", "f1"]
    w.files == ["r", "f0", "f1"] && w.path? 0 == none && w.path? 1 == some "a.si" &&
      w.path? 2 == some "b.si" && w.path? 3 == none &&
      w.packages.map (·.id.name) == #["a", "b"] && w.aliases.get? "a" == some 0 &&
      (w.packages[0]?.bind (·.aliases.get? "x")) == some 1 &&
      (w.packages[1]?.map (·.aliases.isEmpty)) == some true
  | .error _ => false

/-! A single file is the workspace of its root: no package and no alias. -/
#guard let w : Workspace String := "r"
  w.files == ["r"] && w.packages.isEmpty && w.aliases.isEmpty

/-!
The mark of an item of a package in a type name, and the message form of a dependency type
(section 5.6). The root has no mark. A message takes the lowest level at which the prefixes of
the packages that it names differ. The levels add the name, `@` and the version, and the
source. A cut mark prints nothing.
-/
def pkgAt (name version source : String) : Pkg String :=
  ⟨⟨name, version, source, "0"⟩, name ++ ".si", {}, #[{ file := "" }]⟩

def two (a b : Pkg String) : Workspace String := { root := #[{ file := "" }], packages := #[a, b] }

#guard mark 0 "S" == "S"
#guard mark 2 "S" == "\x012\x02S"
#guard unmark (mark 2 "S") == (2, "S")
#guard unmark "S" == (0, "S")
#guard Token.ofPackage 0 == .root && Token.ofPackage 3 == .package 3
#guard (two (pkgAt "a" "1" "s") (pkgAt "b" "1" "s")).expand 0
    ("`" ++ mark 1 "S" ++ "` and `" ++ mark 2 "T" ++ "`") == "`a::S` and `b::T`"
#guard (two (pkgAt "a" "1" "s") (pkgAt "a" "2" "s")).expand 0
    ("`" ++ mark 1 "S" ++ "` and `" ++ mark 2 "S" ++ "`") == "`a@1::S` and `a@2::S`"
#guard (two (pkgAt "a" "1" "s") (pkgAt "a" "1" "t")).expand 0
    ("`" ++ mark 1 "S" ++ "` and `" ++ mark 2 "S" ++ "`") == "`a@1(s)::S` and `a@1(t)::S`"
#guard (two (pkgAt "a" "1" "s") (pkgAt "a" "2" "s")).expand 0 ("`" ++ mark 1 "S" ++ "`") ==
  "`a::S`"
#guard (two (pkgAt "a" "1" "s") (pkgAt "b" "1" "s")).expand 0 "no mark" == "no mark"
#guard (two (pkgAt "a" "1" "s") (pkgAt "b" "1" "s")).expand 0 ("x \x0112") == "x "

/-!
The message form of an item of a member (section 5.6, F83). The stem of a member is a mark of one
length with `s::`, and a serialization prints it as `s::`. In the member `alu` of the root, an
item of `alu` prints bare and an item of `csr` prints `csr::x`. Outside a member of the root,
each item of a member of the root prints its stem. An item of a package prints its member only
when two items of the package print one text. A stem of the root and a package of one name
separate at level 2. An item of the own member with a prelude type name keeps its stem, and an
item of a package keeps its prefix.
-/
def ids2 : Array Id := #[⟨"a", "1", "s", "0"⟩, ⟨"b", "1", "s", "0"⟩]
#guard (stemmed "csr" "S").length == "csr::S".length
#guard unmark (mark 2 (stemmed "csr" "S")) == (2, "csr::S")
#guard unmark (stemmed "c" "S") == (0, "c::S")
#guard expandIn ids2 (some "alu") ("`" ++ stemmed "alu" "Op" ++ "`") == "`Op`"
#guard expandIn ids2 (some "alu") ("`" ++ stemmed "csr" "Operand" ++ "`") == "`csr::Operand`"
#guard expandIn ids2 none ("`" ++ stemmed "alu" "Op" ++ "[8]`") == "`alu::Op[8]`"
#guard expandIn ids2 (some "alu") ("`" ++ mark 1 (stemmed "csr" "Op") ++ "`") == "`a::Op`"
#guard expandIn ids2 none (mark 1 (stemmed "csr" "Op") ++ " and " ++ mark 1 (stemmed "alu" "Op")) ==
  "a::csr::Op and a::alu::Op"
#guard expandIn ids2 none (mark 1 (stemmed "csr" "Op") ++ " and " ++ mark 1 (stemmed "csr" "Op")) ==
  "a::Op and a::Op"
#guard expandIn ids2 none (stemmed "a" "T" ++ " and " ++ mark 1 "T") == "a::T and a@1::T"
#guard expandIn ids2 (some "a") (stemmed "a" "T" ++ " and " ++ mark 1 "T") == "T and a::T"
#guard expandIn ids2 none ("x " ++ mark 2 (stemmed "q" "R") ++ "[" ++ stemmed "q" "S" ++ "]") ==
  "x b::R[q::S]"
#guard expandIn ids2 (some "a") ("`" ++ stemmed "a" "PortKey" ++ "`") == "`a::PortKey`"
#guard expandIn ids2 (some "a") ("a Bool, not " ++ stemmed "a" "Bool") == "a Bool, not a::Bool"
#guard expandIn ids2 (some "a") (mark 1 (stemmed "csr" "PortKey")) == "a::PortKey"
#guard (two (pkgAt "a" "1" "s") (pkgAt "b" "1" "s")).expand 0 (stemmed "c" "S") == "c::S"

/-!
The bound of a message can cut a mark of a stem inside the stem (section 5.6). The message drops
the part of the stem before the cut and keeps the text after the cut. The sweep cuts a mark of a
stem of 1 to 8 letters at each byte before its U+0004. It cuts in the root and in a dependency. A
cut right after the mark of a package leaves an empty name with its prefix.
-/
def cutAt (t : String) (j : Nat) : String := "x " ++ String.ofList (t.toList.take j) ++ "... tail"
#guard expandIn ids2 none ("x \x03cs") == "x "
#guard (List.range 8).all fun n =>
  let stem := String.ofList (List.replicate (n + 1) 's')
  let full := stemmed stem "T"
  ((List.range (n + 2)).all fun j => [none, some stem].all fun own =>
    expandIn ids2 own (cutAt full (j + 1)) == "x ... tail") &&
  ((List.range (n + 5)).all fun j =>
    expandIn ids2 none (cutAt (mark 1 full) (j + 1)) ==
      if j == 2 then "x a::... tail" else "x ... tail")

end Silicon.Source.Test.Package
