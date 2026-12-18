-- SPDX-License-Identifier: Apache-2.0
import Silicon.Source.Names

/-!
These tests check the names of section 7 of the front-end spec. The round trip
`decode (encode p) = some p` holds on each name of a generated set. The set has user names equal
to each core keyword, names close to the made fields, and each made field form. Each encoded
name matches the core name pattern and is not a core keyword.
-/

namespace Silicon.Source.Test.Names

open Silicon.Source Silicon.Source.Names

/-! User names: each core keyword, backend kinds, and names close to the made fields. -/
def users : List String :=
  Core.keywords ++ ["clk", "rst", "silicon_reg_r", "x", "_", "_0k", "k0", "n5", "c3", "v2",
    "b1", "h0", "t4", "e2", "ret", "rdata", "A_b9", "Counter"]

/-! Each made field form, with the boundary values of each number. -/
def made : List Field :=
  [.int 0, .int 5, .int (-5), .int 18446744073709551616, .int (-1), .call 0, .call 3,
   .version 1, .version 12, .bool true, .bool false, .digest "3f2a9c0b1d4e5f60", .digest "0",
   .temp 0, .temp 4, .elem 0, .elem 2, .elem 18446744073709551616,
   .family 0, .family 3, .family 4294967295, .release 1 8 0, .release 0 0 0,
   .release 18446744073709551615 10 2] ++ roles.map .role

def fields : List Field := made ++ (users.map .user)

/-! Names of one, two, and three fields. -/
def names : List Name :=
  users.map (⟨·, []⟩) ++ users.flatMap (fun u => fields.map (⟨u, [·]⟩)) ++
    ["x", "add", "i"].flatMap fun u => fields.flatMap fun f => made.map (⟨u, [f, ·]⟩)

def roundTrip (p : Name) : Bool := decode (encode p) == some p

def legal (p : Name) : Bool := Core.validName (encode p)

#guard names.length > 1000
#guard names.all Name.valid
#guard names.all roundTrip
#guard names.all legal

/-! A user name alone that equals a core keyword gets `0k`. No other name gets it. -/
#guard encode ⟨"add", []⟩ == "add$0k"
#guard encode ⟨"add", [.version 1]⟩ == "add$1v"
#guard encode ⟨"addx", []⟩ == "addx"
#guard encode ⟨"i", [.int 2, .user "r"]⟩ == "i$2$r"
#guard encode ⟨"f", [.call 0, .user "t"]⟩ == "f$0c$t"
#guard encode ⟨"d", [.role .clk]⟩ == "d$0clk"
#guard encode ⟨"i", [.int (-5)]⟩ == "i$5n"
#guard encode ⟨"Fifo", [.int 16, .bool true]⟩ == "Fifo$16$1b"

/-! The leaf names of section 7.3. An element `<k>e` differs from the loop value `k`. -/
#guard encode ⟨"r", [.elem 2]⟩ == "r$2e"
#guard encode ⟨"q", [.version 1, .user "xs", .elem 0]⟩ == "q$1v$xs$0e"
#guard encode ⟨"f", [.call 0, .role .ret, .elem 0]⟩ == "f$0c$0ret$0e"
#guard decode "r$2e" == some ⟨"r", [.elem 2]⟩
#guard decode "p$0e$x" == some ⟨"p", [.elem 0, .user "x"]⟩
#guard decode "p$0$x" == some ⟨"p", [.int 0, .user "x"]⟩
#guard decode "x$02e" == none
#guard decode "x$2e2" == none
#guard decode "x$2ee" == none

/-! The family entry `req[3]` of section 7.2 has the field `3f`. It differs from `3e` and `3`. -/
#guard encode ⟨"req", [.family 3]⟩ == "req$3f"
#guard encode ⟨"u", [.user "req", .family 3, .user "a"]⟩ == "u$req$3f$a"
#guard decode "req$3f" == some ⟨"req", [.family 3]⟩
#guard decode "req$0f$a" == some ⟨"req", [.family 0, .user "a"]⟩
#guard decode "req$03f" == none
#guard decode "req$3ff" == none
#guard decode "req$3fa" == none

/-! `decode` accepts only the texts that `encode` makes. -/
#guard decode "add" == none
#guard decode "x$0k" == none
#guard decode "add$0k$1v" == none
#guard decode "x$05" == none
#guard decode "x$0n" == none
#guard decode "x$2b" == none
#guard decode "x$0h" == none
#guard decode "x$0hA" == none
#guard decode "x$$y" == none
#guard decode "x$" == none
#guard decode "5$x" == none
#guard decode "" == none
#guard decode "x$0clkx" == none
#guard decode "x$0ret" == some ⟨"x", [.role .ret]⟩

/-! A path shares its frame. Its name lists the fields from the outside in. -/
#guard ((Path.child none "i").push (.int 2) |> some |> (Path.child · "r")).name ==
  ⟨"i", [.int 2, .user "r"]⟩

/-! The readable module name, and the digest form for other arguments. -/
def id (m : String) (args : List Value) : InstantiationId := ⟨.root, m, args⟩

#guard encode (moduleName sha16 (id "Counter" [.int 8])) == "Counter$8"
#guard encode (moduleName sha16 (id "Fifo" [.int 16, .bool true])) == "Fifo$16$1b"
#guard encode (moduleName sha16 (id "M" [.int (-5)])) == "M$5n"
#guard encode (moduleName sha16 (id "Top" [])) == "Top"
#guard encode (moduleName sha16 (id "add" [])) == "add$0k"
#guard encode (moduleName sha16 (id "M" [.str "a"])) ==
  "M$0h" ++ sha16 "(instantiation root M ((string \"a\")))"
#guard encode (moduleName sha16 (id "M" [.type .bool])) ==
  "M$0h" ++ sha16 "(instantiation root M ((type bool)))"

/-! The 64-byte limit: a name of 64 bytes stays readable, and one of 65 bytes takes the digest. -/
def long (n : Nat) : String := String.ofList (List.replicate n 'a')

#guard encode (moduleName sha16 (id (long 62) [.int 5])) == long 62 ++ "$5"
#guard encode (moduleName sha16 (id (long 63) [.int 5])) ==
  long 63 ++ "$0h" ++ sha16 s!"(instantiation root {long 63} ((int 5)))"
#guard encode (moduleName sha16 (id (long 64) [])) == long 64
#guard (encode (moduleName sha16 (id (long 65) []))).startsWith (long 65 ++ "$0h")
#guard encode (moduleName sha16 (id "M" [.int (10 ^ 61)])) == "M$1" ++ String.ofList
  (List.replicate 61 '0')
#guard (encode (moduleName sha16 (id "M" [.int (10 ^ 62)]))).startsWith "M$0h"
#guard (encode (moduleName sha16 (id "M" [.int (2 ^ 300)]))).startsWith "M$0h"

/-!
A finite integer gives the token of its integer value, so `C(1)` and `C(UInt[8](1))` share one
name. A negative `SInt` value gets `n`. A magnitude of `2^256` or more has no token.
-/
#guard encode (moduleName sha16 (id "C" [.uint 8 1])) == "C$1"
#guard moduleName sha16 (id "C" [.uint 8 1]) == moduleName sha16 (id "C" [.int 1])
#guard encode (moduleName sha16 (id "C" [.sint 8 (-5)])) == "C$5n"
#guard encode (moduleName sha16 (id "C" [.sint 8 0, .uint 1 1, .bool true])) == "C$0$1$1b"
#guard encode (moduleName sha16 (id "C" [.uint 300 (10 ^ 61)])) == "C$1" ++ String.ofList
  (List.replicate 61 '0')
#guard (encode (moduleName sha16 (id "C" [.uint 300 (2 ^ 300 - 1)]))).startsWith "C$0h"
#guard readable (.uint 300 (2 ^ 256 - 1)) == some (.int (2 ^ 256 - 1))
#guard readable (.uint 300 (2 ^ 256)) == none
#guard readable (.sint 300 (-(2 ^ 256 - 1))) == some (.int (-(2 ^ 256 - 1)))
#guard readable (.sint 300 (-(2 ^ 256))) == none
#guard readable (.int (2 ^ 256)) == none

/-! A keyword module without arguments keeps the readable form. -/
#guard (moduleName sha16 (id "add" [])).rest.isEmpty

/-! The sizes that the charges read equal the lengths of the texts. -/
def ids : List InstantiationId :=
  [id "C" [], id "Counter" [.int 8, .bool true], id "M" [.str "a\"b\n", .int (-5)],
   id "M" [.type (.uint 8), .uint 8 3, .sint 4 (-1)], { id "P" [.int 1] with package := .prelude }]
#guard ids.all fun i =>
  InstantiationId.renderSize (i.package.render #[]) i.module (i.args.map (Value.serialize #[])) ==
    (i.serialize #[]).utf8ByteSize
#guard ids.all fun i => byteSize (moduleName sha16 i) == (encode (moduleName sha16 i)).utf8ByteSize
#guard names.all fun p => byteSize p == (encode p).utf8ByteSize

/-! Each emitted name is a legal core name. -/
#guard [id "Counter" [.int 8], id "add" [], id "M" [.str "x"], id (long 70) []].all
  fun i => legal (moduleName sha16 i) && roundTrip (moduleName sha16 i)

/-!
A module argument of a generated record type has the digest form, because its serialization
holds each name and field type (section 7.1).
-/
def genArg : Value :=
  .type (.struct 0 "" #[] (Meta.struct [Meta.finite 8] []) (.gen [("a", .uint 8)]))
#guard encode (moduleName sha16 (id "M" [genArg])) ==
  "M$0h" ++ sha16 "(instantiation root M ((type (gstruct ((\"a\" (uint 8)))))))"

/-!
Slice 5: the version field of a package prefix (section 7.2). It is the only made field that
ends in `r` and holds `_`, so `decode` reads it back. Each number has no leading zero.
-/
#guard (Field.release 1 8 0).encode == "1_8_0r"
#guard decode "axi$1_8_0r$0h3f2a9c0b1d4e5f60$Fifo$16" ==
  some ⟨"axi", [.release 1 8 0, .digest "3f2a9c0b1d4e5f60", .user "Fifo", .int 16]⟩
#guard decode "x$1_8r" == none
#guard decode "x$1_8_0" == none
#guard decode "x$01_8_0r" == none
#guard decode "x$1_08_0r" == none
#guard decode "x$1_8_00r" == none
#guard decode "x$1__0r" == none
#guard decode "x$1_8_0rr" == none
#guard decode "x$1_8_0_1r" == none
#guard decode "x$_1_8_0r" == some ⟨"x", [.user "_1_8_0r"]⟩

/-!
The prefix of a package (section 7.1): the package name, the version field, and the digest of
the serialization of the `PackageId`. A suffix of the version goes only into the digest.
-/
def hex64 (c : Char) : String := String.ofList (List.replicate 64 c)
def axi : Package.Id := ⟨"axi", "1.8.0", "registry+main", hex64 'a'⟩
def axiRc : Package.Id := ⟨"axi", "1.8.0-rc1", "registry+main", hex64 'a'⟩
def axiFork : Package.Id := ⟨"axi", "1.8.0", "path+fork", hex64 'a'⟩
def big : Package.Id := ⟨"big", "18446744073709551615.0.12+build.5", "s", hex64 'c'⟩

#guard Prefix.of sha16 axi == ⟨"axi", [.release 1 8 0, .digest (sha16 axi.serialize)]⟩
#guard (Prefix.of sha16 axiRc).fields.head? == some (.release 1 8 0)
#guard Prefix.of sha16 axiRc != Prefix.of sha16 axi
#guard (Prefix.of sha16 big).fields.head? == some (.release 18446744073709551615 0 12)

/-! Two sources of one name and version: equal readable fields, other digests. -/
#guard (Prefix.of sha16 axiFork).fields.head? == (Prefix.of sha16 axi).fields.head?
#guard Prefix.of sha16 axiFork != Prefix.of sha16 axi

/-! A module of a dependency: the prefix, then the readable form or the digest form. -/
def pkgId (f : Nat) (m : String) (args : List Value) : InstantiationId := ⟨.package f, m, args⟩
def pre (p : Package.Id) : Option Prefix := some (Prefix.of sha16 p)

#guard encode (moduleName sha16 (pkgId 1 "Fifo" [.int 16]) (pre axi) "") ==
  "axi$1_8_0r$0h" ++ sha16 axi.serialize ++ "$Fifo$16"
#guard encode (moduleName sha16 (pkgId 1 "Top" []) (pre axi) "") ==
  "axi$1_8_0r$0h" ++ sha16 axi.serialize ++ "$Top"
#guard encode (moduleName sha16 (pkgId 1 "add" []) (pre axi) "") ==
  "axi$1_8_0r$0h" ++ sha16 axi.serialize ++ "$add"
#guard encode (moduleName sha16 (pkgId 1 "M" [.str "a"]) (pre axi) "S") ==
  "axi$1_8_0r$0h" ++ sha16 axi.serialize ++ "$M$0h" ++ sha16 "S"

/-! The limit of 64 bytes applies to the module name and its arguments without the prefix. -/
#guard encode (moduleName sha16 (pkgId 1 (long 62) [.int 5]) (pre axi) "") ==
  "axi$1_8_0r$0h" ++ sha16 axi.serialize ++ "$" ++ long 62 ++ "$5"
#guard (encode (moduleName sha16 (pkgId 1 (long 63) [.int 5]) (pre axi) "S")).endsWith
  (long 63 ++ "$0h" ++ sha16 "S")

/-! Each prefixed name is legal, reads back, and has the byte size that the charge reads. -/
def prefixed : List Name :=
  [axi, axiRc, axiFork, big].flatMap fun p =>
    [pkgId 1 "Fifo" [.int 16, .bool true], pkgId 1 "add" [], pkgId 1 "M" [.type .bool],
     pkgId 1 (long 70) []].map fun i => moduleName sha16 i (pre p) "S"
#guard prefixed.all fun p => legal p && roundTrip p && byteSize p == (encode p).utf8ByteSize

/-! A test digest function can make two prefixes equal: then only `S019` tells them apart. -/
def collide (_ : String) : String := "0000000000000000"
#guard Prefix.of collide axiFork == Prefix.of collide axi

end Silicon.Source.Test.Names
