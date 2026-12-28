-- SPDX-License-Identifier: Apache-2.0
import Std.Data.TreeMap
import Silicon.Source.Syntax
import Silicon.Source.Lex
import Silicon.Source.Sha256
import Silicon.Core.Text

/-!
The packages of slice 5 (section 9.7 of the front-end spec). This module holds the package token
of a serialization (section 7.1) and the workspace. It also holds the parser of the dependency map
(section 11.6) and the checks of pass 0 (section 6.2). Both include the extern entries of slice 5b
and the `lean` entries of slice 6a.

Pass 0 is linear in the bytes of the map (section 5.5). The lexer and the parser take one step
for each character and each token. The checks look up each entry and each alias in an ordered
map. The cycle check is an iterative depth-first walk with its own stack. It visits each package
and each alias once.
-/
namespace Silicon.Source.Package

/-!
The `PackageId` of a package entry (section 7.1): the name, the version, the canonical source
identity, and the content digest.
-/
structure Id where
  name : String
  version : String
  source : String
  digest : String
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
The serialization of a `PackageId` (section 7.1), for example
`(package "axi" "1.8.0" "registry+main" <64 hex>)`. A string of the map has no `"`, no `\`, and no
control character, so it needs no escape.
-/
def Id.serialize (p : Id) : String :=
  s!"(package \"{p.name}\" \"{p.version}\" \"{p.source}\" {p.digest})"

/-!
The package token of a serialization (section 7.1). It is the root (`root`), the prelude package
(`std`), or the package with the number `pkg`. The package `i` of the map has the number `i + 1`,
and the root has the number 0 and no `PackageId`.
-/
inductive Token where
  | root
  | std
  | package (pkg : Nat)
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
The text of a token in a serialization. `ids` holds the `PackageId` of each package in index
order, so the package with the number `k` has the entry `k - 1`. Each item of a package comes
from a file of the workspace, so its entry exists.
-/
def Token.render (ids : Array Id) : Token → String
  | .root => "root"
  | .std => "std"
  | .package k => ids[k - 1]!.serialize

/-! The string `s` without its last `n` characters. -/
def dropEnd (s : String) (n : Nat) : String := String.ofList (s.toList.take (s.length - n))

/-! The token of the package with the number `pkg`: the root for 0, else a package. -/
def Token.ofPackage (pkg : Nat) : Token := if pkg == 0 then .root else .package pkg

/-!
The name `x` of an item of the package with the number `pkg` in a type or a value. An item of a
package carries a mark of its package before its name. The mark is the character U+0001, the
number in decimal, and the character U+0002. A message replaces the mark with the prefix of the
package (`expand`), and a serialization with its token (`unmark`). The root has no mark. Thus a
type of the root keeps its form, and two items of one name in two packages have two names.
-/
def mark (pkg : Nat) (x : String) : String :=
  if pkg == 0 then x else "\x01" ++ toString pkg ++ "\x02" ++ x

/-!
The name of an item of a member of a directory (section 7.1, F83). The mark of the stem `s` is the
character U+0003, the stem, and the character U+0004, which takes the place of `s::`. Thus the
mark has the length of the text that it stands for, and a bound of a message counts the same
bytes. A message prints the stem only where its reader writes it (`expandIn`).
-/
def stemmed (s x : String) : String := "\x03" ++ s ++ "\x04" ++ x

/-! The name `y` with `s::` in place of the mark of each stem (`stemmed`). -/
def plainName (y : String) : String := (y.replace "\x03" "").replace "\x04" "::"

/-!
The package number and the name without its mark of a name that `mark` gives. A stem of a member
prints as `s::` (`stemmed`), so a serialization names `csr::Operand`.
-/
def unmark (x : String) : Nat × String :=
  match x.splitOn "\x01" with
  | ["", rest] =>
    match rest.splitOn "\x02" with
    | [f, y] => match f.toNat? with
      | some k => (k, plainName y)
      | none => (0, plainName x)
    | _ => (0, plainName x)
  | _ => (0, plainName x)

/-! An alias table (section 9.7): an ordered map from an alias to a package index. -/
abbrev Aliases := Std.TreeMap String Nat compare

/-! A `deps` entry of an extern entry: an output and its inputs, each name with its position. -/
structure Dep where
  output : String
  outputPos : Pos
  inputs : Array (String × Pos)
  deriving Repr, BEq, Inhabited

/-!
A `domain` field of an extern entry (slice 6b): the name of a domain formal, and the clock and the
reset port names of that domain.
-/
structure DomainField where
  name : String
  namePos : Pos
  clock : Option (String × Pos)
  reset : Option (String × Pos)
  deriving Repr, BEq, Inhabited

/-!
A `crossing` field of an extern entry (slice 6b): the input `input` and the domains `src` (`FROM`)
and `dst` (`TO`), each name with the position of its token.
-/
structure Crossing where
  input : String
  inputPos : Pos
  src : String
  srcPos : Pos
  dst : String
  dstPos : Pos
  deriving Repr, BEq, Inhabited

/-!
An extern entry of the map (section 11.6). It holds the key, the external name, the clock and the
reset port names, and the `deps` field. Each name has the position of its token. An entry with
`domain` fields (slice 6b) has them in `domains`, and no `clock` and no `reset`. `crossings` holds
the `crossing` fields in entry order.
-/
structure Extern where
  key : String
  keyPos : Pos
  name : String
  namePos : Pos
  clock : Option (String × Pos)
  reset : Option (String × Pos)
  deps : Array Dep
  domains : Array DomainField := #[]
  crossings : Array Crossing := #[]
  deriving Repr, BEq, Inhabited

/-!
The clock and the reset port names of each field of the extern entry `x`, in entry order. The form
of slice 5b has one pair, and the other form has one pair for each `domain` field.
-/
def Extern.fields (x : Extern) : List (Option (String × Pos) × Option (String × Pos)) :=
  if x.domains.isEmpty then [(x.clock, x.reset)]
  else x.domains.toList.map fun d => (d.clock, d.reset)

/-! The extern entries of a map by their keys. Pass 0 makes each key unique. -/
abbrev Externs := Std.TreeMap String Extern compare

/-!
A file of a package or of the root (section 11.6, F83). It holds the name of a member of a
directory and the content of the file. A package file and a one-file root have no name.
-/
structure Member (α : Type) where
  name : Option String := none
  file : α

/-!
A package of a workspace: its `PackageId`, the path of its entry in the map, its alias table, and
its files in member order. A package file has one file.
-/
structure Pkg (α : Type) where
  id : Id
  path : String
  aliases : Aliases
  members : Array (Member α)

/-!
The entry of a file in the file table of a workspace (section 9.7). It holds the number of its
package (`Token.ofPackage`) and the path of its error line (section 6.2). A member of a directory
also has its stem (section 11.6). A one-file root has no path.
-/
structure FileInfo where
  pkg : Nat
  path : Option String
  stem : Option String := none
  deriving Repr, BEq, Inhabited

/-!
A workspace (section 9.7): the files of the root with its alias table, the packages in index
order, and the extern entries. `namespaces` maps the index of each package with a `lean` entry to
its Lean namespace (slice 6a). `α` is the content of a file, for example its parsed items. A
command without a dependency map has a workspace with the root only.
-/
structure Workspace (α : Type) where
  root : Array (Member α)
  aliases : Aliases := {}
  packages : Array (Pkg α) := #[]
  externs : Externs := {}
  namespaces : Std.TreeMap Nat String compare := {}

/-! A single file is the workspace of its root. -/
instance : Coe α (Workspace α) := ⟨fun root => { root := #[{ file := root }] }⟩

/-!
The content of each file of `w` in index order (section 9.7). The files of the root come first,
then the files of each package in the order of the map. The files of a directory are in member
order.
-/
def Workspace.files (w : Workspace α) : List α :=
  (w.root ++ w.packages.flatMap (·.members)).toList.map (·.file)

/-! The content of each file of the root, in member order. -/
def Workspace.rootFiles (w : Workspace α) : List α := w.root.toList.map (·.file)

/-!
The file index of the command line: the index after the last file. The table of `w` has no entry
for it, so a position of the command line has no path in an error line (section 8).
-/
def Workspace.commandFile (w : Workspace α) : Nat := w.files.length

/-! The `PackageId` of each package in index order: the package tokens of a serialization. -/
def Workspace.ids (w : Workspace α) : Array Id := w.packages.map (·.id)

/-!
The file table of `w` by file index (section 9.7): the package of each file, the path of its
error line, and its stem. The files of the root have the package 0, and the files of the package
`i` have the package `i + 1`. A package file has its path in the map. A member has the path of its
directory in the map and then its name. A member of a root directory has its name (section 6.2,
F83).
-/
def Workspace.table (w : Workspace α) : Array FileInfo :=
  let info (pkg : Nat) (dir : Option String) (m : Member α) : FileInfo :=
    match m.name with
    | some n => ⟨pkg, some ((dir.getD "") ++ n), some (dropEnd n 3)⟩
    | none => ⟨pkg, dir, none⟩
  w.root.map (info 0 none) ++
    (w.packages.mapIdx fun i p => p.members.map (info (i + 1) (some p.path))).flatten

/-! The path of the error line of the file `file` in the file table `files`, if it has one. -/
def pathOf (files : Array FileInfo) (file : Nat) : Option String :=
  (files[file]?).bind (·.path)

/-!
The package number of the file `file` in the file table `files`. The table of a workspace covers
each of its files. The command line (`Workspace.commandFile`) is outside it and gives the root,
the package 0. The expression of `eval` and the top selection belong to the root. A command
without a table has the root file alone, which has the package 0 too.
-/
def packageOf (files : Array FileInfo) (file : Nat) : Nat :=
  ((files[file]?).map (·.pkg)).getD 0

/-!
The name of the item `x` of the file `file` in a type or a value. It has the mark of its package.
In a member, the mark of its stem comes first (`stemmed`, section 7.1, F83). A module keeps its
bare name.
-/
def itemName (files : Array FileInfo) (file : Nat) (x : String) : String :=
  let y := match (files[file]?).bind (·.stem) with
    | some s => stemmed s x
    | none => x
  mark (packageOf files file) y

/-! The path of the error line of the file `file` of the workspace `w`. -/
def Workspace.path? (w : Workspace α) (file : Nat) : Option String := pathOf w.table file

def Member.map (f : α → β) (m : Member α) : Member β := ⟨m.name, f m.file⟩

def Workspace.map (f : α → β) (w : Workspace α) : Workspace β :=
  { root := w.root.map (·.map f), aliases := w.aliases,
    packages := w.packages.map fun p => ⟨p.id, p.path, p.aliases, p.members.map (·.map f)⟩,
    externs := w.externs, namespaces := w.namespaces }

/-!
The prefix of the package with the number `pkg` at the level `level` (section 5.6, message form
of a dependency type). `ids` holds the `PackageId` of each package in index order. Level 1 is the
package name of the map, level 2 adds `@` and the version, and level 3 adds the source in
parentheses.
-/
def prefixAt (ids : Array Id) (level pkg : Nat) : String :=
  match ids[pkg - 1]? with
  | some p =>
    if level == 1 then p.name
    else if level == 2 then s!"{p.name}@{p.version}"
    else s!"{p.name}@{p.version}({p.source})"
  | none => ""

/-! A piece of a message: text, or the name `x` of an item with its package and its stem. -/
inductive Piece where
  | text (s : String)
  | name (pkg : Nat) (stem : Option String) (x : String)

/-! The name at the start of `s`: its identifier characters, and the text after them. -/
def nameAt (s : String) : String × String :=
  let cs := s.toList
  let ok (c : Char) : Bool := c.isAlphanum || c == '_'
  (String.ofList (cs.takeWhile ok), String.ofList (cs.dropWhile ok))

/-!
The parts of the text `t` after the start of a mark of a stem (U+0003). They are the stem, the
name of the item after the mark, and the text after them. The bound of a message can cut a mark
inside its stem (section 5.6). A cut mark has no U+0004 after its stem, so it gives no name, and
the text after the rest of its stem stays.
-/
def afterStem (t : String) : Option (String × String) × String :=
  let (s, rest) := nameAt t
  if rest.startsWith "\x04" then
    let (x, after) := nameAt (String.ofList (rest.toList.drop 1))
    (some (s, x), after)
  else (none, rest)

/-!
The pieces of the text `t` of the package `pkg`. The text before the first mark of a stem comes
first. Each mark of a stem then gives the name of the item of `pkg` after it, and the text after
the name (`afterStem`).
-/
def stemPieces (pkg : Nat) (t : String) : List Piece :=
  match t.splitOn "\x03" with
  | [] => []
  | first :: parts => .text first :: parts.flatMap fun part =>
    let (n, after) := afterStem part
    (n.map fun (s, x) => [Piece.name pkg (some s) x]).getD [] ++ [.text after]

/-!
The pieces of a message `s` (`mark`, `stemmed`). A mark of a package gives the package of the
name after it. A mark of a stem right after it belongs to that name. Each other mark of a stem
names an item of the root. The rest of a cut mark of a package is its digits, and they print
nothing.
-/
def pieces (s : String) : List Piece :=
  match s.splitOn "\x01" with
  | [] => [.text s]
  | first :: parts => stemPieces 0 first ++ parts.flatMap fun part =>
    match part.splitOn "\x02" with
    | f :: y :: ys =>
      let rest := "\x02".intercalate (y :: ys)
      match f.toNat?, rest.startsWith "\x03" with
      | some k, true =>
        let (n, after) := afterStem (String.ofList (rest.toList.drop 1))
        (n.map fun (st, x) => [Piece.name k (some st) x]).getD [] ++ stemPieces 0 after
      | some k, false =>
        let (x, after) := nameAt rest
        .name k none x :: stemPieces 0 after
      | none, _ => stemPieces 0 rest
    | _ => [.text (String.ofList (part.toList.dropWhile Char.isDigit))]

/-!
The message `s` as its reader writes it (section 5.6, F83). `own` is the stem of the member of the
root in which the message stands, if it stands in one. An item of that member prints its bare name,
unless the name is a prelude type name (`preludeTypeNames`). Such an item keeps its stem, so it
never prints as the prelude type. An item of another member of the root prints `stem::x`. An item of
a package prints `<prefix>::x`. The member comes after the prefix only when two items of that
package print one text. The message takes the lowest level at which no two packages print one head.
An item of a package has the head of its prefix with its member. An item of the root has its stem as
its head when it prints one. Pass 0 rejects two entries with one name, version, and source, so level
3 always separates them.
-/
def expandIn (ids : Array Id) (own : Option String) (s : String) : String :=
  let ps := pieces s
  let names := ps.filterMap fun
    | .name k st x => some (k, st, x)
    | .text _ => none
  -- An item of a package takes its member when another item of the package has its name.
  let twice (k : Nat) (st : Option String) (x : String) : Bool :=
    names.any fun (k', st', x') => k' == k && x' == x && st' != st
  let head (level k : Nat) (st : Option String) (x : String) : Option String :=
    if k == 0 then (if st == own && !preludeTypeNames.contains x then none else st)
    else match st with
      | some m => if twice k st x then some (prefixAt ids level k ++ "::" ++ m)
        else some (prefixAt ids level k)
      | none => some (prefixAt ids level k)
  let apart (level : Nat) : Bool :=
    let hs := names.filterMap fun (k, st, x) => (head level k st x).map (·, k)
    hs.all fun (h, k) => hs.all fun (h', k') => h != h' || k == k'
  let level := if apart 1 then 1 else if apart 2 then 2 else 3
  ps.foldl (init := "") fun o p => match p with
    | .text t => o ++ t
    | .name k st x => match head level k st x with
      | some h => o ++ h ++ "::" ++ x
      | none => o ++ x

/-! The stem of the file `reader` when it is a member of the root (`expandIn`). -/
def ownStem (files : Array FileInfo) (reader : Nat) : Option String :=
  (files[reader]?).bind fun f => if f.pkg == 0 then f.stem else none

/-! The message `s` at a position in the file `reader` of the workspace `w` (`expandIn`). -/
def Workspace.expand (w : Workspace α) (reader : Nat) (s : String) : String :=
  expandIn w.ids (ownStem w.table reader) s

/-! Applies `f` to the file index and the content of each file, in index order. -/
def Workspace.mapM [Monad m] (f : Nat → α → m β) (w : Workspace α) : m (Workspace β) := do
  let mut next := 0
  let mut root : Array (Member β) := #[]
  for u in w.root do
    root := root.push ⟨u.name, ← f next u.file⟩
    next := next + 1
  let mut packages : Array (Pkg β) := #[]
  for p in w.packages do
    let mut members : Array (Member β) := #[]
    for u in p.members do
      members := members.push ⟨u.name, ← f next u.file⟩
      next := next + 1
    packages := packages.push ⟨p.id, p.path, p.aliases, members⟩
  return { root, aliases := w.aliases, packages, externs := w.externs, namespaces := w.namespaces }

/-! The tokens of the map (section 11.6). A string without its end is `badString`. -/
inductive MapKind where
  | lpar
  | rpar
  | atom (text : String)
  | str (text : String)
  | badString
  deriving Repr, DecidableEq, BEq, Inhabited

structure MapToken where
  pos : Pos
  kind : MapKind
  deriving Repr, DecidableEq, BEq, Inhabited

/-! The lexer state between two characters: an atom and a string hold their characters reversed. -/
inductive MapMode where
  | top
  | comment
  | atom (start : Pos) (acc : List Char)
  | str (start : Pos) (acc : List Char)

def flushAtom : MapMode → Array MapToken → Array MapToken
  | .atom s acc, ts => ts.push ⟨s, .atom (String.ofList acc.reverse)⟩
  | _, ts => ts

/-!
The token rules of section 11.6, the rules of the core IR text with strings: one step for each
character. A string ends at its next `"`, and an LF, a `\`, or another control character before
that `"` makes it `badString`. The lexer stops at a `badString`. The result is the tokens and the
position of the end of the file.
-/
def lexMap : MapMode → Pos → Array MapToken → List Char → Array MapToken × Pos
  | .str s _, p, ts, [] => (ts.push ⟨s, .badString⟩, p)
  | m, p, ts, [] => (flushAtom m ts, p)
  | .comment, p, ts, c :: cs =>
    lexMap (if c == '\n' then .top else .comment) (Lex.advance p c) ts cs
  | .str s acc, p, ts, c :: cs =>
    if c == '"' then
      lexMap .top (Lex.advance p c) (ts.push ⟨s, .str (String.ofList acc.reverse)⟩) cs
    else if c == '\\' || Lex.control c then (ts.push ⟨s, .badString⟩, p)
    else lexMap (.str s (c :: acc)) (Lex.advance p c) ts cs
  | m, p, ts, c :: cs =>
    let q := Lex.advance p c
    if c == ';' then lexMap .comment q (flushAtom m ts) cs
    else if c == '"' then lexMap (.str p []) q (flushAtom m ts) cs
    else if c == '(' then lexMap .top q ((flushAtom m ts).push ⟨p, .lpar⟩) cs
    else if c == ')' then lexMap .top q ((flushAtom m ts).push ⟨p, .rpar⟩) cs
    else if Lex.whitespace c then lexMap .top q (flushAtom m ts) cs
    else match m with
      | .atom s acc => lexMap (.atom s (c :: acc)) q ts cs
      | _ => lexMap (.atom p [c]) q ts cs

/-! An alias of a table: the name and the index, each with the position of its token. -/
structure Alias where
  name : String
  namePos : Pos
  index : Nat
  indexPos : Pos
  deriving Repr, BEq, Inhabited

/-! A package entry of the map, with the positions of the tokens that pass 0 can name. -/
structure Entry where
  index : Nat
  indexPos : Pos
  name : String
  namePos : Pos
  version : String
  versionPos : Pos
  source : String
  digest : String
  digestPos : Pos
  path : String
  pathPos : Pos
  aliases : Array Alias
  deriving Repr, BEq, Inhabited

/-! A Lean module of a `lean` entry: its name, its path, and its digest, with their positions. -/
structure LeanModule where
  name : String
  namePos : Pos
  path : String
  pathPos : Pos
  digest : String
  digestPos : Pos
  deriving Repr, BEq, Inhabited

/-!
A `lean` entry of the map (slice 6a, section 11.6): the index of its package, the Lean namespace,
and the Lean modules. Each has the position of its token for pass 0.
-/
structure LeanEntry where
  index : Nat
  indexPos : Pos
  ns : String
  nsPos : Pos
  modules : Array LeanModule
  deriving Repr, BEq, Inhabited

/-!
A parsed map: the root table, the package entries, the `lean` entries, and the extern entries in
file order.
-/
structure Map where
  root : Array Alias
  entries : Array Entry
  leans : Array LeanEntry := #[]
  externs : Array Extern := #[]
  deriving Repr, BEq, Inhabited

/-! The `S023` text "Map syntax" (section 6.2) with the expected tokens `e`. -/
def mapSyntaxText (e : String) : String :=
  s!"expected {e} in the dependency map; write each entry in the form of section 11.6"

/-! The tokens of the map and the position of its end. -/
structure MapInput where
  toks : Array MapToken
  eof : Pos

/-! The parser of the map. The state is the index of the next token. -/
abbrev MapP := ReaderT MapInput (StateT Nat (Except Error))

def peek : MapP (Option MapToken) := do return (← read).toks[← get]?

def skip : MapP Unit := modify (· + 1)

/-!
"Map syntax" at the next token, or at the end of the file. `e` lists the tokens that can come
there. A string without its end expects a string at its `"` (section 11.6).
-/
def expected (e : String) : MapP α := do
  match ← peek with
  | some t =>
    let e := if t.kind == .badString then "a string" else e
    throw ⟨.S023, t.pos, mapSyntaxText e⟩
  | none => throw ⟨.S023, (← read).eof, mapSyntaxText e⟩

def lpar (e : String) : MapP Unit := do
  match ← peek with
  | some ⟨_, .lpar⟩ => skip
  | _ => expected e

def rpar : MapP Unit := do
  match ← peek with
  | some ⟨_, .rpar⟩ => skip
  | _ => expected "`)`"

/-! A keyword at its place in the grammar. -/
def keyword (k : String) : MapP Unit := do
  match ← peek with
  | some ⟨_, .atom a⟩ => if a == k then skip else expected s!"`{k}`"
  | _ => expected s!"`{k}`"

/-! An atom that `ok` accepts, with its position. `e` names its token class. -/
def atomOf (ok : String → Bool) (e : String) : MapP (String × Pos) := do
  match ← peek with
  | some ⟨p, .atom a⟩ =>
    unless ok a do expected e
    skip
    return (a, p)
  | _ => expected e

def string : MapP (String × Pos) := do
  match ← peek with
  | some ⟨p, .str s⟩ =>
    skip
    return (s, p)
  | _ => expected "a string"

/-! An index: `0`, or a decimal number without a leading zero, at most 4294967295. -/
def indexForm (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit && (s == "0" || s.front != '0') && s.length ≤ 10 &&
    s.toNat! ≤ 4294967295

/-! A digest: exactly 64 lowercase hexadecimal digits. -/
def digestForm (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

def index : MapP (Nat × Pos) := do
  let (s, p) ← atomOf indexForm "an index"
  return (s.toNat!, p)

/-!
The tokens of a list until its `)`: `item` reads an element after its `(`. Each element takes a
token, so the bound of the loop is the number of tokens.
-/
def elems (item : MapP β) : MapP (Array β) := do
  let mut out := #[]
  for _ in [0:(← read).toks.size + 1] do
    match ← peek with
    | some ⟨_, .lpar⟩ =>
      skip
      out := out.push (← item)
    | some ⟨_, .rpar⟩ =>
      skip
      return out
    | _ => expected "`(` or `)`"
  expected "`(` or `)`"

/-! `aliases ::= "(" "aliases" alias* ")"` and `alias ::= "(" NAME INDEX ")"`. -/
def aliasTable : MapP (Array Alias) := do
  lpar "`(`"
  keyword "aliases"
  elems do
    let (name, namePos) ← atomOf Lex.identifier "a name"
    let (index, indexPos) ← index
    rpar
    return ({ name, namePos, index, indexPos } : Alias)

/-! `package ::= "(" "package" INDEX STRING STRING STRING DIGEST STRING aliases ")"`. -/
def packageEntry : MapP Entry := do
  keyword "package"
  let (index, indexPos) ← index
  let (name, namePos) ← string
  let (version, versionPos) ← string
  let (source, _) ← string
  let (digest, digestPos) ← atomOf digestForm "a digest"
  let (path, pathPos) ← string
  let aliases ← aliasTable
  rpar
  return { index, indexPos, name, namePos, version, versionPos, source, digest, digestPos, path,
           pathPos, aliases }

/-!
`lean ::= "(" "lean" INDEX NAME module* ")"` and `module ::= "(" "module" STRING STRING DIGEST ")"`
(slice 6a).
-/
def leanEntry : MapP LeanEntry := do
  keyword "lean"
  let (index, indexPos) ← index
  let (ns, nsPos) ← atomOf Lex.identifier "a name"
  let modules ← elems do
    keyword "module"
    let (name, namePos) ← string
    let (path, pathPos) ← string
    let (digest, digestPos) ← atomOf digestForm "a digest"
    rpar
    return ({ name, namePos, path, pathPos, digest, digestPos } : LeanModule)
  return { index, indexPos, ns, nsPos, modules }

/-! The port name of a `clock` or `reset` field after its keyword, up to its `)`. -/
def portName : MapP (Option (String × Pos)) := do
  match ← peek with
  | some ⟨_, .rpar⟩ =>
    skip
    return none
  | some ⟨p, .atom a⟩ =>
    unless Lex.identifier a do expected "a name or `)`"
    skip
    rpar
    return some (a, p)
  | _ => expected "a name or `)`"

/-!
`clock ::= "(" "clock" NAME? ")"` and `reset ::= "(" "reset" NAME? ")"`: the port name of the field
`k`, if it has one.
-/
def portField (k : String) : MapP (Option (String × Pos)) := do
  lpar "`(`"
  keyword k
  portName

/-! The names of the inner list of a `dep` after its `(`, up to `)`. Each name takes a token. -/
def depInputs : MapP (Array (String × Pos)) := do
  let mut out := #[]
  for _ in [0:(← read).toks.size + 1] do
    match ← peek with
    | some ⟨_, .rpar⟩ =>
      skip
      return out
    | some ⟨p, .atom a⟩ =>
      unless Lex.identifier a do expected "a name or `)`"
      skip
      out := out.push (a, p)
    | _ => expected "a name or `)`"
  expected "a name or `)`"

/-! `dep ::= "(" NAME "(" NAME* ")" ")"`, after its `(`. -/
def depEntry : MapP Dep := do
  let (output, outputPos) ← atomOf Lex.identifier "a name"
  lpar "`(`"
  let inputs ← depInputs
  rpar
  return { output, outputPos, inputs }

/-! `domain ::= "(" "domain" NAME clock reset ")"` (slice 6b), after its keyword. -/
def domainField : MapP DomainField := do
  let (name, namePos) ← atomOf Lex.identifier "a name"
  let clock ← portField "clock"
  let reset ← portField "reset"
  rpar
  return { name, namePos, clock, reset }

/-!
The `domain` fields of an extern entry after the `(` and the keyword of the first one, up to the
keyword `deps`, which the loop takes. Each field takes a token, so the bound of the loop is the
number of tokens.
-/
def domainFields : MapP (Array DomainField) := do
  let mut out := #[← domainField]
  for _ in [0:(← read).toks.size + 1] do
    lpar "`(`"
    match ← peek with
    | some ⟨_, .atom "domain"⟩ =>
      skip
      out := out.push (← domainField)
    | some ⟨_, .atom "deps"⟩ =>
      skip
      return out
    | _ => expected "`domain` or `deps`"
  expected "`domain` or `deps`"

/-! `crossing ::= "(" "crossing" NAME NAME NAME ")"` (slice 6b), after its `(`. -/
def crossingEntry : MapP Crossing := do
  keyword "crossing"
  let (input, inputPos) ← atomOf Lex.identifier "a name"
  let (src, srcPos) ← atomOf Lex.identifier "a name"
  let (dst, dstPos) ← atomOf Lex.identifier "a name"
  rpar
  return { input, inputPos, src, srcPos, dst, dstPos }

/-!
`extern ::= "(" "extern" STRING NAME clocks deps crossing* ")"`, `clocks ::= clock reset | domain+`,
and `deps ::= "(" "deps" dep* ")"`.
-/
def externEntry : MapP Extern := do
  keyword "extern"
  let (key, keyPos) ← string
  let (name, namePos) ← atomOf Lex.identifier "a name"
  lpar "`(`"
  let (clock, reset, domains) ← match ← peek with
    | some ⟨_, .atom "clock"⟩ => do
      skip
      let clock ← portName
      let reset ← portField "reset"
      lpar "`(`"
      keyword "deps"
      pure (clock, reset, #[])
    | some ⟨_, .atom "domain"⟩ => do
      skip
      pure (none, none, ← domainFields)
    | _ => expected "`clock` or `domain`"
  let deps ← elems depEntry
  let crossings ← elems crossingEntry
  return { key, keyPos, name, namePos, clock, reset, deps, domains, crossings }

/-!
The entry keywords that can come after the entries `ls` and `xs`, in the order of the grammar.
`package` can come before the first `lean` or extern entry. `lean` can come before the first extern
entry.
-/
def entryKinds (ls : Array LeanEntry) (xs : Array Extern) : String :=
  if !xs.isEmpty then "`extern`"
  else if !ls.isEmpty then "`lean` or `extern`"
  else "`package` or `lean` or `extern`"

/-!
`package* lean* extern* ")"` after the root entry: the package entries, then the `lean` entries,
then the extern entries. An entry of an earlier kind after an entry of a later kind is "Map
syntax" at its keyword.
-/
def entryList : MapP (Array Entry × Array LeanEntry × Array Extern) := do
  let mut ps := #[]
  let mut ls := #[]
  let mut xs := #[]
  for _ in [0:(← read).toks.size + 1] do
    match ← peek with
    | some ⟨_, .lpar⟩ =>
      skip
      match ← peek with
      | some ⟨_, .atom "package"⟩ =>
        unless ls.isEmpty && xs.isEmpty do expected (entryKinds ls xs)
        ps := ps.push (← packageEntry)
      | some ⟨_, .atom "lean"⟩ =>
        unless xs.isEmpty do expected (entryKinds ls xs)
        ls := ls.push (← leanEntry)
      | some ⟨_, .atom "extern"⟩ => xs := xs.push (← externEntry)
      | _ => expected (entryKinds ls xs)
    | some ⟨_, .rpar⟩ =>
      skip
      return (ps, ls, xs)
    | _ => expected "`(` or `)`"
  expected "`(` or `)`"

/-!
`map ::= "(" "deps" root package* lean* extern* ")"` and `root ::= "(" "root" aliases ")"`. A token
after the map expects the end of the file.
-/
def mapForm : MapP Map := do
  lpar "`(`"
  keyword "deps"
  lpar "`(`"
  keyword "root"
  let root ← aliasTable
  rpar
  let (entries, leans, externs) ← entryList
  match ← peek with
  | some _ => expected "the end of the file"
  | none => return { root, entries, leans, externs }

/-! Step 2 of pass 0 (section 6.2): the map text parses, else the first "Map syntax". -/
def parseMap (text : String) : Except Error Map :=
  let (toks, eof) := lexMap .top (Pos.root 1 1) #[] text.toList
  (mapForm.run ⟨toks, eof⟩).run' 0

/-! A package name: an ASCII identifier of at most 64 bytes that is not a keyword (section 6.1). -/
def nameForm (s : String) : Bool :=
  Lex.identifier s && s.utf8ByteSize ≤ 64 && !Lex.keywords.contains s

/-!
The version form of section 11.6: `INT "." INT "." INT suffix?` with each `INT` below 2^64. An
`INT` is `0` or has no leading zero, and a suffix is `[-+][0-9A-Za-z.-]*`.
-/
def versionForm (v : String) : Bool :=
  match int v.toList >>= dot >>= int >>= dot >>= int with
  | some rest => suffix rest
  | none => false
where
  int (cs : List Char) : Option (List Char) :=
    let ds := cs.takeWhile Char.isDigit
    if ds.isEmpty || (1 < ds.length && ds.head? == some '0') || 20 < ds.length then none
    else if (String.ofList ds).toNat! < 2 ^ 64 then some (cs.drop ds.length) else none
  dot : List Char → Option (List Char)
    | '.' :: cs => some cs
    | _ => none
  suffix : List Char → Bool
    | [] => true
    | c :: cs => (c == '-' || c == '+') && cs.all fun d => d.isAlphanum || d == '.' || d == '-'

/-! A path of the map is relative and has no `..` part (section 11.6). -/
def pathForm (f : String) : Bool :=
  !f.startsWith "/" && !(f.splitOn "/").contains ".."

/-! A path of the map names a file: its last part is not empty and not `.` (section 11.6). -/
def fileForm (f : String) : Bool :=
  match (f.splitOn "/").getLast? with
  | some p => p != "" && p != "."
  | none => false

/-! A path `p/` of the map names a package directory when `p` names a file (section 11.6, F83). -/
def dirForm (f : String) : Bool :=
  f.endsWith "/" && fileForm (dropEnd f 1)

/-!
Rule 2 of the discovery (section 11.6): a name that does not start with `.` or `_` and ends with
`.si`, in any case, is a member.
-/
def isMember (name : String) : Bool :=
  let last := String.ofList ((name.toList.drop (name.length - 3)).map Char.toLower)
  !name.startsWith "." && !name.startsWith "_" && last == ".si"

/-!
Rule 3 of the discovery (section 11.6). A member name matches `[a-z][a-z0-9_]*\.si`. Its stem is
not a keyword, not `std`, and not `lib`, and it has at most 64 bytes.
-/
def memberForm (name : String) : Bool :=
  let stem := dropEnd name 3
  let lower (c : Char) := 'a' ≤ c && c ≤ 'z'
  name.endsWith ".si" && stem.utf8ByteSize ≤ 64 && !Lex.keywords.contains stem &&
    stem != "std" && stem != "lib" &&
    match stem.toList with
    | c :: cs => lower c && cs.all fun d => lower d || d.isDigit || d == '_'
    | [] => false

/-!
The listing of a package directory (section 11.6, F83): one line for each member in member order.
A line is the SHA-256 of the member in 64 lowercase hexadecimal digits, two spaces, the name, and
LF. The digest of the directory is the SHA-256 of the listing.
-/
def listing (members : Array (String × ByteArray)) : ByteArray :=
  members.foldl (init := .empty) fun b (n, bytes) =>
    b ++ (Sha256.hex (Sha256.hash bytes) ++ "  " ++ n ++ "\n").toUTF8

/-! The `S023` texts of the package entries (section 6.2). -/
def indexOrderText (i j : Nat) : String :=
  s!"the entry has the index {i}, but the next index is {j}; number the entries 0, 1, 2, and " ++
    "so on, in file order"

def secondEntryText (i j : Nat) (p v o : String) : String :=
  s!"the entries {i} and {j} both give the package `{p}@{v}` from `{o}`; keep one entry, and " ++
    "point each alias at its index"

def packageNameText (p : String) : String :=
  s!"the package name `{p}` is not an ASCII identifier of at most 64 bytes, or it is a " ++
    "keyword; rename the package to an identifier that is not a keyword"

def versionFormText (v p : String) : String :=
  s!"the version `{v}` of `{p}` is not MAJOR.MINOR.PATCH with an optional suffix, each part " ++
    "below 2^64; give the package a version such as `1.0.0`"

def rootPathText (f : String) : String :=
  s!"the path `{f}` is absolute or leaves the directory of the map; give a relative path " ++
    "under that directory, without `..`"

def noFileText (f : String) : String :=
  s!"the path `{f}` names no file; give the relative path of the package file, such as " ++
    "`fifo/lib.si`"

/-! The `S023` texts of the alias tables and of the files (section 6.2). -/
def secondAliasText (p a : String) : String :=
  s!"the package `{p}` has the alias `{a}` twice; give each dependency its own alias"

def unknownIndexText (a p : String) (i : Nat) : String :=
  s!"the alias `{a}` of `{p}` names the index {i}, but the map has no such entry; give the " ++
    "alias the index of a package entry"

def cycleText (p q : String) : String :=
  s!"the package `{p}` depends on itself through `{q}`; remove one dependency of the cycle"

def digestText (f c l : String) : String :=
  s!"the bytes of `{f}` have the digest {c}, but the map gives {l}; lock the packages again, " ++
    "or restore the file"

def dirDigestText (f c l : String) : String :=
  s!"the files of `{f}` have the digest {c}, but the map gives {l}; lock the packages again, " ++
    "or restore the files"

/-! The `S023` texts of the extern entries in pass 0 (section 6.2). -/
def externNameText (n k : String) : String :=
  s!"the name `{n}` in the entry of `\"{k}\"` is not an ASCII identifier, or it is a core " ++
    "keyword; choose an identifier that is not a core keyword"

def secondExternText (k : String) : String :=
  s!"the map has two entries for the extern key `\"{k}\"`; keep one entry for each key"

def externalTwiceText (n k w : String) : String :=
  s!"the external name `{n}` is in the entries of `\"{k}\"` and `\"{w}\"`; give each extern its " ++
    "own external name"

def clockResetText (k n : String) : String :=
  s!"the entry of `\"{k}\"` gives the clock and the reset the name `{n}`; give the reset port " ++
    "another name"

def portTwiceText (k u : String) : String :=
  s!"the entry of `\"{k}\"` gives two clock or reset ports the name `{u}`; give each port its " ++
    "own name"

/-! A name of an extern entry: an ASCII identifier that is not a core keyword (section 5.6). -/
def coreName (s : String) : Bool := Lex.identifier s && !Core.keywords.contains s

/-! The clock and the reset port names of an extern entry in entry order. -/
def Extern.ports (x : Extern) : List (String × Pos) :=
  x.fields.flatMap fun (c, r) => c.toList ++ r.toList

/-!
The names of an extern entry in field order: the external name, then the clock and the reset of
each field.
-/
def Extern.names (x : Extern) : List (String × Pos) :=
  (x.name, x.namePos) :: x.ports

/-!
The extern entries of step 3 in file order, after the package entries. Each entry checks "Extern
name form" on each name in field order. Then it checks "Clock and reset with one name" on each
field in entry order. Then it checks "Extern port name twice" on the port names in entry order.
Then it checks "Second extern entry" and "External name twice".
-/
def checkExterns (m : Map) : Except Error Unit := do
  let mut keys : Std.TreeMap String Unit compare := {}
  let mut names : Std.TreeMap String String compare := {}
  for x in m.externs do
    for (n, p) in x.names do
      unless coreName n do throw ⟨.S023, p, externNameText n x.key⟩
    for f in x.fields do
      if let (some (c, _), some (r, p)) := f then
        if c == r then throw ⟨.S023, p, clockResetText x.key r⟩
    let mut seen : Std.TreeMap String Unit compare := {}
    for (n, p) in x.ports do
      if seen.contains n then throw ⟨.S023, p, portTwiceText x.key n⟩
      seen := seen.insert n ()
    if keys.contains x.key then throw ⟨.S023, x.keyPos, secondExternText x.key⟩
    if let some k := names.get? x.name then
      throw ⟨.S023, x.keyPos, externalTwiceText x.name k x.key⟩
    keys := keys.insert x.key ()
    names := names.insert x.name x.key

/-! The `S023` texts of the `lean` entries in pass 0 (slice 6a, section 6.2). -/
def leanIndexText (i : Nat) : String :=
  s!"the Lean entry names the index {i}, but the map has no such package entry; give the " ++
    "entry the index of a package entry"

def secondLeanText (i : Nat) : String :=
  s!"the map has two Lean entries for the package index {i}; keep one Lean entry for each package"

def leanNamespaceText (n : String) : String :=
  s!"the Lean namespace `{n}` is not an ASCII identifier, or the compiler uses it; choose " ++
    "another identifier for the namespace"

def leanModuleFormText (u n : String) : String :=
  s!"the Lean module `{u}` is not a dotted name of identifiers that starts with `{n}`; rename " ++
    s!"the module so that its first part is `{n}`"

def leanModuleTwiceText (u : String) : String :=
  s!"the Lean module `{u}` is in the map twice; give each Lean module its own name"

def leanNamespaceTwiceText (n : String) : String :=
  s!"the Lean namespace `{n}` is in two `lean` entries; give each package its own namespace, " ++
    "and keep Lean modules for one version of a package"

/-! The Lean namespaces that the compiler uses (section 6.2). -/
def reservedNamespaces : List String :=
  ["Silicon", "SiliconActual", "SiliconCertificate", "Lean", "Init", "Std", "Lake"]

/-! A Lean namespace: an ASCII identifier that the compiler does not use (section 11.6). -/
def namespaceForm (n : String) : Bool :=
  Lex.identifier n && !reservedNamespaces.contains n

/-! A Lean module name: identifiers with a `.` between them, whose first part is `n`. -/
def moduleForm (n u : String) : Bool :=
  let parts := u.splitOn "."
  parts.head? == some n && parts.all Lex.identifier

/-!
The `lean` entries of step 3 in file order, after the package entries and before the extern
entries (section 6.2). An entry checks "Lean index", then "Lean namespace". Then each module checks
"Lean module form", "Path out of the root", and "Path without a file". Then the entry checks
"Second Lean entry" and "Lean namespace twice". Last, each module checks "Lean module twice".
-/
def checkLeans (m : Map) : Except Error Unit := do
  let mut indices : Std.TreeMap Nat Unit compare := {}
  let mut spaces : Std.TreeMap String Unit compare := {}
  let mut modules : Std.TreeMap String Unit compare := {}
  for l in m.leans do
    unless l.index < m.entries.size do throw ⟨.S023, l.indexPos, leanIndexText l.index⟩
    unless namespaceForm l.ns do throw ⟨.S023, l.nsPos, leanNamespaceText l.ns⟩
    for u in l.modules do
      unless moduleForm l.ns u.name do throw ⟨.S023, u.namePos, leanModuleFormText u.name l.ns⟩
      unless pathForm u.path do throw ⟨.S023, u.pathPos, rootPathText u.path⟩
      unless fileForm u.path do throw ⟨.S023, u.pathPos, noFileText u.path⟩
    if indices.contains l.index then throw ⟨.S023, l.indexPos, secondLeanText l.index⟩
    if spaces.contains l.ns then throw ⟨.S023, l.nsPos, leanNamespaceTwiceText l.ns⟩
    for u in l.modules do
      if modules.contains u.name then throw ⟨.S023, u.namePos, leanModuleTwiceText u.name⟩
      modules := modules.insert u.name ()
    indices := indices.insert l.index ()
    spaces := spaces.insert l.ns ()

/-! The order of the keys of "Second package entry": the name, the version, then the source. -/
def keyCompare (a b : String × String × String) : Ordering :=
  (compare a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2))

/-!
Step 3 of pass 0: the entries in file order. Each entry checks "Index order", "Package name",
"Version form", "Path out of the root", and "Path without a file", then "Second package entry".
-/
def checkEntries (m : Map) : Except Error Unit := do
  let mut seen : Std.TreeMap (String × String × String) Nat keyCompare := {}
  for (e, k) in m.entries.toList.zipIdx do
    unless e.index == k do throw ⟨.S023, e.indexPos, indexOrderText e.index k⟩
    unless nameForm e.name do throw ⟨.S023, e.namePos, packageNameText e.name⟩
    unless versionForm e.version do
      throw ⟨.S023, e.versionPos, versionFormText e.version e.name⟩
    unless pathForm e.path do throw ⟨.S023, e.pathPos, rootPathText e.path⟩
    unless fileForm e.path || dirForm e.path do throw ⟨.S023, e.pathPos, noFileText e.path⟩
    if let some i := seen.get? (e.name, e.version, e.source) then
      throw ⟨.S023, e.indexPos, secondEntryText i k e.name e.version e.source⟩
    seen := seen.insert (e.name, e.version, e.source) k

/-!
The aliases of the table of the package `p` in file order, for a map of `n` entries. Each alias
checks "Second alias", then "Unknown index".
-/
def checkTable (n : Nat) (p : String) (as : Array Alias) : Except Error Unit := do
  let mut seen : Std.TreeMap String Unit compare := {}
  for a in as do
    if seen.contains a.name then throw ⟨.S023, a.namePos, secondAliasText p a.name⟩
    unless a.index < n do throw ⟨.S023, a.indexPos, unknownIndexText a.name p a.index⟩
    seen := seen.insert a.name ()

/-! The table of the node `node` of the alias graph: the root (`none`) or a package. -/
def Map.table (m : Map) : Option Nat → Array Alias
  | none => m.root
  | some i => (m.entries[i]?.map (·.aliases)).getD #[]

/-! The name of a node in a text: `root` for the root table (section 6.2). -/
def Map.nameOf (m : Map) : Option Nat → String
  | none => "root"
  | some i => (m.entries[i]?.map (·.name)).getD ""

/-!
The state of the cycle walk. The stack holds each node with the index of its next alias. The
other fields mark the visited packages and the packages on the stack.
-/
structure Walk where
  stack : Array (Option Nat × Nat)
  visited : Array Bool
  onStack : Array Bool

/-!
The depth-first walk from the stack of `w` (section 6.2, "Walk of the cycle check"). Each step
follows one alias in file order or pops one node, so the fuel of `walk` never runs out. The first
alias that names a package on the stack is the back edge: its package is `{p}`, and its table is
`{q}`.
-/
def walk (m : Map) : Nat → Walk → Except Error Walk
  | 0, w => .ok w
  | fuel + 1, w =>
    match w.stack.back? with
    | none => .ok w
    | some (node, k) =>
      match (m.table node)[k]? with
      | none =>
        let onStack := match node with
          | some i => w.onStack.set! i false
          | none => w.onStack
        walk m fuel { w with stack := w.stack.pop, onStack := onStack }
      | some a =>
        let w := { w with stack := w.stack.set! (w.stack.size - 1) (node, k + 1) }
        if w.onStack[a.index]! then
          .error ⟨.S023, a.namePos, cycleText (m.nameOf (some a.index)) (m.nameOf node)⟩
        else if w.visited[a.index]! then walk m fuel w
        else
          walk m fuel { stack := w.stack.push (some a.index, 0),
                        visited := w.visited.set! a.index true,
                        onStack := w.onStack.set! a.index true }

/-!
The fuel of each walk of the cycle check. It is linear in the size of the map. The theorems
`walk_root` and `walk_from` of `Proof.Package` show that each walk of a closed map ends in it.
-/
def Map.fuel (m : Map) : Nat :=
  2 * (m.entries.size + 2) + m.root.size + m.entries.foldl (fun s e => s + e.aliases.size) 0

/-! The walk of the cycle check from the package `i`, if no earlier walk visited it. -/
def walkFrom (m : Map) (fuel : Nat) (w : Walk) (i : Nat) : Except Error Walk :=
  if w.visited[i]! then .ok w
  else walk m fuel { stack := #[(some i, 0)], visited := w.visited.set! i true,
                     onStack := w.onStack.set! i true }

/-!
Step 5 of pass 0: the cycle check. The walk starts at the root table, then at each package that
it did not visit yet, in index order. The aliases name existing entries after step 4. Each walk
takes the fuel `fuel`. The theorems of `Proof.Package` need it as a parameter.
-/
def checkCycle (m : Map) (fuel : Nat := m.fuel) : Except Error Unit := do
  let none' := Array.replicate m.entries.size false
  let w ← walk m fuel { stack := #[(none, 0)], visited := none', onStack := none' }
  discard <| (List.range m.entries.size).foldlM (walkFrom m fuel) w

/-!
Steps 2 to 5 of pass 0 (section 6.2). First come the syntax and the entries in file order. Then
come the alias tables in file order, the root table first, and then the cycle check. Step 1 and
step 6 are the usage errors of the files, and step 7 is `checkDigests`.
-/
def check (text : String) : Except Error Map := do
  let m ← parseMap text
  checkEntries m
  checkLeans m
  checkExterns m
  checkTable m.entries.size "root" m.root
  for e in m.entries do
    checkTable m.entries.size e.name e.aliases
  checkCycle m
  return m

/-! The Lean modules of the `lean` entries in file order (slice 6a). -/
def Map.leanModules (m : Map) : Array LeanModule := m.leans.flatMap (·.modules)

/-!
Step 7 of pass 0: the digest of each package, in index order. Then the digest of each Lean module,
in file order. `bytes` holds the bytes of each package file and the listing of each package
directory (`listing`). `leanBytes` holds the bytes of the Lean modules in the order of
`Map.leanModules`.
-/
def checkDigests (m : Map) (bytes leanBytes : Array ByteArray) : Except Error Unit := do
  let files := m.entries.map (fun e => (e.path, e.digest, e.digestPos)) ++
    m.leanModules.map (fun u => (u.path, u.digest, u.digestPos))
  for ((f, l, p), b) in files.zip (bytes ++ leanBytes) do
    let c := Sha256.hex (Sha256.hash b)
    unless c == l do
      if f.endsWith "/" then throw ⟨.S023, p, dirDigestText f c l⟩
      throw ⟨.S023, p, digestText f c l⟩

/-! The ordered alias table of the aliases `as`. -/
def aliasMap (as : Array Alias) : Aliases :=
  as.foldl (fun t a => t.insert a.name a.index) {}

/-! The workspace of a checked map with the files of the root and of each package. -/
def workspace (m : Map) (root : Array (Member α)) (files : Array (Array (Member α))) :
    Workspace α :=
  { root, aliases := aliasMap m.root,
    packages := (m.entries.zip files).map (fun (e, f) =>
      (⟨⟨e.name, e.version, e.source, e.digest⟩, e.path, aliasMap e.aliases, f⟩ : Pkg α)),
    externs := m.externs.foldl (fun t x => t.insert x.key x) {},
    namespaces := m.leans.foldl (fun t l => t.insert l.index l.ns) {} }

end Silicon.Source.Package
