-- SPDX-License-Identifier: Apache-2.0
import Std.Data.TreeMap
import Silicon.Source.Syntax
import Silicon.Source.Lex
import Silicon.Source.Sha256

/-!
The packages of slice 5 (section 9.7 of the front-end spec). This module holds the package token
of a serialization (section 7.1) and the workspace. It also holds the parser of the dependency map
(section 11.6) and the checks of pass 0 (section 6.2). Slice 5a has no extern entries, so an
extern entry is "Map syntax" at its keyword.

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
(`std`), or the package with the file index `file`. The root has no `PackageId`.
-/
inductive Token where
  | root
  | std
  | package (file : Nat)
  deriving Repr, DecidableEq, BEq, Inhabited

/-!
The text of a token in a serialization. `ids` holds the `PackageId` of each package in index
order, so the package with the file index `f` has the entry `f - 1`. Each item of a package comes
from a file of the workspace, so its entry exists.
-/
def Token.render (ids : Array Id) : Token → String
  | .root => "root"
  | .std => "std"
  | .package f => ids[f - 1]!.serialize

/-! The token of the file `file`: the root for the file 0, else a package. -/
def Token.ofFile (file : Nat) : Token := if file == 0 then .root else .package file

/-!
The name `x` of an item of the file `file` in a type or a value. An item of a package carries a
mark of its file before its name. The mark is the character U+0001, the file index in decimal,
and the character U+0002. A message replaces the mark with the prefix of the package
(`expand`), and a serialization with its token (`unmark`). The root has no mark. Thus a type of
the root keeps its form, and two items of one name in two packages have two names.
-/
def mark (file : Nat) (x : String) : String :=
  if file == 0 then x else "\x01" ++ toString file ++ "\x02" ++ x

/-! The file and the name without its mark of a name that `mark` gives. -/
def unmark (x : String) : Nat × String :=
  match x.splitOn "\x01" with
  | ["", rest] =>
    match rest.splitOn "\x02" with
    | [f, y] => match f.toNat? with
      | some k => (k, y)
      | none => (0, x)
    | _ => (0, x)
  | _ => (0, x)

/-! An alias table (section 9.7): an ordered map from an alias to a package index. -/
abbrev Aliases := Std.TreeMap String Nat compare

/-!
A package of a workspace: its `PackageId`, the path of its file in the map, its alias table, and
the content of its file. The package `i` has the file index `i + 1`.
-/
structure Pkg (α : Type) where
  id : Id
  path : String
  aliases : Aliases
  file : α

/-!
A workspace (section 9.7): the root file with its alias table, and the packages in index order.
The root has the file index 0. `α` is the content of a file, for example its parsed items. A
command without a dependency map has a workspace with the root only.
-/
structure Workspace (α : Type) where
  root : α
  aliases : Aliases := {}
  packages : Array (Pkg α) := #[]

/-! A single file is the workspace of its root. -/
instance : Coe α (Workspace α) := ⟨fun root => { root }⟩

/-! The content of each file in index order: the root, then the packages. -/
def Workspace.files (w : Workspace α) : List α := w.root :: w.packages.toList.map (·.file)

/-! The `PackageId` of each package in index order: the package tokens of a serialization. -/
def Workspace.ids (w : Workspace α) : Array Id := w.packages.map (·.id)

/-! The path in the map of each package in index order. -/
def Workspace.paths (w : Workspace α) : Array String := w.packages.map (·.path)

/-!
The path in the map of the file `file`, with `paths` in index order. The root has no path in the
map.
-/
def pathOf (paths : Array String) (file : Nat) : Option String :=
  if file == 0 then none else paths[file - 1]?

/-! The path in the map of the file `file` of the workspace `w`. -/
def Workspace.path? (w : Workspace α) (file : Nat) : Option String := pathOf w.paths file

def Workspace.map (f : α → β) (w : Workspace α) : Workspace β :=
  { root := f w.root, aliases := w.aliases,
    packages := w.packages.map fun p => (⟨p.id, p.path, p.aliases, f p.file⟩ : Pkg β) }

/-!
The prefix of the file `file` at the level `level` (section 5.6, message form of a dependency
type). Level 1 is the package name of the map, level 2 adds `@` and the version, and level 3 adds
the source in parentheses.
-/
def Workspace.prefixAt (w : Workspace α) (level file : Nat) : String :=
  match w.packages[file - 1]? with
  | some p =>
    if level == 1 then p.id.name
    else if level == 2 then s!"{p.id.name}@{p.id.version}"
    else s!"{p.id.name}@{p.id.version}({p.id.source})"
  | none => ""

/-!
The message `s` with the prefix of its package and `::` at each mark (`mark`). The message takes
the lowest level at which the packages that it names have different prefixes. Pass 0 rejects two
entries with one name, version, and source, so level 3 always separates them. The bound of a
message can cut a mark (`Source.boundText`). The rest of a cut mark is its file digits, and they
print nothing.
-/
def Workspace.expand (w : Workspace α) (s : String) : String :=
  match s.splitOn "\x01" with
  | [] => s
  | first :: parts =>
    let pieces : List (Option Nat × String) := parts.map fun part =>
      match part.splitOn "\x02" with
      | f :: y :: ys => (f.toNat?, "\x02".intercalate (y :: ys))
      | _ => (none, String.ofList (part.toList.dropWhile Char.isDigit))
    let files := (pieces.filterMap (·.1)).eraseDups
    let apart (level : Nat) := (files.map (w.prefixAt level)).eraseDups.length == files.length
    let level := if apart 1 then 1 else if apart 2 then 2 else 3
    pieces.foldl (init := first) fun o (f, y) => match f with
      | some k => o ++ w.prefixAt level k ++ "::" ++ y
      | none => o ++ y

/-! Applies `f` to the file index and the content of each file, in index order. -/
def Workspace.mapM [Monad m] (f : Nat → α → m β) (w : Workspace α) : m (Workspace β) := do
  let root ← f 0 w.root
  let mut packages : Array (Pkg β) := #[]
  for p in w.packages do
    let file ← f (packages.size + 1) p.file
    packages := packages.push ⟨p.id, p.path, p.aliases, file⟩
  return { root, aliases := w.aliases, packages }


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

/-! A parsed map: the root table and the package entries in file order. -/
structure Map where
  root : Array Alias
  entries : Array Entry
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
`map ::= "(" "deps" root package* ")"` and `root ::= "(" "root" aliases ")"`. Slice 5a has no
extern entries. A token after the map expects the end of the file.
-/
def mapForm : MapP Map := do
  lpar "`(`"
  keyword "deps"
  lpar "`(`"
  keyword "root"
  let root ← aliasTable
  rpar
  let entries ← elems packageEntry
  match ← peek with
  | some _ => expected "the end of the file"
  | none => return { root, entries }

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

/-! The order of the keys of "Second package entry": the name, the version, then the source. -/
def keyCompare (a b : String × String × String) : Ordering :=
  (compare a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2))

/-!
Step 3 of pass 0: the entries in file order. Each entry checks "Index order", "Package name",
"Version form", and "Path out of the root", then "Second package entry".
-/
def checkEntries (m : Map) : Except Error Unit := do
  let mut seen : Std.TreeMap (String × String × String) Nat keyCompare := {}
  for (e, k) in m.entries.toList.zipIdx do
    unless e.index == k do throw ⟨.S023, e.indexPos, indexOrderText e.index k⟩
    unless nameForm e.name do throw ⟨.S023, e.namePos, packageNameText e.name⟩
    unless versionForm e.version do
      throw ⟨.S023, e.versionPos, versionFormText e.version e.name⟩
    unless pathForm e.path do throw ⟨.S023, e.pathPos, rootPathText e.path⟩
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
Step 5 of pass 0: the cycle check. The walk starts at the root table, then at each package that
it did not visit yet, in index order. The aliases name existing entries after step 4.
-/
def checkCycle (m : Map) : Except Error Unit := do
  let n := m.entries.size
  let fuel := 2 * (n + 2) + m.root.size + m.entries.foldl (fun s e => s + e.aliases.size) 0
  let none' := Array.replicate n false
  let mut w ← walk m fuel { stack := #[(none, 0)], visited := none', onStack := none' }
  for i in [0:n] do
    unless w.visited[i]! do
      w ← walk m fuel { stack := #[(some i, 0)], visited := w.visited.set! i true,
                        onStack := w.onStack.set! i true }

/-!
Steps 2 to 5 of pass 0 (section 6.2). First come the syntax and the entries in file order. Then
come the alias tables in file order, the root table first, and then the cycle check. Step 1 and
step 6 are the usage errors of the files, and step 7 is `checkDigests`.
-/
def check (text : String) : Except Error Map := do
  let m ← parseMap text
  checkEntries m
  checkTable m.entries.size "root" m.root
  for e in m.entries do
    checkTable m.entries.size e.name e.aliases
  checkCycle m
  return m

/-! Step 7 of pass 0: the digest of the bytes of each file, in index order. -/
def checkDigests (m : Map) (bytes : Array ByteArray) : Except Error Unit := do
  for (e, b) in m.entries.zip bytes do
    let c := Sha256.hex (Sha256.hash b)
    unless c == e.digest do throw ⟨.S023, e.digestPos, digestText e.path c e.digest⟩

/-! The ordered alias table of the aliases `as`. -/
def aliasMap (as : Array Alias) : Aliases :=
  as.foldl (fun t a => t.insert a.name a.index) {}

/-! The workspace of a checked map with the content of the root and of each package file. -/
def workspace (m : Map) (root : α) (files : Array α) : Workspace α :=
  { root, aliases := aliasMap m.root,
    packages := (m.entries.zip files).map fun (e, f) =>
      (⟨⟨e.name, e.version, e.source, e.digest⟩, e.path, aliasMap e.aliases, f⟩ : Pkg α) }

end Silicon.Source.Package
