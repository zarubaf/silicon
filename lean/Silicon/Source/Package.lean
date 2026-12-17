-- SPDX-License-Identifier: Apache-2.0
import Std.Data.TreeMap

/-!
The packages of slice 5 (section 9.7 of the front-end spec). This module holds the package token
of a serialization (section 7.1) and the workspace.
-/
namespace Silicon.Source.Package

/-!
The package token of a serialization (section 7.1): the root package (`root`) or the prelude
(`prelude`). The root has no `PackageId`.
-/
inductive Token where
  | root
  | prelude
  deriving Repr, DecidableEq, BEq, Inhabited

/-! The text of a token in a serialization. -/
def Token.render : Token → String
  | .root => "root"
  | .prelude => "prelude"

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

/-! The path in the map of the file `file`. The root has no path in the map. -/
def Workspace.path? (w : Workspace α) (file : Nat) : Option String :=
  if file == 0 then none else (w.packages[file - 1]?).map (·.path)

def Workspace.map (f : α → β) (w : Workspace α) : Workspace β :=
  { root := f w.root, aliases := w.aliases,
    packages := w.packages.map fun p => (⟨p.id, p.path, p.aliases, f p.file⟩ : Pkg β) }

/-! Applies `f` to the file index and the content of each file, in index order. -/
def Workspace.mapM [Monad m] (f : Nat → α → m β) (w : Workspace α) : m (Workspace β) := do
  let root ← f 0 w.root
  let mut packages : Array (Pkg β) := #[]
  for p in w.packages do
    let file ← f (packages.size + 1) p.file
    packages := packages.push ⟨p.id, p.path, p.aliases, file⟩
  return { root, aliases := w.aliases, packages }

end Silicon.Source.Package
