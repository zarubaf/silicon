-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
The kernel replay of the built modules (contracts spec, section 8.2), as `lean4checker` does. The
replay adds each declaration of a module with the kernel, in an environment of exactly the
modules that the module imports. A declaration that the kernel rejects fails the replay at its
name. The replay adds the declarations in the order of their dependencies, so a declaration comes
after each declaration that it names. The `.olean` file stores its declarations in the order of a
hash map, not in the order of their dependencies. The constructors and the recursors come from the
kernel, and the replay compares them with those of the file.

The axiom audit (section 8.5) collects the axioms of the closure of a set of constants, as
`#print axioms` does.
-/
namespace Silicon.Source.Certify

/-! A failed replay: the declaration that the kernel rejects, and the message of the kernel. -/
structure ReplayFail where
  name : Lean.Name
  detail : String

/-!
The state of a replay: the environment, the declarations to add, the names that the kernel checks,
and the added names. A declaration outside `verify` passed the replay of its own module already,
so the replay adds it without a second check.
-/
structure Replay where
  env : Lean.Kernel.Environment
  pending : Std.HashMap Lean.Name Lean.ConstantInfo
  verify : Lean.NameSet
  added : Lean.NameSet := {}

abbrev ReplayM := StateT Replay (ExceptT ReplayFail IO)

/-! The text of a kernel exception. -/
def kernelText (e : Lean.Kernel.Exception) : IO String :=
  (e.toMessageData {}).toString

/-! The names that `d` adds. An inductive type adds its constructors and its recursors. -/
def declNames : Lean.Declaration → List Lean.Name
  | .inductDecl _ _ types _ =>
    types.flatMap fun t => t.name :: Lean.mkRecName t.name :: t.ctors.map (·.name)
  | .mutualDefnDecl defs => defs.map (·.name)
  | d => d.getNames

/-!
Adds the declaration `d` of the name `n` with the kernel, with its check if `verify` has `n`. A
name that the environment holds already fails, so no built declaration can shadow another
constant, also when the replay adds it without a check.
-/
def addChecked (n : Lean.Name) (d : Lean.Declaration) : ReplayM Unit := do
  let s ← get
  if let some m := (declNames d).find? fun m => (s.env.find? m).isSome then
    throw ⟨m, "the environment holds this name already"⟩
  let r := if s.verify.contains n then s.env.addDecl {} d else s.env.addDeclWithoutChecking d
  match r with
  | .ok env => set { s with env }
  | .error e => throw ⟨n, ← kernelText e⟩

/-! The constants that the type and the value of a declaration name. -/
def ConstantRefs (c : Lean.ConstantInfo) : Array Lean.Name :=
  let value := match c with
    | .defnInfo v => v.value.getUsedConstants
    | .thmInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | _ => #[]
  c.type.getUsedConstants ++ value

/-!
The constructor or the recursor of the file equals the one of the kernel. It has the same kind
and the same type. A recursor also has the same rules.
-/
def sameGenerated (file kernel : Lean.ConstantInfo) : Bool :=
  match file, kernel with
  | .ctorInfo a, .ctorInfo b =>
    a.type == b.type && a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams &&
      a.numFields == b.numFields && a.isUnsafe == b.isUnsafe && a.levelParams == b.levelParams
  | .recInfo a, .recInfo b =>
    a.type == b.type && a.all == b.all && a.numParams == b.numParams &&
      a.numIndices == b.numIndices && a.numMotives == b.numMotives &&
      a.numMinors == b.numMinors && a.k == b.k && a.isUnsafe == b.isUnsafe &&
      a.levelParams == b.levelParams &&
      a.rules.map (fun r => (r.ctor, r.nfields, r.rhs)) ==
        b.rules.map (fun r => (r.ctor, r.nfields, r.rhs))
  | _, _ => false

mutual
  /-- Adds the declaration `n` after the declarations that it names. -/
  partial def ensure (n : Lean.Name) : ReplayM Unit := do
    let s ← get
    if s.added.contains n then return
    let some c := s.pending.get? n | return
    -- The kernel makes a constructor or a recursor with its inductive type, which can come later
    -- in the file. The inductive type marks it as added after the compare.
    let generated (types : List Lean.Name) : ReplayM Unit := do
      for t in types do ensure t
      unless (← get).added.contains n do
        throw ⟨n, "the file declares it without its inductive type"⟩
    match c with
    | .ctorInfo v => generated [v.induct]
    | .recInfo v => generated v.all
    | _ => modify fun s => { s with added := s.added.insert n }
    match c with
    | .inductInfo v => addInductive n v
    | .ctorInfo _ | .recInfo _ => pure ()
    | .defnInfo v =>
      if v.safety == .safe then
        for r in ConstantRefs c do ensure r
        addChecked n (.defnDecl v)
      else
        let defs := v.all.filterMap fun m => match s.pending.get? m with
          | some (.defnInfo w) => some w
          | _ => none
        for m in v.all do modify fun s => { s with added := s.added.insert m }
        for w in defs do
          for r in ConstantRefs (.defnInfo w) do ensure r
        addChecked n (.mutualDefnDecl defs)
    | .thmInfo v =>
      for r in ConstantRefs c do ensure r
      addChecked n (.thmDecl v)
    | .opaqueInfo v =>
      for r in ConstantRefs c do ensure r
      addChecked n (.opaqueDecl v)
    | .axiomInfo v =>
      for r in ConstantRefs c do ensure r
      addChecked n (.axiomDecl v)
    | .quotInfo _ => addChecked n .quotDecl

  /--
  Adds the inductive types of the block of `n` with the kernel. Then it compares each
  constructor and each recursor of the file with the one that the kernel made.
  -/
  partial def addInductive (n : Lean.Name) (v : Lean.InductiveVal) : ReplayM Unit := do
    let s ← get
    let mut types : List Lean.InductiveType := []
    let mut ctorInfos : Array Lean.ConstantInfo := #[]
    for m in v.all do
      let some (.inductInfo w) := s.pending.get? m
        | throw ⟨m, "the inductive block is not whole"⟩
      let mut ctors : List Lean.Constructor := []
      for k in w.ctors do
        let some (.ctorInfo cv) := s.pending.get? k | throw ⟨k, "a constructor is missing"⟩
        ctors := ctors ++ [⟨k, cv.type⟩]
        ctorInfos := ctorInfos.push (.ctorInfo cv)
      types := types ++ [⟨m, w.type, ctors⟩]
    let block := v.all ++ (ctorInfos.map (·.name)).toList
    for m in block do modify fun s => { s with added := s.added.insert m }
    for t in types do
      for r in t.type.getUsedConstants do
        unless block.contains r do ensure r
      for k in t.ctors do
        for r in k.type.getUsedConstants do
          unless block.contains r do ensure r
    addChecked n (.inductDecl v.levelParams v.numParams types v.isUnsafe)
    let env := (← get).env
    let recs := (← get).pending.toList.filterMap fun (m, c) => match c with
      | .recInfo r => if r.all.any (v.all.contains ·) then some m else none
      | _ => none
    for m in (ctorInfos.map (·.name)).toList ++ recs do
      modify fun s => { s with added := s.added.insert m }
      let some file := (← get).pending.get? m | continue
      match env.find? m with
      | some kernel =>
        unless sameGenerated file kernel do throw ⟨m, "it differs from the one of the kernel"⟩
      | none => throw ⟨m, "the kernel makes no such declaration"⟩
end

/-!
Replays the declarations of the modules `mods` in the environment `env` with the kernel. `mods`
come in build order, and the declarations of a module in the order of its file. The kernel checks
the declarations of the module `mods[check]`. The result is the environment with each
declaration, or the first declaration that fails.
-/
def replay (env : Lean.Kernel.Environment) (mods : Array Lean.ModuleData) (check : Option Nat) :
    IO (Except ReplayFail Lean.Kernel.Environment) := do
  let verify := match check.bind (mods[·]?) with
    | some d => d.constants.foldl (·.insert ·.name) {}
    | none => {}
  let pending : Std.HashMap Lean.Name Lean.ConstantInfo :=
    mods.foldl (fun m d => d.constants.foldl (fun m c => m.insert c.name c) m) {}
  let run : ReplayM Unit := mods.forM fun d => d.constants.forM fun c => ensure c.name
  match ← (run.run { env, pending, verify }).run with
  | .ok ((), s) => return .ok s.env
  | .error e => return .error e

/-!
The axiom audit (section 8.5): `axiomsOf` gives the axioms of the closure of the constants `roots`
in `env`, in the byte order of their names. The walk follows the type and the value of each
constant, and the constructors of an inductive type, as `#print axioms` does.
-/
partial def axiomVisit (env : Lean.Kernel.Environment) (n : Lean.Name)
    (st : Lean.NameSet × Array Lean.Name) : Lean.NameSet × Array Lean.Name :=
  if st.1.contains n then st else
  let st := (st.1.insert n, st.2)
  let visitAll (rs : Array Lean.Name) st := rs.foldl (fun st r => axiomVisit env r st) st
  match env.find? n with
  | some c@(.axiomInfo _) =>
    let st := visitAll c.type.getUsedConstants st
    (st.1, st.2.push n)
  | some (.inductInfo v) => visitAll v.ctors.toArray (visitAll v.type.getUsedConstants st)
  | some c => visitAll (ConstantRefs c) st
  | none => st

def axiomsOf (env : Lean.Kernel.Environment) (roots : List Lean.Name) : Array Lean.Name :=
  let (_, xs) := roots.foldl (fun st r => axiomVisit env r st) ({}, #[])
  xs.qsort fun a b => a.toString (escape := false) < b.toString (escape := false)

end Silicon.Source.Certify
