-- SPDX-License-Identifier: Apache-2.0
/-!
The packages of slice 5 (section 9.7 of the front-end spec). This module holds the package token
of a serialization (section 7.1).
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

end Silicon.Source.Package
