-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract.Actual
import Silicon.Core.Kernel.Widths

/-!
`checkK` is a check of `accepts` in a form that the kernel reduces on a large design (#585). It
runs the cheap list checks, then a check for each rule of `WellFormed`. A rule with a slow pass
has its kernel form from `Silicon.Core.Kernel`, and a cheap rule keeps its pass. `Names` comes
first, because the trees of the other checks are correct only for distinct names. `checkK_sound`
in `Silicon.Contract.Actual.Proof.Kernel` proves that `checkK` is sound for `accepts`. No theorem
states that `checkK` is `true` on each design that `accepts` holds for. Thus the tests and
`just actual` run it on valid designs.
-/
namespace Silicon.Contract.Actual

open Silicon.Core.Kernel

def checkK (d : Core.Design) (σ : Schema) : Bool :=
  noExtern d && fits d σ && namesOk d && resolvedOk d && clocksOk d && connectionsOk d &&
    widthsOk d && (Core.Check.e005 d).isEmpty && (Core.Check.e006 d).isEmpty &&
    (Core.Check.e007 d).isEmpty && combinationalOk d && hierarchyOk d &&
    (Core.Check.e012 d).isEmpty && (Core.Check.e013 d).isEmpty

end Silicon.Contract.Actual
