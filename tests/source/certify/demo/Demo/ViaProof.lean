-- SPDX-License-Identifier: Apache-2.0
import Demo.Proof

/-! A contract module that imports the proof module: the import rule rejects it. -/
namespace Demo

def ViaProof (w : Nat) := Status w

end Demo
