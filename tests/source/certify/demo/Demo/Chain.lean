-- SPDX-License-Identifier: Apache-2.0
import Demo.Status
import Demo.Lib

/-! A contract that reaches the actual module through `Demo.Lib`. The import rule rejects it. -/
namespace Demo

def Chain (w : Nat) := Status w

end Demo
