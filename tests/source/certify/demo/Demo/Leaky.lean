-- SPDX-License-Identifier: Apache-2.0
import Demo.Status
import SiliconActual.«Counter$4»

/-! A contract module that imports the actual module: the import rule rejects it. -/
namespace Demo

def Leaky (w : Nat) := Status w

end Demo
