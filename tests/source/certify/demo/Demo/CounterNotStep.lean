-- SPDX-License-Identifier: Apache-2.0
import Demo.Kernel
import Silicon.Contract.Proof.Eval
import SiliconActual.«CounterNot$4»

/-!
The steps of the complement counter `CounterNot(4)`, as the kernel evaluates them. The proof
`Demo.CounterNotProof` reaches the actual module only through this module.
-/
namespace Demo.CounterNot

open Silicon.Contract Silicon.Contract.Actual SiliconActual.«CounterNot$4»

kernel_rfl reset : ∀ (a : machine.State) (e : Bool),
  reg.«stored» (evalNext design schema checked a (true, e, ())) = 15#4
kernel_rfl hold : ∀ (a : machine.State),
  reg.«stored» (evalNext design schema checked a (false, false, ())) = reg.«stored» a
kernel_rfl count : ∀ (a : machine.State),
  reg.«stored» (evalNext design schema checked a (false, true, ())) = reg.«stored» a - 1#4
kernel_rfl out : ∀ (a : machine.State) (i : schema.Input), evalOutput design schema checked a i =
  ((BitVec.ofBool (~~~reg.«stored» a == 15#4)).toNat != 0,
    (BitVec.ofNat 4 (~~~reg.«stored» a).toNat, ()))

theorem next_eq : machine.next = evalNext design schema checked :=
  machine_next design schema checked

theorem output_eq : machine.output = evalOutput design schema checked :=
  machine_output design schema checked

end Demo.CounterNot
