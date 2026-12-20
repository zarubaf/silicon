-- SPDX-License-Identifier: Apache-2.0
/-!
The outputs of the counter as the actual machine gives them, for a count `x` of width 4. The
machine maps the 1-bit `full` to a `Bool` through its number, and `value` through its number.
-/
namespace Demo

theorem counterView (x : BitVec 4) :
    ((BitVec.ofBool (x == 15#4)).toNat != 0, (BitVec.ofNat 4 x.toNat, ())) =
      (x == BitVec.allOnes 4, (x, ())) := by
  have h : (15#4 : BitVec 4) = BitVec.allOnes 4 := by decide
  rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  cases x == BitVec.allOnes 4 <;> rfl

end Demo
