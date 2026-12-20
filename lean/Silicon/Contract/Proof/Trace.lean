-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract

/-!
The meaning of a certificate (contracts spec, section 7). Take a reset step from any actual
state. Then the actual outputs equal the outputs of the specification on each list of inputs
that the specification allows. `silicon-check` does not import this module.
-/
namespace Silicon.Contract

variable {σ : Schema}

/-! From states in `R`, the two runs give equal outputs on each allowed list of inputs. -/
theorem Cycle.run_eq {S : Spec σ} {A : Machine σ} (c : Cycle S A) (is : List σ.Input) :
    ∀ (a : A.State) (s : S.State), c.R a s → S.allows s is → A.run a is = S.run s is := by
  induction is with
  | nil => intro _ _ _ _; rfl
  | cons i is ih =>
    intro a s hr h
    simp only [Spec.allows] at h
    simp only [Machine.run, Spec.run]
    rw [c.output a s i hr h.1, ih _ _ (c.preserve a s i hr h.1) h.2]

/-! The claim of a certificate: equal outputs after the reset step (contracts spec, section 7). -/
theorem Cycle.trace {S : Spec σ} {A : Machine σ} (c : Cycle S A)
    (a : A.State) (r : σ.Input) (hr : σ.Reset r)
    (is : List σ.Input) (h : S.allows S.start is) :
    A.run (A.next a r) is = S.run S.start is :=
  c.run_eq is _ _ (c.reset_actual a r hr) h

end Silicon.Contract
