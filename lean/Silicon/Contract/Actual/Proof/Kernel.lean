-- SPDX-License-Identifier: Apache-2.0
import Silicon.Contract.Actual.Kernel
import Silicon.Core.Kernel.Proof.Widths
import Silicon.Core.Kernel.Proof.Deps

/-!
`checkK` is sound: it gives `WellFormed`, and `check_complete` then gives `accepts`. The kernel thus
never reduces the elaboration. An actual module imports this module and proves `accepts` from
`checkK` by `decide +kernel`. `silicon-check` does not import it.
-/
namespace Silicon.Contract.Actual

open Silicon.Core.Kernel

theorem checkK_sound {d : Core.Design} {σ : Schema} (h : checkK d σ = true) :
    accepts d σ = true := by
  simp only [checkK, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hf⟩, hn⟩, hr⟩, hc⟩, hco⟩, hw⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩, h12⟩, h13⟩ :=
    h
  have names := namesOk_sound hn
  have wf : Core.WellFormed d :=
    ⟨names, resolvedOk_sound names hr, widthsOk_sound names hw, (Core.Check.e005_spec d).mp h5,
      (Core.Check.e006_spec d).mp h6, (Core.Check.e007_spec d).mp h7,
      combinationalOk_sound names h8, clocksOk_sound names hc, hierarchyOk_sound h10,
      connectionsOk_sound names hco, (Core.Check.e012_spec d).mp h12,
      (Core.Check.e013_spec d).mp h13⟩
  obtain ⟨t, ht⟩ := Core.check_complete d wf
  unfold accepts
  rw [hx, hf, ht]
  rfl

end Silicon.Contract.Actual
