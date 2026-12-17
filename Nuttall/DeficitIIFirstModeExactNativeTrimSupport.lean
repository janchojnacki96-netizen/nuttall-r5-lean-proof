import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP

namespace Nuttall.DeficitII
open Set
noncomputable section
set_option autoImplicit false

/-- An exact inverse whose values lie on the source certifies the entire
native interval between the trimmed endpoints, in either orientation.
Only heights inside the original open band are used. -/
theorem native_trim_support_of_inverse_height
    {l r lo hi α β : ℝ} (f inv : ℝ → ℝ) (S : Set ℝ)
    (hα : lo<α) (hαβ : α≤β) (hβ : β<hi)
    (hMon : StrictMonoOn f (Icc l r) ∨ StrictAntiOn f (Icc l r))
    (hInv : ∀ t∈Ioo lo hi, inv t∈Ioo l r ∧ f (inv t)=t ∧ inv t∈S) :
    uIcc (inv α) (inv β) ⊆ S := by
  obtain ⟨ha,hfa,_⟩ := hInv α ⟨hα,hαβ.trans_lt hβ⟩
  obtain ⟨hb,hfb,_⟩ := hInv β ⟨hα.trans_le hαβ,hβ⟩
  intro s hs
  change s∈Icc (min (inv α) (inv β)) (max (inv α) (inv β)) at hs
  have hsI : s∈Ioo l r := ⟨(lt_min ha.1 hb.1).trans_le hs.1,hs.2.trans_lt (max_lt ha.2 hb.2)⟩
  have haC := Ioo_subset_Icc_self ha
  have hbC := Ioo_subset_Icc_self hb
  have hsC := Ioo_subset_Icc_self hsI
  have hsB : f s∈Icc α β := by
    rcases le_total (inv α) (inv β) with hab|hba
    · rw [min_eq_left hab,max_eq_right hab] at hs
      rcases hMon with hm|hm
      · exact ⟨hfa ▸ hm.monotoneOn haC hsC hs.1,hfb ▸ hm.monotoneOn hsC hbC hs.2⟩
      · have h₁ := hm.antitoneOn haC hsC hs.1
        have h₂ := hm.antitoneOn hsC hbC hs.2
        rw [hfa] at h₁
        rw [hfb] at h₂
        exact ⟨hαβ.trans h₂,h₁.trans hαβ⟩
    · rw [min_eq_right hba,max_eq_left hba] at hs
      rcases hMon with hm|hm
      · have h₁ := hm.monotoneOn hbC hsC hs.1
        have h₂ := hm.monotoneOn hsC haC hs.2
        rw [hfb] at h₁
        rw [hfa] at h₂
        exact ⟨hαβ.trans h₁,h₂.trans hαβ⟩
      · exact ⟨hfa ▸ hm.antitoneOn hsC haC hs.2,hfb ▸ hm.antitoneOn hbC hsC hs.1⟩
  obtain ⟨hk,hEq,hS⟩ := hInv (f s) ⟨hα.trans_le hsB.1,hsB.2.trans_lt hβ⟩
  have hInj : Set.InjOn f (Icc l r) := hMon.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hBack := hInj (Ioo_subset_Icc_self hk) hsC hEq
  exact hBack ▸ hS

end
end Nuttall.DeficitII
