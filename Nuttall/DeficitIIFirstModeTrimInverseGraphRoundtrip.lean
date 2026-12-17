import Nuttall.DeficitIIFirstModeExactNativeTrimSupport

namespace Nuttall.DeficitII
open Set Complex Nuttall.DeficitI TruncatedDeformation LensCommonCollar
noncomputable section
set_option autoImplicit false

/-- Every point of the exact native trim rounds back to the same sorted graph point and supported inverse parameter. -/
theorem native_trim_inverse_roundtrip_on_sorted_graph
    {l r lo hi α β : ℝ} (point : ℝ→ℂ) (X inv : ℝ→ℝ) (S : Set ℝ)
    (hα : lo<α) (hαβ : α≤β) (hβ : β<hi)
    :
    let f := fun s => (point s).im
    ( StrictMonoOn f (Icc l r) ∨ StrictAntiOn f (Icc l r)) →
    ( ∀ t∈Ioo lo hi, inv t∈Ioo l r ∧ f (inv t)=t ∧
      point (inv t)=cartPoint (X t) t ∧ inv t∈S) →
    ∀ s∈uIcc (inv α) (inv β), f s∈Icc α β ∧ inv (f s)=s ∧
      point s=cartPoint (X (f s)) (f s) ∧ s∈S := by
  intro f hMon hInv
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
  obtain ⟨hk,hEq,hPoint,hS⟩ := hInv (f s) ⟨hα.trans_le hsB.1,hsB.2.trans_lt hβ⟩
  have hInj : Set.InjOn f (Icc l r) := hMon.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hBack := hInj (Ioo_subset_Icc_self hk) hsC hEq
  exact ⟨hsB,hBack,by simpa only [hBack] using hPoint,hBack ▸ hS⟩

end
end Nuttall.DeficitII
