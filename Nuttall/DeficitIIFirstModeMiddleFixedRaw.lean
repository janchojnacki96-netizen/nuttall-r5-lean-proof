import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIActualStoppedHMiddleOrdinaryRawBank

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensHorizontalOverlap
open Complex Set Filter
open scoped Topology
noncomputable section

/-- Strict middle points away from the three physical abscissae keep a
single label in a full neighborhood. No assumption on the Mellin weight
or on its value at a contour point is needed. -/
theorem firstMode_stopped_H_middle_eventually_fixed_raw
    (stop : D10ActualStoppedContour)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ)
    (coef : Fin p → ℂ) (ell : ℂ) {w : ℂ}
    (hDisk : ∀ tip : Bool, (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖)
    (hMid : w.im ∈ Ioo (d8ActualStoppedLensSeam stop.E stop.Q false)
      (d8ActualStoppedLensSeam stop.E stop.Q true)) :
    let G := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
    ContinuousAt (G false) w.im → ContinuousAt (G true) w.im → ContinuousAt χ w.im →
    w.re ≠ G false w.im → w.re ≠ χ w.im → w.re ≠ G true w.im →
    ∀ᶠ z : ℂ in 𝓝 w, firstModeStoppedH stop q p a b u h R lam d ε ρ χ coef ell z =
      firstModeLipRawRow q p a b u h R lam d ε χ coef ell
        (openedGraphLipRegion (G false) (G true) χ w) z := by
  intro G hL hR hχ h₀ h₁ h₂
  have hRe : ContinuousAt Complex.re w := Complex.continuous_re.continuousAt
  have hIm : ContinuousAt Complex.im w := Complex.continuous_im.continuousAt
  have hL' : ContinuousAt (fun z => G false z.im) w := hL.tendsto.comp hIm.tendsto
  have hR' : ContinuousAt (fun z => G true z.im) w := hR.tendsto.comp hIm.tendsto
  have hC' : ContinuousAt (fun z => χ z.im) w := hχ.tendsto.comp hIm.tendsto
  have cmp {L R : ℂ → ℝ} (hL : ContinuousAt L w) (hR : ContinuousAt R w) (hN : L w ≠ R w) :
      ∀ᶠ z in 𝓝 w, L z < R z ↔ L w < R w := by
    rcases lt_or_gt_of_ne hN with hh | hh
    · exact ((hL.sub hR).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hh))).mono
        fun z hz => iff_of_true (sub_neg.mp hz) hh
    · exact ((hR.sub hL).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hh))).mono
        fun z hz => iff_of_false (not_lt_of_gt (sub_neg.mp hz)) (not_lt_of_gt hh)
  have hLab : ∀ᶠ z in 𝓝 w,
      openedGraphLipRegion (G false) (G true) χ z=openedGraphLipRegion (G false) (G true) χ w := by
    filter_upwards [cmp hRe hL' h₀, cmp hR' hRe h₂.symm, cmp hRe hC' h₁] with z hA hB hC
    simp only [openedGraphLipRegion,hA,hB,hC]
  have hMid' := hIm.tendsto.eventually (isOpen_Ioo.mem_nhds hMid)
  have hD (t : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (stop.E t).ρ < ‖z-(stop.E t).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk t))
  filter_upwards [hLab,hMid',hD false,hD true] with z hl hz h0 h1
  have hDz (t : Bool) : (stop.E t).ρ ≤ ‖z-(stop.E t).chart.tip‖ := by
    cases t
    · exact h0.le
    · exact h1.le
  have hLabel :
      d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ z =
        openedGraphLipRegion (G false) (G true) χ z :=
    d8ActualStoppedOuterLensLabel_middle stop.E stop.Q stop.F ρ χ ⟨hz.1.le,hz.2.le⟩
  rw [firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ coef ell hDz,hLabel,hl]

end
end Nuttall.DeficitII
