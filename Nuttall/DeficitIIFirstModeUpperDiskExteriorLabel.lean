import Nuttall.DeficitIIFirstModeSaddleExteriorLabel
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation LensCommonCollar
noncomputable section

/-- The parameter of C79 need not be a stationary point to apply its
purely geometric conclusion. Keep the actual physical point. -/
theorem c97_upper_physical_coordinate_surjective (a b : ℝ) (w : ℂ) :
    ∃ z, c18W a b z = w := by
  let t := c18LocalT a b w
  refine ⟨t^(1/2:ℂ),?_⟩
  have ht : (t^(1/2:ℂ))^2 = t := by
    rw [← Complex.cpow_nat_mul]
    norm_num <;> simp
  have hI : I*(-I)=1 := by rw [mul_neg,← pow_two,Complex.I_sq,neg_neg]
  unfold c18W
  rw [ht]
  unfold t c18LocalT
  rw [← mul_assoc,hI,one_mul]
  ring

set_option maxHeartbeats 3200000 in
/-- Preserve the actual exterior label on a closed disk when the
physical center has slack in the C79 cone guards. No alternate lens
or separate choice of chart is made. -/
theorem c97_native_upper_label_none_on_margin_disk
    (stop : D10ActualStoppedContour)
    {e lam B r : ℝ} (S : TempoA16Saddle e lam) (c : ℂ) (χ : ℝ → ℝ)
    {Fc₁ Fc₂ : ℂ → ℂ}
    (C : Chart stop.Q (stop.E true).chart.tip (stop.F true) Fc₁ Fc₂
      (stop.E true).chart.Z (stop.E true).chart.W 1)
    (he : 0 < e) (heSmall : e ≤ 1/48) (hB : 0 < B)
    (hTip : (stop.E true).chart.tip = cartPoint S.a S.b)
    (hUpper : ((stop.E true).chart.Z (-(stop.Q.t₀:ℂ))).im ≤ S.b)
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false ≤ d8ActualStoppedLensSeam stop.E stop.Q true)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hRight : S.a+r < c.re)
    (hShift : c.re-S.a+r ≤ 3*B^2*e^3)
    (hVertical : (B^2/2)*e^2+r ≤ c.im-S.b)
    (hScale : 2*stop.Q.V*stop.Q.C₁*e^6 ≤ B^2/4) :
    ∀ w ∈ closedBall c r,
      d8ActualStoppedOuterLensLabel stop.E stop.Q (e^8) stop.F χ w = none := by
  intro w hw
  have hd : ‖w-c‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hw
  have hRe := (Complex.abs_re_le_norm (w-c)).trans hd
  have hIm := (Complex.abs_im_le_norm (w-c)).trans hd
  rw [Complex.sub_re] at hRe
  rw [Complex.sub_im] at hIm
  obtain ⟨z,hz⟩ := c97_upper_physical_coordinate_surjective S.a S.b w
  have hRight' : S.a < (c18W S.a S.b z).re := by
    rw [hz]
    linarith only [hRight, (abs_le.mp hRe).1]
  have hShift' : (c18W S.a S.b z).re-S.a ≤ 3*B^2*e^3 := by
    rw [hz]
    linarith only [hShift, (abs_le.mp hRe).2]
  have hVert' : (B^2/2)*e^2 ≤ (c18W S.a S.b z).im-S.b := by
    rw [hz]
    linarith only [hVertical, (abs_le.mp hIm).1]
  simpa only [hz] using c79_native_upper_saddle_label_none stop S z χ C
    he heSmall hB hTip hUpper hOrder hSmall hRight' hShift' hVert' hScale

end
end Nuttall.DeficitII
