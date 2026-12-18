import Nuttall.DeficitIOuterLog

/-! Part I, §§4, 7: give the existing outer-log Cauchy estimate its
physical sphere budget from a lower clearance in the scaled Mellin
variable. No new logarithm branch or Stirling proof is used. -/
namespace Nuttall.DeficitI.OuterLog

open Complex Set Metric
open Nuttall.DeficitI.OuterWeight

noncomputable section

/-- Rational, Gamma-ratio, and full Dirichlet-series corrections,
respectively bounded by 1/L, 64/L, and the geometric zeta tail. -/
def physicalCorrectionBudget (L : ℝ) : ℝ :=
  65/L+(2:ℝ)^((3-L)/2)

/-- The quantitative numerator of the existing Cauchy estimate; this
uses actual factor errors, not the coarser closeness-to-one threshold. -/
theorem physical_factor_error_sum_le {d L : ℝ} {w : ℂ}
    (hL : 128 ≤ L) (hw : L ≤ d*w.re) :
    ‖ratFactor d w - 1‖ + ‖zetaFactor d w - 1‖ + ‖gammaFactor d w - 1‖ ≤
      physicalCorrectionBudget L := by
  let z : ℂ := (d:ℂ)*w
  let s : ℂ := (1+z)/2
  let v : ℂ := z/4
  have hLpos : 0 < L := by linarith
  have hz : L ≤ z.re := by
    simpa [z,Complex.mul_re] using hw
  have hzn : L ≤ ‖z‖ := hz.trans (Complex.re_le_norm _)
  have hr : ‖ratFactor d w-1‖ ≤ 1/L := by
    change ‖1-z⁻¹-1‖ ≤ 1/L
    rw [show (1:ℂ)-z⁻¹-1 = -z⁻¹ by ring, norm_neg,norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hLpos hzn
  have hs : (1+L)/2 ≤ s.re := by
    unfold s
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      Complex.add_re,Complex.one_re]
    linarith only [hz]
  have hζ : ‖zetaFactor d w-1‖ ≤ (2:ℝ)^((3-L)/2) := by
    change ‖riemannZeta s-1‖ ≤ _
    exact (zeta_tail_bound (by linarith only [hs,hL])).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs]))
  have hv : L/4 ≤ v.re := by
    unfold v
    rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]
    linarith only [hz]
  have hvn := hv.trans (Complex.re_le_norm v)
  have hΓ : ‖gammaFactor d w-1‖ ≤ 64/L := by
    change ‖gammaRatio v-1‖ ≤ _
    refine (gammaRatio_error (by linarith only [hv,hL]) (by linarith only [hvn,hL])).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 16) (by positivity) hvn).trans_eq
      (by ring)
  unfold physicalCorrectionBudget
  linarith only [hr,hζ,hΓ,show (1:ℝ)/L+64/L=65/L by ring]

/-- At the center this is the actual branch-safe sum of the three
principal correction logs; no principal log of their product is taken. -/
theorem correctionLog_norm_le_of_scaled_clearance {d L : ℝ} {w : ℂ}
    (hd : 0 < d) (hL : 128 ≤ L) (hw : L ≤ d*w.re) :
    ‖correctionLog d w‖ ≤ (3/2:ℝ)*physicalCorrectionBudget L :=
  (correctionLog_norm_le hd (hL.trans hw)).trans
    (mul_le_mul_of_nonneg_left (physical_factor_error_sum_le hL hw) (by norm_num))

/-- The good scaled lower clearance on the covering disk supplies the
entire sphere hypothesis of the already verified Cauchy adapter. -/
theorem weightLog_deriv_le_of_scaled_clearance {d r L : ℝ} {w : ℂ}
    (hd : 0 < d) (hr : 0 < r) (hL : 128 ≤ L) (hmargin : L ≤ d*(w.re-r)) :
    ‖deriv (weightLog d) w‖ ≤
      (7/4:ℝ)/‖w‖ + (3/2:ℝ)*physicalCorrectionBudget L/r := by
  refine weightLog_deriv_le hd hr (hL.trans hmargin) ?_
  intro v hv
  have hΔ : w.re-v.re ≤ r := by
    rw [← Complex.sub_re]
    exact (Complex.re_le_norm _).trans (by
      rw [← dist_eq_norm,dist_comm]
      exact (mem_sphere.mp hv).le)
  exact physical_factor_error_sum_le hL
    (hmargin.trans (mul_le_mul_of_nonneg_left (by linarith only [hΔ]) hd.le))

/-- If the tube itself has left edge a−Cρ, use the guard a−(C+1)ρ to
take Cauchy disks of radius ρ. The leading log still contributes the
explicit term (7/4)/|w|. -/
theorem weightLog_deriv_le_on_physical_tube
    {d a C ρ L : ℝ} {w : ℂ}
    (hd : 0 < d) (hρ : 0 < ρ) (hL : 128 ≤ L)
    (hmargin : L ≤ d*(a-(C+1)*ρ)) (hw : a-C*ρ ≤ w.re) :
    ‖deriv (weightLog d) w‖ ≤
      (7/4:ℝ)/‖w‖ + (3/2:ℝ)*physicalCorrectionBudget L/ρ :=
  weightLog_deriv_le_of_scaled_clearance hd hρ hL
    (hmargin.trans (mul_le_mul_of_nonneg_left (by linarith only [hw]) hd.le))

end
end Nuttall.DeficitI.OuterLog
