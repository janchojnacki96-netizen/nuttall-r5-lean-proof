import Nuttall.MomentXiSquaredSublinearGrowth
import Nuttall.MomentXiNormalizedSeries
import Nuttall.MomentDeterminantBoundary
import Mathlib.Analysis.Complex.JensenFormula

namespace Nuttall

open Complex Filter Metric Set

/-- The nonzero constant coefficient lets Jensen count every zero
with its analytic multiplicity in the squared variable. -/
theorem xiIntegralSquaredSeries_at_zero_ne_zero : xiIntegralSquaredSeries.sum 0 ≠ 0 := by
  rw [xiIntegralSquaredSeries_sum_zero]
  have h : 0 < riemannXiEvenCoefficient 0 := by
    simpa [riemannXiEvenCoefficient] using
      mul_pos (by norm_num : (0:ℝ)<8) (thetaEvenMoment_pos 0 le_rfl)
  exact ofReal_ne_zero.mpr h.ne'

noncomputable def xiSquaredRadialMajorant (r : ℝ) : ℝ :=
  256*Real.exp ((2*Real.sqrt r+1)*Real.sqrt (2*Real.sqrt r+1))

/-- The squared-variable xi zero count in a radius r is bounded using
the majorant on radius 2r and the explicit value at the origin. -/
theorem xiIntegralSquaredSeries_jensen {r : ℝ} (hr : 0<r) :
    ((∑ᶠ u, MeromorphicOn.divisor xiIntegralSquaredSeries.sum (closedBall 0 r) u : ℤ):ℝ)
      ≤ Real.log (xiSquaredRadialMajorant (2*r)/‖xiIntegralSquaredSeries.sum 0‖) / Real.log 2 := by
  have hr₂ : 0<2*r := by positivity
  have H (z : ℂ) (hz : z∈sphere 0 |2*r|) :
      ‖xiIntegralSquaredSeries.sum z‖≤xiSquaredRadialMajorant (2*r) := by
    have HN : ‖z‖=2*r := by simpa only [mem_sphere,dist_zero_right,abs_of_pos hr₂] using hz
    simpa only [xiSquaredRadialMajorant,HN] using norm_xiIntegralSquaredSeries_le_stretched_exp z
  have hM : 1≤xiSquaredRadialMajorant (2*r) := by
    have E : (1:ℝ)≤Real.exp ((2*Real.sqrt (2*r)+1)*Real.sqrt (2*Real.sqrt (2*r)+1)) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    dsimp only [xiSquaredRadialMajorant]
    linarith only [E]
  have hj := AnalyticOnNhd.sum_divisor_le (c:=(0:ℂ)) (r:=r) (R:=2*r)
    (M:=xiSquaredRadialMajorant (2*r)) (f:=xiIntegralSquaredSeries.sum)
    (by simpa only [abs_of_pos hr] using hr)
    (by rw [abs_of_pos hr,abs_of_pos hr₂]; linarith only [hr]) hM
    (xiIntegralSquaredSeries_analytic.mono (subset_univ _))
    xiIntegralSquaredSeries_at_zero_ne_zero H
  rw [abs_of_pos hr, mul_div_cancel_right₀ _ hr.ne'] at hj
  exact hj

#print axioms xiIntegralSquaredSeries_jensen

end Nuttall
