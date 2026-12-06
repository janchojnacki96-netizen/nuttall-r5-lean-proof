import Nuttall.MomentXiComplexSeries
import Nuttall.MomentSectorXiBridge

namespace Nuttall

open Complex

/-- The normalized analytic function whose elementary symmetric
coefficients occur in the sector calculation. -/
noncomputable def xiNormalizedSquare (z : ℂ) : ℂ :=
  ((riemannXiEvenCoefficient 0:ℝ):ℂ)⁻¹ * xiIntegralSquaredSeries.sum z

theorem xiIntegralEvenCoeff_eq_riemannXiEvenCoefficient (j : ℕ) :
    xiIntegralEvenCoeff j = riemannXiEvenCoefficient j := by
  rw [riemannXiEvenCoefficient,thetaEvenMoment,if_neg (not_lt.mpr (Int.natCast_nonneg j))]
  simp only [Int.toNat_natCast,xiIntegralEvenCoeff]
  ring

theorem xiIntegralSquaredSeries_sum_zero :
    xiIntegralSquaredSeries.sum 0 = (riemannXiEvenCoefficient 0:ℂ) := by
  change FormalMultilinearSeries.ofScalarsSum (fun j => (xiIntegralEvenCoeff j:ℂ)) 0 = _
  rw [FormalMultilinearSeries.ofScalarsSum_zero,xiIntegralEvenCoeff_eq_riemannXiEvenCoefficient,
    smul_eq_mul,mul_one]

/-- At every complex square the normalized series equals the actual
centered xi divided by its value at the center. -/
theorem xiNormalizedSquare_apply_sq (z : ℂ) :
    xiNormalizedSquare (z^2) = riemannXiRegularized (1/2+z)/riemannXiRegularized (1/2) := by
  have H := xiIntegralSquaredSeries_eq_centered 0
  rw [zero_pow (by decide : (2:ℕ)≠0),add_zero,xiIntegralSquaredSeries_sum_zero] at H
  rw [xiNormalizedSquare,xiIntegralSquaredSeries_eq_centered,H]
  calc
    _ = riemannXiRegularized (1/2+z)*(riemannXiRegularized (1/2))⁻¹ := mul_comm _ _
    _ = _ := (div_eq_mul_inv _ _).symm

/-- The genuine normalized xi has precisely the scalar formal series
consumed by the coefficientwise determinant limit. -/
theorem xiNormalizedSquare_hasFPowerSeries :
    HasFPowerSeriesAt xiNormalizedSquare
      (FormalMultilinearSeries.ofScalars ℂ
        (fun j => ((riemannXiEvenCoefficient j/riemannXiEvenCoefficient 0:ℝ):ℂ))) 0 := by
  let c : ℂ := ((riemannXiEvenCoefficient 0:ℝ):ℂ)⁻¹
  have hR : 0<xiIntegralSquaredSeries.radius := by
    rw [xiIntegralSquaredSeries_radius]
    exact ENNReal.zero_lt_top
  have H := (xiIntegralSquaredSeries.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt.const_smul (c:=c)
  have he : c • xiIntegralSquaredSeries =
      FormalMultilinearSeries.ofScalars ℂ
        (fun j => ((riemannXiEvenCoefficient j/riemannXiEvenCoefficient 0:ℝ):ℂ)) := by
    rw [xiIntegralSquaredSeries,← FormalMultilinearSeries.ofScalars_smul]
    congr 1
    funext j
    rw [Pi.smul_apply,smul_eq_mul,xiIntegralEvenCoeff_eq_riemannXiEvenCoefficient,Complex.ofReal_div]
    dsimp [c]
    rw [div_eq_mul_inv,mul_comm]
  rw [he] at H
  exact H

#print axioms xiNormalizedSquare_apply_sq
#print axioms xiNormalizedSquare_hasFPowerSeries

end Nuttall
