import Nuttall.MomentXiRiemannCoefficients
import W5.PhiPositivity
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Nuttall

open Complex MeasureTheory Set

/-- The nonnegative even coefficients in the integral formula for centered xi. -/
noncomputable def xiIntegralEvenCoeff (j : ℕ) : ℝ :=
  8 * 4^j * (∫ t in Ioi (0 : ℝ), t^(2*j) * W5.Phi t) / ((2*j).factorial : ℝ)

theorem xiIntegralEvenCoeff_nonneg (j : ℕ) : 0 ≤ xiIntegralEvenCoeff j := by
  have hI : 0 ≤ ∫ t in Ioi (0 : ℝ), t^(2*j) * W5.Phi t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    exact mul_nonneg (pow_nonneg ht'.le _) (W5.Phi_pos t ht'.le).le
  unfold xiIntegralEvenCoeff
  positivity

/-- The centered even moment series is absolutely summable for every
complex argument. This does not yet identify its complex sum with xi. -/
theorem summable_norm_xiIntegralEvenSeries (z : ℂ) :
    Summable (fun j : ℕ => ‖(xiIntegralEvenCoeff j : ℂ) * z^(2*j)‖) := by
  have h : Summable (fun j : ℕ => xiIntegralEvenCoeff j * ‖z‖^(2*j)) :=
    Complex.summable_ofReal.mp (hasSum_riemannXiRegularized_even_moments ‖z‖).summable
  convert h using 1
  funext j
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (xiIntegralEvenCoeff_nonneg j)]

theorem summable_xiIntegralEvenSeries (z : ℂ) :
    Summable (fun j : ℕ => (xiIntegralEvenCoeff j : ℂ) * z^(2*j)) :=
  (summable_norm_xiIntegralEvenSeries z).of_norm

#print axioms summable_norm_xiIntegralEvenSeries
#print axioms summable_xiIntegralEvenSeries

end Nuttall
