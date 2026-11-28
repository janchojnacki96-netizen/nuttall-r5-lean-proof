import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

namespace Nuttall

/-- At the cutoff k^(-2/5), the cubic Taylor error multiplied by k
is at most k^(-1/5). -/
theorem phiOscillation_cubic_cutoff {k v : ℝ} (hk : 0 < k)
    (hv : |v| ≤ k^(-2/5:ℝ)) : k*|v|^3 ≤ k^(-1/5:ℝ) := by
  calc
    _ ≤ k*(k^(-2/5:ℝ))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv _) hk.le
    _ = k^(1:ℝ)*(k^(-2/5:ℝ))^3 := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_mul_natCast hk.le, ← Real.rpow_add hk]
      norm_num

/-- Outside the cutoff k^(-2/5), the quadratic loss multiplied by k
is at least k^(1/5). -/
theorem phiOscillation_quadratic_cutoff {k v : ℝ} (hk : 0 < k)
    (hv : k^(-2/5:ℝ) ≤ |v|) : k^(1/5:ℝ) ≤ k*v^2 := by
  calc
    _ = k^(1:ℝ)*(k^(-2/5:ℝ))^2 := by
      rw [← Real.rpow_mul_natCast hk.le, ← Real.rpow_add hk]
      norm_num
    _ = k*(k^(-2/5:ℝ))^2 := by rw [Real.rpow_one]
    _ ≤ _ := by
      rw [← sq_abs v]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hk.le _) hv _) hk.le

/-- The Gaussian integral with the normalization in the local saddle
expansion, including the complex square root. -/
theorem phiOscillation_gaussian_integral {q : ℂ} (hq : 0 < q.re) :
    ∫ x : ℝ, Complex.exp (-(q/2)*(x:ℂ)^2) =
      ((2*(Real.pi:ℂ))/q)^(1/2:ℂ) := by
  have hp : 0 < (q/2).re := by rw [Complex.div_ofNat_re]; positivity
  have qne : q ≠ 0 := by intro h; simp [h] at hq
  rw [integral_gaussian_complex hp]
  congr 1
  field_simp

#print axioms phiOscillation_cubic_cutoff
#print axioms phiOscillation_quadratic_cutoff
#print axioms phiOscillation_gaussian_integral

end Nuttall
