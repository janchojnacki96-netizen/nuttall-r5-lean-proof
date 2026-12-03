import Nuttall.PhiBargmannFiniteCoefficientMass
import Nuttall.PhiBargmannEnergyNormalization
import Nuttall.PhiBargmannCoupledMass

namespace Nuttall

open scoped ENNReal BigOperators

/-- Finite Gaussian Bessel estimate for the factorial-normalized
coefficients of the manuscript's two-variable exponential. -/
theorem bargmann_finite_normalizedEnergy_le (A B C : ℝ) (hC : |C| < 1)
    (S : Finset (ℕ × ℕ)) :
    (∑ i ∈ S, ‖bargmannNormalizedCoefficient A B C i‖^2) ≤
      bargmannGaussianExpectation A B C := by
  have H := bargmann_finiteCoefficient_gaussianMass A B C S
  simp_rw [bargmann_energy_normalization] at H
  rw [bargmannComplexGaussian_lintegral_coordinates,bargmann_coupledPair_lintegral A B C hC,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.mul_sum] at H
  have hmass : 0 ≤ bargmannGaussianExpectation A B C := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hC
    rw [bargmannGaussianExpectation_eq A B C hC]
    have hn : 0 < 1-C^2 := by
      have P := mul_pos (show 0 < 1-C by linarith) (show 0 < 1+C by linarith)
      nlinarith only [P]
    positivity
  have HH := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hmass)).mp H
  exact le_of_mul_le_mul_left HH (sq_pos_of_pos Real.pi_pos)

#print axioms bargmann_finite_normalizedEnergy_le

end Nuttall
