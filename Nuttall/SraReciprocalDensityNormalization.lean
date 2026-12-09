import Nuttall.LaplaceDensityReciprocalCoefficients

namespace Nuttall

open MeasureTheory Set

/-- Normalizing the denominator at zero preserves analyticity and produces
the reciprocal of the probability-density transform. The input coefficient
formula is kept explicit; this lemma does not identify a specific density. -/
theorem analyticDensity_normalizeDenominator
    (a : ℕ → ℝ) {F f : ℝ → ℝ} (hF : AnalyticAt ℝ F 0)
    (hF₀ : 0 < F 0) {ε : ℝ}
    (hL : ∀ s ∈ Ioo (0:ℝ) ε, weightedLaplaceDensity f 0 s = F 0 / F s)
    (hcoeff : ∀ k, normalizedDerivZero F k = 8*4^k*a k) :
    let G : ℝ → ℝ := fun s => (F 0)⁻¹ * F s
    AnalyticAt ℝ G 0 ∧ G 0 = 1 ∧
      (∀ s ∈ Ioo (0:ℝ) ε, weightedLaplaceDensity f 0 s = (G s)⁻¹) ∧
      (∀ k, normalizedDerivZero G k = (8 / F 0)*4^k*a k) ∧
      (8 / F 0)*a 0 = 1 := by
  dsimp only
  refine ⟨analyticAt_const.mul hF, inv_mul_cancel₀ hF₀.ne', ?_, ?_, ?_⟩
  · intro s hs
    rw [hL s hs, mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]
  · intro k
    have H := hcoeff k
    unfold normalizedDerivZero at H ⊢
    rw [iteratedDeriv_const_mul (F 0)⁻¹ hF.contDiffAt, mul_div_assoc, H]
    ring
  · have H := hcoeff 0
    simp [normalizedDerivZero] at H
    rw [div_eq_mul_inv, mul_right_comm, ← H, mul_inv_cancel₀ hF₀.ne']

#print axioms analyticDensity_normalizeDenominator

end Nuttall
