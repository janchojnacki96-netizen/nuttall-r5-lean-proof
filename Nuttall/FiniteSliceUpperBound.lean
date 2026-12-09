import Nuttall.FiniteSliceTailRatio
import Nuttall.ShiftedMomentEvaluationPositivity

namespace Nuttall

/-- The central Wronskians and the checked relative tail imply the signed
Wronskians at level 2r throughout the t half-line. -/
theorem signRegularWronskians_two_mul_of_finiteSlice_valid (row : FiniteSliceCutoff)
    (hcheck : row.Valid) {r : ℕ}
    (hr₂ : 2 ≤ r) (hrS : r ≤ row.lastRank)
    (hkn : ∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r → k < 2*r-p →
      ∀ u : ℝ, 0 < u → u ≤ row.cutoff → 0 < shiftedMomentWronskian (2*r-p) k u)
    (hoff : ∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r →
      ∀ u : ℝ, 0 < u → u ≤ row.cutoff →
      (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) →
      0 < shiftedMomentWronskian (2*r-p) k u) : signRegularWronskians (2*r) r := by
  have hB : 0 < row.cutoff := zero_lt_one.trans_le hcheck.1
  intro p hp hpr t ht
  apply signed_wronskian_pos_of_relative_orthant_tail_at_cutoff hp hpr ht hB
    (shiftedOrthantIntegrand_central_sign_of_evaluation_at_cutoff
      (shiftedMoment_evaluation_det_pos_of_wronskians_at_cutoff hr₂ hkn hoff p hp hpr) (thetaScale t))
  refine ⟨(p:ℝ)/(4*(row.lastRank:ℝ)), ?_,
    shiftedOrthant_finite_relative_tail_le_of_valid row hcheck
      hr₂ hp hpr hrS ht⟩
  have hpc : (p:ℝ) ≤ row.lastRank := by exact_mod_cast hpr.trans hrS
  have hS : 0 < (row.lastRank:ℝ) := by exact_mod_cast (show 0 < row.lastRank by omega)
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < 4*row.lastRank)).2
  linarith

theorem signRegularWronskians_two_mul_of_finiteSlice (row : FiniteSliceCutoff)
    (hcheck : checkFiniteSliceCutoff row = true) {r : ℕ}
    (hr₂ : 2 ≤ r) (hrS : r ≤ row.lastRank)
    (hkn : ∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r → k < 2*r-p →
      ∀ u : ℝ, 0 < u → u ≤ row.cutoff → 0 < shiftedMomentWronskian (2*r-p) k u)
    (hoff : ∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r →
      ∀ u : ℝ, 0 < u → u ≤ row.cutoff →
      (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) →
      0 < shiftedMomentWronskian (2*r-p) k u) : signRegularWronskians (2*r) r :=
  signRegularWronskians_two_mul_of_finiteSlice_valid row (finiteSliceCutoff_sound hcheck)
    hr₂ hrS hkn hoff

end Nuttall
