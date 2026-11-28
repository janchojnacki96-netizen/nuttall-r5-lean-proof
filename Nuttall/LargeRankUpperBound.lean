import Nuttall.AnalyticUpperBound
import Nuttall.ShiftLargeRankMargin

namespace Nuttall

/-- Every initial signed Wronskian has the required sign at level 2r
from the quantitative threshold in §4.2. -/
theorem signRegularWronskians_two_mul_of_large_rank {r : ℕ} (hr : 10^11 ≤ r) :
    signRegularWronskians (2*r) r := by
  have hr₂ : 2 ≤ r := by omega
  have hr₄ : 4 ≤ r := by omega
  have hr' : (10:ℝ)^11 ≤ (r:ℝ) := by exact_mod_cast hr
  have hB : 0 < shiftCriticalCutoff r :=
    (by norm_num : (0:ℝ) < 7).trans (shiftCriticalCutoff_large_rank_bounds hr').1
  have hkn (p k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) (hL : k < 2*r-p)
      (u : ℝ) (hu : 0 < u) (huB : u ≤ shiftCriticalCutoff r) :
      0 < shiftedMomentWronskian (2*r-p) k u :=
    shiftedMomentWronskian_pos_at_knots_of_large_rank hr hk hkp hpr hL hu huB
  have hoff (p k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
      (u : ℝ) (hu : 0 < u) (huB : u ≤ shiftCriticalCutoff r)
      (hne : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
      0 < shiftedMomentWronskian (2*r-p) k u :=
    shiftedMomentWronskian_pos_of_large_rank hr hk hkp hpr hu huB hne
  intro p hp hpr t ht
  have hX : Real.pi ≤ thetaScale t := by
    unfold thetaScale
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp (by linarith))
  apply signed_wronskian_pos_of_relative_orthant_tail hp hpr ht hB
    (shiftedOrthantIntegrand_central_sign_of_evaluation
      (shiftedMoment_evaluation_det_pos_of_wronskians hr₂ hkn hoff p hp hpr) (thetaScale t))
  have hη := shiftRelativeTailRatio_mul_lt_quarter hr₄ hpr hX
  exact ⟨_, hη.trans (by norm_num), shiftedOrthant_relative_tail_le hr₂ hp hpr ht hB⟩

/-- The explicit analytic upper bound for all ranks at least 10¹¹. -/
theorem kernelIntegrationOrder_le_two_mul_of_large_rank {r : ℕ} (hr : 10^11 ≤ r) :
    kernelIntegrationOrder r ≤ ((2*r : ℕ) : ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_large_rank hr).strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_of_large_rank
#print axioms kernelIntegrationOrder_le_two_mul_of_large_rank

end Nuttall
