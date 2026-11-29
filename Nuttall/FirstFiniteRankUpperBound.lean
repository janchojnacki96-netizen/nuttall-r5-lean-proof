import Nuttall.FiniteScalarFirstBlock
import Nuttall.FiniteSliceTailRatio
import Nuttall.ShiftedMomentEvaluationPositivity
import Nuttall.ReverseSignRegularity

namespace Nuttall

private def firstFiniteSliceCutoff : FiniteSliceCutoff := ⟨1450,1504,229,8285520⟩

private theorem firstFiniteSliceCutoff_checked : checkFiniteSliceCutoff firstFiniteSliceCutoff = true := by
  decide +kernel

/-- The initial intermediate rank blocks of Theorem 4.1,
including the complement of the central cube. -/
theorem signRegularWronskians_two_mul_of_firstFiniteRankBlock {r : ℕ}
    (hr : 1450 ≤ r) (hrS : r ≤ 1504) : signRegularWronskians (2*r) r := by
  have hr₂ : 2 ≤ r := by omega
  have hB : 0 < firstFiniteSliceCutoff.cutoff := by
    norm_num [firstFiniteSliceCutoff, FiniteSliceCutoff.cutoff]
  have hkn (p k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) (hL : k < 2*r-p)
      (u : ℝ) (hu : 0 < u) (huB : u ≤ firstFiniteSliceCutoff.cutoff) :
      0 < shiftedMomentWronskian (2*r-p) k u :=
    shiftedMomentWronskian_pos_at_knots_of_firstScalarBlock hr hk hkp hpr hL hu huB
  have hoff (p k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
      (u : ℝ) (hu : 0 < u) (huB : u ≤ firstFiniteSliceCutoff.cutoff)
      (hne : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
      0 < shiftedMomentWronskian (2*r-p) k u :=
    shiftedMomentWronskian_pos_of_firstScalarBlock hr hk hkp hpr hu huB hne
  intro p hp hpr t ht
  apply signed_wronskian_pos_of_relative_orthant_tail_at_cutoff hp hpr ht hB
    (shiftedOrthantIntegrand_central_sign_of_evaluation_at_cutoff
      (shiftedMoment_evaluation_det_pos_of_wronskians_at_cutoff hr₂ hkn hoff p hp hpr) (thetaScale t))
  refine ⟨(p:ℝ)/(4*(firstFiniteSliceCutoff.lastRank:ℝ)), ?_,
    shiftedOrthant_finite_relative_tail_le firstFiniteSliceCutoff firstFiniteSliceCutoff_checked
      hr₂ hp hpr hrS ht⟩
  have hpc : (p:ℝ) ≤ 1504 := by exact_mod_cast hpr.trans hrS
  change (p:ℝ)/(4*1504) < 1/2
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 4*1504)).2
  linarith

theorem kernelIntegrationOrder_le_two_mul_of_firstFiniteRankBlock {r : ℕ}
    (hr : 1450 ≤ r) (hrS : r ≤ 1504) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_firstFiniteRankBlock hr hrS).strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_of_firstFiniteRankBlock
#print axioms kernelIntegrationOrder_le_two_mul_of_firstFiniteRankBlock

end Nuttall
