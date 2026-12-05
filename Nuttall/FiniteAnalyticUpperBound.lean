import Nuttall.FiniteScalarUpperBound
import Nuttall.FiniteAnalyticRankCertificates
import Nuttall.LargeRankUpperBound

namespace Nuttall

/-- Theorem 4.1 on the 17 blocks between the scalar replay and the
unbounded analytic estimate. -/
theorem signRegularWronskians_two_mul_of_analyticRankBlocks {r : ℕ}
    (hlo : 16405453 ≤ r) (hhi : r < 10^11) : signRegularWronskians (2*r) r := by
  obtain ⟨row, hrow, hr, hrS, hcheck⟩ := exists_preprintFiniteSliceCutoff (by omega) hhi
  obtain ⟨hR, hB, hscore⟩ := preprintAnalyticRankCertificate_sound hrow (hlo.trans hrS)
  have hcentral (u : ℝ) (hu : 0 < u) (hub : u ≤ row.cutoff) : CentralWronskians r u := by
    by_cases hK : lastActiveTheta u < 12835
    · exact preprintScalarRankBlock_completedPrefix hlo hu hK
    · have hm {p k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) :=
        finiteAnalytic_symmetric_margin hR hr hk hkp hpr hu hub hB (by omega) hscore
      refine ⟨?_, ?_⟩
      · intro p k hk hkp hpr hL
        exact shiftedMomentWronskian_pos_at_knots_of_symmetric_margin hL (by omega) hu
          (hm hk hkp hpr)
      · intro p k hk hkp hpr hoff
        exact shiftedMomentWronskian_pos_of_symmetric_margin (by omega) hu hoff (hm hk hkp hpr)
  refine signRegularWronskians_two_mul_of_finiteSlice row hcheck (by omega) hrS ?_ ?_
  · intro p k hk hkp hpr hL u hu hub
    exact (hcentral u hu hub).1 p k hk hkp hpr hL
  · intro p k hk hkp hpr u hu hub hoff
    exact (hcentral u hu hub).2 p k hk hkp hpr hoff

theorem kernelIntegrationOrder_le_two_mul_of_analyticRankBlocks {r : ℕ}
    (hlo : 16405453 ≤ r) (hhi : r < 10^11) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_analyticRankBlocks hlo hhi).strictReverseSignRegular.reverseSignRegular

theorem signRegularWronskians_two_mul_of_rank_ge_1450 {r : ℕ}
    (hr : 1450 ≤ r) : signRegularWronskians (2*r) r := by
  by_cases h : r < 16405453
  · exact signRegularWronskians_two_mul_of_scalarRankBlocks hr h
  · by_cases h' : r < 10^11
    · exact signRegularWronskians_two_mul_of_analyticRankBlocks (le_of_not_gt h) h'
    · exact signRegularWronskians_two_mul_of_large_rank (le_of_not_gt h')

theorem kernelIntegrationOrder_le_two_mul_of_rank_ge_1450 {r : ℕ}
    (hr : 1450 ≤ r) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_ge_1450 hr).strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_of_analyticRankBlocks
#print axioms kernelIntegrationOrder_le_two_mul_of_analyticRankBlocks
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_ge_1450

end Nuttall
