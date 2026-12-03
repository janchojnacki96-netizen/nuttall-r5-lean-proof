import Nuttall.MiddleSchurCoarseBlockTransport
import Nuttall.MiddleSchurCoarseProbe304To306

namespace Nuttall

private theorem coarse304To306_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 304 ≤ row.1.lastRank →
      row.1.firstRank ≤ 306 → row.1.cutoffHundredths ≤ 187 := by
  native_decide

private theorem coarse304To306_cutoff : checkScalarCutoffIndex 187 42 = true := by
  native_decide

/-- Strict signs on the whole half-axis for ranks 304 to 306. -/
theorem signRegularWronskians_two_mul_of_rank_304_to_306 {r : ℕ}
    (hlo : 304 ≤ r) (hhi : r ≤ 306) : signRegularWronskians (2*r) r :=
  signRegularWronskians_two_mul_of_coarseBlock
    (by decide : 33 ≤ 304) (by decide : 306 < 650) hlo hhi (by decide : 42 ≤ 12835)
    coarse304To306_cutoff
    (fun row hm ha hb => coarse304To306_cover row hm (hlo.trans hb) (ha.trans hhi))
    middleSchurCoarseProbe304To306_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_304_to_306 {r : ℕ}
    (hlo : 304 ≤ r) (hhi : r ≤ 306) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_304_to_306 hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_304_to_306
end Nuttall
