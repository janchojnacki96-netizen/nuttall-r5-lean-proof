import Nuttall.MiddleSchurCoarseBlockTransport
import Nuttall.MiddleSchurCoarseProbe288To289

namespace Nuttall

private theorem coarse288To289_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 288 ≤ row.1.lastRank →
      row.1.firstRank ≤ 289 → row.1.cutoffHundredths ≤ 185 := by
  native_decide

private theorem coarse288To289_cutoff : checkScalarCutoffIndex 185 40 = true := by
  native_decide

/-- Strict signs on the whole half-axis for ranks 288 to 289. -/
theorem signRegularWronskians_two_mul_of_rank_288_to_289 {r : ℕ}
    (hlo : 288 ≤ r) (hhi : r ≤ 289) : signRegularWronskians (2*r) r :=
  signRegularWronskians_two_mul_of_coarseBlock
    (by decide : 33 ≤ 288) (by decide : 289 < 650) hlo hhi (by decide : 40 ≤ 12835)
    coarse288To289_cutoff
    (fun row hm ha hb => coarse288To289_cover row hm (hlo.trans hb) (ha.trans hhi))
    middleSchurCoarseProbe288To289_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_288_to_289 {r : ℕ}
    (hlo : 288 ≤ r) (hhi : r ≤ 289) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_288_to_289 hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_288_to_289
end Nuttall
