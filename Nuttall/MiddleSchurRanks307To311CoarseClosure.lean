import Nuttall.MiddleSchurCoarseBlockTransport
import Nuttall.MiddleSchurCoarseProbe307To311

namespace Nuttall

private theorem coarse307To311_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 307 ≤ row.1.lastRank →
      row.1.firstRank ≤ 311 → row.1.cutoffHundredths ≤ 187 := by
  native_decide

private theorem coarse307To311_cutoff : checkScalarCutoffIndex 187 42 = true := by
  native_decide

/-- Strict signs on the whole half-axis for ranks 307 to 311. -/
theorem signRegularWronskians_two_mul_of_rank_307_to_311 {r : ℕ}
    (hlo : 307 ≤ r) (hhi : r ≤ 311) : signRegularWronskians (2*r) r :=
  signRegularWronskians_two_mul_of_coarseBlock
    (by decide : 33 ≤ 307) (by decide : 311 < 650) hlo hhi (by decide : 42 ≤ 12835)
    coarse307To311_cutoff
    (fun row hm ha hb => coarse307To311_cover row hm (hlo.trans hb) (ha.trans hhi))
    middleSchurCoarseProbe307To311_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_307_to_311 {r : ℕ}
    (hlo : 307 ≤ r) (hhi : r ≤ 311) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_307_to_311 hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_307_to_311
end Nuttall
