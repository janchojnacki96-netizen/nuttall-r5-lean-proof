import Nuttall.MiddleSchurCoarseBlockTransport
import Nuttall.MiddleSchurCoarseProbe296To300

namespace Nuttall

private theorem coarse296To300_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 296 ≤ row.1.lastRank →
      row.1.firstRank ≤ 300 → row.1.cutoffHundredths ≤ 186 := by
  native_decide

private theorem coarse296To300_cutoff : checkScalarCutoffIndex 186 41 = true := by
  native_decide

/-- Strict signs on the whole half-axis for ranks 296 to 300. -/
theorem signRegularWronskians_two_mul_of_rank_296_to_300 {r : ℕ}
    (hlo : 296 ≤ r) (hhi : r ≤ 300) : signRegularWronskians (2*r) r :=
  signRegularWronskians_two_mul_of_coarseBlock
    (by decide : 33 ≤ 296) (by decide : 300 < 650) hlo hhi (by decide : 41 ≤ 12835)
    coarse296To300_cutoff
    (fun row hm ha hb => coarse296To300_cover row hm (hlo.trans hb) (ha.trans hhi))
    middleSchurCoarseProbe296To300_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_296_to_300 {r : ℕ}
    (hlo : 296 ≤ r) (hhi : r ≤ 300) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_296_to_300 hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_296_to_300
end Nuttall
