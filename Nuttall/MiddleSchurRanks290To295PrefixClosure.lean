import Nuttall.MiddleSchurCoarsePrefixTransport
import Nuttall.MiddleSchurUpperPrefix290To295Candidate
import Nuttall.MiddleSchurFastBandSound

namespace Nuttall

private theorem coarse290To295_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 290 ≤ row.1.lastRank →
      row.1.firstRank ≤ 295 → row.1.cutoffHundredths ≤ 186 := by
  native_decide

private theorem coarse290To295_cutoff : checkScalarCutoffIndex 186 41 = true := by
  native_decide

/-- Strict signs on the whole half-axis for ranks 290 to 295. -/
theorem signRegularWronskians_two_mul_of_rank_290_to_295 {r : ℕ}
    (hlo : 290 ≤ r) (hhi : r ≤ 295) : signRegularWronskians (2*r) r :=
  signRegularWronskians_two_mul_of_coarsePrefix
    (by decide : 33 ≤ 290) (by decide : 295 < 650) hlo hhi (by decide : 41 ≤ 12835)
    coarse290To295_cutoff
    (fun row hm ha hb => coarse290To295_cover row hm (hlo.trans hb) (ha.trans hhi))
    upperPrefix290To295_coarse_checked
    (fun u hu _ huK hno =>
      upperPrefix290To295.soundFastBand (by decide) hlo hhi (by decide) (by decide)
        hu huK hno upperPrefix290To295_last_checked)

theorem kernelIntegrationOrder_le_two_mul_of_rank_290_to_295 {r : ℕ}
    (hlo : 290 ≤ r) (hhi : r ≤ 295) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_290_to_295 hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_290_to_295
end Nuttall
