import Nuttall.MiddleSchurCoarsePrefixTransport
import Nuttall.MiddleSchurUpperPrefix301To303Candidate
import Nuttall.MiddleSchurFastBandSound

namespace Nuttall

private theorem coarse301To303_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 301 ≤ row.1.lastRank →
      row.1.firstRank ≤ 303 → row.1.cutoffHundredths ≤ 187 := by
  native_decide

private theorem coarse301To303_cutoff : checkScalarCutoffIndex 187 42 = true := by
  native_decide

/-- Strict signs on the whole half-axis for ranks 301 to 303. -/
theorem signRegularWronskians_two_mul_of_rank_301_to_303 {r : ℕ}
    (hlo : 301 ≤ r) (hhi : r ≤ 303) : signRegularWronskians (2*r) r :=
  signRegularWronskians_two_mul_of_coarsePrefix
    (by decide : 33 ≤ 301) (by decide : 303 < 650) hlo hhi (by decide : 42 ≤ 12835)
    coarse301To303_cutoff
    (fun row hm ha hb => coarse301To303_cover row hm (hlo.trans hb) (ha.trans hhi))
    upperPrefix301To303_coarse_checked
    (fun u hu _ huK hno =>
      upperPrefix301To303.soundFastBand (by decide) hlo hhi (by decide) (by decide)
        hu huK hno upperPrefix301To303_last_checked)

theorem kernelIntegrationOrder_le_two_mul_of_rank_301_to_303 {r : ℕ}
    (hlo : 301 ≤ r) (hhi : r ≤ 303) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_301_to_303 hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_301_to_303
end Nuttall
