import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept262To265Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept262To265_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 262 ≤ row.1.lastRank →
      row.1.firstRank ≤ 265 → row.1.cutoffHundredths ≤ 183 := by native_decide
private theorem upperExcept262To265_cutoff : checkScalarCutoffIndex 183 38 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_262_to_265_except {r : ℕ}
    (hlo : 262 ≤ r) (hhi : r ≤ 265) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 262) (by decide : 265 < 650) hlo hhi (by decide : 38 ≤ 12835)
    upperExcept262To265_cutoff
    (fun row hm ha hb => upperExcept262To265_cover row hm (hlo.trans hb) (ha.trans hhi))
    [37,38] upperExcept262To265_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he
  · exact upperExcept262To265.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept262To265_band37_checked
  · exact upperExcept262To265.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept262To265_band38_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_262_to_265_except {r : ℕ}
    (hlo : 262 ≤ r) (hhi : r ≤ 265) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_262_to_265_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_262_to_265_except
end Nuttall
