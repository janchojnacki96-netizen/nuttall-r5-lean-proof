import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept229To231Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept229To231_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 229 ≤ row.1.lastRank →
      row.1.firstRank ≤ 231 → row.1.cutoffHundredths ≤ 179 := by native_decide
private theorem upperExcept229To231_cutoff : checkScalarCutoffIndex 179 35 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_229_to_231_except {r : ℕ}
    (hlo : 229 ≤ r) (hhi : r ≤ 231) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 229) (by decide : 231 < 650) hlo hhi (by decide : 35 ≤ 12835)
    upperExcept229To231_cutoff
    (fun row hm ha hb => upperExcept229To231_cover row hm (hlo.trans hb) (ha.trans hhi))
    [33,34,35] upperExcept229To231_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he
  · exact upperExcept229To231.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept229To231_band33_checked
  · exact upperExcept229To231.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept229To231_band34_checked
  · exact upperExcept229To231.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept229To231_band35_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_229_to_231_except {r : ℕ}
    (hlo : 229 ≤ r) (hhi : r ≤ 231) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_229_to_231_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_229_to_231_except
end Nuttall
