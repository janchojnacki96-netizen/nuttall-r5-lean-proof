import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept202To204Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept202To204_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 202 ≤ row.1.lastRank →
      row.1.firstRank ≤ 204 → row.1.cutoffHundredths ≤ 176 := by native_decide
private theorem upperExcept202To204_cutoff : checkScalarCutoffIndex 176 33 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_202_to_204_except {r : ℕ}
    (hlo : 202 ≤ r) (hhi : r ≤ 204) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 202) (by decide : 204 < 650) hlo hhi (by decide : 33 ≤ 12835)
    upperExcept202To204_cutoff
    (fun row hm ha hb => upperExcept202To204_cover row hm (hlo.trans hb) (ha.trans hhi))
    [30,31,32,33] upperExcept202To204_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he
  · exact upperExcept202To204.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept202To204_band30_checked
  · exact upperExcept202To204.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept202To204_band31_checked
  · exact upperExcept202To204.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept202To204_band32_checked
  · exact upperExcept202To204.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept202To204_band33_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_202_to_204_except {r : ℕ}
    (hlo : 202 ≤ r) (hhi : r ≤ 204) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_202_to_204_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_202_to_204_except
end Nuttall
