import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept214To216Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept214To216_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 214 ≤ row.1.lastRank →
      row.1.firstRank ≤ 216 → row.1.cutoffHundredths ≤ 178 := by native_decide
private theorem upperExcept214To216_cutoff : checkScalarCutoffIndex 178 35 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_214_to_216_except {r : ℕ}
    (hlo : 214 ≤ r) (hhi : r ≤ 216) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 214) (by decide : 216 < 650) hlo hhi (by decide : 35 ≤ 12835)
    upperExcept214To216_cutoff
    (fun row hm ha hb => upperExcept214To216_cover row hm (hlo.trans hb) (ha.trans hhi))
    [31,32,33,34,35] upperExcept214To216_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept214To216.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept214To216_band31_checked
  · exact upperExcept214To216.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept214To216_band32_checked
  · exact upperExcept214To216.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept214To216_band33_checked
  · exact upperExcept214To216.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept214To216_band34_checked
  · exact upperExcept214To216.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept214To216_band35_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_214_to_216_except {r : ℕ}
    (hlo : 214 ≤ r) (hhi : r ≤ 216) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_214_to_216_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_214_to_216_except
end Nuttall
