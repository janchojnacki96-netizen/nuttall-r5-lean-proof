import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept226To228Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept226To228_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 226 ≤ row.1.lastRank →
      row.1.firstRank ≤ 228 → row.1.cutoffHundredths ≤ 179 := by native_decide
private theorem upperExcept226To228_cutoff : checkScalarCutoffIndex 179 35 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_226_to_228_except {r : ℕ}
    (hlo : 226 ≤ r) (hhi : r ≤ 228) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 226) (by decide : 228 < 650) hlo hhi (by decide : 35 ≤ 12835)
    upperExcept226To228_cutoff
    (fun row hm ha hb => upperExcept226To228_cover row hm (hlo.trans hb) (ha.trans hhi))
    [33,34,35] upperExcept226To228_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he
  · exact upperExcept226To228.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept226To228_band33_checked
  · exact upperExcept226To228.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept226To228_band34_checked
  · exact upperExcept226To228.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept226To228_band35_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_226_to_228_except {r : ℕ}
    (hlo : 226 ≤ r) (hhi : r ≤ 228) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_226_to_228_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_226_to_228_except
end Nuttall
