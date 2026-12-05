import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept211To213Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept211To213_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 211 ≤ row.1.lastRank →
      row.1.firstRank ≤ 213 → row.1.cutoffHundredths ≤ 177 := by native_decide
private theorem upperExcept211To213_cutoff : checkScalarCutoffIndex 177 34 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_211_to_213_except {r : ℕ}
    (hlo : 211 ≤ r) (hhi : r ≤ 213) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 211) (by decide : 213 < 650) hlo hhi (by decide : 34 ≤ 12835)
    upperExcept211To213_cutoff
    (fun row hm ha hb => upperExcept211To213_cover row hm (hlo.trans hb) (ha.trans hhi))
    [31,32,33,34] upperExcept211To213_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he
  · exact upperExcept211To213.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept211To213_band31_checked
  · exact upperExcept211To213.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept211To213_band32_checked
  · exact upperExcept211To213.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept211To213_band33_checked
  · exact upperExcept211To213.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept211To213_band34_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_211_to_213_except {r : ℕ}
    (hlo : 211 ≤ r) (hhi : r ≤ 213) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_211_to_213_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_211_to_213_except
end Nuttall
