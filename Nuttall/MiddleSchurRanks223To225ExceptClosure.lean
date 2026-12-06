import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept223To225Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept223To225_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 223 ≤ row.1.lastRank →
      row.1.firstRank ≤ 225 → row.1.cutoffHundredths ≤ 179 := by native_decide
private theorem upperExcept223To225_cutoff : checkScalarCutoffIndex 179 35 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_223_to_225_except {r : ℕ}
    (hlo : 223 ≤ r) (hhi : r ≤ 225) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 223) (by decide : 225 < 650) hlo hhi (by decide : 35 ≤ 12835)
    upperExcept223To225_cutoff
    (fun row hm ha hb => upperExcept223To225_cover row hm (hlo.trans hb) (ha.trans hhi))
    [32,33,34,35] upperExcept223To225_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he
  · exact upperExcept223To225.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept223To225_band32_checked
  · exact upperExcept223To225.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept223To225_band33_checked
  · exact upperExcept223To225.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept223To225_band34_checked
  · exact upperExcept223To225.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept223To225_band35_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_223_to_225_except {r : ℕ}
    (hlo : 223 ≤ r) (hhi : r ≤ 225) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_223_to_225_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_223_to_225_except
end Nuttall
