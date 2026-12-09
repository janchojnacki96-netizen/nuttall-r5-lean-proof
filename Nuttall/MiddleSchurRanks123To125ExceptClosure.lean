import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept123To125Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept123To125_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 123 ≤ row.1.lastRank →
      row.1.firstRank ≤ 125 → row.1.cutoffHundredths ≤ 163 := by native_decide
private theorem upperExcept123To125_cutoff : checkScalarCutoffIndex 163 26 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_123_to_125_except {r : ℕ}
    (hlo : 123 ≤ r) (hhi : r ≤ 125) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 123) (by decide : 125 < 650) hlo hhi (by decide : 26 ≤ 12835)
    upperExcept123To125_cutoff
    (fun row hm ha hb => upperExcept123To125_cover row hm (hlo.trans hb) (ha.trans hhi))
    [20,21,22,23,24,25,26] upperExcept123To125_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept123To125.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept123To125_band20_checked
  · exact upperExcept123To125.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept123To125_band21_checked
  · exact upperExcept123To125.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept123To125_band22_checked
  · exact upperExcept123To125.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept123To125_band23_checked
  · exact upperExcept123To125.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept123To125_band24_checked
  · exact upperExcept123To125.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept123To125_band25_checked
  · exact upperExcept123To125.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept123To125_band26_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_123_to_125_except {r : ℕ}
    (hlo : 123 ≤ r) (hhi : r ≤ 125) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_123_to_125_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_123_to_125_except
end Nuttall
