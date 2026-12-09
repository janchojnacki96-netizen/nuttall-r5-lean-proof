import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept135To137Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept135To137_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 135 ≤ row.1.lastRank →
      row.1.firstRank ≤ 137 → row.1.cutoffHundredths ≤ 165 := by native_decide
private theorem upperExcept135To137_cutoff : checkScalarCutoffIndex 165 27 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_135_to_137_except {r : ℕ}
    (hlo : 135 ≤ r) (hhi : r ≤ 137) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 135) (by decide : 137 < 650) hlo hhi (by decide : 27 ≤ 12835)
    upperExcept135To137_cutoff
    (fun row hm ha hb => upperExcept135To137_cover row hm (hlo.trans hb) (ha.trans hhi))
    [21,22,23,24,25,26,27] upperExcept135To137_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept135To137.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept135To137_band21_checked
  · exact upperExcept135To137.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept135To137_band22_checked
  · exact upperExcept135To137.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept135To137_band23_checked
  · exact upperExcept135To137.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept135To137_band24_checked
  · exact upperExcept135To137.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept135To137_band25_checked
  · exact upperExcept135To137.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept135To137_band26_checked
  · exact upperExcept135To137.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept135To137_band27_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_135_to_137_except {r : ℕ}
    (hlo : 135 ≤ r) (hhi : r ≤ 137) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_135_to_137_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_135_to_137_except
end Nuttall
