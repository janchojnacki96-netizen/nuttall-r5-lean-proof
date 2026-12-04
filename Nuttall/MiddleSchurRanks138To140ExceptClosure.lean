import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept138To140Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept138To140_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 138 ≤ row.1.lastRank →
      row.1.firstRank ≤ 140 → row.1.cutoffHundredths ≤ 166 := by native_decide
private theorem upperExcept138To140_cutoff : checkScalarCutoffIndex 166 27 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_138_to_140_except {r : ℕ}
    (hlo : 138 ≤ r) (hhi : r ≤ 140) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 138) (by decide : 140 < 650) hlo hhi (by decide : 27 ≤ 12835)
    upperExcept138To140_cutoff
    (fun row hm ha hb => upperExcept138To140_cover row hm (hlo.trans hb) (ha.trans hhi))
    [21,22,23,24,25,26,27] upperExcept138To140_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept138To140.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept138To140_band21_checked
  · exact upperExcept138To140.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept138To140_band22_checked
  · exact upperExcept138To140.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept138To140_band23_checked
  · exact upperExcept138To140.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept138To140_band24_checked
  · exact upperExcept138To140.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept138To140_band25_checked
  · exact upperExcept138To140.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept138To140_band26_checked
  · exact upperExcept138To140.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept138To140_band27_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_138_to_140_except {r : ℕ}
    (hlo : 138 ≤ r) (hhi : r ≤ 140) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_138_to_140_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_138_to_140_except
end Nuttall
