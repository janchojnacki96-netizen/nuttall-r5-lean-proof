import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept111To113Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept111To113_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 111 ≤ row.1.lastRank →
      row.1.firstRank ≤ 113 → row.1.cutoffHundredths ≤ 160 := by native_decide
private theorem upperExcept111To113_cutoff : checkScalarCutoffIndex 160 24 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_111_to_113_except {r : ℕ}
    (hlo : 111 ≤ r) (hhi : r ≤ 113) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 111) (by decide : 113 < 650) hlo hhi (by decide : 24 ≤ 12835)
    upperExcept111To113_cutoff
    (fun row hm ha hb => upperExcept111To113_cover row hm (hlo.trans hb) (ha.trans hhi))
    [18,19,20,21,22,23,24] upperExcept111To113_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept111To113.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept111To113_band18_checked
  · exact upperExcept111To113.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept111To113_band19_checked
  · exact upperExcept111To113.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept111To113_band20_checked
  · exact upperExcept111To113.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept111To113_band21_checked
  · exact upperExcept111To113.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept111To113_band22_checked
  · exact upperExcept111To113.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept111To113_band23_checked
  · exact upperExcept111To113.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept111To113_band24_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_111_to_113_except {r : ℕ}
    (hlo : 111 ≤ r) (hhi : r ≤ 113) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_111_to_113_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_111_to_113_except
end Nuttall
