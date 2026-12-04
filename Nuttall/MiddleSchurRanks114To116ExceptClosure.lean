import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept114To116Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept114To116_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 114 ≤ row.1.lastRank →
      row.1.firstRank ≤ 116 → row.1.cutoffHundredths ≤ 161 := by native_decide
private theorem upperExcept114To116_cutoff : checkScalarCutoffIndex 161 25 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_114_to_116_except {r : ℕ}
    (hlo : 114 ≤ r) (hhi : r ≤ 116) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 114) (by decide : 116 < 650) hlo hhi (by decide : 25 ≤ 12835)
    upperExcept114To116_cutoff
    (fun row hm ha hb => upperExcept114To116_cover row hm (hlo.trans hb) (ha.trans hhi))
    [18,19,20,21,22,23,24,25] upperExcept114To116_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he | he
  · exact upperExcept114To116.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept114To116_band18_checked
  · exact upperExcept114To116.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept114To116_band19_checked
  · exact upperExcept114To116.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept114To116_band20_checked
  · exact upperExcept114To116.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept114To116_band21_checked
  · exact upperExcept114To116.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept114To116_band22_checked
  · exact upperExcept114To116.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept114To116_band23_checked
  · exact upperExcept114To116.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept114To116_band24_checked
  · exact upperExcept114To116.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept114To116_band25_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_114_to_116_except {r : ℕ}
    (hlo : 114 ≤ r) (hhi : r ≤ 116) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_114_to_116_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_114_to_116_except
end Nuttall
