import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept141To143Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept141To143_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 141 ≤ row.1.lastRank →
      row.1.firstRank ≤ 143 → row.1.cutoffHundredths ≤ 167 := by native_decide
private theorem upperExcept141To143_cutoff : checkScalarCutoffIndex 167 28 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_141_to_143_except {r : ℕ}
    (hlo : 141 ≤ r) (hhi : r ≤ 143) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 141) (by decide : 143 < 650) hlo hhi (by decide : 28 ≤ 12835)
    upperExcept141To143_cutoff
    (fun row hm ha hb => upperExcept141To143_cover row hm (hlo.trans hb) (ha.trans hhi))
    [22,23,24,25,26,27,28] upperExcept141To143_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept141To143.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept141To143_band22_checked
  · exact upperExcept141To143.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept141To143_band23_checked
  · exact upperExcept141To143.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept141To143_band24_checked
  · exact upperExcept141To143.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept141To143_band25_checked
  · exact upperExcept141To143.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept141To143_band26_checked
  · exact upperExcept141To143.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept141To143_band27_checked
  · exact upperExcept141To143.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept141To143_band28_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_141_to_143_except {r : ℕ}
    (hlo : 141 ≤ r) (hhi : r ≤ 143) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_141_to_143_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_141_to_143_except
end Nuttall
