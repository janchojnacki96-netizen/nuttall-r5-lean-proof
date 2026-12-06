import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept153To155Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept153To155_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 153 ≤ row.1.lastRank →
      row.1.firstRank ≤ 155 → row.1.cutoffHundredths ≤ 169 := by native_decide
private theorem upperExcept153To155_cutoff : checkScalarCutoffIndex 169 29 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_153_to_155_except {r : ℕ}
    (hlo : 153 ≤ r) (hhi : r ≤ 155) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 153) (by decide : 155 < 650) hlo hhi (by decide : 29 ≤ 12835)
    upperExcept153To155_cutoff
    (fun row hm ha hb => upperExcept153To155_cover row hm (hlo.trans hb) (ha.trans hhi))
    [23,24,25,26,27,28,29] upperExcept153To155_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept153To155.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept153To155_band23_checked
  · exact upperExcept153To155.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept153To155_band24_checked
  · exact upperExcept153To155.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept153To155_band25_checked
  · exact upperExcept153To155.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept153To155_band26_checked
  · exact upperExcept153To155.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept153To155_band27_checked
  · exact upperExcept153To155.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept153To155_band28_checked
  · exact upperExcept153To155.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept153To155_band29_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_153_to_155_except {r : ℕ}
    (hlo : 153 ≤ r) (hhi : r ≤ 155) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_153_to_155_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_153_to_155_except
end Nuttall
