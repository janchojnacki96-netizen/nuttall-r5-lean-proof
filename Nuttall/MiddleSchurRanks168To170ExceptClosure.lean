import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept168To170Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept168To170_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 168 ≤ row.1.lastRank →
      row.1.firstRank ≤ 170 → row.1.cutoffHundredths ≤ 171 := by native_decide
private theorem upperExcept168To170_cutoff : checkScalarCutoffIndex 171 30 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_168_to_170_except {r : ℕ}
    (hlo : 168 ≤ r) (hhi : r ≤ 170) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 168) (by decide : 170 < 650) hlo hhi (by decide : 30 ≤ 12835)
    upperExcept168To170_cutoff
    (fun row hm ha hb => upperExcept168To170_cover row hm (hlo.trans hb) (ha.trans hhi))
    [25,26,27,28,29,30] upperExcept168To170_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he
  · exact upperExcept168To170.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept168To170_band25_checked
  · exact upperExcept168To170.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept168To170_band26_checked
  · exact upperExcept168To170.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept168To170_band27_checked
  · exact upperExcept168To170.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept168To170_band28_checked
  · exact upperExcept168To170.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept168To170_band29_checked
  · exact upperExcept168To170.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept168To170_band30_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_168_to_170_except {r : ℕ}
    (hlo : 168 ≤ r) (hhi : r ≤ 170) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_168_to_170_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_168_to_170_except
end Nuttall
