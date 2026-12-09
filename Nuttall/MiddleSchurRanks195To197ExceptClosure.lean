import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept195To197Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept195To197_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 195 ≤ row.1.lastRank →
      row.1.firstRank ≤ 197 → row.1.cutoffHundredths ≤ 175 := by native_decide
private theorem upperExcept195To197_cutoff : checkScalarCutoffIndex 175 33 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_195_to_197_except {r : ℕ}
    (hlo : 195 ≤ r) (hhi : r ≤ 197) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 195) (by decide : 197 < 650) hlo hhi (by decide : 33 ≤ 12835)
    upperExcept195To197_cutoff
    (fun row hm ha hb => upperExcept195To197_cover row hm (hlo.trans hb) (ha.trans hhi))
    [29,30,31,32,33] upperExcept195To197_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept195To197.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept195To197_band29_checked
  · exact upperExcept195To197.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept195To197_band30_checked
  · exact upperExcept195To197.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept195To197_band31_checked
  · exact upperExcept195To197.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept195To197_band32_checked
  · exact upperExcept195To197.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept195To197_band33_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_195_to_197_except {r : ℕ}
    (hlo : 195 ≤ r) (hhi : r ≤ 197) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_195_to_197_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_195_to_197_except
end Nuttall
