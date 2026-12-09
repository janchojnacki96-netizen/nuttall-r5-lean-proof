import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept192To194Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept192To194_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 192 ≤ row.1.lastRank →
      row.1.firstRank ≤ 194 → row.1.cutoffHundredths ≤ 175 := by native_decide
private theorem upperExcept192To194_cutoff : checkScalarCutoffIndex 175 33 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_192_to_194_except {r : ℕ}
    (hlo : 192 ≤ r) (hhi : r ≤ 194) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 192) (by decide : 194 < 650) hlo hhi (by decide : 33 ≤ 12835)
    upperExcept192To194_cutoff
    (fun row hm ha hb => upperExcept192To194_cover row hm (hlo.trans hb) (ha.trans hhi))
    [28,29,30,31,32,33] upperExcept192To194_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he
  · exact upperExcept192To194.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept192To194_band28_checked
  · exact upperExcept192To194.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept192To194_band29_checked
  · exact upperExcept192To194.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept192To194_band30_checked
  · exact upperExcept192To194.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept192To194_band31_checked
  · exact upperExcept192To194.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept192To194_band32_checked
  · exact upperExcept192To194.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept192To194_band33_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_192_to_194_except {r : ℕ}
    (hlo : 192 ≤ r) (hhi : r ≤ 194) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_192_to_194_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_192_to_194_except
end Nuttall
