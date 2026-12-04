import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept208To210Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept208To210_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 208 ≤ row.1.lastRank →
      row.1.firstRank ≤ 210 → row.1.cutoffHundredths ≤ 177 := by native_decide
private theorem upperExcept208To210_cutoff : checkScalarCutoffIndex 177 34 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_208_to_210_except {r : ℕ}
    (hlo : 208 ≤ r) (hhi : r ≤ 210) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 208) (by decide : 210 < 650) hlo hhi (by decide : 34 ≤ 12835)
    upperExcept208To210_cutoff
    (fun row hm ha hb => upperExcept208To210_cover row hm (hlo.trans hb) (ha.trans hhi))
    [30,31,32,33,34] upperExcept208To210_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept208To210.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept208To210_band30_checked
  · exact upperExcept208To210.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept208To210_band31_checked
  · exact upperExcept208To210.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept208To210_band32_checked
  · exact upperExcept208To210.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept208To210_band33_checked
  · exact upperExcept208To210.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept208To210_band34_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_208_to_210_except {r : ℕ}
    (hlo : 208 ≤ r) (hhi : r ≤ 210) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_208_to_210_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_208_to_210_except
end Nuttall
