import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept186To188Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept186To188_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 186 ≤ row.1.lastRank →
      row.1.firstRank ≤ 188 → row.1.cutoffHundredths ≤ 174 := by native_decide
private theorem upperExcept186To188_cutoff : checkScalarCutoffIndex 174 32 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_186_to_188_except {r : ℕ}
    (hlo : 186 ≤ r) (hhi : r ≤ 188) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 186) (by decide : 188 < 650) hlo hhi (by decide : 32 ≤ 12835)
    upperExcept186To188_cutoff
    (fun row hm ha hb => upperExcept186To188_cover row hm (hlo.trans hb) (ha.trans hhi))
    [28,29,30,31,32] upperExcept186To188_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept186To188.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept186To188_band28_checked
  · exact upperExcept186To188.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept186To188_band29_checked
  · exact upperExcept186To188.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept186To188_band30_checked
  · exact upperExcept186To188.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept186To188_band31_checked
  · exact upperExcept186To188.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept186To188_band32_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_186_to_188_except {r : ℕ}
    (hlo : 186 ≤ r) (hhi : r ≤ 188) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_186_to_188_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_186_to_188_except
end Nuttall
