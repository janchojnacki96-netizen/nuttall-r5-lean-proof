import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept241To243Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept241To243_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 241 ≤ row.1.lastRank →
      row.1.firstRank ≤ 243 → row.1.cutoffHundredths ≤ 181 := by native_decide
private theorem upperExcept241To243_cutoff : checkScalarCutoffIndex 181 37 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_241_to_243_except {r : ℕ}
    (hlo : 241 ≤ r) (hhi : r ≤ 243) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 241) (by decide : 243 < 650) hlo hhi (by decide : 37 ≤ 12835)
    upperExcept241To243_cutoff
    (fun row hm ha hb => upperExcept241To243_cover row hm (hlo.trans hb) (ha.trans hhi))
    [35,36,37] upperExcept241To243_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he
  · exact upperExcept241To243.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept241To243_band35_checked
  · exact upperExcept241To243.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept241To243_band36_checked
  · exact upperExcept241To243.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept241To243_band37_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_241_to_243_except {r : ℕ}
    (hlo : 241 ≤ r) (hhi : r ≤ 243) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_241_to_243_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_241_to_243_except
end Nuttall
