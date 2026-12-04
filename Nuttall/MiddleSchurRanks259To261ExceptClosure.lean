import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept259To261Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept259To261_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 259 ≤ row.1.lastRank →
      row.1.firstRank ≤ 261 → row.1.cutoffHundredths ≤ 183 := by native_decide
private theorem upperExcept259To261_cutoff : checkScalarCutoffIndex 183 38 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_259_to_261_except {r : ℕ}
    (hlo : 259 ≤ r) (hhi : r ≤ 261) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 259) (by decide : 261 < 650) hlo hhi (by decide : 38 ≤ 12835)
    upperExcept259To261_cutoff
    (fun row hm ha hb => upperExcept259To261_cover row hm (hlo.trans hb) (ha.trans hhi))
    [37,38] upperExcept259To261_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he
  · exact upperExcept259To261.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept259To261_band37_checked
  · exact upperExcept259To261.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept259To261_band38_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_259_to_261_except {r : ℕ}
    (hlo : 259 ≤ r) (hhi : r ≤ 261) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_259_to_261_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_259_to_261_except
end Nuttall
