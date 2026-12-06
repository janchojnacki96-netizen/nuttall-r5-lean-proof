import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept266To268Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept266To268_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 266 ≤ row.1.lastRank →
      row.1.firstRank ≤ 268 → row.1.cutoffHundredths ≤ 183 := by native_decide
private theorem upperExcept266To268_cutoff : checkScalarCutoffIndex 183 38 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_266_to_268_except {r : ℕ}
    (hlo : 266 ≤ r) (hhi : r ≤ 268) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 266) (by decide : 268 < 650) hlo hhi (by decide : 38 ≤ 12835)
    upperExcept266To268_cutoff
    (fun row hm ha hb => upperExcept266To268_cover row hm (hlo.trans hb) (ha.trans hhi))
    [38] upperExcept266To268_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  exact upperExcept266To268.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept266To268_band38_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_266_to_268_except {r : ℕ}
    (hlo : 266 ≤ r) (hhi : r ≤ 268) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_266_to_268_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_266_to_268_except
end Nuttall
