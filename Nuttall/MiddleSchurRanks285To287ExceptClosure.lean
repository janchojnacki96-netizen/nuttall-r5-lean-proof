import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept285To287Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept285To287_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 285 ≤ row.1.lastRank →
      row.1.firstRank ≤ 287 → row.1.cutoffHundredths ≤ 185 := by native_decide
private theorem upperExcept285To287_cutoff : checkScalarCutoffIndex 185 40 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_285_to_287_except {r : ℕ}
    (hlo : 285 ≤ r) (hhi : r ≤ 287) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 285) (by decide : 287 < 650) hlo hhi (by decide : 40 ≤ 12835)
    upperExcept285To287_cutoff
    (fun row hm ha hb => upperExcept285To287_cover row hm (hlo.trans hb) (ha.trans hhi))
    [40] upperExcept285To287_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  exact upperExcept285To287.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept285To287_band40_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_285_to_287_except {r : ℕ}
    (hlo : 285 ≤ r) (hhi : r ≤ 287) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_285_to_287_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_285_to_287_except
end Nuttall
