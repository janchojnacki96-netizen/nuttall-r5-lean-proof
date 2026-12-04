import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept276To278Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept276To278_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 276 ≤ row.1.lastRank →
      row.1.firstRank ≤ 278 → row.1.cutoffHundredths ≤ 184 := by native_decide
private theorem upperExcept276To278_cutoff : checkScalarCutoffIndex 184 39 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_276_to_278_except {r : ℕ}
    (hlo : 276 ≤ r) (hhi : r ≤ 278) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 276) (by decide : 278 < 650) hlo hhi (by decide : 39 ≤ 12835)
    upperExcept276To278_cutoff
    (fun row hm ha hb => upperExcept276To278_cover row hm (hlo.trans hb) (ha.trans hhi))
    [39] upperExcept276To278_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  exact upperExcept276To278.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept276To278_band39_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_276_to_278_except {r : ℕ}
    (hlo : 276 ≤ r) (hhi : r ≤ 278) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_276_to_278_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_276_to_278_except
end Nuttall
