import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept273To275Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept273To275_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 273 ≤ row.1.lastRank →
      row.1.firstRank ≤ 275 → row.1.cutoffHundredths ≤ 184 := by native_decide
private theorem upperExcept273To275_cutoff : checkScalarCutoffIndex 184 39 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_273_to_275_except {r : ℕ}
    (hlo : 273 ≤ r) (hhi : r ≤ 275) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 273) (by decide : 275 < 650) hlo hhi (by decide : 39 ≤ 12835)
    upperExcept273To275_cutoff
    (fun row hm ha hb => upperExcept273To275_cover row hm (hlo.trans hb) (ha.trans hhi))
    [39] upperExcept273To275_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  exact upperExcept273To275.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept273To275_band39_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_273_to_275_except {r : ℕ}
    (hlo : 273 ≤ r) (hhi : r ≤ 275) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_273_to_275_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_273_to_275_except
end Nuttall
