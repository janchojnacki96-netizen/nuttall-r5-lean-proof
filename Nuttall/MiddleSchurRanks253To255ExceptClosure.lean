import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept253To255Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept253To255_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 253 ≤ row.1.lastRank →
      row.1.firstRank ≤ 255 → row.1.cutoffHundredths ≤ 182 := by native_decide
private theorem upperExcept253To255_cutoff : checkScalarCutoffIndex 182 38 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_253_to_255_except {r : ℕ}
    (hlo : 253 ≤ r) (hhi : r ≤ 255) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 253) (by decide : 255 < 650) hlo hhi (by decide : 38 ≤ 12835)
    upperExcept253To255_cutoff
    (fun row hm ha hb => upperExcept253To255_cover row hm (hlo.trans hb) (ha.trans hhi))
    [36,37,38] upperExcept253To255_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he
  · exact upperExcept253To255.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept253To255_band36_checked
  · exact upperExcept253To255.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept253To255_band37_checked
  · exact upperExcept253To255.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept253To255_band38_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_253_to_255_except {r : ℕ}
    (hlo : 253 ≤ r) (hhi : r ≤ 255) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_253_to_255_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_253_to_255_except
end Nuttall
