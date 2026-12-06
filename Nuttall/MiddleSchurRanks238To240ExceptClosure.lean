import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept238To240Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept238To240_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 238 ≤ row.1.lastRank →
      row.1.firstRank ≤ 240 → row.1.cutoffHundredths ≤ 180 := by native_decide
private theorem upperExcept238To240_cutoff : checkScalarCutoffIndex 180 36 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_238_to_240_except {r : ℕ}
    (hlo : 238 ≤ r) (hhi : r ≤ 240) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 238) (by decide : 240 < 650) hlo hhi (by decide : 36 ≤ 12835)
    upperExcept238To240_cutoff
    (fun row hm ha hb => upperExcept238To240_cover row hm (hlo.trans hb) (ha.trans hhi))
    [34,35,36] upperExcept238To240_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he
  · exact upperExcept238To240.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept238To240_band34_checked
  · exact upperExcept238To240.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept238To240_band35_checked
  · exact upperExcept238To240.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept238To240_band36_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_238_to_240_except {r : ℕ}
    (hlo : 238 ≤ r) (hhi : r ≤ 240) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_238_to_240_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_238_to_240_except
end Nuttall
