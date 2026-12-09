import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept220To222Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept220To222_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 220 ≤ row.1.lastRank →
      row.1.firstRank ≤ 222 → row.1.cutoffHundredths ≤ 178 := by native_decide
private theorem upperExcept220To222_cutoff : checkScalarCutoffIndex 178 35 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_220_to_222_except {r : ℕ}
    (hlo : 220 ≤ r) (hhi : r ≤ 222) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 220) (by decide : 222 < 650) hlo hhi (by decide : 35 ≤ 12835)
    upperExcept220To222_cutoff
    (fun row hm ha hb => upperExcept220To222_cover row hm (hlo.trans hb) (ha.trans hhi))
    [32,33,34,35] upperExcept220To222_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he
  · exact upperExcept220To222.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept220To222_band32_checked
  · exact upperExcept220To222.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept220To222_band33_checked
  · exact upperExcept220To222.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept220To222_band34_checked
  · exact upperExcept220To222.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept220To222_band35_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_220_to_222_except {r : ℕ}
    (hlo : 220 ≤ r) (hhi : r ≤ 222) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_220_to_222_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_220_to_222_except
end Nuttall
