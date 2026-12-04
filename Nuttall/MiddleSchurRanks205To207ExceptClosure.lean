import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept205To207Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept205To207_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 205 ≤ row.1.lastRank →
      row.1.firstRank ≤ 207 → row.1.cutoffHundredths ≤ 177 := by native_decide
private theorem upperExcept205To207_cutoff : checkScalarCutoffIndex 177 34 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_205_to_207_except {r : ℕ}
    (hlo : 205 ≤ r) (hhi : r ≤ 207) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 205) (by decide : 207 < 650) hlo hhi (by decide : 34 ≤ 12835)
    upperExcept205To207_cutoff
    (fun row hm ha hb => upperExcept205To207_cover row hm (hlo.trans hb) (ha.trans hhi))
    [30,31,32,33,34] upperExcept205To207_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept205To207.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept205To207_band30_checked
  · exact upperExcept205To207.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept205To207_band31_checked
  · exact upperExcept205To207.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept205To207_band32_checked
  · exact upperExcept205To207.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept205To207_band33_checked
  · exact upperExcept205To207.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept205To207_band34_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_205_to_207_except {r : ℕ}
    (hlo : 205 ≤ r) (hhi : r ≤ 207) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_205_to_207_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_205_to_207_except
end Nuttall
