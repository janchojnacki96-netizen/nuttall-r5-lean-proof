import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept198To200Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept198To200_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 198 ≤ row.1.lastRank →
      row.1.firstRank ≤ 200 → row.1.cutoffHundredths ≤ 176 := by native_decide
private theorem upperExcept198To200_cutoff : checkScalarCutoffIndex 176 33 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_198_to_200_except {r : ℕ}
    (hlo : 198 ≤ r) (hhi : r ≤ 200) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 198) (by decide : 200 < 650) hlo hhi (by decide : 33 ≤ 12835)
    upperExcept198To200_cutoff
    (fun row hm ha hb => upperExcept198To200_cover row hm (hlo.trans hb) (ha.trans hhi))
    [29,30,31,32,33] upperExcept198To200_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept198To200.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept198To200_band29_checked
  · exact upperExcept198To200.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept198To200_band30_checked
  · exact upperExcept198To200.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept198To200_band31_checked
  · exact upperExcept198To200.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept198To200_band32_checked
  · exact upperExcept198To200.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept198To200_band33_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_198_to_200_except {r : ℕ}
    (hlo : 198 ≤ r) (hhi : r ≤ 200) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_198_to_200_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_198_to_200_except
end Nuttall
