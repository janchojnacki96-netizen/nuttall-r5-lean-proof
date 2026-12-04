import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept81To83Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept81To83_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 81 ≤ row.1.lastRank →
      row.1.firstRank ≤ 83 → row.1.cutoffHundredths ≤ 152 := by native_decide
private theorem upperExcept81To83_cutoff : checkScalarCutoffIndex 152 20 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_81_to_83_except {r : ℕ}
    (hlo : 81 ≤ r) (hhi : r ≤ 83) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 81) (by decide : 83 < 650) hlo hhi (by decide : 20 ≤ 12835)
    upperExcept81To83_cutoff
    (fun row hm ha hb => upperExcept81To83_cover row hm (hlo.trans hb) (ha.trans hhi))
    [14,15,16,17,18,19,20] upperExcept81To83_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept81To83.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept81To83_band14_checked
  · exact upperExcept81To83.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept81To83_band15_checked
  · exact upperExcept81To83.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept81To83_band16_checked
  · exact upperExcept81To83.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept81To83_band17_checked
  · exact upperExcept81To83.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept81To83_band18_checked
  · exact upperExcept81To83.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept81To83_band19_checked
  · exact upperExcept81To83.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept81To83_band20_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_81_to_83_except {r : ℕ}
    (hlo : 81 ≤ r) (hhi : r ≤ 83) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_81_to_83_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_81_to_83_except
end Nuttall
