import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept244To246Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept244To246_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 244 ≤ row.1.lastRank →
      row.1.firstRank ≤ 246 → row.1.cutoffHundredths ≤ 181 := by native_decide
private theorem upperExcept244To246_cutoff : checkScalarCutoffIndex 181 37 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_244_to_246_except {r : ℕ}
    (hlo : 244 ≤ r) (hhi : r ≤ 246) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 244) (by decide : 246 < 650) hlo hhi (by decide : 37 ≤ 12835)
    upperExcept244To246_cutoff
    (fun row hm ha hb => upperExcept244To246_cover row hm (hlo.trans hb) (ha.trans hhi))
    [35,36,37] upperExcept244To246_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he
  · exact upperExcept244To246.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept244To246_band35_checked
  · exact upperExcept244To246.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept244To246_band36_checked
  · exact upperExcept244To246.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept244To246_band37_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_244_to_246_except {r : ℕ}
    (hlo : 244 ≤ r) (hhi : r ≤ 246) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_244_to_246_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_244_to_246_except
end Nuttall
