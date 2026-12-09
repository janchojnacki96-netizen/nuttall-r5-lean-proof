import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept247To249Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept247To249_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 247 ≤ row.1.lastRank →
      row.1.firstRank ≤ 249 → row.1.cutoffHundredths ≤ 181 := by native_decide
private theorem upperExcept247To249_cutoff : checkScalarCutoffIndex 181 37 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_247_to_249_except {r : ℕ}
    (hlo : 247 ≤ r) (hhi : r ≤ 249) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 247) (by decide : 249 < 650) hlo hhi (by decide : 37 ≤ 12835)
    upperExcept247To249_cutoff
    (fun row hm ha hb => upperExcept247To249_cover row hm (hlo.trans hb) (ha.trans hhi))
    [35,36,37] upperExcept247To249_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he
  · exact upperExcept247To249.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept247To249_band35_checked
  · exact upperExcept247To249.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept247To249_band36_checked
  · exact upperExcept247To249.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept247To249_band37_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_247_to_249_except {r : ℕ}
    (hlo : 247 ≤ r) (hhi : r ≤ 249) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_247_to_249_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_247_to_249_except
end Nuttall
