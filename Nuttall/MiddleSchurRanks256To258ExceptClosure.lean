import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept256To258Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept256To258_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 256 ≤ row.1.lastRank →
      row.1.firstRank ≤ 258 → row.1.cutoffHundredths ≤ 182 := by native_decide
private theorem upperExcept256To258_cutoff : checkScalarCutoffIndex 182 38 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_256_to_258_except {r : ℕ}
    (hlo : 256 ≤ r) (hhi : r ≤ 258) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 256) (by decide : 258 < 650) hlo hhi (by decide : 38 ≤ 12835)
    upperExcept256To258_cutoff
    (fun row hm ha hb => upperExcept256To258_cover row hm (hlo.trans hb) (ha.trans hhi))
    [37,38] upperExcept256To258_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he
  · exact upperExcept256To258.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept256To258_band37_checked
  · exact upperExcept256To258.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept256To258_band38_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_256_to_258_except {r : ℕ}
    (hlo : 256 ≤ r) (hhi : r ≤ 258) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_256_to_258_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_256_to_258_except
end Nuttall
