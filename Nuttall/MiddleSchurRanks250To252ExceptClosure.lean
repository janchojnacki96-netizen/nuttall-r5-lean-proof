import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept250To252Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept250To252_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 250 ≤ row.1.lastRank →
      row.1.firstRank ≤ 252 → row.1.cutoffHundredths ≤ 182 := by native_decide
private theorem upperExcept250To252_cutoff : checkScalarCutoffIndex 182 38 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_250_to_252_except {r : ℕ}
    (hlo : 250 ≤ r) (hhi : r ≤ 252) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 250) (by decide : 252 < 650) hlo hhi (by decide : 38 ≤ 12835)
    upperExcept250To252_cutoff
    (fun row hm ha hb => upperExcept250To252_cover row hm (hlo.trans hb) (ha.trans hhi))
    [36,37,38] upperExcept250To252_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he
  · exact upperExcept250To252.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept250To252_band36_checked
  · exact upperExcept250To252.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept250To252_band37_checked
  · exact upperExcept250To252.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept250To252_band38_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_250_to_252_except {r : ℕ}
    (hlo : 250 ≤ r) (hhi : r ≤ 252) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_250_to_252_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_250_to_252_except
end Nuttall
