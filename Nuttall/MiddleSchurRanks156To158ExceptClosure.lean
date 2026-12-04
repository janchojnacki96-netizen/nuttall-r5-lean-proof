import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept156To158Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept156To158_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 156 ≤ row.1.lastRank →
      row.1.firstRank ≤ 158 → row.1.cutoffHundredths ≤ 169 := by native_decide
private theorem upperExcept156To158_cutoff : checkScalarCutoffIndex 169 29 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_156_to_158_except {r : ℕ}
    (hlo : 156 ≤ r) (hhi : r ≤ 158) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 156) (by decide : 158 < 650) hlo hhi (by decide : 29 ≤ 12835)
    upperExcept156To158_cutoff
    (fun row hm ha hb => upperExcept156To158_cover row hm (hlo.trans hb) (ha.trans hhi))
    [24,25,26,27,28,29] upperExcept156To158_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he
  · exact upperExcept156To158.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept156To158_band24_checked
  · exact upperExcept156To158.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept156To158_band25_checked
  · exact upperExcept156To158.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept156To158_band26_checked
  · exact upperExcept156To158.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept156To158_band27_checked
  · exact upperExcept156To158.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept156To158_band28_checked
  · exact upperExcept156To158.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept156To158_band29_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_156_to_158_except {r : ℕ}
    (hlo : 156 ≤ r) (hhi : r ≤ 158) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_156_to_158_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_156_to_158_except
end Nuttall
