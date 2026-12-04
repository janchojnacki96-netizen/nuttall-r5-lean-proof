import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept87To89Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept87To89_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 87 ≤ row.1.lastRank →
      row.1.firstRank ≤ 89 → row.1.cutoffHundredths ≤ 154 := by native_decide
private theorem upperExcept87To89_cutoff : checkScalarCutoffIndex 154 21 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_87_to_89_except {r : ℕ}
    (hlo : 87 ≤ r) (hhi : r ≤ 89) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 87) (by decide : 89 < 650) hlo hhi (by decide : 21 ≤ 12835)
    upperExcept87To89_cutoff
    (fun row hm ha hb => upperExcept87To89_cover row hm (hlo.trans hb) (ha.trans hhi))
    [15,16,17,18,19,20,21] upperExcept87To89_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept87To89.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept87To89_band15_checked
  · exact upperExcept87To89.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept87To89_band16_checked
  · exact upperExcept87To89.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept87To89_band17_checked
  · exact upperExcept87To89.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept87To89_band18_checked
  · exact upperExcept87To89.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept87To89_band19_checked
  · exact upperExcept87To89.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept87To89_band20_checked
  · exact upperExcept87To89.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept87To89_band21_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_87_to_89_except {r : ℕ}
    (hlo : 87 ≤ r) (hhi : r ≤ 89) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_87_to_89_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_87_to_89_except
end Nuttall
