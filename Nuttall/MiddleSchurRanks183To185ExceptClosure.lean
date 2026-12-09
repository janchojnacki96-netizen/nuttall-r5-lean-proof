import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept183To185Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept183To185_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 183 ≤ row.1.lastRank →
      row.1.firstRank ≤ 185 → row.1.cutoffHundredths ≤ 174 := by native_decide
private theorem upperExcept183To185_cutoff : checkScalarCutoffIndex 174 32 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_183_to_185_except {r : ℕ}
    (hlo : 183 ≤ r) (hhi : r ≤ 185) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 183) (by decide : 185 < 650) hlo hhi (by decide : 32 ≤ 12835)
    upperExcept183To185_cutoff
    (fun row hm ha hb => upperExcept183To185_cover row hm (hlo.trans hb) (ha.trans hhi))
    [27,28,29,30,31,32] upperExcept183To185_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he
  · exact upperExcept183To185.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept183To185_band27_checked
  · exact upperExcept183To185.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept183To185_band28_checked
  · exact upperExcept183To185.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept183To185_band29_checked
  · exact upperExcept183To185.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept183To185_band30_checked
  · exact upperExcept183To185.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept183To185_band31_checked
  · exact upperExcept183To185.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept183To185_band32_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_183_to_185_except {r : ℕ}
    (hlo : 183 ≤ r) (hhi : r ≤ 185) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_183_to_185_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_183_to_185_except
end Nuttall
