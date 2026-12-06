import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept159To161Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept159To161_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 159 ≤ row.1.lastRank →
      row.1.firstRank ≤ 161 → row.1.cutoffHundredths ≤ 170 := by native_decide
private theorem upperExcept159To161_cutoff : checkScalarCutoffIndex 170 29 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_159_to_161_except {r : ℕ}
    (hlo : 159 ≤ r) (hhi : r ≤ 161) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 159) (by decide : 161 < 650) hlo hhi (by decide : 29 ≤ 12835)
    upperExcept159To161_cutoff
    (fun row hm ha hb => upperExcept159To161_cover row hm (hlo.trans hb) (ha.trans hhi))
    [24,25,26,27,28,29] upperExcept159To161_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he
  · exact upperExcept159To161.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept159To161_band24_checked
  · exact upperExcept159To161.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept159To161_band25_checked
  · exact upperExcept159To161.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept159To161_band26_checked
  · exact upperExcept159To161.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept159To161_band27_checked
  · exact upperExcept159To161.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept159To161_band28_checked
  · exact upperExcept159To161.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept159To161_band29_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_159_to_161_except {r : ℕ}
    (hlo : 159 ≤ r) (hhi : r ≤ 161) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_159_to_161_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_159_to_161_except
end Nuttall
