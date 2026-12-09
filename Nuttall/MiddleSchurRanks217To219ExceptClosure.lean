import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept217To219Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept217To219_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 217 ≤ row.1.lastRank →
      row.1.firstRank ≤ 219 → row.1.cutoffHundredths ≤ 178 := by native_decide
private theorem upperExcept217To219_cutoff : checkScalarCutoffIndex 178 35 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_217_to_219_except {r : ℕ}
    (hlo : 217 ≤ r) (hhi : r ≤ 219) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 217) (by decide : 219 < 650) hlo hhi (by decide : 35 ≤ 12835)
    upperExcept217To219_cutoff
    (fun row hm ha hb => upperExcept217To219_cover row hm (hlo.trans hb) (ha.trans hhi))
    [32,33,34,35] upperExcept217To219_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he
  · exact upperExcept217To219.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept217To219_band32_checked
  · exact upperExcept217To219.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept217To219_band33_checked
  · exact upperExcept217To219.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept217To219_band34_checked
  · exact upperExcept217To219.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept217To219_band35_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_217_to_219_except {r : ℕ}
    (hlo : 217 ≤ r) (hhi : r ≤ 219) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_217_to_219_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_217_to_219_except
end Nuttall
