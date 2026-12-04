import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept177To179Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept177To179_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 177 ≤ row.1.lastRank →
      row.1.firstRank ≤ 179 → row.1.cutoffHundredths ≤ 173 := by native_decide
private theorem upperExcept177To179_cutoff : checkScalarCutoffIndex 173 31 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_177_to_179_except {r : ℕ}
    (hlo : 177 ≤ r) (hhi : r ≤ 179) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 177) (by decide : 179 < 650) hlo hhi (by decide : 31 ≤ 12835)
    upperExcept177To179_cutoff
    (fun row hm ha hb => upperExcept177To179_cover row hm (hlo.trans hb) (ha.trans hhi))
    [27,28,29,30,31] upperExcept177To179_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept177To179.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept177To179_band27_checked
  · exact upperExcept177To179.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept177To179_band28_checked
  · exact upperExcept177To179.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept177To179_band29_checked
  · exact upperExcept177To179.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept177To179_band30_checked
  · exact upperExcept177To179.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept177To179_band31_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_177_to_179_except {r : ℕ}
    (hlo : 177 ≤ r) (hhi : r ≤ 179) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_177_to_179_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_177_to_179_except
end Nuttall
