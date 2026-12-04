import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept162To164Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept162To164_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 162 ≤ row.1.lastRank →
      row.1.firstRank ≤ 164 → row.1.cutoffHundredths ≤ 170 := by native_decide
private theorem upperExcept162To164_cutoff : checkScalarCutoffIndex 170 29 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_162_to_164_except {r : ℕ}
    (hlo : 162 ≤ r) (hhi : r ≤ 164) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 162) (by decide : 164 < 650) hlo hhi (by decide : 29 ≤ 12835)
    upperExcept162To164_cutoff
    (fun row hm ha hb => upperExcept162To164_cover row hm (hlo.trans hb) (ha.trans hhi))
    [25,26,27,28,29] upperExcept162To164_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept162To164.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept162To164_band25_checked
  · exact upperExcept162To164.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept162To164_band26_checked
  · exact upperExcept162To164.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept162To164_band27_checked
  · exact upperExcept162To164.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept162To164_band28_checked
  · exact upperExcept162To164.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept162To164_band29_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_162_to_164_except {r : ℕ}
    (hlo : 162 ≤ r) (hhi : r ≤ 164) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_162_to_164_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_162_to_164_except
end Nuttall
