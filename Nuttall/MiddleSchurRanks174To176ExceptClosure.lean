import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept174To176Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept174To176_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 174 ≤ row.1.lastRank →
      row.1.firstRank ≤ 176 → row.1.cutoffHundredths ≤ 172 := by native_decide
private theorem upperExcept174To176_cutoff : checkScalarCutoffIndex 172 31 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_174_to_176_except {r : ℕ}
    (hlo : 174 ≤ r) (hhi : r ≤ 176) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 174) (by decide : 176 < 650) hlo hhi (by decide : 31 ≤ 12835)
    upperExcept174To176_cutoff
    (fun row hm ha hb => upperExcept174To176_cover row hm (hlo.trans hb) (ha.trans hhi))
    [26,27,28,29,30,31] upperExcept174To176_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he
  · exact upperExcept174To176.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept174To176_band26_checked
  · exact upperExcept174To176.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept174To176_band27_checked
  · exact upperExcept174To176.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept174To176_band28_checked
  · exact upperExcept174To176.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept174To176_band29_checked
  · exact upperExcept174To176.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept174To176_band30_checked
  · exact upperExcept174To176.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept174To176_band31_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_174_to_176_except {r : ℕ}
    (hlo : 174 ≤ r) (hhi : r ≤ 176) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_174_to_176_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_174_to_176_except
end Nuttall
