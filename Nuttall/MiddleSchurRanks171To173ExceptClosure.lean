import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept171To173Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept171To173_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 171 ≤ row.1.lastRank →
      row.1.firstRank ≤ 173 → row.1.cutoffHundredths ≤ 172 := by native_decide
private theorem upperExcept171To173_cutoff : checkScalarCutoffIndex 172 31 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_171_to_173_except {r : ℕ}
    (hlo : 171 ≤ r) (hhi : r ≤ 173) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 171) (by decide : 173 < 650) hlo hhi (by decide : 31 ≤ 12835)
    upperExcept171To173_cutoff
    (fun row hm ha hb => upperExcept171To173_cover row hm (hlo.trans hb) (ha.trans hhi))
    [26,27,28,29,30,31] upperExcept171To173_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he
  · exact upperExcept171To173.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept171To173_band26_checked
  · exact upperExcept171To173.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept171To173_band27_checked
  · exact upperExcept171To173.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept171To173_band28_checked
  · exact upperExcept171To173.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept171To173_band29_checked
  · exact upperExcept171To173.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept171To173_band30_checked
  · exact upperExcept171To173.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept171To173_band31_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_171_to_173_except {r : ℕ}
    (hlo : 171 ≤ r) (hhi : r ≤ 173) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_171_to_173_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_171_to_173_except
end Nuttall
