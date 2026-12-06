import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept269To272Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept269To272_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 269 ≤ row.1.lastRank →
      row.1.firstRank ≤ 272 → row.1.cutoffHundredths ≤ 184 := by native_decide
private theorem upperExcept269To272_cutoff : checkScalarCutoffIndex 184 39 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_269_to_272_except {r : ℕ}
    (hlo : 269 ≤ r) (hhi : r ≤ 272) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 269) (by decide : 272 < 650) hlo hhi (by decide : 39 ≤ 12835)
    upperExcept269To272_cutoff
    (fun row hm ha hb => upperExcept269To272_cover row hm (hlo.trans hb) (ha.trans hhi))
    [38,39] upperExcept269To272_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he
  · exact upperExcept269To272.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept269To272_band38_checked
  · exact upperExcept269To272.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept269To272_band39_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_269_to_272_except {r : ℕ}
    (hlo : 269 ≤ r) (hhi : r ≤ 272) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_269_to_272_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_269_to_272_except
end Nuttall
