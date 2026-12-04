import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept235To237Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept235To237_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 235 ≤ row.1.lastRank →
      row.1.firstRank ≤ 237 → row.1.cutoffHundredths ≤ 180 := by native_decide
private theorem upperExcept235To237_cutoff : checkScalarCutoffIndex 180 36 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_235_to_237_except {r : ℕ}
    (hlo : 235 ≤ r) (hhi : r ≤ 237) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 235) (by decide : 237 < 650) hlo hhi (by decide : 36 ≤ 12835)
    upperExcept235To237_cutoff
    (fun row hm ha hb => upperExcept235To237_cover row hm (hlo.trans hb) (ha.trans hhi))
    [34,35,36] upperExcept235To237_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he
  · exact upperExcept235To237.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept235To237_band34_checked
  · exact upperExcept235To237.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept235To237_band35_checked
  · exact upperExcept235To237.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept235To237_band36_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_235_to_237_except {r : ℕ}
    (hlo : 235 ≤ r) (hhi : r ≤ 237) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_235_to_237_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_235_to_237_except
end Nuttall
