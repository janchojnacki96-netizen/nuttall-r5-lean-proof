import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept232To234Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept232To234_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 232 ≤ row.1.lastRank →
      row.1.firstRank ≤ 234 → row.1.cutoffHundredths ≤ 180 := by native_decide
private theorem upperExcept232To234_cutoff : checkScalarCutoffIndex 180 36 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_232_to_234_except {r : ℕ}
    (hlo : 232 ≤ r) (hhi : r ≤ 234) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 232) (by decide : 234 < 650) hlo hhi (by decide : 36 ≤ 12835)
    upperExcept232To234_cutoff
    (fun row hm ha hb => upperExcept232To234_cover row hm (hlo.trans hb) (ha.trans hhi))
    [34,35,36] upperExcept232To234_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he
  · exact upperExcept232To234.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept232To234_band34_checked
  · exact upperExcept232To234.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept232To234_band35_checked
  · exact upperExcept232To234.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept232To234_band36_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_232_to_234_except {r : ℕ}
    (hlo : 232 ≤ r) (hhi : r ≤ 234) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_232_to_234_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_232_to_234_except
end Nuttall
