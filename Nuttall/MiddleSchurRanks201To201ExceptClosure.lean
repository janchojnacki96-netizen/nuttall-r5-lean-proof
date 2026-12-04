import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept201To201Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept201To201_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 201 ≤ row.1.lastRank →
      row.1.firstRank ≤ 201 → row.1.cutoffHundredths ≤ 176 := by native_decide
private theorem upperExcept201To201_cutoff : checkScalarCutoffIndex 176 33 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_201_to_201_except {r : ℕ}
    (hlo : 201 ≤ r) (hhi : r ≤ 201) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 201) (by decide : 201 < 650) hlo hhi (by decide : 33 ≤ 12835)
    upperExcept201To201_cutoff
    (fun row hm ha hb => upperExcept201To201_cover row hm (hlo.trans hb) (ha.trans hhi))
    [29,30,31,32,33] upperExcept201To201_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept201To201.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept201To201_band29_checked
  · exact upperExcept201To201.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept201To201_band30_checked
  · exact upperExcept201To201.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept201To201_band31_checked
  · exact upperExcept201To201.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept201To201_band32_checked
  · exact upperExcept201To201.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept201To201_band33_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_201_to_201_except {r : ℕ}
    (hlo : 201 ≤ r) (hhi : r ≤ 201) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_201_to_201_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_201_to_201_except
end Nuttall
