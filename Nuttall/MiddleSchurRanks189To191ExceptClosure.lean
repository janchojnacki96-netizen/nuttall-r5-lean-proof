import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept189To191Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept189To191_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 189 ≤ row.1.lastRank →
      row.1.firstRank ≤ 191 → row.1.cutoffHundredths ≤ 174 := by native_decide
private theorem upperExcept189To191_cutoff : checkScalarCutoffIndex 174 32 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_189_to_191_except {r : ℕ}
    (hlo : 189 ≤ r) (hhi : r ≤ 191) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 189) (by decide : 191 < 650) hlo hhi (by decide : 32 ≤ 12835)
    upperExcept189To191_cutoff
    (fun row hm ha hb => upperExcept189To191_cover row hm (hlo.trans hb) (ha.trans hhi))
    [28,29,30,31,32] upperExcept189To191_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept189To191.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept189To191_band28_checked
  · exact upperExcept189To191.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept189To191_band29_checked
  · exact upperExcept189To191.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept189To191_band30_checked
  · exact upperExcept189To191.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept189To191_band31_checked
  · exact upperExcept189To191.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept189To191_band32_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_189_to_191_except {r : ℕ}
    (hlo : 189 ≤ r) (hhi : r ≤ 191) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_189_to_191_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_189_to_191_except
end Nuttall
