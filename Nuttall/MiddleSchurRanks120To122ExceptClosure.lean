import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept120To122Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept120To122_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 120 ≤ row.1.lastRank →
      row.1.firstRank ≤ 122 → row.1.cutoffHundredths ≤ 162 := by native_decide
private theorem upperExcept120To122_cutoff : checkScalarCutoffIndex 162 25 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_120_to_122_except {r : ℕ}
    (hlo : 120 ≤ r) (hhi : r ≤ 122) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 120) (by decide : 122 < 650) hlo hhi (by decide : 25 ≤ 12835)
    upperExcept120To122_cutoff
    (fun row hm ha hb => upperExcept120To122_cover row hm (hlo.trans hb) (ha.trans hhi))
    [19,20,21,22,23,24,25] upperExcept120To122_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept120To122.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept120To122_band19_checked
  · exact upperExcept120To122.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept120To122_band20_checked
  · exact upperExcept120To122.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept120To122_band21_checked
  · exact upperExcept120To122.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept120To122_band22_checked
  · exact upperExcept120To122.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept120To122_band23_checked
  · exact upperExcept120To122.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept120To122_band24_checked
  · exact upperExcept120To122.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept120To122_band25_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_120_to_122_except {r : ℕ}
    (hlo : 120 ≤ r) (hhi : r ≤ 122) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_120_to_122_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_120_to_122_except
end Nuttall
