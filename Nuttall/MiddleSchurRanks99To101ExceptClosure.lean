import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept99To101Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept99To101_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 99 ≤ row.1.lastRank →
      row.1.firstRank ≤ 101 → row.1.cutoffHundredths ≤ 157 := by native_decide
private theorem upperExcept99To101_cutoff : checkScalarCutoffIndex 157 23 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_99_to_101_except {r : ℕ}
    (hlo : 99 ≤ r) (hhi : r ≤ 101) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 99) (by decide : 101 < 650) hlo hhi (by decide : 23 ≤ 12835)
    upperExcept99To101_cutoff
    (fun row hm ha hb => upperExcept99To101_cover row hm (hlo.trans hb) (ha.trans hhi))
    [16,17,18,19,20,21,22,23] upperExcept99To101_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he | he
  · exact upperExcept99To101.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept99To101_band16_checked
  · exact upperExcept99To101.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept99To101_band17_checked
  · exact upperExcept99To101.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept99To101_band18_checked
  · exact upperExcept99To101.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept99To101_band19_checked
  · exact upperExcept99To101.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept99To101_band20_checked
  · exact upperExcept99To101.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept99To101_band21_checked
  · exact upperExcept99To101.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept99To101_band22_checked
  · exact upperExcept99To101.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept99To101_band23_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_99_to_101_except {r : ℕ}
    (hlo : 99 ≤ r) (hhi : r ≤ 101) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_99_to_101_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_99_to_101_except
end Nuttall
