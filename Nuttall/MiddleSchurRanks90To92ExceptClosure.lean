import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept90To92Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept90To92_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 90 ≤ row.1.lastRank →
      row.1.firstRank ≤ 92 → row.1.cutoffHundredths ≤ 155 := by native_decide
private theorem upperExcept90To92_cutoff : checkScalarCutoffIndex 155 22 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_90_to_92_except {r : ℕ}
    (hlo : 90 ≤ r) (hhi : r ≤ 92) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 90) (by decide : 92 < 650) hlo hhi (by decide : 22 ≤ 12835)
    upperExcept90To92_cutoff
    (fun row hm ha hb => upperExcept90To92_cover row hm (hlo.trans hb) (ha.trans hhi))
    [15,16,17,18,19,20,21,22] upperExcept90To92_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he | he
  · exact upperExcept90To92.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept90To92_band15_checked
  · exact upperExcept90To92.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept90To92_band16_checked
  · exact upperExcept90To92.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept90To92_band17_checked
  · exact upperExcept90To92.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept90To92_band18_checked
  · exact upperExcept90To92.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept90To92_band19_checked
  · exact upperExcept90To92.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept90To92_band20_checked
  · exact upperExcept90To92.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept90To92_band21_checked
  · exact upperExcept90To92.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept90To92_band22_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_90_to_92_except {r : ℕ}
    (hlo : 90 ≤ r) (hhi : r ≤ 92) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_90_to_92_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_90_to_92_except
end Nuttall
