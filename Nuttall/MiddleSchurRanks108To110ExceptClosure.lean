import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept108To110Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept108To110_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 108 ≤ row.1.lastRank →
      row.1.firstRank ≤ 110 → row.1.cutoffHundredths ≤ 160 := by native_decide
private theorem upperExcept108To110_cutoff : checkScalarCutoffIndex 160 24 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_108_to_110_except {r : ℕ}
    (hlo : 108 ≤ r) (hhi : r ≤ 110) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 108) (by decide : 110 < 650) hlo hhi (by decide : 24 ≤ 12835)
    upperExcept108To110_cutoff
    (fun row hm ha hb => upperExcept108To110_cover row hm (hlo.trans hb) (ha.trans hhi))
    [17,18,19,20,21,22,23,24] upperExcept108To110_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he | he
  · exact upperExcept108To110.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept108To110_band17_checked
  · exact upperExcept108To110.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept108To110_band18_checked
  · exact upperExcept108To110.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept108To110_band19_checked
  · exact upperExcept108To110.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept108To110_band20_checked
  · exact upperExcept108To110.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept108To110_band21_checked
  · exact upperExcept108To110.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept108To110_band22_checked
  · exact upperExcept108To110.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept108To110_band23_checked
  · exact upperExcept108To110.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept108To110_band24_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_108_to_110_except {r : ℕ}
    (hlo : 108 ≤ r) (hhi : r ≤ 110) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_108_to_110_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_108_to_110_except
end Nuttall
