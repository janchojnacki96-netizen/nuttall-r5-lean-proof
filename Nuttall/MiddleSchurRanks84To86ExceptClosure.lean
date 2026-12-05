import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept84To86Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept84To86_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 84 ≤ row.1.lastRank →
      row.1.firstRank ≤ 86 → row.1.cutoffHundredths ≤ 153 := by native_decide
private theorem upperExcept84To86_cutoff : checkScalarCutoffIndex 153 21 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_84_to_86_except {r : ℕ}
    (hlo : 84 ≤ r) (hhi : r ≤ 86) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 84) (by decide : 86 < 650) hlo hhi (by decide : 21 ≤ 12835)
    upperExcept84To86_cutoff
    (fun row hm ha hb => upperExcept84To86_cover row hm (hlo.trans hb) (ha.trans hhi))
    [14,15,16,17,18,19,20,21] upperExcept84To86_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he | he
  · exact upperExcept84To86.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept84To86_band14_checked
  · exact upperExcept84To86.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept84To86_band15_checked
  · exact upperExcept84To86.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept84To86_band16_checked
  · exact upperExcept84To86.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept84To86_band17_checked
  · exact upperExcept84To86.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept84To86_band18_checked
  · exact upperExcept84To86.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept84To86_band19_checked
  · exact upperExcept84To86.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept84To86_band20_checked
  · exact upperExcept84To86.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept84To86_band21_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_84_to_86_except {r : ℕ}
    (hlo : 84 ≤ r) (hhi : r ≤ 86) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_84_to_86_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_84_to_86_except
end Nuttall
