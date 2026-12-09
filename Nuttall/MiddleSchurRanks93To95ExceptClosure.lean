import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept93To95Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept93To95_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 93 ≤ row.1.lastRank →
      row.1.firstRank ≤ 95 → row.1.cutoffHundredths ≤ 156 := by native_decide
private theorem upperExcept93To95_cutoff : checkScalarCutoffIndex 156 22 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_93_to_95_except {r : ℕ}
    (hlo : 93 ≤ r) (hhi : r ≤ 95) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 93) (by decide : 95 < 650) hlo hhi (by decide : 22 ≤ 12835)
    upperExcept93To95_cutoff
    (fun row hm ha hb => upperExcept93To95_cover row hm (hlo.trans hb) (ha.trans hhi))
    [16,17,18,19,20,21,22] upperExcept93To95_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept93To95.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept93To95_band16_checked
  · exact upperExcept93To95.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept93To95_band17_checked
  · exact upperExcept93To95.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept93To95_band18_checked
  · exact upperExcept93To95.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept93To95_band19_checked
  · exact upperExcept93To95.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept93To95_band20_checked
  · exact upperExcept93To95.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept93To95_band21_checked
  · exact upperExcept93To95.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept93To95_band22_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_93_to_95_except {r : ℕ}
    (hlo : 93 ≤ r) (hhi : r ≤ 95) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_93_to_95_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_93_to_95_except
end Nuttall
