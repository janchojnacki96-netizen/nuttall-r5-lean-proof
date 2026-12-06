import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept96To98Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept96To98_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 96 ≤ row.1.lastRank →
      row.1.firstRank ≤ 98 → row.1.cutoffHundredths ≤ 157 := by native_decide
private theorem upperExcept96To98_cutoff : checkScalarCutoffIndex 157 23 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_96_to_98_except {r : ℕ}
    (hlo : 96 ≤ r) (hhi : r ≤ 98) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 96) (by decide : 98 < 650) hlo hhi (by decide : 23 ≤ 12835)
    upperExcept96To98_cutoff
    (fun row hm ha hb => upperExcept96To98_cover row hm (hlo.trans hb) (ha.trans hhi))
    [16,17,18,19,20,21,22,23] upperExcept96To98_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he | he
  · exact upperExcept96To98.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept96To98_band16_checked
  · exact upperExcept96To98.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept96To98_band17_checked
  · exact upperExcept96To98.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept96To98_band18_checked
  · exact upperExcept96To98.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept96To98_band19_checked
  · exact upperExcept96To98.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept96To98_band20_checked
  · exact upperExcept96To98.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept96To98_band21_checked
  · exact upperExcept96To98.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept96To98_band22_checked
  · exact upperExcept96To98.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept96To98_band23_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_96_to_98_except {r : ℕ}
    (hlo : 96 ≤ r) (hhi : r ≤ 98) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_96_to_98_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_96_to_98_except
end Nuttall
