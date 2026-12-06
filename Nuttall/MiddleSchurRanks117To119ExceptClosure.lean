import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept117To119Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept117To119_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 117 ≤ row.1.lastRank →
      row.1.firstRank ≤ 119 → row.1.cutoffHundredths ≤ 162 := by native_decide
private theorem upperExcept117To119_cutoff : checkScalarCutoffIndex 162 25 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_117_to_119_except {r : ℕ}
    (hlo : 117 ≤ r) (hhi : r ≤ 119) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 117) (by decide : 119 < 650) hlo hhi (by decide : 25 ≤ 12835)
    upperExcept117To119_cutoff
    (fun row hm ha hb => upperExcept117To119_cover row hm (hlo.trans hb) (ha.trans hhi))
    [19,20,21,22,23,24,25] upperExcept117To119_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept117To119.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept117To119_band19_checked
  · exact upperExcept117To119.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept117To119_band20_checked
  · exact upperExcept117To119.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept117To119_band21_checked
  · exact upperExcept117To119.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept117To119_band22_checked
  · exact upperExcept117To119.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept117To119_band23_checked
  · exact upperExcept117To119.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept117To119_band24_checked
  · exact upperExcept117To119.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept117To119_band25_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_117_to_119_except {r : ℕ}
    (hlo : 117 ≤ r) (hhi : r ≤ 119) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_117_to_119_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_117_to_119_except
end Nuttall
