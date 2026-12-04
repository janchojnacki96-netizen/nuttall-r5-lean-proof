import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept126To128Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept126To128_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 126 ≤ row.1.lastRank →
      row.1.firstRank ≤ 128 → row.1.cutoffHundredths ≤ 164 := by native_decide
private theorem upperExcept126To128_cutoff : checkScalarCutoffIndex 164 26 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_126_to_128_except {r : ℕ}
    (hlo : 126 ≤ r) (hhi : r ≤ 128) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 126) (by decide : 128 < 650) hlo hhi (by decide : 26 ≤ 12835)
    upperExcept126To128_cutoff
    (fun row hm ha hb => upperExcept126To128_cover row hm (hlo.trans hb) (ha.trans hhi))
    [20,21,22,23,24,25,26] upperExcept126To128_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept126To128.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept126To128_band20_checked
  · exact upperExcept126To128.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept126To128_band21_checked
  · exact upperExcept126To128.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept126To128_band22_checked
  · exact upperExcept126To128.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept126To128_band23_checked
  · exact upperExcept126To128.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept126To128_band24_checked
  · exact upperExcept126To128.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept126To128_band25_checked
  · exact upperExcept126To128.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept126To128_band26_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_126_to_128_except {r : ℕ}
    (hlo : 126 ≤ r) (hhi : r ≤ 128) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_126_to_128_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_126_to_128_except
end Nuttall
