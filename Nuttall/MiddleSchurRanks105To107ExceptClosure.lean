import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept105To107Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept105To107_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 105 ≤ row.1.lastRank →
      row.1.firstRank ≤ 107 → row.1.cutoffHundredths ≤ 159 := by native_decide
private theorem upperExcept105To107_cutoff : checkScalarCutoffIndex 159 24 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_105_to_107_except {r : ℕ}
    (hlo : 105 ≤ r) (hhi : r ≤ 107) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 105) (by decide : 107 < 650) hlo hhi (by decide : 24 ≤ 12835)
    upperExcept105To107_cutoff
    (fun row hm ha hb => upperExcept105To107_cover row hm (hlo.trans hb) (ha.trans hhi))
    [17,18,19,20,21,22,23,24] upperExcept105To107_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he | he
  · exact upperExcept105To107.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept105To107_band17_checked
  · exact upperExcept105To107.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept105To107_band18_checked
  · exact upperExcept105To107.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept105To107_band19_checked
  · exact upperExcept105To107.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept105To107_band20_checked
  · exact upperExcept105To107.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept105To107_band21_checked
  · exact upperExcept105To107.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept105To107_band22_checked
  · exact upperExcept105To107.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept105To107_band23_checked
  · exact upperExcept105To107.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept105To107_band24_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_105_to_107_except {r : ℕ}
    (hlo : 105 ≤ r) (hhi : r ≤ 107) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_105_to_107_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_105_to_107_except
end Nuttall
