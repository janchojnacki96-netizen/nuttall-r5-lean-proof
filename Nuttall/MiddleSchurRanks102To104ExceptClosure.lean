import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept102To104Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept102To104_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 102 ≤ row.1.lastRank →
      row.1.firstRank ≤ 104 → row.1.cutoffHundredths ≤ 158 := by native_decide
private theorem upperExcept102To104_cutoff : checkScalarCutoffIndex 158 23 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_102_to_104_except {r : ℕ}
    (hlo : 102 ≤ r) (hhi : r ≤ 104) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 102) (by decide : 104 < 650) hlo hhi (by decide : 23 ≤ 12835)
    upperExcept102To104_cutoff
    (fun row hm ha hb => upperExcept102To104_cover row hm (hlo.trans hb) (ha.trans hhi))
    [17,18,19,20,21,22,23] upperExcept102To104_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept102To104.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept102To104_band17_checked
  · exact upperExcept102To104.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept102To104_band18_checked
  · exact upperExcept102To104.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept102To104_band19_checked
  · exact upperExcept102To104.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept102To104_band20_checked
  · exact upperExcept102To104.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept102To104_band21_checked
  · exact upperExcept102To104.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept102To104_band22_checked
  · exact upperExcept102To104.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept102To104_band23_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_102_to_104_except {r : ℕ}
    (hlo : 102 ≤ r) (hhi : r ≤ 104) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_102_to_104_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_102_to_104_except
end Nuttall
