import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept129To131Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept129To131_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 129 ≤ row.1.lastRank →
      row.1.firstRank ≤ 131 → row.1.cutoffHundredths ≤ 164 := by native_decide
private theorem upperExcept129To131_cutoff : checkScalarCutoffIndex 164 26 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_129_to_131_except {r : ℕ}
    (hlo : 129 ≤ r) (hhi : r ≤ 131) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 129) (by decide : 131 < 650) hlo hhi (by decide : 26 ≤ 12835)
    upperExcept129To131_cutoff
    (fun row hm ha hb => upperExcept129To131_cover row hm (hlo.trans hb) (ha.trans hhi))
    [20,21,22,23,24,25,26] upperExcept129To131_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept129To131.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept129To131_band20_checked
  · exact upperExcept129To131.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept129To131_band21_checked
  · exact upperExcept129To131.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept129To131_band22_checked
  · exact upperExcept129To131.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept129To131_band23_checked
  · exact upperExcept129To131.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept129To131_band24_checked
  · exact upperExcept129To131.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept129To131_band25_checked
  · exact upperExcept129To131.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept129To131_band26_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_129_to_131_except {r : ℕ}
    (hlo : 129 ≤ r) (hhi : r ≤ 131) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_129_to_131_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_129_to_131_except
end Nuttall
