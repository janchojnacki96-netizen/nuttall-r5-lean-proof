import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept144To146Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept144To146_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 144 ≤ row.1.lastRank →
      row.1.firstRank ≤ 146 → row.1.cutoffHundredths ≤ 167 := by native_decide
private theorem upperExcept144To146_cutoff : checkScalarCutoffIndex 167 28 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_144_to_146_except {r : ℕ}
    (hlo : 144 ≤ r) (hhi : r ≤ 146) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 144) (by decide : 146 < 650) hlo hhi (by decide : 28 ≤ 12835)
    upperExcept144To146_cutoff
    (fun row hm ha hb => upperExcept144To146_cover row hm (hlo.trans hb) (ha.trans hhi))
    [22,23,24,25,26,27,28] upperExcept144To146_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept144To146.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept144To146_band22_checked
  · exact upperExcept144To146.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept144To146_band23_checked
  · exact upperExcept144To146.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept144To146_band24_checked
  · exact upperExcept144To146.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept144To146_band25_checked
  · exact upperExcept144To146.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept144To146_band26_checked
  · exact upperExcept144To146.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept144To146_band27_checked
  · exact upperExcept144To146.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept144To146_band28_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_144_to_146_except {r : ℕ}
    (hlo : 144 ≤ r) (hhi : r ≤ 146) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_144_to_146_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_144_to_146_except
end Nuttall
