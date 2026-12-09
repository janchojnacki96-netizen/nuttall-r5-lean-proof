import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept165To167Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept165To167_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 165 ≤ row.1.lastRank →
      row.1.firstRank ≤ 167 → row.1.cutoffHundredths ≤ 171 := by native_decide
private theorem upperExcept165To167_cutoff : checkScalarCutoffIndex 171 30 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_165_to_167_except {r : ℕ}
    (hlo : 165 ≤ r) (hhi : r ≤ 167) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 165) (by decide : 167 < 650) hlo hhi (by decide : 30 ≤ 12835)
    upperExcept165To167_cutoff
    (fun row hm ha hb => upperExcept165To167_cover row hm (hlo.trans hb) (ha.trans hhi))
    [25,26,27,28,29,30] upperExcept165To167_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he
  · exact upperExcept165To167.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept165To167_band25_checked
  · exact upperExcept165To167.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept165To167_band26_checked
  · exact upperExcept165To167.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept165To167_band27_checked
  · exact upperExcept165To167.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept165To167_band28_checked
  · exact upperExcept165To167.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept165To167_band29_checked
  · exact upperExcept165To167.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept165To167_band30_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_165_to_167_except {r : ℕ}
    (hlo : 165 ≤ r) (hhi : r ≤ 167) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_165_to_167_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_165_to_167_except
end Nuttall
