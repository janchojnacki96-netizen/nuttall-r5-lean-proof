import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept132To134Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept132To134_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 132 ≤ row.1.lastRank →
      row.1.firstRank ≤ 134 → row.1.cutoffHundredths ≤ 165 := by native_decide
private theorem upperExcept132To134_cutoff : checkScalarCutoffIndex 165 27 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_132_to_134_except {r : ℕ}
    (hlo : 132 ≤ r) (hhi : r ≤ 134) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 132) (by decide : 134 < 650) hlo hhi (by decide : 27 ≤ 12835)
    upperExcept132To134_cutoff
    (fun row hm ha hb => upperExcept132To134_cover row hm (hlo.trans hb) (ha.trans hhi))
    [21,22,23,24,25,26,27] upperExcept132To134_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept132To134.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept132To134_band21_checked
  · exact upperExcept132To134.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept132To134_band22_checked
  · exact upperExcept132To134.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept132To134_band23_checked
  · exact upperExcept132To134.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept132To134_band24_checked
  · exact upperExcept132To134.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept132To134_band25_checked
  · exact upperExcept132To134.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept132To134_band26_checked
  · exact upperExcept132To134.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept132To134_band27_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_132_to_134_except {r : ℕ}
    (hlo : 132 ≤ r) (hhi : r ≤ 134) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_132_to_134_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_132_to_134_except
end Nuttall
