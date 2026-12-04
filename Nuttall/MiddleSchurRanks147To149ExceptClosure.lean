import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept147To149Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept147To149_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 147 ≤ row.1.lastRank →
      row.1.firstRank ≤ 149 → row.1.cutoffHundredths ≤ 168 := by native_decide
private theorem upperExcept147To149_cutoff : checkScalarCutoffIndex 168 28 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_147_to_149_except {r : ℕ}
    (hlo : 147 ≤ r) (hhi : r ≤ 149) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 147) (by decide : 149 < 650) hlo hhi (by decide : 28 ≤ 12835)
    upperExcept147To149_cutoff
    (fun row hm ha hb => upperExcept147To149_cover row hm (hlo.trans hb) (ha.trans hhi))
    [23,24,25,26,27,28] upperExcept147To149_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he
  · exact upperExcept147To149.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept147To149_band23_checked
  · exact upperExcept147To149.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept147To149_band24_checked
  · exact upperExcept147To149.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept147To149_band25_checked
  · exact upperExcept147To149.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept147To149_band26_checked
  · exact upperExcept147To149.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept147To149_band27_checked
  · exact upperExcept147To149.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept147To149_band28_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_147_to_149_except {r : ℕ}
    (hlo : 147 ≤ r) (hhi : r ≤ 149) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_147_to_149_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_147_to_149_except
end Nuttall
