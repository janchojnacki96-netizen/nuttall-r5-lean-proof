import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept180To182Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept180To182_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 180 ≤ row.1.lastRank →
      row.1.firstRank ≤ 182 → row.1.cutoffHundredths ≤ 173 := by native_decide
private theorem upperExcept180To182_cutoff : checkScalarCutoffIndex 173 31 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_180_to_182_except {r : ℕ}
    (hlo : 180 ≤ r) (hhi : r ≤ 182) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 180) (by decide : 182 < 650) hlo hhi (by decide : 31 ≤ 12835)
    upperExcept180To182_cutoff
    (fun row hm ha hb => upperExcept180To182_cover row hm (hlo.trans hb) (ha.trans hhi))
    [27,28,29,30,31] upperExcept180To182_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact upperExcept180To182.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept180To182_band27_checked
  · exact upperExcept180To182.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept180To182_band28_checked
  · exact upperExcept180To182.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept180To182_band29_checked
  · exact upperExcept180To182.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept180To182_band30_checked
  · exact upperExcept180To182.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept180To182_band31_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_180_to_182_except {r : ℕ}
    (hlo : 180 ≤ r) (hhi : r ≤ 182) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_180_to_182_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_180_to_182_except
end Nuttall
