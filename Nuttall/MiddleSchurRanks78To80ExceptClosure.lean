import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept78To80Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept78To80_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 78 ≤ row.1.lastRank →
      row.1.firstRank ≤ 80 → row.1.cutoffHundredths ≤ 151 := by native_decide
private theorem upperExcept78To80_cutoff : checkScalarCutoffIndex 151 20 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_78_to_80_except {r : ℕ}
    (hlo : 78 ≤ r) (hhi : r ≤ 80) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 78) (by decide : 80 < 650) hlo hhi (by decide : 20 ≤ 12835)
    upperExcept78To80_cutoff
    (fun row hm ha hb => upperExcept78To80_cover row hm (hlo.trans hb) (ha.trans hhi))
    [14,15,16,17,18,19,20] upperExcept78To80_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he | he
  · exact upperExcept78To80.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept78To80_band14_checked
  · exact upperExcept78To80.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept78To80_band15_checked
  · exact upperExcept78To80.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept78To80_band16_checked
  · exact upperExcept78To80.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept78To80_band17_checked
  · exact upperExcept78To80.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept78To80_band18_checked
  · exact upperExcept78To80.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept78To80_band19_checked
  · exact upperExcept78To80.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept78To80_band20_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_78_to_80_except {r : ℕ}
    (hlo : 78 ≤ r) (hhi : r ≤ 80) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_78_to_80_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_78_to_80_except
end Nuttall
