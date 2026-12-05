import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept150To152Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept150To152_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 150 ≤ row.1.lastRank →
      row.1.firstRank ≤ 152 → row.1.cutoffHundredths ≤ 168 := by native_decide
private theorem upperExcept150To152_cutoff : checkScalarCutoffIndex 168 28 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_150_to_152_except {r : ℕ}
    (hlo : 150 ≤ r) (hhi : r ≤ 152) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 150) (by decide : 152 < 650) hlo hhi (by decide : 28 ≤ 12835)
    upperExcept150To152_cutoff
    (fun row hm ha hb => upperExcept150To152_cover row hm (hlo.trans hb) (ha.trans hhi))
    [23,24,25,26,27,28] upperExcept150To152_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he | he
  · exact upperExcept150To152.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept150To152_band23_checked
  · exact upperExcept150To152.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept150To152_band24_checked
  · exact upperExcept150To152.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept150To152_band25_checked
  · exact upperExcept150To152.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept150To152_band26_checked
  · exact upperExcept150To152.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept150To152_band27_checked
  · exact upperExcept150To152.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept150To152_band28_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_150_to_152_except {r : ℕ}
    (hlo : 150 ≤ r) (hhi : r ≤ 152) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_150_to_152_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_150_to_152_except
end Nuttall
