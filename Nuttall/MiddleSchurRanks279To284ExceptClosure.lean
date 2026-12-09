import Nuttall.MiddleSchurCoarseExceptTransport
import Nuttall.MiddleSchurUpperExcept279To284Candidate
import Nuttall.MiddleSchurFastBandSound
namespace Nuttall

private theorem upperExcept279To284_cover :
    ∀ row ∈ middlePreciseSliceCutoffs, 279 ≤ row.1.lastRank →
      row.1.firstRank ≤ 284 → row.1.cutoffHundredths ≤ 185 := by native_decide
private theorem upperExcept279To284_cutoff : checkScalarCutoffIndex 185 40 = true := by native_decide

theorem signRegularWronskians_two_mul_of_rank_279_to_284_except {r : ℕ}
    (hlo : 279 ≤ r) (hhi : r ≤ 284) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_coarseExcept
    (by decide : 33 ≤ 279) (by decide : 284 < 650) hlo hhi (by decide : 40 ≤ 12835)
    upperExcept279To284_cutoff
    (fun row hm ha hb => upperExcept279To284_cover row hm (hlo.trans hb) (ha.trans hhi))
    [39,40] upperExcept279To284_coarse_checked
  intro u hu hb he hno
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he
  · exact upperExcept279To284.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept279To284_band39_checked
  · exact upperExcept279To284.soundFastBand (by decide) hlo hhi (by decide) (by decide) hu he hno upperExcept279To284_band40_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_279_to_284_except {r : ℕ}
    (hlo : 279 ≤ r) (hhi : r ≤ 284) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_279_to_284_except hlo hhi).strictReverseSignRegular.reverseSignRegular
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_279_to_284_except
end Nuttall
