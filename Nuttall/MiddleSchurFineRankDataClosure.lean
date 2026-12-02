import Nuttall.MiddleSchurFineRankData
import Nuttall.MiddleParityAssembly
import Nuttall.MiddleParityReplayAll
import Nuttall.ReverseSignRegularity

namespace Nuttall

/-- An arithmetic fine certificate for this rank closes the sole remaining
zero-deficit case, provided it covers the selected analytic cutoff. -/
theorem MiddleSchurFineRankData.signRegular (d : MiddleSchurFineRankData)
    (hr : 33 ≤ d.rank) (hr' : d.rank < 650) (hd : d.check = true)
    (hcut : ∀ row ∈ middlePreciseSliceCutoffs, row.1.firstRank ≤ d.rank →
      d.rank ≤ row.1.lastRank → row.1.cutoffHundredths ≤ d.cutoffHundredths) :
    signRegularWronskians (2*d.rank) d.rank := by
  apply signRegularWronskians_two_mul_of_lowerMiddleSchur hr hr' middleParityRows_all_checked
  intro row hrow h₁ h₂ u hu hub hno
  apply d.sound hd hu _ hno
  have H := hcut row hrow h₁ h₂
  exact hub.trans (div_le_div_of_nonneg_right (by exact_mod_cast H) (by norm_num))

theorem MiddleSchurFineRankData.integrationOrder_le (d : MiddleSchurFineRankData)
    (hr : 33 ≤ d.rank) (hr' : d.rank < 650) (hd : d.check = true)
    (hcut : ∀ row ∈ middlePreciseSliceCutoffs, row.1.firstRank ≤ d.rank →
      d.rank ≤ row.1.lastRank → row.1.cutoffHundredths ≤ d.cutoffHundredths) :
    kernelIntegrationOrder d.rank ≤ ((2*d.rank:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (d.signRegular hr hr' hd hcut).strictReverseSignRegular.reverseSignRegular

#print axioms MiddleSchurFineRankData.integrationOrder_le

end Nuttall
