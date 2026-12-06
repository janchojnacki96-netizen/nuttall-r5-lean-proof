import Nuttall.MiddleSchurFineGroupFast
import Nuttall.MiddleParityAssembly
import Nuttall.MiddleParityReplayAll
import Nuttall.ReverseSignRegularity

namespace Nuttall

/-- A grouped signed certificate closes every rank in the block once
its analytical cutoff list is covered. -/
theorem MiddleSchurFineGroupData.signRegularFast (d : MiddleSchurFineGroupData)
    {r : ℕ} (hr : 33 ≤ r) (hr' : r < 650)
    (hlo : d.firstRank ≤ r) (hhi : r ≤ d.lastRank) (hd : d.checkFast = true)
    (hcut : ∀ row ∈ middlePreciseSliceCutoffs, row.1.firstRank ≤ r →
      r ≤ row.1.lastRank → row.1.cutoffHundredths ≤ d.cutoffHundredths) :
    signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_lowerMiddleSchur hr hr' middleParityRows_all_checked
  intro row hrow h₁ h₂ u hu hub hno
  apply d.soundFast hd hlo hhi hu _ hno
  exact hub.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hcut row hrow h₁ h₂) (by norm_num))

theorem MiddleSchurFineGroupData.integrationOrderFast_le (d : MiddleSchurFineGroupData)
    {r : ℕ} (hr : 33 ≤ r) (hr' : r < 650)
    (hlo : d.firstRank ≤ r) (hhi : r ≤ d.lastRank) (hd : d.checkFast = true)
    (hcut : ∀ row ∈ middlePreciseSliceCutoffs, row.1.firstRank ≤ r →
      r ≤ row.1.lastRank → row.1.cutoffHundredths ≤ d.cutoffHundredths) :
    kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (d.signRegularFast hr hr' hlo hhi hd hcut).strictReverseSignRegular.reverseSignRegular

#print axioms MiddleSchurFineGroupData.integrationOrderFast_le

end Nuttall
