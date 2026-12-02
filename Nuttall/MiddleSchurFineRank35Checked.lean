import Nuttall.MiddleSchurFineRank35Data
import Nuttall.MiddleSchurFineRankDataClosure

namespace Nuttall

private theorem fineRank35_cutoff_bound :
    ∀ x ∈ middlePreciseSliceCutoffs, x.1.firstRank ≤ 35 → 35 ≤ x.1.lastRank →
      x.1.cutoffHundredths ≤ fineRank35.cutoffHundredths := by native_decide

theorem signRegularWronskians_two_mul_rank_35 : signRegularWronskians (2*35) 35 :=
  fineRank35.signRegular (by decide) (by decide) fineRank35_checked fineRank35_cutoff_bound

theorem kernelIntegrationOrder_le_two_mul_rank_35 :
    kernelIntegrationOrder 35 ≤ ((2*35 : ℕ) : ℕ∞) :=
  fineRank35.integrationOrder_le (by decide) (by decide) fineRank35_checked fineRank35_cutoff_bound

#print axioms kernelIntegrationOrder_le_two_mul_rank_35

end Nuttall
