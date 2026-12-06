import Nuttall.MiddleSchurFineRank34Data
import Nuttall.MiddleSchurFineRankDataClosure

namespace Nuttall

private theorem fineRank34_cutoff_bound :
    ∀ x ∈ middlePreciseSliceCutoffs, x.1.firstRank ≤ 34 → 34 ≤ x.1.lastRank →
      x.1.cutoffHundredths ≤ fineRank34.cutoffHundredths := by native_decide

theorem signRegularWronskians_two_mul_rank_34 : signRegularWronskians (2*34) 34 :=
  fineRank34.signRegular (by decide) (by decide) fineRank34_checked fineRank34_cutoff_bound

theorem kernelIntegrationOrder_le_two_mul_rank_34 :
    kernelIntegrationOrder 34 ≤ ((2*34 : ℕ) : ℕ∞) :=
  fineRank34.integrationOrder_le (by decide) (by decide) fineRank34_checked fineRank34_cutoff_bound

#print axioms kernelIntegrationOrder_le_two_mul_rank_34

end Nuttall
