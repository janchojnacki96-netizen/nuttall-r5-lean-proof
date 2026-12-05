import Nuttall.AnalyticUpperBound
import Nuttall.LimitTwoReduction

namespace Nuttall

open Filter
open scoped Topology

/-- The proved analytic upper bound supplies the upper side of §13.
Only the draft's analytic exclusion of weak RR remains as a hypothesis. -/
theorem kernelIntegrationOrder_tendsto_two_of_sampled_RR_failure
    (hexcl : ∀ᶠ q : ℕ in atTop, ¬ reverseSignRegular (psi (2*q)) (limitTwoWindow q)) :
    Tendsto (fun r : ℕ => ((kernelIntegrationOrder r).toNat : ℝ) / (r : ℝ)) atTop (𝓝 2) :=
  kernelIntegrationOrder_tendsto_two_of_exclusion hexcl eventually_kernelIntegrationOrder_le_two_mul

#print axioms kernelIntegrationOrder_tendsto_two_of_sampled_RR_failure

end Nuttall
