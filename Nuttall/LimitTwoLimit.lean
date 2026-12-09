import Nuttall.AnalyticUpperBound
import Nuttall.LimitTwoMellinExclusion

/-! The asymptotic integration order of the full theta kernel. -/
namespace Nuttall

open Filter
open scoped Topology

/-- For the full theta kernel the minimum number of integrations divided by
rank tends to `2`. The lower bound uses the actual theta-mode exclusion,
and the upper bound comes from the analytic strict signs at level `2*r`. -/
theorem kernelIntegrationOrder_tendsto_two :
    Tendsto (fun r : ℕ => ((kernelIntegrationOrder r).toNat : ℝ) / (r : ℝ)) atTop (𝓝 2) :=
  kernelIntegrationOrder_tendsto_two_of_exclusion
    LimitTwo.eventually_not_reverseSignRegular_theta_critical_window
    eventually_kernelIntegrationOrder_le_two_mul

#print axioms kernelIntegrationOrder_tendsto_two

end Nuttall
