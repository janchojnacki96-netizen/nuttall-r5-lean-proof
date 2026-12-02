import Nuttall.MiddleParityAssembly
import Nuttall.MiddleParityReplayAll
import Nuttall.ReverseSignRegularity

namespace Nuttall

/-- All signed Wronskians in the upper middle band, including its
zero-deficit corner and the boundaries of the analytic slices. -/
theorem signRegularWronskians_two_mul_of_rank_650_to_1311
    {r : ℕ} (hr : 650 ≤ r) (hr' : r ≤ 1311) :
    signRegularWronskians (2*r) r :=
  signRegularWronskians_two_mul_of_upperMiddleParity hr (by omega) middleParityRows_all_checked

theorem kernelIntegrationOrder_le_two_mul_of_rank_650_to_1311
    {r : ℕ} (hr : 650 ≤ r) (hr' : r ≤ 1311) :
    kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_650_to_1311 hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_of_rank_650_to_1311
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_650_to_1311

end Nuttall
