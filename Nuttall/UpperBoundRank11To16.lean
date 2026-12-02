import Nuttall.CenteredReplay11To13
import Nuttall.CenteredReplay14To16Fast
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem signRegularWronskians_two_mul_of_rank_11_to_16 {r : ℕ}
    (hr : 11 ≤ r) (hr' : r ≤ 16) : signRegularWronskians (2*r) r := by
  by_cases h : r ≤ 13
  · exact signs_two_mul_rank11To13 hr h
  · exact signs_two_mul_rank14To16_fast (by omega) hr'

theorem kernelIntegrationOrder_le_two_mul_of_rank_11_to_16 {r : ℕ}
    (hr : 11 ≤ r) (hr' : r ≤ 16) :
    kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_11_to_16 hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_11_to_16

end Nuttall
