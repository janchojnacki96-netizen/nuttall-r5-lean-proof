import Nuttall.MiddleSchurCoarseMediumChecked
import Nuttall.MiddleSchurHighChecked
import Nuttall.MiddleParityUpperChecked

namespace Nuttall

/-- Global strict signs across the checked consecutive middle ranks. -/
theorem signRegularWronskians_two_mul_of_rank_312_to_1311 {r : ℕ}
    (hr : 312 ≤ r) (hr' : r ≤ 1311) : signRegularWronskians (2*r) r := by
  by_cases h : r ≤ 567
  · exact signRegularWronskians_two_mul_of_rank_312_to_567 hr h
  by_cases h' : r ≤ 649
  · exact signRegularWronskians_two_mul_of_rank_568_to_649 (by omega) h'
  · exact signRegularWronskians_two_mul_of_rank_650_to_1311 (by omega) hr'

/-- The expected upper bound over a consecutive block of one thousand ranks. -/
theorem kernelIntegrationOrder_le_two_mul_of_rank_312_to_1311 {r : ℕ}
    (hr : 312 ≤ r) (hr' : r ≤ 1311) :
    kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_312_to_1311 hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_of_rank_312_to_1311
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_312_to_1311

end Nuttall
