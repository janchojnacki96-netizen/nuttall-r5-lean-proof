import Nuttall.MiddleSchurHighCorners
import Nuttall.MiddleParityAssembly
import Nuttall.MiddleParityReplayAll
import Nuttall.ReverseSignRegularity

namespace Nuttall

/-- All Wronskian signs for ranks 568 through 649, the portion of the
lower middle band where the absolute diagonal bound already suffices. -/
theorem signRegularWronskians_two_mul_of_rank_568_to_649
    {r : ℕ} (hr : 568 ≤ r) (hr' : r ≤ 649) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_lowerMiddleSchur (by omega) (by omega)
    middleParityRows_all_checked
  exact shiftedMomentWronskian_pos_highMiddleSchur hr hr'

theorem kernelIntegrationOrder_le_two_mul_of_rank_568_to_649
    {r : ℕ} (hr : 568 ≤ r) (hr' : r ≤ 649) :
    kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_568_to_649 hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_of_rank_568_to_649
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_568_to_649

end Nuttall
