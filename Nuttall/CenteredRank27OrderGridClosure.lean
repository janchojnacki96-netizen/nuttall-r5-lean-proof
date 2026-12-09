import Nuttall.CenteredRankOrderReplayBridge
import Nuttall.CenteredRank27AllIntegerGrids
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem signs_two_mul_rank27_order_grid : signRegularWronskians (2*27) 27 := by
  apply signs_of_centered_order_grid (by decide) (by decide)
  exact centeredRank27_all_integer_grids

theorem kernelIntegrationOrder_le_two_mul_rank_27_order_grid :
    kernelIntegrationOrder 27 ≤ ((2*27:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank27_order_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_27_order_grid

end Nuttall
