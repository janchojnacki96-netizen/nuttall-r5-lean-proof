import Nuttall.CenteredRankOrderReplayBridge
import Nuttall.CenteredRank28AllIntegerGrids
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem signs_two_mul_rank28_order_grid : signRegularWronskians (2*28) 28 := by
  apply signs_of_centered_order_grid (by decide) (by decide)
  exact centeredRank28_all_integer_grids

theorem kernelIntegrationOrder_le_two_mul_rank_28_order_grid :
    kernelIntegrationOrder 28 ≤ ((2*28:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank28_order_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_28_order_grid

end Nuttall
