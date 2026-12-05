import Nuttall.CenteredRankOrderReplayBridge
import Nuttall.CenteredRank24AllIntegerGrids
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem signs_two_mul_rank24_order_grid : signRegularWronskians (2*24) 24 := by
  apply signs_of_centered_order_grid (by decide) (by decide)
  exact centeredRank24_all_integer_grids

theorem kernelIntegrationOrder_le_two_mul_rank_24_order_grid :
    kernelIntegrationOrder 24 ≤ ((2*24:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank24_order_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_24_order_grid

end Nuttall
