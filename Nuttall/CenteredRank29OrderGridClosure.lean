import Nuttall.CenteredRankOrderReplayBridge
import Nuttall.CenteredRank29AllIntegerGrids
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem signs_two_mul_rank29_order_grid : signRegularWronskians (2*29) 29 := by
  apply signs_of_centered_order_grid (by decide) (by decide)
  exact centeredRank29_all_integer_grids

theorem kernelIntegrationOrder_le_two_mul_rank_29_order_grid :
    kernelIntegrationOrder 29 ≤ ((2*29:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank29_order_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_29_order_grid

end Nuttall
