import Nuttall.CenteredRankOrderReplayBridge
import Nuttall.CenteredRank26AllIntegerGrids
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem signs_two_mul_rank26_order_grid : signRegularWronskians (2*26) 26 := by
  apply signs_of_centered_order_grid (by decide) (by decide)
  exact centeredRank26_all_integer_grids

theorem kernelIntegrationOrder_le_two_mul_rank_26_order_grid :
    kernelIntegrationOrder 26 ≤ ((2*26:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank26_order_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_26_order_grid

end Nuttall
