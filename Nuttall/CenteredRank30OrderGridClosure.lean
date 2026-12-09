import Nuttall.CenteredRankOrderReplayBridge
import Nuttall.CenteredRank30AllIntegerGrids
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem signs_two_mul_rank30_order_grid : signRegularWronskians (2*30) 30 := by
  apply signs_of_centered_order_grid (by decide) (by decide)
  exact centeredRank30_all_integer_grids

theorem kernelIntegrationOrder_le_two_mul_rank_30_order_grid :
    kernelIntegrationOrder 30 ≤ ((2*30:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank30_order_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_30_order_grid

end Nuttall
