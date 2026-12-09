import Nuttall.CenteredRankOrderReplayBridge
import Nuttall.CenteredRank25AllIntegerGrids
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem signs_two_mul_rank25_order_grid : signRegularWronskians (2*25) 25 := by
  apply signs_of_centered_order_grid (by decide) (by decide)
  exact centeredRank25_all_integer_grids

theorem kernelIntegrationOrder_le_two_mul_rank_25_order_grid :
    kernelIntegrationOrder 25 ≤ ((2*25:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank25_order_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_25_order_grid

end Nuttall
