import Nuttall.CenteredRankOrderReplayBridge
import Nuttall.CenteredRank22SharedCompleteGrid

namespace Nuttall

/-- Assemble the exact grid with the analytical passage between the grid
cells, at the knots, and in the unbounded tail. -/
theorem signs_two_mul_rank22_shared_grid : signRegularWronskians (2*22) 22 := by
  apply signs_of_centered_order_grid (by decide) (by decide)
  exact centeredRank22_all_shared_grids

#print axioms signs_two_mul_rank22_shared_grid

end Nuttall
