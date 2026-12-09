import Nuttall.CenteredRank20SharedSigns
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem kernelIntegrationOrder_le_two_mul_rank_20_shared_grid :
    kernelIntegrationOrder 20 ≤ ((2*20:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank20_shared_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_20_shared_grid

end Nuttall
