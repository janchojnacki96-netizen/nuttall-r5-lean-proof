import Nuttall.CenteredRank22SharedSigns
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem kernelIntegrationOrder_le_two_mul_rank_22_shared_grid :
    kernelIntegrationOrder 22 ≤ ((2*22:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank22_shared_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_22_shared_grid

end Nuttall
