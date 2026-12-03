import Nuttall.CenteredRank21SharedSigns
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem kernelIntegrationOrder_le_two_mul_rank_21_shared_grid :
    kernelIntegrationOrder 21 ≤ ((2*21:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank21_shared_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_21_shared_grid

end Nuttall
