import Nuttall.CenteredRank19SharedSigns
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem kernelIntegrationOrder_le_two_mul_rank_19_shared_grid :
    kernelIntegrationOrder 19 ≤ ((2*19:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank19_shared_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_19_shared_grid

end Nuttall
