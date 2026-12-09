import Nuttall.CenteredRank23SharedSigns
import Nuttall.ReverseSignRegularity

namespace Nuttall

theorem kernelIntegrationOrder_le_two_mul_rank_23_shared_grid :
    kernelIntegrationOrder 23 ≤ ((2*23:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank23_shared_grid.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_23_shared_grid

end Nuttall
