import Nuttall.UpperBoundRank11To16
import Nuttall.CenteredReplayRank17FastArithmetic

namespace Nuttall

theorem signs_two_mul_rank17 : signRegularWronskians (2*17) 17 :=
  signs_of_centered_smallRank_replay_fast (by decide) (by decide)
    replayRank17Fast_checked

theorem kernelIntegrationOrder_le_two_mul_rank_17 :
    kernelIntegrationOrder 17 ≤ ((2*17:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank17.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_17

end Nuttall
