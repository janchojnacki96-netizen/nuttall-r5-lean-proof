import Nuttall.CenteredSmallRankReplayFastKernel

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem replay14To16Fast_checked :
    ∀ r ∈ Finset.Icc 14 16, centeredSmallRankReplayFast r = true := by
  native_decide

#print axioms replay14To16Fast_checked

end Nuttall
