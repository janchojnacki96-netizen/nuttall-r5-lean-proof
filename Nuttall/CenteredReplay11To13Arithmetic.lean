import Nuttall.CenteredSmallRankReplayKernel

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem replay11To13_checked :
    ∀ r ∈ Finset.Icc 11 13, centeredSmallRankReplay r = true := by
  native_decide

end Nuttall
