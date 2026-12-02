import Nuttall.CenteredSmallRankReplayFastKernel

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem replayRank17Fast_checked :
    centeredSmallRankReplayFast 17 = true := by
  native_decide

#print axioms replayRank17Fast_checked

end Nuttall
