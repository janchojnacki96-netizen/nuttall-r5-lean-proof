import Nuttall.CenteredReplayFastCells

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank18K5To6_checked :
    ∀ K ∈ Finset.Icc 5 6, centeredSmallRankReplayFastBand 18 K = true := by
  native_decide

#print axioms rank18K5To6_checked

end Nuttall
