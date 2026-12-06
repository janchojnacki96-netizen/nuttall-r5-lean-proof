import Nuttall.CenteredReplayFastCells

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank18K3To4_checked :
    ∀ K ∈ Finset.Icc 3 4, centeredSmallRankReplayFastBand 18 K = true := by
  native_decide

#print axioms rank18K3To4_checked

end Nuttall
