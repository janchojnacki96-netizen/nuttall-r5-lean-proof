import Nuttall.CenteredReplayFastCells

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank18K7To9_checked :
    ∀ K ∈ Finset.Icc 7 9, centeredSmallRankReplayFastBand 18 K = true := by
  native_decide

#print axioms rank18K7To9_checked

end Nuttall
