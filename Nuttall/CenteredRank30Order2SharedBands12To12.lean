import Nuttall.CenteredRankSharedBandSlices

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order2SharedBands12To12_checked :
    CenteredPure.checkOrderGridSharedBandSlice 30 2 125 12 1 = true := by native_decide

#print axioms centeredRank30Order2SharedBands12To12_checked

end Nuttall
