import Nuttall.CenteredRankSharedBandSlices

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank29Order3SharedBands11To11_checked :
    CenteredPure.checkOrderGridSharedBandSlice 29 3 124 11 1 = true := by native_decide

#print axioms centeredRank29Order3SharedBands11To11_checked

end Nuttall
