import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank29Order28SharedBands8To8_checked :
    CenteredPure.checkOrderGridSharedBandSlice 29 28 124 8 1 = true := by native_decide
#print axioms centeredRank29Order28SharedBands8To8_checked
end Nuttall
