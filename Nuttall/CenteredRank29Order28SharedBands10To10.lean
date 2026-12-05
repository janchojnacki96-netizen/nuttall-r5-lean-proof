import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank29Order28SharedBands10To10_checked :
    CenteredPure.checkOrderGridSharedBandSlice 29 28 124 10 1 = true := by native_decide
#print axioms centeredRank29Order28SharedBands10To10_checked
end Nuttall
