import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order30SharedBands4To4_checked :
    CenteredPure.checkOrderGridSharedBandSlice 30 30 125 4 1 = true := by native_decide
#print axioms centeredRank30Order30SharedBands4To4_checked
end Nuttall
