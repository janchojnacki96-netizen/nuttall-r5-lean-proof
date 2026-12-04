import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank29Order4SharedBands5To5_checked :
    CenteredPure.checkOrderGridSharedBandSlice 29 4 124 5 1 = true := by native_decide
#print axioms centeredRank29Order4SharedBands5To5_checked
end Nuttall
