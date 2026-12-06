import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank31Order18SharedBands5To5_checked :
    CenteredPure.checkOrderGridSharedBandSlice 31 18 126 5 1 = true := by native_decide
#print axioms centeredRank31Order18SharedBands5To5_checked
end Nuttall
