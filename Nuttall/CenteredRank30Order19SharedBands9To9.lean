import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order19SharedBands9To9_checked :
    CenteredPure.checkOrderGridSharedBandSlice 30 19 125 9 1 = true := by native_decide
#print axioms centeredRank30Order19SharedBands9To9_checked
end Nuttall
