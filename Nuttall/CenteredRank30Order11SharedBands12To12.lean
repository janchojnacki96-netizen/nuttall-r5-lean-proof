import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order11SharedBands12To12_checked :
    CenteredPure.checkOrderGridSharedBandSlice 30 11 125 12 1 = true := by native_decide
#print axioms centeredRank30Order11SharedBands12To12_checked
end Nuttall
