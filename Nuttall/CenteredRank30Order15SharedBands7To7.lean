import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order15SharedBands7To7_checked :
    CenteredPure.checkOrderGridSharedBandSlice 30 15 125 7 1 = true := by native_decide
#print axioms centeredRank30Order15SharedBands7To7_checked
end Nuttall
