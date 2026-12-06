import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order22SharedBands4To4_checked :
    CenteredPure.checkOrderGridSharedBandSlice 30 22 125 4 1 = true := by native_decide
#print axioms centeredRank30Order22SharedBands4To4_checked
end Nuttall
