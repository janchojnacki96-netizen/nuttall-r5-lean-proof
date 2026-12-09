import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank29Order24SharedBands4To4_checked :
    CenteredPure.checkOrderGridSharedBandSlice 29 24 124 4 1 = true := by native_decide
#print axioms centeredRank29Order24SharedBands4To4_checked
end Nuttall
