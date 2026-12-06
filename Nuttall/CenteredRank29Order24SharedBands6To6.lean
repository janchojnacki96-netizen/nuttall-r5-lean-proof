import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank29Order24SharedBands6To6_checked :
    CenteredPure.checkOrderGridSharedBandSlice 29 24 124 6 1 = true := by native_decide
#print axioms centeredRank29Order24SharedBands6To6_checked
end Nuttall
