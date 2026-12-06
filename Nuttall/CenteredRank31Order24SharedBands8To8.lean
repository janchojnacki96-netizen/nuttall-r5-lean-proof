import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank31Order24SharedBands8To8_checked :
    CenteredPure.checkOrderGridSharedBandSlice 31 24 126 8 1 = true := by native_decide
#print axioms centeredRank31Order24SharedBands8To8_checked
end Nuttall
