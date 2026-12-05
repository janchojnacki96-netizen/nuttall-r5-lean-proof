import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank29Order14SharedBands11To11_checked :
    CenteredPure.checkOrderGridSharedBandSlice 29 14 124 11 1 = true := by native_decide
#print axioms centeredRank29Order14SharedBands11To11_checked
end Nuttall
