import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank29Order27SharedBands9To9_checked :
    CenteredPure.checkOrderGridSharedBandSlice 29 27 124 9 1 = true := by native_decide
#print axioms centeredRank29Order27SharedBands9To9_checked
end Nuttall
