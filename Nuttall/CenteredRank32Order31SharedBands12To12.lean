import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank32Order31SharedBands12To12_checked :
    CenteredPure.checkOrderGridSharedBandSlice 32 31 127 12 1 = true := by native_decide
#print axioms centeredRank32Order31SharedBands12To12_checked
end Nuttall
