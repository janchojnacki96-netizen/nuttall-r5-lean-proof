import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank32Order5SharedBands9To9_checked :
    CenteredPure.checkOrderGridSharedBandSlice 32 5 127 9 1 = true := by native_decide
#print axioms centeredRank32Order5SharedBands9To9_checked
end Nuttall
