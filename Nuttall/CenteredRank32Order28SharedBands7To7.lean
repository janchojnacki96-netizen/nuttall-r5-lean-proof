import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank32Order28SharedBands7To7_checked :
    CenteredPure.checkOrderGridSharedBandSlice 32 28 127 7 1 = true := by native_decide
#print axioms centeredRank32Order28SharedBands7To7_checked
end Nuttall
