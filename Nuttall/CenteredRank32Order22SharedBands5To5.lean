import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank32Order22SharedBands5To5_checked :
    CenteredPure.checkOrderGridSharedBandSlice 32 22 127 5 1 = true := by native_decide
#print axioms centeredRank32Order22SharedBands5To5_checked
end Nuttall
