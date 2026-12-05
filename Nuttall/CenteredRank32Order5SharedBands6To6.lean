import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank32Order5SharedBands6To6_checked :
    CenteredPure.checkOrderGridSharedBandSlice 32 5 127 6 1 = true := by native_decide
#print axioms centeredRank32Order5SharedBands6To6_checked
end Nuttall
