import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank32Order21SharedBands8To8_checked :
    CenteredPure.checkOrderGridSharedBandSlice 32 21 127 8 1 = true := by native_decide
#print axioms centeredRank32Order21SharedBands8To8_checked
end Nuttall
