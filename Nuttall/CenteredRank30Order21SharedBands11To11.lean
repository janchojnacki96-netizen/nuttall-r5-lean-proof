import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order21SharedBands11To11_checked :
    CenteredPure.checkOrderGridSharedBandSlice 30 21 125 11 1 = true := by native_decide
#print axioms centeredRank30Order21SharedBands11To11_checked
end Nuttall
