import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order29SharedBands6To6_checked :
    CenteredPure.checkOrderGridSharedBandSlice 30 29 125 6 1 = true := by native_decide
#print axioms centeredRank30Order29SharedBands6To6_checked
end Nuttall
