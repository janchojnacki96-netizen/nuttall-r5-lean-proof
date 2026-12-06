import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank32Order20SharedBands6To6_checked :
    CenteredPure.checkOrderGridSharedBandSlice 32 20 127 6 1 = true := by native_decide
#print axioms centeredRank32Order20SharedBands6To6_checked
end Nuttall
