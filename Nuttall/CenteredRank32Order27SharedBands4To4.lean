import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank32Order27SharedBands4To4_checked :
    CenteredPure.checkOrderGridSharedBandSlice 32 27 127 4 1 = true := by native_decide
#print axioms centeredRank32Order27SharedBands4To4_checked
end Nuttall
