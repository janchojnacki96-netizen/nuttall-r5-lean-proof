import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank32Order20SharedBands3To3_checked :
    CenteredPure.checkOrderGridSharedBandSlice 32 20 127 3 1 = true := by native_decide
#print axioms centeredRank32Order20SharedBands3To3_checked
end Nuttall
