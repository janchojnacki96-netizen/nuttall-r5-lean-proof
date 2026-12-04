import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank31Order16SharedBands9To9_checked :
    CenteredPure.checkOrderGridSharedBandSlice 31 16 126 9 1 = true := by native_decide
#print axioms centeredRank31Order16SharedBands9To9_checked
end Nuttall
