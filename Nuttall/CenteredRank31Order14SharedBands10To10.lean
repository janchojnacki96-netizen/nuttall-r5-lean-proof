import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank31Order14SharedBands10To10_checked :
    CenteredPure.checkOrderGridSharedBandSlice 31 14 126 10 1 = true := by native_decide
#print axioms centeredRank31Order14SharedBands10To10_checked
end Nuttall
