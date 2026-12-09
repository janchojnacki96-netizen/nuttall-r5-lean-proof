import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank31Order8SharedBands12To12_checked :
    CenteredPure.checkOrderGridSharedBandSlice 31 8 126 12 1 = true := by native_decide
#print axioms centeredRank31Order8SharedBands12To12_checked
end Nuttall
