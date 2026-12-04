import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank31Order7SharedBands7To7_checked :
    CenteredPure.checkOrderGridSharedBandSlice 31 7 126 7 1 = true := by native_decide
#print axioms centeredRank31Order7SharedBands7To7_checked
end Nuttall
