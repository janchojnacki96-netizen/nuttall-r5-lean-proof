import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank31Order13SharedBands11To11_checked :
    CenteredPure.checkOrderGridSharedBandSlice 31 13 126 11 1 = true := by native_decide
#print axioms centeredRank31Order13SharedBands11To11_checked
end Nuttall
