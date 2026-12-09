import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank31Order11SharedBands10To10_checked :
    CenteredPure.checkOrderGridSharedBandSlice 31 11 126 10 1 = true := by native_decide
#print axioms centeredRank31Order11SharedBands10To10_checked
end Nuttall
