import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order17SharedBands3To3_checked :
    CenteredPure.checkOrderGridSharedBandSlice 30 17 125 3 1 = true := by native_decide
#print axioms centeredRank30Order17SharedBands3To3_checked
end Nuttall
