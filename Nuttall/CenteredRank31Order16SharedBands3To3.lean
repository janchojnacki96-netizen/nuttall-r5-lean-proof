import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank31Order16SharedBands3To3_checked :
    CenteredPure.checkOrderGridSharedBandSlice 31 16 126 3 1 = true := by native_decide
#print axioms centeredRank31Order16SharedBands3To3_checked
end Nuttall
