import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order16SharedBands5To5_checked :
    CenteredPure.checkOrderGridSharedBandSlice 30 16 125 5 1 = true := by native_decide
#print axioms centeredRank30Order16SharedBands5To5_checked
end Nuttall
